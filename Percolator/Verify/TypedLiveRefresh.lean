import Percolator.Verify.TypedLiqMultiLegFinal
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiveRefresh

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedLiqForwardHelpers

/-- Saturating insurance NAV, exactly as in the runtime. -/
def frontNav (M : Market) : UInt64 :=
  if M.insurance > 0xFFFFFFFFFFFFFFFF - M.insFronted then 0xFFFFFFFFFFFFFFFF
  else M.insurance + M.insFronted

def frontCap (M : Market) : UInt64 :=
  if M.maxFrontBps.toUInt64 == BPS_DEN then frontNav M
  else UInt64.ofNat ((frontNav M).toNat * M.maxFrontBps.toUInt64.toNat / BPS_DEN.toNat)

def frontAvail (M : Market) : UInt64 :=
  if frontCap M > M.insFronted then
    if frontCap M - M.insFronted < M.insurance then frontCap M - M.insFronted else M.insurance
  else 0

/-- Pure description of the three active-market winner outcomes. No execution premise. -/
inductive Payout (D : Dex) (M : Market) (H : PortfolioHeader) (pp : UInt64) :
    Dex → Market → PortfolioHeader → UInt64 → Prop
  | deferred : Payout D M H pp D M H pp
  | pool : Payout D M H pp
      { D with totalResidual := D.totalResidual - pp, totalCapital := D.totalCapital + pp }
      { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp }
      { H with capital := H.capital + pp } 0
  | fronted : Payout D M H pp
      { D with totalResidual := D.totalResidual - minU pp M.realizedPool,
               totalInsurance := D.totalInsurance - (pp - minU pp M.realizedPool),
               totalCapital := D.totalCapital + pp }
      { M with realizedPool := M.realizedPool - minU pp M.realizedPool,
               insurance := M.insurance - (pp - minU pp M.realizedPool),
               insFronted := M.insFronted + (pp - minU pp M.realizedPool),
               cumFronted := M.cumFronted + (pp - minU pp M.realizedPool),
               totalPosPnl := M.totalPosPnl - pp }
      { H with capital := H.capital + pp } 0

/-- Checked arithmetic obligations for realization. The funding test itself is unrestricted. -/
structure PayoutFits (D : Dex) (M : Market) (H : PortfolioHeader) (pp : UInt64) : Prop where
  posTot : pp.toNat ≤ M.totalPosPnl.toNat
  residual : (minU pp M.realizedPool).toNat ≤ D.totalResidual.toNat
  insurance : M.totalPosPnl ≤ M.realizedPool + frontAvail M →
    (pp - minU pp M.realizedPool).toNat ≤ M.insurance.toNat
  totalInsurance : M.totalPosPnl ≤ M.realizedPool + frontAvail M →
    (pp - minU pp M.realizedPool).toNat ≤ D.totalInsurance.toNat
  fronted : M.totalPosPnl ≤ M.realizedPool + frontAvail M →
    M.insFronted.toNat + (pp - minU pp M.realizedPool).toNat < 2 ^ 64
  capital : H.capital.toNat + pp.toNat < 2 ^ 64
  totalCapital : D.totalCapital.toNat + pp.toNat < 2 ^ 64
  available : M.realizedPool.toNat + (frontAvail M).toNat < 2 ^ 64
  cap : (frontNav M).toNat * M.maxFrontBps.toUInt64.toNat / BPS_DEN.toNat < 2 ^ 64

private theorem afterAction {α β : Type} {op : SolanaM α} {k : α → SolanaM β}
    {s : SvmState} {Q : β → SvmState → Prop}
    (run : ∃ a t, op s = .ok a t)
    (next : ∀ a t, (op >>= pure) s = .ok a t → ExecAuto.ExecOk (k a) t Q) :
    ExecAuto.ExecOk (op >>= k) s Q := by
  obtain ⟨a, t, h⟩ := run
  exact ExecAuto.ExecOk.bind_of_eq h (next a t (bind_step h rfl))

local macro "live_act " h:ident run:term : tactic => `(tactic| (
  refine afterAction $run fun _ _ $h => ?_
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))

/-- Constructive fronting, including the insufficient-total-funding branch. -/
theorem fronted_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (pp : UInt64) (fits : PayoutFits D M H pp) :
    ∃ r t D' M' H', realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl (frontAvail M) s = .ok r t ∧
      Ctx s0 t d m p lp D' M' H' L ∧ Payout D M H pp D' M' H' r := by
  suffices ExecAuto.ExecOk (realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl (frontAvail M)) s
      (fun r t => ∃ D' M' H', Ctx s0 t d m p lp D' M' H' L ∧ Payout D M H pp D' M' H' r) by
    obtain ⟨r, t, run, D', M', H', ct, pay⟩ := this
    exact ⟨r, t, D', M', H', run, ct, pay⟩
  unfold realizeFrontedPnl
  refine ExecAuto.ExecOk.bind_of_eq (checkedAdd64_succeeds _ _ s fits.available) ?_
  by_cases funded : (decide (M.realizedPool + frontAvail M ≥ M.totalPosPnl) &&
      decide (pp ≤ M.totalPosPnl)) = true
  · rw [ite_eq_left funded]
    have funding : M.totalPosPnl ≤ M.realizedPool + frontAvail M := by
      exact ((Bool.and_eq_true ..).mp funded).1 |> of_decide_eq_true
    have rLe : (minU pp M.realizedPool).toNat ≤ M.realizedPool.toNat := by
      rw [minU_toNat]
      exact Nat.min_le_right _ _
    dsimp only
    by_cases rpos : (if pp < M.realizedPool then pp else M.realizedPool) > 0
    case' pos =>
      rw [ite_eq_left rpos]
      live_act h op17_sub_ok (show _ ≤ (Market.read _ m).realizedPool.toNat from c.rm ▸ rLe)
      live_act h op17_sub_ok (show _ ≤ (Dex.read _ d).totalResidual.toNat from c.rd ▸ fits.residual)
    case' neg => rw [ite_eq_right rpos]
    all_goals
      by_cases ipos : pp - (if pp < M.realizedPool then pp else M.realizedPool) > 0
      case' pos =>
        rw [ite_eq_left ipos]
        live_act h op17_sub_ok
          (show _ ≤ (Market.read _ m).insurance.toNat from c.rm ▸ fits.insurance funding)
        live_act h op17_sub_ok
          (show _ ≤ (Dex.read _ d).totalInsurance.toNat from c.rd ▸ fits.totalInsurance funding)
        live_act h op17_add_ok
          (show (Market.read _ m).insFronted.toNat + _ < _ from c.rm ▸ fits.fronted funding)
        refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.cumFronted c.rm) ?_
        live_act h ⟨(), _, rfl⟩
      case' neg => rw [ite_eq_right ipos]
      all_goals
        live_act h op17_add_ok
          (show (PortfolioHeader.read _ p).capital.toNat + _ < _ from c.rh ▸ fits.capital)
        live_act h op17_add_ok
          (show (Dex.read _ d).totalCapital.toNat + _ < _ from c.rd ▸ fits.totalCapital)
        live_act h op17_sub_ok
          (show _ ≤ (Market.read _ m).totalPosPnl.toNat from c.rm ▸ fits.posTot)
        refine ⟨0, _, rfl, _, _, _, ?_, Payout.fronted⟩
        try have rz := u64_eq_zero_of_not_pos rpos
        try have iz := u64_eq_zero_of_not_pos ipos
        simp_all only [minU, UInt64.sub_zero, UInt64.add_zero]

  · rw [ite_eq_right funded]
    exact ⟨pp, s, rfl, D, M, H, c, Payout.deferred⟩

/-- Realized, fronted and deferred outcomes, without an oracle-age assumption. -/
theorem winner_exists {d m p : Ptr} {i : UInt64} (f : Frame d m p (legPtrAt p i))
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 8)
    (pp : UInt64) (active : M.status = STATUS_ACTIVE) (fits : PayoutFits D M H pp) :
    ∃ r t D' M' H', realizeWinnerPnl d m p pp s = .ok r t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L ∧ Payout D M H pp D' M' H' r := by
  by_cases zero : pp = 0
  · subst zero
    exact ⟨0, s, D, M, H, rfl, c, Payout.deferred⟩
  by_cases pool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat
  · have ppool : pp.toNat ≤ M.realizedPool.toNat := Nat.le_trans fits.posTot pool
    have mn : minU pp M.realizedPool = pp := by
      apply UInt64.toNat_inj.mp
      rw [minU_toNat, Nat.min_eq_left ppool]
    obtain ⟨t, run, -, ct⟩ := realize_paid_exists f c pp active pool fits.posTot ppool
      (mn ▸ fits.residual) fits.capital fits.totalCapital
    exact ⟨0, t, _, _, _, run, ct, Payout.pool⟩
  suffices ExecAuto.ExecOk (realizeWinnerPnl d m p pp) s
      (fun r t => ∃ D' M' H', Ctx s0 t d m p (legPtrAt p i) D' M' H' L ∧
        Payout D M H pp D' M' H' r) by
    obtain ⟨r, t, run, D', M', H', ct, pay⟩ := this
    exact ⟨r, t, D', M', H', run, ct, pay⟩
  unfold realizeWinnerPnl
  rw [ite_eq_right (by simpa using zero)]
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.realizedPool c.rm) ?_
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.totalPosPnl c.rm) ?_
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.status c.rm) ?_
  rw [ite_eq_right (by simp [active]), ite_eq_right (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    exact fun h => pool h.1)]
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.maxFrontBps c.rm) ?_
  split
  · refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.insurance c.rm) ?_
    refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.insFronted c.rm) ?_
    change ExecAuto.ExecOk (do
      let cap ← if M.maxFrontBps.toUInt64 == BPS_DEN then pure (frontNav M)
        else mulDiv64 (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN
      realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl
        (if cap > M.insFronted then
          if cap - M.insFronted < M.insurance then cap - M.insFronted else M.insurance else 0)) s _
    have capRun : ∃ a, (if M.maxFrontBps.toUInt64 == BPS_DEN then pure (frontNav M)
        else mulDiv64 (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN) s = .ok (frontCap M) a ∧
        MemStackOr s a (fun _ => False) := by
      by_cases full : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
      · exact ⟨s, by simp [full, frontCap], MemStackOr.refl _ _⟩
      · obtain ⟨q, a, run, val, -, -, mem, -⟩ := mulDiv64_succeeds_full
          (frontNav M) M.maxFrontBps.toUInt64 BPS_DEN s (by decide) fits.cap room
        have eq : q = frontCap M := by
          apply UInt64.toNat_inj.mp
          simp only [frontCap, full, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt fits.cap]
          exact val
        exact ⟨a, by simpa [full, eq] using run, memStackOr_false_of_stack mem⟩
    obtain ⟨a, run, mem⟩ := capRun
    by_cases full : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
    all_goals
      simp only [full, Bool.false_eq_true, ↓reduceIte] at run ⊢
      refine ExecAuto.ExecOk.bind_of_eq run ?_
      obtain ⟨r, t, D', M', H', run, ct, pay⟩ := fronted_exists f (c.stackOnly f mem) pp fits
      exact ⟨r, t, run, D', M', H', ct, pay⟩
  · exact ⟨pp, s, rfl, D, M, H, c, Payout.deferred⟩

private theorem eval_bind {α β : Type} {op : SolanaM α} {s t : SvmState} {a : α}
    (h : op s = .ok a t) (k : α → SolanaM β) : (op >>= k) s = k a t := by
  change (match op s with | .ok a u => k a u | .err e u => .err e u) = _
  rw [h]

/-- Pure state after the mark-to-market prefix, before realizing positive PnL. -/
def markedD (D : Dex) (H : PortfolioHeader) (L : Leg) (M : Market) : Dex :=
  if kSideOf L M < L.entryK then solventD D H L M else D

def markedM (H : PortfolioHeader) (L : Leg) (M : Market) : Market :=
  if kSideOf L M < L.entryK then solventM H L M
  else { M with totalPosPnl := M.totalPosPnl + winGain L M }

def markedH (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  if kSideOf L M < L.entryK then solventH H L M else H

def markedL (H : PortfolioHeader) (L : Leg) (M : Market) : Leg :=
  { (if kSideOf L M < L.entryK then solventL H L M else L) with entryK := kSideOf L M }

def markedPnl (L : Leg) (M : Market) : UInt64 :=
  if kSideOf L M < L.entryK then L.posPnl - solventBurn L M else L.posPnl + winGain L M

/-- Overflow/underflow obligations for the solvent-loss waterfall. -/
structure LossFits (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  posTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  debit : (solventDebit H L M).toNat ≤ D.totalCapital.toNat
  insurance : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64
  totalInsurance : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64
  pool : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64
  residual : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64

/-- The mark-to-market prefix of settlement, isolated to expose its constructive witness. -/
def markLeg (d m p i : Ptr) : SolanaM UInt64 := do
  let side ← Leg.get_side (legPtrAt p i)
  let raw ← Leg.get_rawBasis (legPtrAt p i)
  let pp ← Leg.get_posPnl (legPtrAt p i)
  if side != SIDE_FLAT && raw > 0 then
    let k ← loadU64 m (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)
    let entry ← Leg.get_entryK (legPtrAt p i)
    let pp ← if k > entry then do
        let gain ← mulDiv64Sat raw (k - entry) (POS_SCALE * K_SCALE)
        creditSatGain m pp gain
      else if entry > k then do
        let loss ← mulDiv64CeilSat raw (entry - k) (POS_SCALE * K_SCALE)
        let (r, _) ← settleFirewallLoss d m p (legPtrAt p i) pp loss false
        pure r
      else pure pp
    Leg.set_entryK (legPtrAt p i) k
    pure pp
  else pure pp

theorem mark_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (fits : kSideOf L M < L.entryK → LossFits D M H L) :
    ∃ t, markLeg d m p i s = .ok (markedPnl L M) t ∧
      Ctx s0 t d m p (legPtrAt p i) (markedD D H L M) (markedM H L M)
        (markedH H L M) (markedL H L M) ∧ StackRoom t 48 ∧
      (∀ slot, settleAndRefreshLeg d m p i slot false s =
        (do
          let pp ← markLeg d m p i
          let r ← realizeWinnerPnl d m p pp
          Leg.set_posPnl (legPtrAt p i) r
          syncLegMargins m p i slot
          pure 0) s) := by
  have f := pf.leg hi
  have rs : Leg.get_side (legPtrAt p i) s = .ok L.side s := fieldRun Leg.side c.rl
  have rr : Leg.get_rawBasis (legPtrAt p i) s = .ok L.rawBasis s := fieldRun Leg.rawBasis c.rl
  have rp : Leg.get_posPnl (legPtrAt p i) s = .ok L.posPnl s := fieldRun Leg.posPnl c.rl
  have re : Leg.get_entryK (legPtrAt p i) s = .ok L.entryK s := fieldRun Leg.entryK c.rl
  have act : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro side risk
  have loadK := Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
    Market.kLongOff Market.kShortOff M.kLong M.kShort
    (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
  change loadU64 m (if L.side == SIDE_LONG then Market.kLongOff else Market.kShortOff) s =
    .ok (kSideOf L M) s at loadK
  by_cases loss : kSideOf L M < L.entryK
  · obtain ⟨q, a, qr, qv, qs⟩ := mulDiv64CeilSat_exists L.rawBasis (L.entryK - kSideOf L M)
      (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
    have qe : q = coverLossU L M := by
      apply UInt64.toNat_inj.mp
      rw [coverLossU_toNat, legLossNat, ite_eq_left loss]
      exact qv
    subst qe
    have ca := c.stackOnly f qs.2.1
    have fit := fits loss
    obtain ⟨b, br, bsp, cb⟩ := solvent_firewall_exists f ca solvent fit.posTot fit.locked fit.debit
      fit.insurance fit.totalInsurance fit.pool fit.residual
    obtain ⟨t, er, esp, ct⟩ := ctx_set_Leg_entryK f cb (kSideOf L M)
    have roomT : StackRoom t 48 :=
      ((qs.1.room_after (room.mono (by omega))).of_sp_eq bsp).of_sp_eq esp
    have run : markLeg d m p i s = .ok (markedPnl L M) t := by
      unfold markLeg
      refine bind_step rs (bind_step rr
        (bind_step rp ?_))
      rw [ite_eq_left act]
      refine bind_step loadK (bind_step re ?_)
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt loss)), ite_eq_left loss]
      rw [eval_bind qr, eval_bind br]
      exact bind_step rfl (bind_step er (by simp [markedPnl, loss]))
    refine ⟨t, run, ?_, roomT, ?_⟩
    · simpa only [markedD, markedM, markedH, markedL, solventD, solventM, solventH, solventL, loss, ↓reduceIte] using ct
    · intro slot
      rw [eval_bind run]
      unfold settleAndRefreshLeg
      simp only [eval_bind rs, eval_bind rr,
        eval_bind rp, act, ↓reduceIte, eval_bind loadK,
        eval_bind re]
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt loss)), ite_eq_left loss]
      rw [eval_bind qr, eval_bind br]
      rw [ite_eq_right (by decide : ¬ (0 : UInt64) > 0), eval_bind er]
      simp only [markedPnl, loss, ↓reduceIte]
  · by_cases win : L.entryK < kSideOf L M
    · obtain ⟨g, a, gr, gs, gm⟩ := coverMulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK)
        (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
      obtain ⟨gv, -⟩ := mulDiv64Sat_spec (by decide) (room.mono (by omega)) gr
      have ca := c.stackOnly f gm
      obtain ⟨pp, b, br⟩ : ∃ pp b, creditSatGain m L.posPnl g a = .ok pp b := ⟨_, _, rfl⟩
      obtain ⟨rfl, bsp, -, cb⟩ := creditSatGain_spec f _ _ _ _ _ ca.rd ca.rm ca.rh ca.rl br
      have gain : winGain L M = satAddGain g L.posPnl M.totalPosPnl := by
        rw [winGain, ite_eq_left win, winRawGain, ← gv, UInt64.ofNat_toNat]
      obtain ⟨t, er, esp, ct⟩ := ctx_set_Leg_entryK f (ca.trans cb) (kSideOf L M)
      have run : markLeg d m p i s = .ok (markedPnl L M) t := by
        unfold markLeg
        refine bind_step rs (bind_step rr
          (bind_step rp ?_))
        rw [ite_eq_left act]
        refine bind_step loadK (bind_step re ?_)
        rw [ite_eq_left win]
        exact bind_step gr (bind_step br (bind_step er (by simp [markedPnl, loss, gain])))
      refine ⟨t, run, ?_, ((gs.room_after (room.mono (by omega))).of_sp_eq bsp).of_sp_eq esp, ?_⟩
      · simpa only [markedD, markedM, markedH, markedL, loss, ↓reduceIte, gain] using ct
      · intro slot
        rw [eval_bind run]
        unfold settleAndRefreshLeg
        simp only [eval_bind rs, eval_bind rr,
          eval_bind rp, act, ↓reduceIte, eval_bind loadK,
          eval_bind re]
        rw [ite_eq_left win]
        rw [eval_bind gr, eval_bind br, eval_bind er]
        simp only [markedPnl, loss, ↓reduceIte, gain]
    · have gain : winGain L M = 0 := by simp [winGain, win]
      obtain ⟨t, er, esp, ct⟩ := ctx_set_Leg_entryK f c (kSideOf L M)
      have run : markLeg d m p i s = .ok (markedPnl L M) t := by
        unfold markLeg
        refine bind_step rs (bind_step rr
          (bind_step rp ?_))
        rw [ite_eq_left act]
        refine bind_step loadK (bind_step re ?_)
        rw [ite_eq_right win, ite_eq_right loss]
        exact bind_step rfl (bind_step er (by simp [markedPnl, loss, gain]))
      refine ⟨t, run, ?_, (room.mono (by omega)).of_sp_eq esp, ?_⟩
      · simpa only [markedD, markedM, markedH, markedL, loss, ↓reduceIte, gain, UInt64.add_zero] using ct
      · intro slot
        rw [eval_bind run]
        unfold settleAndRefreshLeg
        simp only [eval_bind rs, eval_bind rr,
          eval_bind rp, act, ↓reduceIte, eval_bind loadK,
          eval_bind re]
        rw [ite_eq_right win, ite_eq_right loss]
        rw [eval_bind er]
        simp only [markedPnl, loss, ↓reduceIte, gain, UInt64.add_zero]

/-- An accepted live mark, with positive open interest on the refreshed side.
There is deliberately no bound on the age of `lastOracleSlot`. -/
structure LiveMarket (M : Market) (L : Leg) : Prop where
  active : M.status = STATUS_ACTIVE
  oi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  price : 0 < M.markPrice.toNat
  accepted : 0 < M.lastOracleSlot.toNat

/-- All premises are pure record/arithmetic facts, independent of successful execution.
The finite `Payout` relation includes all three winner branches, including deferred PnL. -/
structure LiveFits (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  loss : kSideOf L M < L.entryK → LossFits D M H L
  payout : PayoutFits (markedD D H L M) (markedM H L M) (markedH H L M) (markedPnl L M)
  margins : ∀ D' M' H' r,
    Payout (markedD D H L M) (markedM H L M) (markedH H L M) (markedPnl L M) D' M' H' r →
    SyncFits { markedL H L M with posPnl := r } M' H'

/-- Active-market non-bankrupt settlement, for solvent losses, zero delta and saturated gains.
Winner realization may pay from the pool, front insurance, or retain the entire pending PnL. -/
theorem settle_live_nonbankrupt_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (live : LiveMarket M L) (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (nonbankrupt : legShortfallNat H L M = 0) (fits : LiveFits D M H L) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i curSlot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧ L'.lastRefreshSlot = curSlot ∧
      L'.side = L.side ∧ L'.rawBasis = L.rawBasis ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read t (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) := by
  have solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
    unfold legShortfallNat at nonbankrupt
    omega
  obtain ⟨a, ar, ca, roomA, expand⟩ := mark_exists pf hi c room side risk solvent fits.loss
  have active : (markedM H L M).status = STATUS_ACTIVE := by
    unfold markedM
    split
    · exact live.active
    · exact live.active
  obtain ⟨r, b, D1, M1, H1, br, cb, pay⟩ := winner_exists (pf.leg hi) ca (roomA.mono (by omega))
    (markedPnl L M) active fits.payout
  have step := Percolator.Verify.TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p
    (markedPnl L M) (roomA.mono (by omega)) br
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hi) cb r
  have sideM : (markedL H L M).side = L.side := by
    unfold markedL
    split
    · rfl
    · rfl
  have rawM : (markedL H L M).rawBasis = L.rawBasis := by
    unfold markedL
    split
    · rfl
    · rfl
  obtain ⟨t, nM, nI, tr, -, -, ct, -, -⟩ := TypedWindDownLosingLeg.syncLegMargins_act_exists pf hi curSlot cu
    (step.room_after roomA |>.of_sp_eq usp) (sideM ▸ side) (rawM ▸ risk) (fits.margins _ _ _ _ pay)
  refine ⟨t, _, _, _, _, ?_, ct, rfl, sideM, rawM, fun j hj ne => Ctx.other_leg pf hi hj ne.symm ct⟩
  rw [expand curSlot]
  exact bind_step ar (bind_step br (bind_step ur (bind_step tr rfl)))

open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

/-- The exact account, scan and live-settlement hypotheses for ordinary Op 10 (`optFlag = 0`). -/
structure RefreshAccounts (dexKey mktKey : Pubkey) (d m f : ChainAcct) (i : UInt64) : Prop where
  magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey
  index : i.toNat < 8
  first : ∀ j < i.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes f.data j).marketId ≠ (Market.readBytes m.data).marketId
  target : (portfolioLayout.readSlotBytes f.data i.toNat).active ≠ 0 ∧
    (portfolioLayout.readSlotBytes f.data i.toNat).marketId = (Market.readBytes m.data).marketId ∧
    (portfolioLayout.readSlotBytes f.data i.toNat).market = mktKey
  side : (portfolioLayout.readSlotBytes f.data i.toNat).side ≠ SIDE_FLAT
  risk : 0 < (portfolioLayout.readSlotBytes f.data i.toNat).rawBasis.toNat
  live : LiveMarket (Market.readBytes m.data) (portfolioLayout.readSlotBytes f.data i.toNat)
  nonbankrupt : legShortfallNat (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data) = 0
  fits : LiveFits (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat)

/-- Committed stamp, sibling slots and unrelated accounts. The three writable accounts keep
both their owners and data sizes. -/
def RefreshPost (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (i : UInt64) (t : SvmState) : Prop :=
  let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
  (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
    post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
    d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
    (portfolioLayout.readSlotBytes f'.data i.toNat).lastRefreshSlot = c.slot ∧
    (∀ j, j < 8 → j ≠ i.toNat →
      portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
  ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key

private theorem free_of_side {s : SvmState} {p i : Ptr}
    (side : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT) : freeLegIfEmpty p i s = .ok () s := by
  have hE : ¬ (s.readU8 (legPtrAt p i + Leg.sideOff) == SIDE_FLAT &&
      s.readU64 (legPtrAt p i + Leg.rawBasisOff) == 0 &&
      s.readU64 (legPtrAt p i + Leg.posPnlOff) == 0 &&
      s.readU64 (legPtrAt p i + Leg.lockedMmOff) == 0) = true := by
    simp [show s.readU8 (legPtrAt p i + Leg.sideOff) ≠ SIDE_FLAT from side]
  by_cases hA : (s.readU8 (legPtrAt p i + Leg.activeOff) != 0) = true
  all_goals
    obtain ⟨_, t, run, rfl⟩ : ExecAuto.ExecOk (freeLegIfEmpty p i) s (fun _ t => t = s) := by
      svm_fwd
    exact run

/-- Permissionless refresh on an accepted ACTIVE market with live OI. The serialized one-byte
instruction selects ordinary settlement, and permits arbitrarily stale accepted oracle marks. -/
theorem handleRefreshLeg_active_exists (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (i : UInt64) (h : RefreshAccounts dexKey mktKey d m f i) :
    ∃ t, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      RefreshPost c pid dexKey mktKey pflKey d m f i t := by
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size h.magic h.linked h.index h.first h.target
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨t, D', M', H', L', settle, ct, stamp, side, -, -⟩ :=
    settle_live_nonbankrupt_exists pf h.index c.slot c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
      h.live h.side h.risk h.nonbankrupt h.fits
  have free : freeLegIfEmpty (S.slots.dataPtr 2) i t = .ok () t := by
    apply free_of_side
    intro bad
    exact h.side (side.symm.trans ((congrArg Leg.side ct.rl).symm.trans bad))
  have run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) ?_
    dsimp only
    refine checks _ _ (bind_step (fieldRun Market.status (rd _ (MemStackOr.refl _ _)).1.rm)
      (bind_step (guard (by simp [h.live.active])) (bind_step clock ?_)))
    refine scan _ _ ?_
    rw [ite_eq_right (by decide : ¬ (UInt64.ofNat refreshIx.size ≥ 2))]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true))
      (bind_step settle free)
  refine ⟨t, run, ?_⟩
  apply epi clk t clockFrame (op17_wall_of_ctx (pf.leg h.index) ct)
  intro d' m' f' _ _ _ leg siblings
  exact ⟨by rw [leg, ct.rl, stamp], siblings⟩

/-- Direct Op 10 dispatch lift of the handler existence theorem, with identical postcondition. -/
theorem dispatch_refreshLeg_active_exists (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (i : UInt64) (h : RefreshAccounts dexKey mktKey d m f i) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      RefreshPost c pid dexKey mktKey pflKey d m f i t := by
  obtain ⟨t, run, post⟩ := handleRefreshLeg_active_exists c pid dexKey mktKey pflKey d m f
    distinct hd hm hf owner size i h
  exact ⟨t, (route_serialized bounds (by decide)).trans run, post⟩

/-- Small pure witnesses ensure the funding hypotheses include every winner branch. -/
def witnessD : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0,
    quoteMint := ⟨0, 0, 0, 0⟩, vaultPda := ⟨0, 0, 0, 0⟩, nextMarketId := 0, nextPortfolioId := 0,
    vaultBalance := 200, totalCapital := 0, totalInsurance := 100, totalResidual := 100,
    totalRewards := 0, totalBuffer := 0 }

def witnessH : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 0, totalLockedMm := 0,
    dex := ⟨0, 0, 0, 0⟩, owner := ⟨0, 0, 0, 0⟩, capital := 0, totalMm := 0, totalIm := 0,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

def witnessL : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 0, marketId := 0,
    market := ⟨0, 0, 0, 0⟩, rawBasis := POS_SCALE, entryK := 0, posPnl := 0,
    cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }

def witnessM (backed full : Bool) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 10000, marketId := 0,
    dex := ⟨0, 0, 0, 0⟩, oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := POS_SCALE, lastOracleSlot := 1,
    windDownSlot := 0, exitWindow := 0, maxStaleness := 0, imBps := 0, mmBps := 0,
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0, maxOi := POS_SCALE,
    realizedPool := (if backed then 100 else 0), insurance := (if full then 100 else 20),
    totalPosPnl := 0, totalInsShares := 0, oiLong := POS_SCALE, oiShort := POS_SCALE,
    rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE, adlLong := ADL_ONE, adlShort := ADL_ONE,
    kLong := 1000000, kShort := 0, resolvedNum := 0, resolvedDen := 0, activeLegs := 1, minMm := 0,
    rewardAccrued := 0, rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0,
    insFronted := 0, insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 0, bufferAuth := ⟨0, 0, 0, 0⟩,
    cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

theorem winner_fits_witness (backed full : Bool) :
    LiveFits witnessD (witnessM backed full) witnessH witnessL := by
  cases backed
  all_goals cases full
  all_goals
    constructor
    · intro loss
      exact (show ¬ kSideOf witnessL (witnessM _ _) < witnessL.entryK by decide) loss |>.elim
    · constructor
      all_goals decide
    · intro D' M' H' r pay
      cases pay
      all_goals
        unfold SyncFits
        decide

theorem winner_live_witness (backed full : Bool) :
    LiveMarket (witnessM backed full) witnessL ∧
      legShortfallNat witnessH witnessL (witnessM backed full) = 0 := by
  cases backed
  all_goals cases full
  all_goals
    refine ⟨?_, by decide⟩
    constructor
    all_goals decide

/-- A losing leg spends 40 free capital and its own 60 locked margin, with no bad debt. -/
def lossWitnessH : PortfolioHeader := { witnessH with capital := 40, totalLockedMm := 60 }

def lossWitnessL : Leg := { witnessL with entryK := 2000000, lockedMm := 60 }

theorem loss_fits_witness :
    LiveFits { witnessD with totalCapital := 100 } (witnessM true true) lossWitnessH lossWitnessL ∧
      legShortfallNat lossWitnessH lossWitnessL (witnessM true true) = 0 := by
  refine ⟨?_, by decide⟩
  constructor
  · intro _
    constructor
    all_goals decide
  · constructor
    all_goals decide
  · intro D' M' H' r pay
    cases pay
    all_goals
      unfold SyncFits
      decide

/-- Zero delta and zero pending PnL are included even while the market has live OI. -/
theorem zero_delta_fits_witness :
    LiveFits witnessD (witnessM false false) witnessH { witnessL with entryK := 1000000 } ∧
      markedPnl { witnessL with entryK := 1000000 } (witnessM false false) = 0 := by
  refine ⟨?_, by decide⟩
  constructor
  · intro loss
    exact (show ¬ kSideOf { witnessL with entryK := 1000000 } (witnessM false false) <
      ({ witnessL with entryK := 1000000 } : Leg).entryK by decide) loss |>.elim
  · constructor
    all_goals decide
  · intro D' M' H' r pay
    cases pay
    all_goals
      unfold SyncFits
      decide

/-- Gain is 100 in all fixtures. The latter two have no realized pool:
100 insurance fronts the gain, whereas 20 insurance leaves it pending. -/
theorem winner_branch_witnesses :
    markedPnl witnessL (witnessM true true) = 100 ∧
    markedPnl witnessL (witnessM false true) = 100 ∧
    markedPnl witnessL (witnessM false false) = 100 ∧
    (markedM witnessH witnessL (witnessM true true)).totalPosPnl ≤
      (markedM witnessH witnessL (witnessM true true)).realizedPool ∧
    (markedM witnessH witnessL (witnessM false true)).realizedPool <
      (markedM witnessH witnessL (witnessM false true)).totalPosPnl ∧
    (markedM witnessH witnessL (witnessM false true)).totalPosPnl ≤
      (markedM witnessH witnessL (witnessM false true)).realizedPool +
        frontAvail (markedM witnessH witnessL (witnessM false true)) ∧
    (markedM witnessH witnessL (witnessM false false)).realizedPool +
        frontAvail (markedM witnessH witnessL (witnessM false false)) <
      (markedM witnessH witnessL (witnessM false false)).totalPosPnl := by
  decide

#print axioms settle_live_nonbankrupt_exists
#print axioms handleRefreshLeg_active_exists
#print axioms dispatch_refreshLeg_active_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveRefresh."

end Percolator.Verify.TypedLiveRefresh
