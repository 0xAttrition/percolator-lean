import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedLiqMultiLegFinal
import Percolator.Verify.TypedCoreInsBufLink
import Percolator.Verify.TypedCoreLiveOpsDischarge

/-!
Bad-debt accounting uses an unbounded ghost counter. The on-chain counter wraps.
A charge is the capped genuine shortfall, never the gross loss or an LP withdrawal.

Cross-market settlement intentionally depends on transaction order: free capital belongs
to the portfolio and the first settlement consumes it first. Only the target's positive
PnL and locked margin enter its waterfall. A sibling's unrealized gain is unavailable
until winner realization credits shared capital. Freshness does not realize that gain.
The sibling-frame theorem below preserves its entire leg, including locked margin and PnL.

The trace theorem extracts its ledger from compiled handler executions on the tracked
market. Bankruptcy events retain the actual settlement, its computed genuine shortfall
and the committed pre-buffer. LP cash movements, dust routing and non-bankrupt operations
supply zero-charge events. Exact ghost conservation composes with the wrapping counter.
-/
namespace Percolator.Verify.TypedBufferShortfallAccounting

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs

/-- Saturating natural subtraction expresses the genuine shortfall. -/
def genuineShortfall (loss posPnl freeCapital lockedMm : Nat) : Nat :=
  loss - posPnl - freeCapital - lockedMm

/-- No arithmetic in the collateral waterfall wraps. -/
theorem waterfall_shortfall_toNat (loss pos cap lock : UInt64) :
    let pb := minU loss pos
    let fd := minU (loss - pb) cap
    let ld := minU (loss - pb - fd) lock
    (loss - pb - fd - ld).toNat = genuineShortfall loss.toNat pos.toNat cap.toNat lock.toNat := by
  dsimp only
  have pb := minU_toNat loss pos
  have r1 := UInt64.toNat_sub_of_le loss (minU loss pos)
    (UInt64.le_iff_toNat_le.mpr (pb ▸ Nat.min_le_left _ _))
  have fd := minU_toNat (loss - minU loss pos) cap
  have r2 := UInt64.toNat_sub_of_le (loss - minU loss pos) (minU (loss - minU loss pos) cap)
    (UInt64.le_iff_toNat_le.mpr (fd ▸ Nat.min_le_left _ _))
  have ld := minU_toNat (loss - minU loss pos - minU (loss - minU loss pos) cap) lock
  have r3 := UInt64.toNat_sub_of_le
    (loss - minU loss pos - minU (loss - minU loss pos) cap)
    (minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock)
    (UInt64.le_iff_toNat_le.mpr (ld ▸ Nat.min_le_left _ _))
  have accounting := TypedLiqMultiLegFinal.waterfallNat_accounting
    loss.toNat pos.toNat cap.toNat lock.toNat
  dsimp [TypedLiqMultiLegFinal.waterfallNat] at accounting
  unfold genuineShortfall
  omega

/-- The exact compiled write-off projection, including the wrapping counter. -/
theorem compiled_writeOff_counter {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) (ab : Bool) {s t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (run : writeOffShortfall d m sf ab s = .ok ret t) :
    ∃ D' N, Ctx s t d m p lp D' N H L ∧ ret = sf ∧
      N.buffer = M.buffer - minU sf M.buffer ∧
      N.cumBadDebtPaid = M.cumBadDebtPaid + minU sf M.buffer ∧
      (sf ≠ 0 → ab = true) := by
  obtain ⟨hr, cases⟩ := writeOffShortfall_spec f sf ret ab s t hD hM hH hL run
  rcases cases with ⟨hz, c⟩ | ⟨hn, ha, D', N, c, _, hN, _⟩
  · exact ⟨D, M, c, hr, by rw [hz, minU_zero_left, UInt64.sub_zero],
      by rw [hz, minU_zero_left, UInt64.add_zero], fun h => (h hz).elim⟩
  · exact ⟨D', N, c, hr, by rw [hN], by rw [hN], fun _ => ha⟩

/-- The firewall preserves its exact charge through the subsequent loser credit. -/
theorem compiled_firewall_counter {d m p lp : Ptr} (f : Frame d m p lp)
    (pos loss : UInt64) (ab : Bool) {s t : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    (Market.read t m).buffer = M.buffer - minU ret.2 M.buffer ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid + minU ret.2 M.buffer := by
  let pb := minU loss pos
  let fd := minU (loss - pb) H.capital
  let ld := minU (loss - pb - fd) L.lockedMm
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pos then loss else pos) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < H.capital then loss - pb else H.capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, _⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < L.lockedMm then loss - pb - fd else L.lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, _⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨D2, M2, c2, hr, hb, hc, _⟩ := compiled_writeOff_counter f _ _ ab c.rd c.rm c.rh c.rl hk
  have c := c.trans c2
  bd
  obtain ⟨D3, M3, c, _, _, hM3, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨he, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  rw [c.rm, hM3]
  cases he
  dsimp only
  rw [hr, hb, hc, hM1]
  exact ⟨rfl, rfl⟩

/-- A successful compiled bankruptcy firewall charges exactly the capped genuine
shortfall. The counter equality is UInt64 addition, hence modulo `2^64`. -/
theorem compiled_bankruptcy_firewall_buffer_charge_exact {d m p lp : Ptr} (f : Frame d m p lp)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (run : settleFirewallLoss d m p lp pos loss true s = .ok ret t) :
    let sf := genuineShortfall loss.toNat pos.toNat H.capital.toNat L.lockedMm.toNat
    let charge := min sf M.buffer.toNat
    let uncovered := sf - charge
    ret.2.toNat = sf ∧ charge + uncovered = sf ∧
      (Market.read t m).buffer.toNat + charge = M.buffer.toNat ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid + minU ret.2 M.buffer ∧
      (Market.read t m).cumBadDebtPaid.toNat = (M.cumBadDebtPaid.toNat + charge) % 2 ^ 64 := by
  dsimp only
  obtain ⟨_, hs, _⟩ := settleFirewallLoss_spec f pos loss true s t ret hD hM hH hL run
  have hsNat := congrArg UInt64.toNat hs
  rw [waterfall_shortfall_toNat] at hsNat
  obtain ⟨hb, hc⟩ := compiled_firewall_counter f pos loss true hD hM hH hL run
  have ch := minU_toNat ret.2 M.buffer
  rw [hsNat] at ch
  have le : (minU ret.2 M.buffer).toNat ≤ M.buffer.toNat := ch ▸ Nat.min_le_right _ _
  refine ⟨hsNat, by omega, ?_, hc, ?_⟩
  · rw [hb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le), ch]
    omega
  · rw [hc, UInt64.toNat_add, ch]

/-- The same compiled write-off rejects any positive shortfall when bankruptcy is disabled. -/
theorem nonbankrupt_writeOff_never_charges {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (run : writeOffShortfall d m sf false s = .ok ret t) :
    sf = 0 ∧ ret = 0 ∧ Market.read t m = M := by
  obtain ⟨hr, cases⟩ := writeOffShortfall_spec f sf ret false s t hD hM hH hL run
  rcases cases with ⟨hz, c⟩ | ⟨_, bad, _⟩
  · exact ⟨hz, hr.trans hz, c.rm⟩
  · cases bad

/-- Winner realization preserves the bad-debt projections, including when fronting insurance. -/
theorem winner_counter_frame {d m p lp : Ptr} (f : Frame d m p lp)
    (pos ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (room : StackRoom s 8)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    (Market.read t m).buffer = M.buffer ∧ (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  have out := realizeWinnerPnl_spec f pos ret s t hD hM hH hL room run
  rcases out with ⟨_, c⟩ | ⟨_, _, D', M', H', c, _, _, _, _, branches⟩
  · rw [c.rm]
    exact ⟨rfl, rfl⟩
  · rw [c.rm]
    rcases branches with ⟨_, _, he, _⟩ | ⟨_, he, _⟩
    all_goals
      rw [he]
      exact ⟨rfl, rfl⟩

/-- The tail after shortfall settlement performs winner realization and margin synchronization. -/
theorem tail_counter_frame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur pp sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 48)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p i cur pp sf s = .ok ret t) :
    ret = sf ∧ (Market.read t m).buffer = M.buffer ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  have f := pf.leg hi
  unfold tailK at h
  bdn v s1 hk
  have frame := winner_counter_frame f pp v hD hM hH hL (room.mono (by omega)) hk
  obtain ⟨D1, M1, H1, c, _⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s s1 hD hM hH hL (room.mono (by omega)) hk)
  rw [c.rm] at frame
  have step := hRW _ _ _ _ (room.mono (by omega)) hk
  setL Leg.read_after_set_posPnl
  have room1 := StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))
  bdn v2 s2 hk2
  obtain ⟨_, _, _, _, c2, _⟩ := syncLegMargins_spec pf hi cur _ s2 c.rd c.rm c.rh c.rl room1 hk2
  obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr, c2.rm ▸ frame⟩

/-- Updating the target's entry price cannot affect either bad-debt field. -/
theorem fin_counter_frame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur k pp sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 48)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p i cur k pp sf s = .ok ret t) :
    ret = sf ∧ (Market.read t m).buffer = M.buffer ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  setL Leg.read_after_set_entryK
  exact tail_counter_frame pf hi cur pp sf ret c.rd c.rm c.rh c.rl
    (StackRoom.of_sp_eq room (storeU64_sp hk)) hRW h

/-- Exact endpoint accounting for a compiled settlement's returned genuine shortfall. -/
def ChargeEffect (M N : Market) (sf : UInt64) : Prop :=
  N.buffer = M.buffer - minU sf M.buffer ∧
    N.cumBadDebtPaid = M.cumBadDebtPaid + minU sf M.buffer

/-- A zero-shortfall settlement preserves both projections. -/
theorem chargeEffect_zero {M N : Market}
    (hb : N.buffer = M.buffer) (hc : N.cumBadDebtPaid = M.cumBadDebtPaid) : ChargeEffect M N 0 := by
  simpa [ChargeEffect, minU_zero_left] using And.intro hb hc

/-- The exact saturated ceiling loss computed by the compiled settlement kernel. -/
def settlementLoss (M : Market) (L : Leg) : UInt64 :=
  let k := if L.side == SIDE_LONG then M.kLong else M.kShort
  if (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true ∧ L.entryK > k then
    UInt64.ofNat (min (2 ^ 64 - 1)
      ((L.rawBasis.toNat * (L.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
        (POS_SCALE * K_SCALE).toNat))
  else 0

/-- The returned shortfall retains the input leg's exact loss and collateral waterfall. -/
def SettlementExact (M : Market) (H : PortfolioHeader) (L : Leg) (ret : UInt64) : Prop :=
  ret.toNat = genuineShortfall (settlementLoss M L).toNat L.posPnl.toNat H.capital.toNat L.lockedMm.toNat

/-- Full compiled settlement, including the optional wind-down and margin synchronization. -/
theorem compiled_settle_charge_effect {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok ret t) :
    ChargeEffect M (Market.read t m) ret ∧ SettlementExact M H L ret := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases active : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [active, ↓reduceIte] at h
    ctx_peel h
    have hd : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    generalize hks :
      s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = k at h
    have kread : s.readU64
        (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
        (if L.side == SIDE_LONG then M.kLong else M.kShort) := by
      split
      · exact congrArg Market.kLong hM
      · exact congrArg Market.kShort hM
    have keq := hks.symm.trans kread
    by_cases gain : k > L.entryK
    · simp only [gain, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨_, step⟩ := mulDiv64Sat_spec hd (room.mono (by omega)) hk1
      have c := c.stackOnly f step.2.1
      bdn pn sB hk2
      obtain ⟨_, spB, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      obtain ⟨hr, hb, hc⟩ := fin_counter_frame pf hi cur k pn 0 ret c.rd c.rm c.rh c.rl
        (StackStep.room_after room (StackStep.of_sp step.1 spB)) hRW h
      rw [hr]
      refine ⟨chargeEffect_zero hb hc, ?_⟩
      have noLoss : ¬ L.entryK > k := by
        have gainNat := UInt64.lt_iff_toNat_lt.mp gain
        intro loss
        have lossNat := UInt64.lt_iff_toNat_lt.mp loss
        omega
      unfold SettlementExact settlementLoss
      rw [← keq]
      simp [noLoss, genuineShortfall]
    · simp only [gain, ↓reduceIte] at h
      by_cases lossBranch : L.entryK > k
      · simp only [lossBranch, ↓reduceIte] at h
        bdn loss sA hk1
        obtain ⟨lossNat, step⟩ := mulDiv64CeilSat_spec hd (room.mono (by omega)) hk1
        have lossEq : settlementLoss M L = loss := by
          apply UInt64.toNat_inj.mp
          have bound : min (2 ^ 64 - 1)
              ((L.rawBasis.toNat * (L.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
                (POS_SCALE * K_SCALE).toNat) < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
          simpa only [settlementLoss, ← keq, active, lossBranch, and_self, ↓reduceIte,
            UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound] using lossNat.symm
        have c := c.stackOnly f step.2.1
        bdn x sB hk2
        have eff := compiled_firewall_counter f L.posPnl loss ab c.rd c.rm c.rh c.rl hk2
        obtain ⟨_, sfEq, _, _, D1, M1, H1, L1, cB, _⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        rw [cB.rm] at eff
        have c := c.trans cB
        have st : StackStep s sB 8 := StackStep.of_sp step.1 (hSF _ _ _ _ _ hk2)
        have finish {sC : SvmState} {N : Market}
            (cC : Ctx s sC d m p (legPtrAt p i) D1 N H1 L1)
            (frames : N.buffer = M1.buffer ∧ N.cumBadDebtPaid = M1.cumBadDebtPaid)
            (roomC : StackRoom sC 48)
            (run : finK d m p i cur k x.1 x.2 sC = .ok ret t) :
            ChargeEffect M (Market.read t m) ret ∧ SettlementExact M H L ret := by
          obtain ⟨hr, hb, hc⟩ := fin_counter_frame pf hi cur k x.1 x.2 ret
            cC.rd cC.rm cC.rh cC.rl roomC hRW run
          rw [hr]
          refine ⟨⟨hb.trans (frames.1.trans eff.1), hc.trans (frames.2.trans eff.2)⟩, ?_⟩
          unfold SettlementExact
          rw [lossEq, sfEq, waterfall_shortfall_toNat]
        by_cases positive : x.2 > 0
        · simp only [positive, ↓reduceIte] at h
          ctx_peel h
          by_cases flip : (M1.status == STATUS_ACTIVE && M1.buffer == 0) = true
          · simp only [flip, ↓reduceIte] at h
            setM Market.read_after_set_status
            exact finish c ⟨rfl, rfl⟩
              (StackStep.room_after room (StackStep.of_sp st (storeU8_sp hk))) h
          · simp only [flip, Bool.false_eq_true, ↓reduceIte] at h
            exact finish c ⟨rfl, rfl⟩ (StackStep.room_after room st) h
        · simp only [positive, ↓reduceIte] at h
          exact finish c ⟨rfl, rfl⟩ (StackStep.room_after room st) h
      · simp only [lossBranch, ↓reduceIte] at h
        obtain ⟨hr, hb, hc⟩ := fin_counter_frame pf hi cur k _ 0 ret hD hM hH hL
          (room.mono (by omega)) hRW h
        rw [hr]
        refine ⟨chargeEffect_zero hb hc, ?_⟩
        unfold SettlementExact settlementLoss
        rw [← keq]
        simp [lossBranch, genuineShortfall]
  · simp only [active, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hr, hb, hc⟩ := tail_counter_frame pf hi cur _ 0 ret hD hM hH hL
      (room.mono (by omega)) hRW h
    rw [hr]
    refine ⟨chargeEffect_zero hb hc, ?_⟩
    simp [SettlementExact, settlementLoss, active, genuineShortfall]

/-- Handler provenance fixes all settlement pointers and collateral reads to the
actual serialized transaction. Its pre-state differs only in stack memory. -/
def TransactionSettlementOrigin
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas sg ix pid n) (M : Market) (sf : UInt64) : Prop :=
  ∃ (i cur : UInt64) (ab : Bool) (s t : SvmState),
    i.toNat < 8 ∧ Market.read b.sPre (b.dataPtr 1) = M ∧
    MemStackOr b.sPre s (fun _ => False) ∧
    findLegLoop (b.dataPtr 2) (Market.read s (b.dataPtr 1)).marketId 0 s = .ok i s ∧
    settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) i cur ab s = .ok sf t ∧
    SettlementExact M (PortfolioHeader.read b.sPre (b.dataPtr 2))
      (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) sf

/-- Event provenance packages the originating transaction and its actual market slot. -/
def EventSettlementOrigin (c : Chain) (key : Pubkey) (M : Market) (sf : UInt64) : Prop :=
  ∃ (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (n : Nat) (b : TxSlotBundle c metas sg ix pid n) (hs : 1 < n),
    key = b.key ⟨1, hs⟩ ∧ TransactionSettlementOrigin b M sf

/-- Exact transaction provenance is extracted at the compiled settlement boundary. -/
theorem transaction_settlement_origin
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas sg ix pid n)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {s t : SvmState} {sf : UInt64} {M : Market}
    (preM : Market.read b.sPre (b.dataPtr 1) = M)
    (mem : MemStackOr b.sPre s (fun _ => False)) (room : StackRoom s 56)
    (find : findLegLoop (b.dataPtr 2) (Market.read s (b.dataPtr 1)).marketId 0 s = .ok i s)
    (run : settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) i cur ab s = .ok sf t) :
    TransactionSettlementOrigin b M sf := by
  have exactSf := (compiled_settle_charge_effect pf hi cur ab rfl rfl rfl rfl room run).2
  have market := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ bad => bad.elim)
  obtain ⟨header, legs⟩ := TypedLiqId.pfl_read_frame pf mem (fun _ _ bad => bad.elim)
  unfold SettlementExact at exactSf
  rw [market, preM, header, legs i hi] at exactSf
  exact ⟨i, cur, ab, s, t, hi, preM, mem, find, run, exactSf⟩

/-- Full compiled bankruptcy settlement exposes its computed loss and capped charge. -/
theorem compiled_bankruptcy_settle_buffer_charge_exact {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur true s = .ok ret t) :
    let loss := settlementLoss M L
    let sf := genuineShortfall loss.toNat L.posPnl.toNat H.capital.toNat L.lockedMm.toNat
    let charge := min ret.toNat M.buffer.toNat
    let uncovered := ret.toNat - charge
    ret.toNat = sf ∧ charge = min ret.toNat M.buffer.toNat ∧
      uncovered = ret.toNat - charge ∧ charge + uncovered = ret.toNat ∧
      (loss = 0 → ret = 0) ∧ ChargeEffect M (Market.read t m) ret := by
  obtain ⟨effect, exactSf⟩ := compiled_settle_charge_effect pf hi cur true hD hM hH hL room run
  refine ⟨exactSf, rfl, rfl, ?_, ?_, effect⟩
  · have := Nat.min_le_left ret.toNat M.buffer.toNat
    omega
  · intro zero
    apply UInt64.toNat_inj.mp
    simpa [SettlementExact, zero, genuineShortfall] using exactSf

/-- All successful settlement calls with `allowBankrupt = false` preserve buffer
and counter. These are the calls used by refresh, trade, matcher trade, and takeover.
This theorem is at the shared compiled kernel boundary. -/
theorem nonbankrupt_settle_never_charges_buffer {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur false s = .ok ret t) :
    ret = 0 ∧ (Market.read t m).buffer = M.buffer ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  have spec := settleAndRefreshLeg_spec pf hi cur false s t ret hD hM hH hL room hSF hRW run
  have zero : ret = 0 := by
    by_cases hz : ret = 0
    · exact hz
    · have bad := spec.2.1 hz
      cases bad
  have eff := compiled_settle_charge_effect pf hi cur false hD hM hH hL room run
  exact ⟨zero, by simpa [ChargeEffect, zero, minU_zero_left] using eff.1⟩

/-- Whole-leg isolation applies to the compiled bankruptcy firewall, independently
of how much free capital or target margin it consumes. -/
theorem compiled_firewall_sibling_frame {d m p : Ptr} (pf : PFrame d m p)
    {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    (run : settleFirewallLoss d m p (legPtrAt p i) pos loss true s = .ok ret t) :
    Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  obtain ⟨_, _, _, _, D', M', H', L', c, _⟩ :=
    settleFirewallLoss_spec (pf.leg hi) pos loss true s t ret rfl rfl rfl rfl run
  exact c.other_leg pf hi hj hne

/-- Free capital after a waterfall, using the exact Nat model of the compiled kernel. -/
def remainingCapital (loss pnl cap : Nat) : Nat := cap - min (loss - min loss pnl) cap

/-- Two identical losses, each larger than its isolated lock, compete for shared
capital. With capital 10, losses 10 and locks 2, the first shortfall is 0 and the
second is 8. Swapping transaction order swaps which market owes that shortfall.
Sibling locked margin and unrealized gains are excluded from `genuineShortfall`.
Realizing an 8-unit sibling gain first would instead cover the later shortfall. -/
theorem cross_bankruptcy_sibling_frame_and_nat_order
    {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    (run : settleFirewallLoss d m p (legPtrAt p i) pos loss true s = .ok ret t) :
    (Leg.read t (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm ∧
      (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl ∧
      (genuineShortfall 10 0 10 2,
        genuineShortfall 10 0 (remainingCapital 10 0 10) 2) = (0, 8) ∧
      (genuineShortfall 10 0 (remainingCapital 10 0 10) 2,
        genuineShortfall 10 0 10 2) = (8, 0) ∧
      genuineShortfall 10 0 (remainingCapital 10 0 10 + 8) 2 = 0 := by
  have frame := compiled_firewall_sibling_frame pf hi hj hne pos loss run
  exact ⟨congrArg Leg.lockedMm frame, congrArg Leg.posPnl frame, rfl, rfl, rfl⟩

/-- An accounting event records the gross shortfall and buffer before its charge.
LP cash movements and dust routing use a zero-shortfall event. -/
structure ShortfallEvent where
  shortfall : Nat
  bufferPre : Nat

/-- The bad-debt debit, independent of other changes in buffer cash. -/
def ShortfallEvent.charge (e : ShortfallEvent) : Nat := min e.shortfall e.bufferPre

/-- Loss that the buffer cannot cover is recorded rather than silently discarded. -/
def ShortfallEvent.uncovered (e : ShortfallEvent) : Nat := e.shortfall - e.charge

/-- The unbounded ghost sum counts charges, including after the UInt64 counter wraps. -/
def ghostBadDebtPaid (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.charge).sum

/-- Sum of genuine shortfalls, before the buffer cap. -/
def sumGenuineShortfalls (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.shortfall).sum

/-- The explicit remainder in the capped waterfall. -/
def sumUncovered (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.uncovered).sum

/-- Per-step counter certificates compose independently of buffer cash movements.
This relation requires an endpoint counter certificate for every step. It is not
an unconditional refinement theorem for serialized Core handler execution. -/
inductive CounterTrace : Market → List ShortfallEvent → Market → Prop where
  | nil (M : Market) : CounterTrace M [] M
  | cons {M N P : Market} {e : ShortfallEvent} {es : List ShortfallEvent}
      (counter : N.cumBadDebtPaid = M.cumBadDebtPaid + UInt64.ofNat e.charge)
      (tail : CounterTrace N es P) : CounterTrace M (e :: es) P

/-- Exact additive waterfall conservation does not require sufficient buffer. -/
theorem event_trace_conservation (events : List ShortfallEvent) :
    ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have bound : e.charge ≤ e.shortfall := Nat.min_le_left _ _
    simp only [ghostBadDebtPaid, sumUncovered, sumGenuineShortfalls, List.map_cons, List.sum_cons] at *
    simp only [ShortfallEvent.uncovered] at *
    omega

/-- The sufficient-buffer corollary is separate from unconditional conservation. -/
theorem event_trace_sufficient_buffer (events : List ShortfallEvent)
    (enough : ∀ e ∈ events, e.shortfall ≤ e.bufferPre) :
    ghostBadDebtPaid events = sumGenuineShortfalls events := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have he : e.charge = e.shortfall := Nat.min_eq_left (enough e (by simp))
    have ht := ih (fun x hx => enough x (List.mem_cons_of_mem e hx))
    simp only [ghostBadDebtPaid, sumGenuineShortfalls, List.map_cons, List.sum_cons] at *
    rw [he, ht]

/-- Modular correspondence from any initial ghost value, so traces can be concatenated. -/
theorem counterTrace_modular {M N : Market} {events : List ShortfallEvent}
    (trace : CounterTrace M events N) (initialGhost : Nat)
    (initial : M.cumBadDebtPaid.toNat = initialGhost % 2 ^ 64) :
    N.cumBadDebtPaid.toNat = (initialGhost + ghostBadDebtPaid events) % 2 ^ 64 := by
  induction trace generalizing initialGhost with
  | nil M => simpa [ghostBadDebtPaid] using initial
  | @cons M N P e es counter tail ih =>
    have step : N.cumBadDebtPaid.toNat = (initialGhost + e.charge) % 2 ^ 64 := by
      rw [counter, UInt64.toNat_add, UInt64.toNat_ofNat', initial]
      exact (Nat.add_mod _ _ _).symm
    have result := ih (initialGhost + e.charge) step
    simpa only [ghostBadDebtPaid, List.map_cons, List.sum_cons, Nat.add_assoc] using result

/-- Trace accounting with explicit per-step counter certificates. Initialization is
zero here. For an existing market use `counterTrace_modular` with its initial ghost.
The conservation and sufficient-buffer conclusions remain exact after counter wrap. -/
theorem counter_certificate_trace_conservation {M N : Market} {events : List ShortfallEvent}
    (trace : CounterTrace M events N) (initial : M.cumBadDebtPaid = 0) :
    ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events ∧
      N.cumBadDebtPaid.toNat = ghostBadDebtPaid events % 2 ^ 64 ∧
      (ghostBadDebtPaid events < 2 ^ 64 → N.cumBadDebtPaid.toNat = ghostBadDebtPaid events) ∧
      ((∀ e ∈ events, e.shortfall ≤ e.bufferPre) →
        ghostBadDebtPaid events = sumGenuineShortfalls events) := by
  have start : M.cumBadDebtPaid.toNat = 0 % 2 ^ 64 := by simp [initial]
  have modular := counterTrace_modular trace 0 start
  simp only [Nat.zero_add] at modular
  exact ⟨event_trace_conservation events, modular,
    fun bound => modular.trans (Nat.mod_eq_of_lt bound), event_trace_sufficient_buffer events⟩

/-- Every actual compiled settlement supplies its counter certificate without any
counter-effect assumption. The returned shortfall has already passed the own-PnL,
free-capital and target-locked-margin waterfall. -/
theorem compiled_settle_counter_certificate {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {s t : SvmState} {ret : UInt64} (room : StackRoom s 56) :
    settleAndRefreshLeg d m p i cur ab s = .ok ret t →
      (Market.read t m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid +
        UInt64.ofNat (ShortfallEvent.charge ⟨ret.toNat, (Market.read s m).buffer.toNat⟩) := by
  intro run
  have eff := compiled_settle_charge_effect pf hi cur ab rfl rfl rfl rfl room run
  have charge : UInt64.ofNat (ShortfallEvent.charge ⟨ret.toNat, (Market.read s m).buffer.toNat⟩) =
      minU ret (Market.read s m).buffer := by
    rw [← UInt64.ofNat_toNat (x := minU ret (Market.read s m).buffer), minU_toNat]
    rfl
  rw [charge]
  exact eff.1.2

/-- Unconditional equality between charges and shortfalls would be false. -/
theorem exhausted_buffer_counterexample :
    ShortfallEvent.charge ⟨10, 3⟩ = 3 ∧ ShortfallEvent.uncovered ⟨10, 3⟩ = 7 ∧
      ShortfallEvent.charge ⟨10, 3⟩ ≠ (10 : Nat) := by
  decide

open LeanSVM.Input TypedChainComposition in
/-- Buffer LP deposits change cash, but cannot increment bad-debt payments. -/
theorem compiled_depositBuffer_counter_frame
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨b, _, _, _, _, _, pre, result⟩ := TypedVaultSpecs.handleDepositBuffer_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, _, _, read⟩ := result.stateCommit
  have counter := congrArg Market.cumBadDebtPaid read
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen, b.acct 1, m2, pre.stPresent, hm2, counter⟩

open LeanSVM.Input TypedChainComposition in
/-- Buffer LP withdrawals are cash exits, not bad-debt charges. -/
theorem compiled_withdrawBuffer_counter_frame
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨b, _, _, _, _, _, _, _, _, pre, result⟩ :=
    TypedVaultSpecs.handleWithdrawBuffer_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, _, _, read⟩ := result.stateCommit
  have counter := congrArg Market.cumBadDebtPaid read
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen, b.acct 1, m2, pre.stPresent, hm2, counter⟩

/-- Each compiled dust-routing stage leaves the bad-debt counter unchanged. -/
theorem dust_counter_frame (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.dustSweepSpec hasIns hasBuf hasRew D M).2.cumBadDebtPaid = M.cumBadDebtPaid := by
  have residual (d : Dex) (m : Market) :
      (TypedDustRouting.stageResidual hasIns hasRew d m).2.cumBadDebtPaid = m.cumBadDebtPaid := by
    unfold TypedDustRouting.stageResidual
    split
    · split
      · rfl
      · split
        all_goals rfl
    · rfl
  have insurance (d : Dex) (m : Market) :
      (TypedDustRouting.stageOrphanIns hasIns hasRew d m).2.cumBadDebtPaid = m.cumBadDebtPaid := by
    unfold TypedDustRouting.stageOrphanIns
    split
    · split
      all_goals rfl
    · rfl
  have buffer (d : Dex) (m : Market) :
      (TypedDustRouting.stageOrphanBuf hasIns hasBuf hasRew d m).2.cumBadDebtPaid = m.cumBadDebtPaid := by
    unfold TypedDustRouting.stageOrphanBuf
    split
    · split
      · rfl
      · split
        all_goals rfl
    · rfl
  unfold TypedDustRouting.dustSweepSpec
  exact (buffer _ _).trans ((insurance _ _).trans (residual D M))

open TypedChainComposition TypedBufferNavAndBounty in
/-- The complete resolution routing record preserves the counter, even when buffer
cash is routed to insurance or rewards. -/
theorem resolved_routing_counter_frame {m1 m2 : ChainAcct} (routing : BufResolvedRouting m1 m2) :
    (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  have route := routing.2
  rw [route]
  split
  · rw [dust_counter_frame]
    dsimp only [bufPreSweep]
    split
    all_goals rfl
  · dsimp only [bufPreSweep]
    split
    all_goals rfl

open LeanSVM.Input TypedChainComposition in
/-- The compiled resolution handler supplies its counter frame from its exact routing record. -/
theorem compiled_resolveMarket_counter_frame
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .resolveMarket) (by simp) run
  have effect := TypedSimpleSpecs.resolveMarket_effect bounds defaultRun
  obtain ⟨v, d0, m0, -, hm0, -, status, -⟩ := effect.1
  obtain ⟨b, d, m, mid, hd, hm, dex, market, -, pf, writes, -, read, sweep⟩ := effect.2
  have same : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  have tail := TypedTradeWire1.sweepResolvedDust_frame pf sweep
  have touched : MemStackOr b.tx.sPre t (fun x =>
      inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (writes.weaken fun _ => Or.inr).trans_same (tail.weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) := by
    apply touched.weaken
    intro x hx
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm market.2.1 hx
  obtain ⟨m2, hm2, -, -, -, postRead⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (market.2.1 ▸ Nat.le_refl _) b.mkt_writable
  rw [committed] at hm2
  obtain ⟨-, buf⟩ := TypedCoreLiveOpsDischarge.resolution_sweep_records pf status read postRead sweep
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 2) b.tx.hLen, m, m2, hm, hm2,
    resolved_routing_counter_frame buf.2.2.2.2⟩

/-- Two distinct markets share one portfolio, with capital 10 and a lock of 2 per leg.
Each market starts with buffer 20. Both losses are 10 and both own PnLs are zero. -/
def orderWitnessState : SvmState :=
  { stackSp := STACK_MEM_HI
    mem := fun x =>
      if x = ACC_MEM_LO + Dex.totalCapitalOff then 14
      else if x = ACC_MEM_LO + Dex.totalBufferOff then 40
      else if x = ACC_MEM_LO + 1000 + Market.bufferOff then 20
      else if x = ACC_MEM_LO + 2000 + Market.bufferOff then 20
      else if x = ACC_MEM_LO + 3000 + PortfolioHeader.capitalOff then 10
      else if x = ACC_MEM_LO + 3000 + PortfolioHeader.totalLockedMmOff then 4
      else if x = legPtrAt (ACC_MEM_LO + 3000) 0 + Leg.lockedMmOff then 2
      else if x = legPtrAt (ACC_MEM_LO + 3000) 1 + Leg.lockedMmOff then 2
      else 0 }

/-- Execute the actual compiled waterfall twice and inspect the two market counters.
Errors in either settlement make the witness false. The first market pays zero,
the second pays eight, and the first settlement preserves the sibling's lock. -/
def compiledOrderProbe (reverse : Bool) : Bool :=
  let d := ACC_MEM_LO
  let a := d + 1000
  let b := d + 2000
  let p := d + 3000
  let la := legPtrAt p 0
  let lb := legPtrAt p 1
  let first := if reverse then b else a
  let second := if reverse then a else b
  let lf := if reverse then lb else la
  let ls := if reverse then la else lb
  match settleFirewallLoss d first p lf 0 10 true orderWitnessState with
  | .err _ _ => false
  | .ok r1 s1 =>
    match settleFirewallLoss d second p ls 0 10 true s1 with
    | .err _ _ => false
    | .ok r2 s2 =>
      r1 == (0, 0) && r2 == (0, 8) &&
        s1.readU64 (ls + Leg.lockedMmOff) == 2 &&
        s2.readU64 (p + PortfolioHeader.capitalOff) == 0 &&
        s2.readU64 (first + Market.cumBadDebtPaidOff) == 0 &&
        s2.readU64 (second + Market.cumBadDebtPaidOff) == 8 &&
        s2.readU64 (first + Market.bufferOff) == 20 &&
        s2.readU64 (second + Market.bufferOff) == 12

/-- A concrete two-market execution witness checked by the Lean kernel. -/
theorem compiled_order_witness : compiledOrderProbe false = true ∧ compiledOrderProbe true = true := by
  decide +kernel

/-- The sibling's locked margin and PnL are strictly isolated in compiled execution.
The concrete two-market runs demonstrate transaction-order dependence: A then B
charges B by 8, while B then A charges A by 8. Shared capital is consumed first.
The sibling's gain is unavailable until actually realized into that shared capital. -/
theorem cross_bankruptcy_sibling_lockedMm_isolated_and_order_witness
    {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    (run : settleFirewallLoss d m p (legPtrAt p i) pos loss true s = .ok ret t) :
    (Leg.read t (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm ∧
      (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl ∧
      compiledOrderProbe false = true ∧ compiledOrderProbe true = true := by
  have frame := compiled_firewall_sibling_frame pf hi hj hne pos loss run
  exact ⟨congrArg Leg.lockedMm frame, congrArg Leg.posPnl frame, compiled_order_witness⟩

section RefreshHandler
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Input
open TypedTradeWire1 TypedChainComposition

local instance (base other err : Ptr) : PureOp (Leg.require_market base other err) :=
  ⟨LeanSVM.Verify.PureM.requireKeyEq _ _ _⟩

/-- Both actual refresh branches preserve buffer and bad-debt counter. -/
theorem refreshLeg_counter_fields
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ u : DMPCtx c metas signers ix pid,
      c.accts (u.b.key 1) = some u.oM ∧ ∀ {m1 m2 : ChainAcct},
      mktOf m1 = Market.read u.b.sPre (u.b.dataPtr 1) →
      mktOf m2 = Market.read sPost (u.b.dataPtr 1) →
      (mktOf m2).buffer = (mktOf m1).buffer ∧
        (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  unfold Core.TradeAndLiqOps.handleRefreshLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  have pf := u.pf
  svm_peel_step h
  refine ⟨u, u.hM, ?_⟩
  intro m1 m2 hm1 hm2
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 96) (by omega)
  have clock := o13_clock (room.mono (by omega)) hClk
  have hSp : StackRoom sC 56 := StackStep.room_after (need := 56) (k := 40) room clock.2
  have clockM : Market.read sC (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clock.1 (fun _ _ h => h.elim)
  have before : mktOf m1 = Market.read sC (u.b.dataPtr 1) := hm1.trans clockM.symm
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, hFR⟩ := findLegLoop_spec (h := hFind)
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
        svm_peel_all h
        have f := pf.leg hi
        have c1 := (Ctx.init : Ctx sC sC _ _ _ _ _ _ _ _).stackOnly f hstep.2.1
        obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl
          ((storeU8_ok_iff _ _ _ _ _ _).mpr rfl)
        have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r1) w1
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h
        have c3 := c2.wL f (by decide) (by decide) (c2.rl ▸ r2) w2
        have same := hm2.trans (c3.rm.trans before.symm)
        rw [same]
        exact ⟨rfl, rfl⟩
    · svm_peel_step h
      obtain ⟨rr, settled, settle, free⟩ := (bind_ok_iff ..).mp h
      have after := (TypedTradeWire3.freeLegIfEmpty_pres pf hi free).2.1
      have result := nonbankrupt_settle_never_charges_buffer pf hi slot rfl rfl rfl rfl hSp settle
      rw [hm2, after, before]
      exact result.2

/-- Serialized refresh execution supplies a committed-market counter certificate. -/
theorem compiled_refreshLeg_counter_frame
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨u, _, fields⟩ := refreshLeg_counter_fields bounds run
  obtain ⟨v, cert⟩ := TypedCoreLiveOpsDischarge.refreshLeg_cert bounds run
  have writes := cert.1
  change MemStackOr u.b.sPre post (TypedKernelInvPfl.PflFoot
    (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) at writes
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    writes.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, _, _, _, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 3) u.b.hLen, u.oM, m2, u.hM, hm2, fields u.rdM read⟩

end RefreshHandler

open LeanSVM.Input LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open TypedChainComposition TypedCoreInsBufLink TypedTradeWire1
open TypedInsuranceSpecs TypedInsCoreLiveOpsLaw TypedBufferNavAndBounty

namespace CounterTrade

/-- Financial fields preserved by matching stages, before adding the counter frame. -/
def MarketInsBufEq (M N : Market) : Prop :=
  N.insurance = M.insurance ∧ N.insFronted = M.insFronted ∧ N.buffer = M.buffer ∧
    N.status = M.status ∧ N.maxFrontBps = M.maxFrontBps

open TypedTradeWire3 Core.TradeAndLiqOps
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.MathSpecs
open TypedKernelInvPfl (closeCap_frame)

def FinancialEffect (s t : SvmState) (_d m : Ptr) : Prop :=
  SettleEffect (Market.read s m) (Market.read t m) ∧
    (Market.read t m).buffer = (Market.read s m).buffer ∧
    (Market.read t m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid

theorem FinancialEffect.of_fields {s t : SvmState} {d m : Ptr}
    (fields : MarketInsBufEq (Market.read s m) (Market.read t m) ∧
      (Market.read t m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid) : FinancialEffect s t d m := by
  obtain ⟨⟨cash, front, buffer, status, bps⟩, counter⟩ := fields
  exact ⟨TypedCoreInsBufLink.effect_keep cash front status buffer bps, buffer, counter⟩

private theorem FinancialEffect.of_reads {s t : SvmState} {d m : Ptr}
    (_dex : Dex.read t d = Dex.read s d) (market : Market.read t m = Market.read s m) :
    FinancialEffect s t d m := by
  apply FinancialEffect.of_fields
  rw [market]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem FinancialEffect.trans {s t u : SvmState} {d m : Ptr}
    (a : FinancialEffect s t d m) (b : FinancialEffect t u d m) : FinancialEffect s u d m :=
  ⟨TypedCoreInsBufLink.effect_trans a.1 b.1,
    b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

theorem financial_stack {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : FinancialEffect s t d m :=
  FinancialEffect.of_reads
    (Dex.read_eq_of_memStackOr pf.vd mem fun _ _ h => h.elim)
    (Market.read_eq_of_memStackOr pf.vm mem fun _ _ h => h.elim)

variable {d m p q : Ptr} {s s' t : SvmState}
private structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
private theorem _root_.Percolator.Verify.TypedTradeWire3.QuadFrame.pfb {Q : Quad} (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS
variable {Q : Quad} {b : Bool}
private theorem rule_of {W : Ptr → Prop} {k : Nat} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ MathSpecs.StackStep s s' k := AccountFrameAuto.StepFrame.iff_symFrame.mp f
/-- Stack-only steps leave both the DEX and the market credit untouched. -/
private theorem md_stack (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s s') : FinancialEffect s s' d m := financial_stack pf (f.to_memStackOr hHi)
/-- A write confined to portfolio memory leaves both credits untouched. -/
private theorem md_pfl (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan p PflOff.size)) : FinancialEffect s s' d m :=
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm))
/-- `FinancialEffect` together with the monotone stack pointer, so chained `omega` side goals close. -/
def Md (s s' : SvmState) (d m : Ptr) : Prop := FinancialEffect s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat
private theorem Md.of_pair {k : Nat} {d m : Ptr} (h : MathSpecs.StackStep s s' k ∧ FinancialEffect s s' d m) :
    MathSpecs.StackStep s s' k ∧ Md s s' d m := ⟨h.1, h.2, h.1.2⟩
@[local svm_symexec_rule]
private theorem step_clock {α : Type} {k : UInt64 → SolanaM α} {r : α}
    (room : MathSpecs.StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ MathSpecs.StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩
private theorem oracle_rule {β : Type} {mk cur : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h
private theorem oracle_ite {β : Type} {c : Prop} [Decidable c] {mk cur : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  all_goals first | exact oracle_rule h | exact h
private theorem alloc_rule {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m ∧ i.toNat < 8 := by
  obtain ⟨hi, _, _, _, _, mem, hsp, _⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid h
  have st : MathSpecs.StackStep s s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hsp
  exact ⟨st, ⟨md_pfl (qf.pfb b) hHi mem, st.2⟩, hi⟩
private theorem free_rule {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec (qf.pfb b) i hi s s' h
  exact ⟨PeelFrameAuto.StackStep.of_sp_eq 0 (freeLegIfEmpty_pres (qf.pfb b) hi h).2.2.2.2.2.2.1, .of_reads hd hm⟩
private theorem settle_rule {i cur rr : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    (lo : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') :
    MathSpecs.StackStep s s' 56 ∧ Md s s' d m := by
  refine Md.of_pair ⟨(settleAndRefreshLeg_frame pf hi ⟨lo, hHi⟩ h).stack, ?_⟩
  exact ⟨settle_effect pf hi cur false rfl rfl rfl rfl ⟨lo, hHi⟩ h,
    (nonbankrupt_settle_never_charges_buffer pf hi cur rfl rfl rfl rfl ⟨lo, hHi⟩ h).2⟩
private theorem md_wall (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x) (f : SymExec.SymFrame W s s') :
    FinancialEffect s s' d m :=
  have mem : MemBelowSpOr s s' W := f.mem
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi fun x hx w => (hW x w).1 hx))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi fun x hx w => (hW x w).2 hx))
private theorem premium_rule {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') : MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  have pf := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨MathSpecs.StackStep.refl _ _, .of_reads rfl rfl⟩)
      | (refine ⟨hstack, ?_⟩
         obtain ⟨vd, vm, -, dm, -⟩ := pf
         have hd : Dex.read s' Q.d = Dex.read s Q.d := by svm_struct_update
         apply FinancialEffect.of_fields
         rw [show Market.read s' Q.m = _ from by svm_struct_update]
         exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
private theorem pfl_wall (pf : PFrame d m p) : ∀ x, inSpan p PflOff.size x →
    ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x := fun _ hx =>
  ⟨fun h => not_inSpan_of_spansDisjoint pf.dp hx h, fun h => not_inSpan_of_spansDisjoint pf.mp hx h⟩
private theorem sf_md (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop} {k : Nat}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x)
    (f : AccountFrameAuto.StepFrame W k s s') : MathSpecs.StackStep s s' k ∧ FinancialEffect s s' d m :=
  ⟨f.stack, md_wall pf hHi hW f.toSymFrame⟩
private theorem setCap_sf {c : UInt64} (qf : Q.QF) (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ MathSpecs.StackStep s s' 0 :=
  have pf := qf.pfb b
  rule_of (((AccountFrameAuto.StepFrame.of_storeU64 h).to_region
    pf.vp (by decide)).weaken
    fun _ h => h.elim id False.elim)
private theorem addCap_sf {c r : UInt64} (qf : Q.QF) (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ MathSpecs.StackStep s s' 0 :=
  have pf := qf.pfb b
  rule_of (((AccountFrameAuto.StepFrame.of_addU64AtErr h).to_region
    pf.vp (by decide)).weaken
    fun _ h => h.elim id False.elim)
private theorem spread_rule {qty px : UInt64} {clamp : Bool} (qf : Q.QF)
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    MathSpecs.StackStep s s' 16 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  have room : MathSpecs.StackRoom s 16 := ⟨hlo, hHi⟩
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_sf, addCap_sf]
  all_goals
    try subst hpost
    exact sf_md (qf.pfb b) hHi (W := fun x => inSpan (Q.p b) PflOff.size x ∨ inSpan (Q.p !b) PflOff.size x)
      (fun x hx => hx.elim (pfl_wall (qf.pfb b) x) (pfl_wall (qf.pfb !b) x)) (by svm_step_compose)
private theorem fee_rule {c : UInt64} (qf : Q.QF)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') : MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨hstack, ?_⟩
  apply FinancialEffect.of_fields
  rw [show Market.read s' Q.m = _ from by svm_struct_update]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
private theorem postAdl_rule {a oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : postAdlRawAddU64 a oi raw s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 8 := by
  have room : MathSpecs.StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem marginReq_rule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : computeMarginReq eff mark bps s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 16 := by
  have room : MathSpecs.StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem sideCap_rule {oi rM rL a r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : sideCapAndRedU64 oi rM rL a s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 16 := by
  have room : MathSpecs.StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem requireIm_rule {fc cur : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 320 :=
  have ⟨hFresh, _⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨st, _⟩ := checkAllLegsFreshLoop_stepB (qf.pfb b) fc cur 0 true ⟨hlo, hHi⟩ hFresh
  ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1⟩
private theorem findLeg_rule {β : Type} {mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, _⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, e ▸ h2⟩
private theorem credit_rule {i cur raw : UInt64} {side : UInt8} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') : MathSpecs.StackStep s s' 40 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := some side) (qf.pfb b) hi ⟨lo, hHi⟩ h
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := some side) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack, by
    exact FinancialEffect.of_fields ⟨⟨by rw [c.rm], by rw [c.rm], by rw [c.rm],
      by rw [c.rm], by rw [c.rm]⟩, by rw [c.rm]⟩⟩
private theorem debit_rule {i cur raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') : MathSpecs.StackStep s s' 40 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := none) (qf.pfb b) hi ⟨lo, hHi⟩ h
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := none) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack, by
    exact FinancialEffect.of_fields ⟨⟨by rw [c.rm], by rw [c.rm], by rw [c.rm],
      by rw [c.rm], by rw [c.rm]⟩, by rw [c.rm]⟩⟩
private theorem mktWrite_rule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, MathSpecs.StackStep s t 0 ∧ Md s t Q.d Q.m ∧ k t = .ok r s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  refine ⟨_, hstack, ?_, h⟩
  refine ⟨?_, hstack.2⟩
  apply FinancialEffect.of_fields
  rw [show Market.read s₆ Q.m = _ from by svm_struct_update]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
private theorem setCap_rule {c : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') : MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m :=
  Md.of_pair ⟨(setCap_sf qf h).2, md_wall (qf.pfb b) hHi (pfl_wall (qf.pfb b)) (setCap_sf qf h).1⟩
private theorem bilat_rule {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    MathSpecs.StackStep s s' 112 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨u, _, _, _, _, _, _, fr, _, _, tail⟩ :=
    TypedKernelInvPfl.reduction_prefix (⟨by omega, hHi⟩ : MathSpecs.StackRoom s 32) h
  unfold TypedKernelInvPfl.reductionTail at tail
  obtain ⟨t1, st1, md1, rest⟩ := mktWrite_rule qf tail
  obtain ⟨_, t2, d1, d2⟩ := (bind_ok_iff ..).mp rest
  have f1 := fr.stack
  unfold MathSpecs.StackStep at f1 st1
  have u1 := md1.2
  obtain ⟨sd1, md2⟩ := debit_rule qf hi (by omega) (by omega) d1
  unfold MathSpecs.StackStep at sd1
  obtain ⟨sd2, md3⟩ := debit_rule (b := !b) qf hj (by omega) (by omega) d2
  have m0 : FinancialEffect s u Q.d Q.m := financial_stack qf.pfL (fr.to_memStackOr hHi)
  unfold MathSpecs.StackStep at sd2
  refine ⟨?_, ((m0.trans md1.1).trans md2.1).trans md3.1⟩
  unfold MathSpecs.StackStep
  omega
open Lean Elab Tactic Meta in
elab "counter_mkt_close " pf:ident : tactic => withMainContext do
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  evalTactic (← `(tactic| try simp only [Md] at *))
  let decls := (← getLCtx).decls.toList.filterMap id
  let frames := decls.filter fun decl => decl.type.isAppOfArity ``SymExec.SymFrame 3
  for decl in frames do
    let h := mkIdent decl.userName
    evalTactic (← `(tactic| have bound := ($h).spLe))
  for decl in frames do
    if ← isDefEq decl.type.getAppArgs[0]! empty then
      let h := mkIdent decl.userName
      evalTactic (← `(tactic| have step := md_stack $pf (by omega) $h))
  evalTactic (← `(tactic| constructor))
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let mut edges : Array (Expr × Expr) := #[]
    let rec collect (fuel : Nat) (proof type : Expr) : MetaM (Array (Expr × Expr)) := do
      match fuel with
      | 0 => return #[]
      | fuel + 1 =>
        if type.isAppOfArity ``And 2 then
          let left ← mkAppM ``And.left #[proof]
          let right ← mkAppM ``And.right #[proof]
          return (← collect fuel left type.getAppArgs[0]!) ++
            (← collect fuel right type.getAppArgs[1]!)
        if type.isAppOfArity ``FinancialEffect 4 then return #[(proof, type)]
        return #[]
    for decl in (← getLCtx) do
      if !decl.isImplementationDetail then
        edges := edges ++ (← collect 16 (mkFVar decl.fvarId) (← instantiateMVars decl.type))
    let rec chain (fuel : Nat) (current finish : Expr)
        (unused : Array (Expr × Expr)) : MetaM (Option Expr) := do
      match fuel with
      | 0 => return none
      | fuel + 1 =>
        for i in [:unused.size] do
          let (proof, type) := unused[i]!
          let args := type.getAppArgs
          if ← isDefEq args[0]! current then
            if ← isDefEq args[1]! finish then return some proof
            if let some tail ← chain fuel args[1]! finish
                (unused.extract 0 i ++ unused.extract (i + 1) unused.size) then
              return some (← mkAppM ``FinancialEffect.trans #[proof, tail])
        return none
    let args := target.getAppArgs
    if let some proof ← chain edges.size args[0]! args[1]! edges then
      goal.assign proof
      replaceMainGoal (← getGoals).tail!
    else throwError "No financial effect chain found"
  evalTactic (← `(tactic| omega))
private theorem open_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, oracle_rule, alloc_rule, settle_rule, spread_rule, postAdl_rule,
    deriveAdl_frame, closeCap_frame, marginReq_rule, setCap_rule, fee_rule, premium_rule, mktWrite_rule,
    credit_rule, requireIm_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by counter_mkt_close pfL⟩
private theorem close_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, findLeg_rule, settle_rule, sideCap_rule, bilat_rule, spread_rule,
    requireIm_rule, free_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by counter_mkt_close pfL⟩
set_option hygiene false in
local macro "m23_body " pf:ident : tactic => `(tactic| (
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  replace h := oracle_ite h
  svm_symexec +split h using [findLeg_rule, alloc_rule, settle_rule, sideCap_rule, closeCap_frame, debit_rule,
    spread_rule, marginReq_rule, setCap_rule, fee_rule, premium_rule, credit_rule, requireIm_rule, free_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by counter_mkt_close $pf⟩))
private theorem m2_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2) (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  m23_body pfL
private theorem m3_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 3) (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  m23_body pfL
private theorem core_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact open_md qf room m0 h
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact close_md qf room m1 h
  by_cases m2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact m2_md qf room m2 h
  by_cases m3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact m3_md qf room m3 h
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h
private theorem core_rule {args : Ptr} (qf : Q.QF) (lo : 1056 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () s') : MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  cases b
  · exact core_md (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p false) (Q.p true)⟩) qf.swap ⟨lo, hHi⟩ h
  · exact core_md qf ⟨lo, hHi⟩ h
private theorem legCap_rule {mid : UInt64} {side : UInt8} {r : UInt64} (hSp : MathSpecs.StackRoom s 8)
    (h : legCloseCapU64 m p mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem ms_of_mem (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {k : Nat}
    (mem : SymExec.MemBelowSpOr s t (fun _ => False)) (st : MathSpecs.StackStep s t k) :
    MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m := ⟨st, financial_stack qf.pfL (mem.to_memStackOr hHi), st.2⟩
private theorem MS.trans {k n : Nat} {u : SvmState} (a : MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m)
    (b : MathSpecs.StackStep t u n ∧ Md t u Q.d Q.m) : MathSpecs.StackStep s u (k + n) ∧ Md s u Q.d Q.m :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, Nat.le_trans b.2.2 a.2.2⟩
private theorem MS.mono {k n : Nat} (a : MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m) (h : k ≤ n) :
    MathSpecs.StackStep s t n ∧ Md s t Q.d Q.m := ⟨KernelSpecs.stackStep_mono a.1 h, a.2⟩
private theorem sub_md {sub : Ptr} {md : UInt8} {q : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (hR : 1056 ≤ s.stackSp.toNat)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have a : MathSpecs.StackStep s s₂ 0 ∧ Md s s₂ Q.d Q.m :=
    ⟨hstack, financial_stack qf.pfL (mem.to_memStackOr h0), hstack.2⟩
  have st := hstack
  unfold MathSpecs.StackStep at st
  have c := core_rule (b := b) qf (by omega) (by omega) hc
  exact ⟨s', run, MS.mono (MS.trans a c) (by omega)⟩
private def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()
private def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
  if rem1 > 0 then do
    let remS ← legCloseCapU64 m pS mid SIDE_LONG
    let remB ← legCloseCapU64 m pB mid SIDE_SHORT
    if remS > 0 then do
      TradeArgs.set_mode sub 2
      TradeArgs.set_qty sub (if rem1 < remS then rem1 else remS)
      tradeCore d m pS pB sub
      tailJp d m pB pS sub (rem1 - if rem1 < remS then rem1 else remS)
    else if remB > 0 then do
      TradeArgs.set_mode sub 3
      TradeArgs.set_qty sub (if rem1 < remB then rem1 else remB)
      tradeCore d m pB pS sub
      tailJp d m pB pS sub (rem1 - if rem1 < remB then rem1 else remB)
    else tailJp d m pB pS sub rem1
  else tailJp d m pB pS sub rem1
private theorem jp_md {sub : Ptr} {rem2 : UInt64} {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (h : tailJp Q.d Q.m (Q.p true) (Q.p false) sub rem2 s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  unfold tailJp at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, hp, q⟩ := sub_md (k := pure) (b := true) (s0 := s0) qf hSub h0 hs hR
      (by simpa only [bind_pure, Bool.not_true] using h)
    cases hp
    exact q
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨MathSpecs.StackStep.refl _ _, FinancialEffect.of_reads rfl rfl, Nat.le_refl _⟩
private theorem tail_md {sub : Ptr} {mid rem1 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 2128 ≤ s.stackSp.toNat)
    (h : nettedTail Q.d Q.m (Q.p true) (Q.p false) sub mid rem1 s = .ok () s') :
    MathSpecs.StackStep s s' 2128 ∧ Md s s' Q.d Q.m := by
  unfold nettedTail at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hR3 : MathSpecs.StackRoom s 16 := ⟨by omega, by omega⟩
    svm_symexec h 2 using [legCap_rule]
    have q3b := ms_of_mem qf (by omega) hframe.mem hstack
    have a4 := q3b.1
    unfold MathSpecs.StackStep at a4
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_md (b := false) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold MathSpecs.StackStep at a5
      exact MS.mono (MS.trans q3b (MS.trans q4 (jp_md qf hSub h0 (by omega) (by omega) h))) (by omega)
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_md (b := true) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold MathSpecs.StackStep at a5
      exact MS.mono (MS.trans q3b (MS.trans q4 (jp_md qf hSub h0 (by omega) (by omega) h))) (by omega)
    · exact MS.mono (MS.trans q3b (jp_md qf hSub h0 (by omega) (by omega) h)) (by omega)
  · exact MS.mono (jp_md qf hSub h0 hs (by omega) h) (by omega)
private theorem netted_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 3368)
    (h : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' Q.d Q.m := by
  have hHi := room.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have q2 := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
  obtain ⟨s3, q3, h⟩ : ∃ s3, (MathSpecs.StackStep s s3 1112 ∧ Md s s3 Q.d Q.m) ∧ (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have q2f := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have a2 := hstack
      have r1 := room.1
      unfold MathSpecs.StackStep at a2
      have q := core_rule (b := false) qf (by omega) (by omega) hPos
      exact ⟨s3, MS.mono (MS.trans q2f q) (by omega), h⟩
    · exact ⟨s₆, MS.mono q2 (by omega), h⟩
  have r1 := room.1
  have a3 := q3.1
  unfold MathSpecs.StackStep at a3
  have q4 := tail_md (sub := subArgs) (s0 := s) qf hSub hHi (by omega) (by omega) h
  exact MS.mono (MS.trans q3 q4) (by omega)
theorem owned_valid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) : SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd
theorem owned_quad {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨owned_valid dex, owned_valid mkt, owned_valid left, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨owned_valid dex, owned_valid mkt, owned_valid right, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩,
    disj left right lr⟩
private theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right
theorem core_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore d m pL pS args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' d m :=
  have c := core_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨by omega, hHi⟩ h
  ⟨KernelSpecs.stackStep_mono c.1 (by decide), c.2⟩
theorem netted_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' d m :=
  netted_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨hlo, hHi⟩ h
theorem trade_md (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)) :
    FinancialEffect ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 0)
      ((fullBundle hB w.progId).dataPtr 1) ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (fullBundle hB w.progId).specs 0)) := by
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold Core.TradeAndLiqOps.TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  refine ⟨?_, hkey⟩
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, hRun⟩ := pure_ite_bind' hRun
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  svm_symexec +split hRun using [core_top, netted_top]
  all_goals
    have mem0 : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have p0 : FinancialEffect (b.sPreCpi hCpi) s₁₅ (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) := financial_stack qf'.pfL (mem0.to_memStackOr hHi)
    first
      | exact p0.trans htradeCore_1.1
      | exact p0.trans htradeNettedCore_1.1

theorem qf_cond {d m pL pS : Ptr} (tl : Bool) (qf : QuadFrame d m pL pS) :
    QuadFrame d m (cond tl pL pS) (cond tl pS pL) := tl.casesOn qf.swap qf
theorem md_dispatch {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (lo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : Md s s' d m := by
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (netted_top (qf_cond tl qf) lo hHi run).2
  · exact (core_top (qf_cond tl qf) lo hHi run).2
theorem settleDelta {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → FinancialEffect s sEnd (b.dataPtr 0) (b.dataPtr (6 + j)) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, -, -, -, -, -, -, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, _⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have md := md_dispatch _ qfBase (by omega) (by omega) run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have recH := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      have other (j : Nat) (hj : j < k.toNat) (ne : j ≠ i.toNat) :
          Market.read corePost (b.dataPtr (6 + j)) = Market.read s (b.dataPtr (6 + j)) := by
        have o := hMkt j hj
        have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = s.mem x :=
          fun x hx => cleanSlotData b
            ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
            o.nd (by simp +arith [ne]) o.fits hx
        have ov := owned_valid o
        exact Market.read_eq_of_mem_agree (s1 := s) (s2 := corePost) ov
          fun x hx => (clean x hx).symm
      intro j hj
      have first : FinancialEffect s corePost (b.dataPtr 0) (b.dataPtr (6 + j)) := by
        by_cases eq : j = i.toNat
        · subst j
          have first := md.1
          unfold FinancialEffect at first ⊢
          rw [hQuad16.2.1] at first
          exact first
        · exact FinancialEffect.of_fields (by
            rw [other j hj eq]
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
      exact first.trans (recH j hj)
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      intro j hj
      exact FinancialEffect.of_reads rfl rfl
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    intro j hj
    exact FinancialEffect.of_reads rfl rfl



open LeanSVM.Math LeanSVM.CPI CpiInvokeAuto Classical

theorem op23_setup' {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 0) = a0 ∧ u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧
      u.readU64 (ctxBuf + 32) = reqBuf ∧ u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : MathSpecs.StackRoom s 576 := by
    rw [MathSpecs.StackRoom, hSp]
    decide
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    omega

theorem matcher_counter_frame (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (k : Nat) (len : 6 + k ≤ metas.length),
      k = ((serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1)).toNat ∧
      0 < k ∧ k ≤ 8 ∧
      ∀ (j : Nat) (hj : j < k), ∃ m1 m2 : ChainAcct,
        c.accts ((fullBundle hB w.progId).key ⟨6 + j, by omega⟩) = some m1 ∧
        (commitTx c metas signers sPost).accts
          ((fullBundle hB w.progId).key ⟨6 + j, by omega⟩) = some m2 ∧
        (mktOf m2).buffer = (mktOf m1).buffer ∧
          (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  have hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
    .ok () sPost := run
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (fullBundle hB w.progId).specs (UInt64.ofNat ix.size) := (fullBundle hB w.progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB w.progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [Core.Kernels.pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize hkByte : (serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB w.progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ w.progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  -- Middle: clock, request/context buffers, `prepMatcherOffersLoop_spec`, `matcherCall_spec`.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC0, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB w.progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB w.progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, _, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen
      (by omega) (by omega) hMktHi
      (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
      hSettleC1 hSettleC3 hSettleC4
      dex taker lp
      (fun j hj =>
        have ⟨_, _, market⟩ := hPrepMkts j (Nat.zero_le _) hj
        market) (fun j _ => hSettleMktArr j)
      hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have dv := owned_valid dex
  have hDPreEq := Dex.read_eq_of_mem_agree dv (same dex (show 0 ≠ 5 by decide))
  have mkts (j : Nat) (hj : j < k8.toUInt64.toNat) : Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET :=
    (hPrepMkts j (Nat.zero_le _) hj).2.2
  have loop := settleDelta b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _) hk8Nat hMLen
    (by omega) (by omega) hMktHi (show (8 - 0) * 3368 ≤ _ by omega) (by omega) hSettleC1 hSettleC3 hSettleC4
    dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have sameM (j : Nat) (hj : j < k8.toUInt64.toNat) :
      Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) := by
    have ov := owned_valid (mkts j hj)
    have sm := same (mkts j hj) (show 6 + j ≠ 5 by omega)
    exact Market.read_eq_of_mem_agree ov sm
  refine ⟨k8.toUInt64.toNat, hMLen, rfl, by omega, hk8Nat, ?_⟩
  intro j hj
  have market := mkts j hj
  have memory := hSettleMemPre.trans_union hLoopStack
  have hdr := hdr_unchanged_of_memStackOr_dirtyDataSlots b memory market.nd (by simp +arith)
  have rb := (TxCommitFrame.readback_of_header (b := b) ⟨market.nd, market.wr⟩ hdr).1
  have after := rb.readStruct (svm_codec Market) market.fits
  have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
  have effect := loop j hj
  unfold FinancialEffect at effect
  rw [sameM j hj] at effect
  refine ⟨b.acct ⟨6 + j, by omega⟩, _, market.old, rb.lookup, ?_⟩
  change (Market.readBytes _).buffer = (Market.readBytes _).buffer ∧
    (Market.readBytes _).cumBadDebtPaid = (Market.readBytes _).cumBadDebtPaid
  change Market.readBytes _ = Market.read _ _ at after
  change Market.read _ _ = Market.readBytes _ at before
  rw [after, ← before]
  exact effect.2

theorem compiled_trade_counter_frame (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := TypedTradeWire3.handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  have quad := owned_quad dex market left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨effect, -⟩ := trade_md w bounds run quad
  have memory : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (TypedTradeWire3.dataSlots_wall dex market left right)
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx b rfl memory
    market.nd market.old market.fits market.wr
  have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
  unfold FinancialEffect at effect
  rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at effect
  refine ⟨by omega, b.acct ⟨1, by omega⟩, m2, market.old, hm2, ?_⟩
  change (Market.readBytes m2.data).buffer = (Market.readBytes _).buffer ∧
    (Market.readBytes m2.data).cumBadDebtPaid = (Market.readBytes _).cumBadDebtPaid
  change Market.read _ _ = Market.readBytes _ at before
  rw [read, ← before]
  exact effect.2

end CounterTrade

section ClearHandler
local instance clear_requireMarket (base other err : Ptr) :
    LeanSVM.Verify.SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨LeanSVM.Verify.PureM.requireKeyEq _ _ _⟩
open LeanSVM.Input LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open TypedTradeWire1 TypedChainComposition

/-- The two financial projections tracked by the shortfall ledger. -/
def BadDebtFieldsEq (M N : Market) : Prop :=
  N.buffer = M.buffer ∧ N.cumBadDebtPaid = M.cumBadDebtPaid

private theorem closeSide_badDebtFields {d m p : Ptr} (pf : PFrame d m p)
    (long : Bool) (raw : UInt64) (wd : Bool) {s t : SvmState} (room : StackRoom s 16)
    (run : (if long then Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
      Market.adlLongOff raw wd else Core.Kernels.closeSingleLegSide m Market.oiShortOff
      Market.rawBasisShortOff Market.adlShortOff raw wd) s = .ok () t) :
    BadDebtFieldsEq (Market.read s m) (Market.read t m) := by
  have h : Core.Kernels.closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long)
      (InvMkt.sAdl long) raw wd s = .ok () t := by
    cases long
    all_goals exact run
  obtain ⟨oi, adl, -, read, -, -⟩ := InvMkt.closeSide_effect long pf.vm room h
  rw [read]
  cases long
  all_goals exact ⟨rfl, rfl⟩

private theorem clear_tail_badDebtFields {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot : UInt64) (room : StackRoom s 40)
    (h : (do
      Leg.set_side (Core.Kernels.legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (Core.Kernels.legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      Core.Kernels.syncLegMargins m p i slot
      Core.Kernels.freeLegIfEmpty p i : SolanaM Unit) s = .ok () t) :
    BadDebtFieldsEq (Market.read s m) (Market.read t m) := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (Core.Kernels.legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  obtain ⟨_, mid, sync, free⟩ := (bind_ok_iff ..).mp h
  have room3 : StackRoom s3 40 := by
    simpa only [LeanSVM.Verify.MathSpecs.StackRoom, sp3, sp2, sp1] using room
  have syncM := (TypedKernelInvPfl.syncLegMargins_preserves_lockedMm pf hi slot s3 mid room3 sync).2.2.1
  have freeM := (TypedTradeWire3.freeLegIfEmpty_pres pf hi free).2.1
  rw [freeM, syncM, c.rm]
  exact ⟨rfl, rfl⟩

private theorem clear_rest_badDebtFields {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) :
    BadDebtFieldsEq (Market.read s m) (Market.read t m) := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    have run : (if side == SIDE_LONG then Core.Kernels.closeSingleLegSide m Market.oiLongOff
        Market.rawBasisLongOff Market.adlLongOff raw wd else Core.Kernels.closeSingleLegSide m
        Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s = .ok () mid := by
      simpa only [long, Bool.false_eq_true, ↓reduceIte] using close
    obtain ⟨a, b⟩ := closeSide_badDebtFields pf (side == SIDE_LONG) raw wd (room.mono (by decide)) run
    obtain ⟨a', b'⟩ := clear_tail_badDebtFields pf hi slot
      (StackStep.room_after room (closeSingleLegSide_frame pf (side == SIDE_LONG) raw wd
        (room.mono (by decide)) run).2) tail
    exact ⟨a'.trans a, b'.trans b⟩

theorem clearDeadLeg_charge_effect
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ u : DMPCtx c metas sg ix pid, c.accts (u.b.key 1) = some u.oM ∧
      ∃ sf : UInt64, ChargeEffect (Market.read u.b.sPre (u.b.dataPtr 1))
        (Market.read post (u.b.dataPtr 1)) sf ∧
        TransactionSettlementOrigin u.b (Market.read u.b.sPre (u.b.dataPtr 1)) sf := by
  unfold Core.TradeAndLiqOps.handleClearDeadLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds parse chk r1 r2
  have pf := u.pf
  refine ⟨u, u.hM, ?_⟩
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 2048) (by omega)
  svm_peel_step h
  obtain ⟨slot, sc, clock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨clockM, clockS⟩ := o13_clock (room.mono (by omega)) clock
  svm_peel_all h
  obtain ⟨idx, sf, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, first⟩ := findLegLoop_spec _ _ _ _ _ _ find
  subst sf
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  obtain ⟨rr, settled, settle, h⟩ := (bind_ok_iff ..).mp h
  have shape := compiled_settle_charge_effect (s := sc) (t := settled) (ret := rr) pf hi slot true rfl rfl rfl rfl
    (o13_room room clockS (by omega)) settle
  have cert := o13_settle_cert pf hi (o13_room room clockS (by omega)) (o10_first first hi) settle
  obtain ⟨fresh, mem, stack, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO) (mkt := u.b.slotPtr 1)
    (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr) (curSlot := slot)
    (o13_room room (clockS.trans cert.2.1) (by omega)) h
  have fields := clear_rest_badDebtFields pf hi slot _ _ _
    (o13_room room ((clockS.trans cert.2.1).trans stack) (by omega)) rest
  have freshM := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ h => h)
  have preM : Market.read sc (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clockM (fun _ _ h => h)
  obtain ⟨buffer, counter⟩ := fields
  rw [freshM] at buffer counter
  refine ⟨rr, ?_, ?_⟩
  · rw [← preM]
    exact ⟨buffer.trans shape.1.1, counter.trans shape.1.2⟩
  · exact transaction_settlement_origin u.b pf hi slot true rfl clockM
      (o13_room room clockS (by omega)) find settle

/-- Actual dead-leg clearing supplies a capped shortfall certificate on committed accounts. -/
theorem compiled_clearDeadLeg_charge_effect (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix w.progId 3) (m1 m2 : ChainAcct) (sf : UInt64) (bufferPre : Nat),
      c.accts (b.key 1) = some m1 ∧ (commitTx c metas sg post).accts (b.key 1) = some m2 ∧
      bufferPre = (mktOf (b.acct 1)).buffer.toNat ∧ bufferPre = (mktOf m1).buffer.toNat ∧
      ChargeEffect (mktOf m1) (mktOf m2) sf ∧
        TransactionSettlementOrigin b (mktOf m1) sf := by
  obtain ⟨u, _, sf, effect, origin⟩ := clearDeadLeg_charge_effect bounds run
  obtain ⟨v, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  have writes := cert.1
  change MemStackOr u.b.sPre post (TypedKernelInvPfl.PflFoot
    (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) at writes
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    writes.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, _, _, _, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  refine ⟨u.b, u.oM, m2, sf, (mktOf u.oM).buffer.toNat, u.hM, hm2, ?_, rfl, ?_, ?_⟩
  · change (mktOf u.oM).buffer.toNat = (mktOf (c.acctOrEmpty (u.b.key 1))).buffer.toNat
    rw [LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup u.hM]
  · change ChargeEffect (Market.readBytes u.oM.data) (Market.readBytes m2.data) sf
    rw [u.rdM, read]
    exact effect
  · change TransactionSettlementOrigin u.b (Market.readBytes u.oM.data) sf
    rw [u.rdM]
    exact origin

end ClearHandler

/-- Decode liquidation mode through the actual compiled parser and optional-byte load. -/
def liquidationInputMode (input : Ptr) (s : SvmState) : Option UInt8 :=
  match Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s with
  | .err _ _ => none
  | .ok (_, _, _, _, _, _, _, ix, _) parsed =>
    match loadOptU8 ix.ptr ix.len 1 parsed with
    | .err _ _ => none
    | .ok mode _ => some mode

open TypedLiqMode1 TypedLiqPhases TypedKernelInvPfl Core.TradeAndLiqOps
open TypedLiqMeta (MPq mp_clock mp_settle mp_cafl)

theorem liq_prefix_state_with_mode {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      LiqPrefix input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sFresh ∧
      liquidationInputMode input s = some mode ∧
      Market.get_marketId mkt.dataPtr sIn = .ok mid sIn := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ :=
    bind_pureM_ok (liqUnpack_pure _) h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, modeRead, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  have modeValue : liquidationInputMode input s = some mode := by
    simp only [liquidationInputMode, hParse, modeRead]
  obtain ⟨hMode, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨reqQty, _, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  iterate 2 obtain ⟨⟨⟩, linked, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP ‹_› ‹_›
  obtain ⟨⟨⟩, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hSpIn := cs.room_after (need := 2008) hSp
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, midRead, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨⟨⟩, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rawB, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hOpen, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok h)
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS := hStS.room_after (need := 1952) hSpIn
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  let cap := (PortfolioHeader.read sSettle victim.dataPtr).capital
  let leg := Leg.read sSettle (legPtrAt victim.dataPtr slotIdx)
  let close := liqRawClose shortfall cap leg.lockedMm reqQty rawB
  let tail ctx := liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt victim.dataPtr slotIdx) leg.posPnl
    close (rawB - close) cap leg.lockedMm leg.cachedMm shortfall mode side
    (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid ctx slotIdx)
  suffices joined : ∃ ctx u, Stk sSettle u 240 ∧ MPq sSettle u ∧ tail ctx u = .ok () sPost by
    obtain ⟨ctx, u, total, metadata, rest⟩ := joined
    have steps : StackStep s u 336 := (cs.trans (hStS.trans (k2 := 240) total.2)).mono (by decide)
    obtain ⟨fee, feeIn, feeOut, mathStep, meta', out⟩ :=
      liqPostFresh_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (steps.room_after (hSp.mono (by decide))) rest
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, ctx, sIn, sSettle, u, ⟨hParse, hn, hDMP, ‹_›, ‹_›, hVM, hKN, of_decide_eq_true hMode,
      hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, ⟨cm, cs⟩, hLoc, hSettle, total, steps,
      (LiqKeeps.of_stk pf ⟨cm, cs⟩).trans (hKS.trans (LiqKeeps.of_stk pf total)), fee, feeIn, feeOut, mathStep,
      (((MPq.of_pres mp_clock TypedLiqMeta.pp_clock hClock).trans
        (MPq.of_pres (mp_settle _ _ _ _ _ _) (TypedLiqMeta.pp_settle _ _ _ _ _ _) hSettle)).trans metadata).trans
        meta', out⟩, modeValue, midRead⟩
  svm_symexec +split h
  all_goals
    change (checkAllLegsFreshLoop victim.dataPtr freshCtx curSlot 0 false >>= fun _ => tail freshCtx) sSettle₈ =
      .ok () sPost at h
    clear_value tail
    obtain ⟨⟨⟩, u, loop, rest⟩ := (bind_ok_iff ..).mp h
    have before : MPq sSettle sSettle₈ := by
      rw [hsSettle₈, hsSettle₇, hsSettle₆, hsSettle₅, hsSettle₄, hsSettle₃, hsSettle₂, hsSettle₁]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨_, u, Stk.trans (k1 := 48) (k2 := 192) ⟨by svm_frame_close, hstack⟩
        (checkAllLegsFreshLoop_stack _ _ _ 0 false (hstack.room_after (hSpS.mono (by decide))) loop),
      before.trans (MPq.of_pres (mp_cafl _ _ _ _ _ 0 rfl) (TypedLiqMeta.pp_cafl _ _ _ _ _ 0 rfl) loop), rest⟩
namespace CounterLiquidation
open CounterTrade TypedTradeWire2 TypedLiqMode1 TypedLiqPhases TypedLiqId TypedLiqEnv4 TypedKernelInvPfl
open Core.TradeAndLiqOps LeanSVM.Math LeanSVM.CPI LeanSVM.Verify.TxCommitAuto
open TypedCoreLiveOpsDischarge.FinancialLiquidation
open TypedTradeWire2 (DirtyData size_le slot_avoid)

private theorem raw_effect {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : MathSpecs.StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) : FinancialEffect s t d m := by
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect pf hi room run
  apply FinancialEffect.of_fields
  rw [c.rm]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem close_effect {d m p : Ptr} (pf : PFrame d m p) (long : Bool) (raw : UInt64)
    {s t : SvmState} (room : MathSpecs.StackRoom s 16)
    (run : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw true
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw true)
      s = .ok () t) : FinancialEffect s t d m := by
  have h : closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long) (InvMkt.sAdl long) raw true s =
      .ok () t := by
    cases long
    all_goals exact run
  obtain ⟨_, _, _, read, _, _⟩ := InvMkt.closeSide_effect long pf.vm room h
  apply FinancialEffect.of_fields
  rw [read]
  cases long
  all_goals exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem free_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (run : freeLegIfEmpty p i s = .ok () t) : FinancialEffect s t d m := by
  apply FinancialEffect.of_fields
  rw [(TypedTradeWire3.freeLegIfEmpty_pres pf hi run).2.1]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem adl_step {a b r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : deriveAdlU64 a b s = .ok r t) : MathSpecs.StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  ⟨(deriveAdlU64_spec room h).2.2.1, (deriveAdlU64_spec room h).2.2.2.1⟩
theorem prop_step {a b c r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r t) : MathSpecs.StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  ⟨(proportionalOiForRawU64_spec room h).2.1, (proportionalOiForRawU64_spec room h).2.2.1⟩
private theorem adl_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw : UInt64) (room : MathSpecs.StackRoom s 48)
    (active : (Market.read s m).status = STATUS_ACTIVE)
    (h : adlActive m side raw s = .ok () t) : FinancialEffect s t d m := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold adlActive at h
  svm_symexec h using [prop_step, adl_step]
  have c := ((c.stackOnly f hproportionalOiForRawU64_1).stackOnly f hderiveAdlU64_1).stackOnly f hderiveAdlU64_1_1
  have sr : MathSpecs.StackRoom _ 16 := hstack.room_after (room.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · setM Market.read_after_set_status
    have next := close_effect pf (side == SIDE_LONG) raw (sr.of_sp_eq (storeU8_sp hk)) h
    refine FinancialEffect.trans ?_ next
    unfold FinancialEffect
    rw [c.rm]
    exact ⟨TypedCoreInsBufLink.effect_flip _ active, rfl, rfl⟩
  · obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    setM Market.read_after_set_oiLong
    have hstack := Percolator.Core.Kernels.Specs.StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_oiShort
    have hstack := Percolator.Core.Kernels.Specs.StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisLong
    have hstack := Percolator.Core.Kernels.Specs.StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisShort
    have hstack := Percolator.Core.Kernels.Specs.StackStep.of_sp hstack (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    setM Market.read_after_set_adlLong
    have hstack := Percolator.Core.Kernels.Specs.StackStep.of_sp (hstack.trans st.1) (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    obtain ⟨read, writes⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
    have c := c.wM f (by decide) (by decide) (c.rm ▸ read) writes
    apply FinancialEffect.of_fields
    rw [c.rm]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem mode0_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : MathSpecs.StackRoom s 128)
    (live : (Market.read s m).status = STATUS_ACTIVE ∨ (Market.read s m).status = STATUS_WINDDOWN)
    (h : mode0Phase m p i side raw cur s = .ok () t) : FinancialEffect s t d m := by
  replace h := SvmPeel.bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, u, close, h⟩ := (bind_ok_iff ..).mp h
  have balance : FinancialEffect s u d m := by
    split at close
    · exact close_effect pf (side == SIDE_LONG) raw (room.mono (by omega)) close
    · have active : (Market.read s m).status = STATUS_ACTIVE := live.resolve_right (by
        intro eq
        simp only [Market.read] at eq
        simp only [eq, beq_self_eq_true] at *
        contradiction)
      exact adl_effect pf hi side raw (room.mono (by omega)) active close
  have step : MathSpecs.StackStep s u 64 := (IdK.run (hr := fun _ => room.mono (by omega)) (hok := close) (by
    have c := cl3 false d m
    apply IdK.mono
    unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega)).1
  bdn ret v debit
  exact balance.trans ((raw_effect (side := none) pf hi (step.room_after (room.mono (by omega))) debit).trans
    (free_effect pf hi h))
theorem mode1_effect {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    FinancialEffect s t dex.dataPtr mkt.dataPtr := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok h).2
  obtain ⟨hj, _, dx4, mk4, _⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)).2
  have b6 := (show FinancialEffect s4 s6 dex.dataPtr mkt.dataPtr from
    ⟨settle_effect tf.pf hj cur false rfl rfl rfl rfl (room4.mono (by omega)) settle,
      (nonbankrupt_settle_never_charges_buffer tf.pf hj cur rfl rfl rfl rfl
        (room4.mono (by omega)) settle).2⟩)
  obtain ⟨_, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have b7 := raw_effect (side := some side) tf.pf hj (room6.mono (by omega)) raw7
  obtain ⟨_, _, _, _, _, _, step7, _⟩ := TypedTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active)
    (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  exact (FinancialEffect.of_reads dx4 mk4).trans (b6.trans (b7.trans ((financial_stack pf mem8).trans
    ((raw_effect (side := none) pf hi (step8.room_after (room7.mono (by omega))) debit).trans
      (free_effect pf hi free)))))

theorem compiled_liquidation_charge_effect (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix w.progId 7) (m1 m2 : ChainAcct),
      c.accts (b.key 1) = some m1 ∧ (commitTx c metas sg post).accts (b.key 1) = some m2 ∧
      ∃ (sf : UInt64) (bufferPre : Nat),
        bufferPre = (mktOf (b.acct 1)).buffer.toNat ∧ bufferPre = (mktOf m1).buffer.toNat ∧
        ChargeEffect (mktOf m1) (mktOf m2) sf ∧
        TransactionSettlementOrigin b (mktOf m1) sf ∧
        (liquidationInputMode ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1 → sf = 0) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed, modeValue, midRead⟩ := liq_prefix_state_with_mode room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, -, -, hi, -, -, -, input, loc, settle, refresh, steps, -,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, -, feeRun, tail⟩ := parsed
  have active0 := liquidate_active unpack run
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : MathSpecs.StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have midEq : mid = (Market.read sIn (b.dataPtr 1)).marketId :=
    ((pure_ok_iff ..).mp midRead).1
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, -, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    change (Leg.read feeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).active ≠ 0
    rw [legs i hi]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : MathSpecs.StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEq := fee_market_eq P pf hnd policy hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEffect : FinancialEffect feeIn feeOut (b.dataPtr 0) (b.dataPtr 1) := by
    apply FinancialEffect.of_fields
    rw [feeEq]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have settlement := settle_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle
  have balance := effect_trans (effect_trans (financial_stack pf input.1).1 settlement)
    (effect_trans (financial_stack pf mem).1 feeEffect.1)
  have debit := compiled_settle_charge_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle
  have preM := Market.read_eq_of_memStackOr pf.vm input.1 (fun _ _ h => h.elim)
  rw [preM] at debit
  have middle := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ h => h.elim)
  have feeKeep := feeEffect.2
  change Market.read feeIn (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) at middle
  rw [middle] at feeKeep
  have charge : ChargeEffect (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
      (Market.read feeOut (b.dataPtr 1)) shortfall :=
    ⟨feeKeep.1.trans debit.1.1, feeKeep.2.trans debit.1.2⟩
  have finish (ex : List Nat) (exSlots : ∀ j ∈ ex, j = 7)
      (tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ ex)))
      (effect : FinancialEffect feeOut post (b.dataPtr 0) (b.dataPtr 1)) :
      ∃ (b : TxSlotBundle c metas sg ix w.progId 7) (m1 m2 : ChainAcct),
      c.accts (b.key 1) = some m1 ∧ (commitTx c metas sg post).accts (b.key 1) = some m2 ∧
        ∃ (sf : UInt64) (bufferPre : Nat),
        bufferPre = (mktOf (b.acct 1)).buffer.toNat ∧ bufferPre = (mktOf m1).buffer.toNat ∧
        ChargeEffect (mktOf m1) (mktOf m2) sf ∧
        TransactionSettlementOrigin b (mktOf m1) sf ∧
        (liquidationInputMode ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1 → sf = 0) := by
    have hdr : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := by
      intro x hx
      have len1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen
      have pre := mem_clean FS.foot len1 (b.hNonDup 1 (hnd 1))
        (fun hit => by
          rcases FS.hdsS 1 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx
      have last := mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
        len1 (b.hNonDup 1 (hnd 1)) nofun (Or.inr rfl) (Nat.le_add_right _ _) hx
      exact (last.trans pre).symm
    have rb := (TxCommitFrame.readback_of_header (b := b) ⟨hnd 1, P.wM⟩ hdr).1
    have read := rb.readStruct (svm_codec Market) (size_le P.hM P.szM)
    have result : ChargeEffect (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (Market.read post (b.dataPtr 1)) shortfall :=
      ⟨effect.2.1.trans charge.1, effect.2.2.trans charge.2⟩
    rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at result
    change Market.readBytes _ = Market.read _ _ at read
    refine ⟨b, P.oM, _, P.hM, rb.lookup, shortfall, (mktOf P.oM).buffer.toNat, ?_, rfl, ?_, ?_, ?_⟩
    · change (mktOf P.oM).buffer.toNat = (mktOf (c.acctOrEmpty (b.key 1))).buffer.toNat
      have oldM : c.accts (b.key 1) = some P.oM := P.hM
      rw [LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup oldM]
    · change ChargeEffect (Market.readBytes _) (Market.readBytes _) shortfall
      rw [P.rdM, read]
      exact result
    · change TransactionSettlementOrigin b (Market.readBytes P.oM.data) shortfall
      rw [P.rdM]
      exact transaction_settlement_origin b pf hi cur (mode == 0) rfl input.1 roomIn
        (by rw [← midEq]
            exact loc) settle
    · intro one
      have modeOne : mode = 1 := Option.some.inj (modeValue.symm.trans one)
      subst mode
      have settleFalse : settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
          i cur false sIn = .ok shortfall sSettle := settle
      exact (nonbankrupt_settle_never_charges_buffer pf hi cur rfl rfl rfl rfl roomIn settleFalse).1
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, -, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (fun hit => by
          rcases FS.hdsS 0 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, -, -⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, -⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : TypedKernelInvPfl.PflFoot
        (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    exact finish [7] (fun _ => List.mem_singleton.mp) tailMem (mode1_effect pf hi ts.frame FS.room rest)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, -, frame, -, -⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    have live : (Market.read feeOut (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read feeOut (b.dataPtr 1)).status = STATUS_WINDDOWN := by
      obtain ⟨⟨R, A, -, -, status, -⟩, -⟩ := balance
      rcases status with same | flip
      · exact Or.inl (same.trans active0)
      · exact Or.inr flip.2
    exact finish [] nofun (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit))
      (mode0_effect pf hi side _ cur (FS.room.mono (by omega)) live tail)

end CounterLiquidation

open TypedTradeWire3 in
/-- Mode 1, decoded through the compiled parser, makes the victim and takeover
settlements non-bankrupt. Fee transfer and all subsequent phases preserve the counter. -/
theorem compiled_takeover_counter_frame (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (takeover : liquidationInputMode ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix w.progId 7) (m1 m2 : ChainAcct),
      c.accts (b.key 1) = some m1 ∧ (commitTx c metas sg post).accts (b.key 1) = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨b, m1, m2, old, new, sf, _, _, _, effect, _, zero⟩ :=
    CounterLiquidation.compiled_liquidation_charge_effect w bounds inv policy h22 signer scope run
  have hs := zero takeover
  refine ⟨b, m1, m2, old, new, ?_⟩
  simpa only [ChargeEffect, hs, minU_zero_left, UInt64.sub_zero, UInt64.add_zero] using effect

/-- Every compiled matcher market, including the first, preserves bad-debt fields. -/
theorem compiled_matcher_first_counter_frame (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave w.progId hCpi)
    (run : Core.TradeAndLiqOps.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (hs : 6 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[6].key = some m1 ∧ (commitTx c metas sg post).accts metas[6].key = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨k, len, _, positive, _, markets⟩ := CounterTrade.matcher_counter_frame w bounds policy run
  obtain ⟨m1, m2, old, new, fields⟩ := markets 0 positive
  exact ⟨by omega, m1, m2, old, new, fields⟩

open TypedTradeWire3

/-- Every market in the actual transaction batch preserves both bad-debt fields.
Matcher markets start at zero-based index 6 in the compiled six-account prefix. -/
theorem nonbankrupt_ops_never_charge_buffer (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp) (allowed : op ∈ [.refreshLeg, .trade, .tradeWithMatcher, .liquidate])
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : op = .liquidate → w.VaultSeedScope .liquidate metas)
    (takeover : op = .liquidate → liquidationInputMode ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    if op = .tradeWithMatcher then
      ∃ (k : Nat) (len : 6 + k ≤ metas.length),
        k = ((serializeTxWithCpi c metas sg ix w.progId hCpi).readU8
          (afterAccsPtr ACC_MEM_LO (fullBundle bounds w.progId).specs + 8 + 1)).toNat ∧
        0 < k ∧ k ≤ 8 ∧ ∀ (i : Nat) (hi : i < k), ∃ m1 m2 : ChainAcct,
          c.accts metas[6 + i].key = some m1 ∧
          (commitTx c metas sg post).accts metas[6 + i].key = some m2 ∧
          (mktOf m2).buffer = (mktOf m1).buffer ∧
          (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid
    else ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  cases op
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at allowed
  all_goals simp only [reduceCtorEq, ↓reduceIte]
  all_goals first
    | contradiction
    | exact compiled_refreshLeg_counter_frame bounds run
    | exact CounterTrade.compiled_trade_counter_frame w bounds run
    | exact CounterTrade.matcher_counter_frame w bounds policy run
    | obtain ⟨b, m1, m2, old, new, fields⟩ :=
        compiled_takeover_counter_frame w bounds inv policy h22 signer (scope rfl) (takeover rfl) run
      exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen, m1, m2, old, new, fields⟩

/-- The market account at the tracked key, read from each committed chain state. -/
def trackedMarket (c : Chain) (key : Pubkey) : Market := mktOf (c.acctOrEmpty key)

/-- Selection is tied to the actual transaction market, or an actual matcher batch member. -/
def TrackedNonbankruptSlot (op : LiveOp) (metas : List TxAccMeta) (s : SvmState)
    (ixPtr : Ptr) (key : Pubkey) : Prop :=
  if op = .tradeWithMatcher then
    ∃ (i : Nat) (hi : 6 + i < metas.length),
      i < (s.readU8 (ixPtr + 1)).toNat ∧ key = metas[6 + i].key
  else ∃ (hi : 1 < metas.length), key = metas[1].key

/-- A step contains a successful compiled handler execution, never an assumed counter law. -/
inductive CompiledBufferStep (w : TypedWorld) (mktKey : Pubkey) : Chain → Chain → Type where
  | liquidate {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
      (policy : CpiPolicyAgave w.progId hCpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
      (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (scope : w.VaultSeedScope .liquidate metas)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (mode : liquidationInputMode ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 0)
      (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | clearDeadLeg {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | depositBuffer {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave w.progId hCpi)
      (hNe22 : w.progId ≠ splToken2022ProgId)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | withdrawBuffer {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave w.progId hCpi)
      (hNe22 : w.progId ≠ splToken2022ProgId)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | resolveMarket {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | nonbankrupt {c metas sg ix hCpi post}
      (op : LiveOp) (allowed : op ∈ [.refreshLeg, .trade, .tradeWithMatcher, .liquidate])
      (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
      (policy : CpiPolicyAgave w.progId hCpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
      (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (scope : op = .liquidate → w.VaultSeedScope .liquidate metas)
      (takeover : op = .liquidate → liquidationInputMode ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1)
      (tracked : TrackedNonbankruptSlot op metas (serializeTxWithCpi c metas sg ix w.progId hCpi)
        (afterAccsPtr ACC_MEM_LO (fullBundle bounds w.progId).specs + 8) mktKey)
      (run : op.handler ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)

/-- Per-step shortfall provenance: bankruptcy steps bind strictly to the exact
transaction's `TransactionSettlementOrigin` (never permitting a zero fallback
when the buffer is exhausted, and never referencing a different transaction),
while non-bankrupt / LP / resolution steps strictly record zero shortfall. -/
def StepOriginSpec {w : TypedWorld} {key : Pubkey} :
    {c c' : Chain} → CompiledBufferStep w key c c' → ShortfallEvent → Prop
  | c, _, .liquidate (metas := metas) (sg := sg) (ix := ix) .., e =>
    ∃ (b : TxSlotBundle c metas sg ix w.progId 7) (sf : UInt64),
      e.shortfall = sf.toNat ∧ TransactionSettlementOrigin b (trackedMarket c key) sf
  | c, _, .clearDeadLeg (metas := metas) (sg := sg) (ix := ix) .., e =>
    ∃ (b : TxSlotBundle c metas sg ix w.progId 3) (sf : UInt64),
      e.shortfall = sf.toNat ∧ TransactionSettlementOrigin b (trackedMarket c key) sf
  | _, _, .depositBuffer .., e => e.shortfall = 0
  | _, _, .withdrawBuffer .., e => e.shortfall = 0
  | _, _, .resolveMarket .., e => e.shortfall = 0
  | _, _, .nonbankrupt .., e => e.shortfall = 0

/-- Execution-indexed event specification tying pre-buffer, counter increment,
and exact per-step shortfall provenance directly to `step`. -/
def StepExtractedEvent {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    (step : CompiledBufferStep w key c c') (e : ShortfallEvent) : Prop :=
  e.bufferPre = (trackedMarket c key).buffer.toNat ∧
    (trackedMarket c' key).cumBadDebtPaid =
      (trackedMarket c key).cumBadDebtPaid + UInt64.ofNat e.charge ∧
    StepOriginSpec step e

/-- Convert actual committed bankruptcy reads into an exact charge update. -/
private theorem extract_bankruptcy_charge {c c' : Chain} {key k2 : Pubkey} {m1 m2 : ChainAcct}
    {sf : UInt64} (hk : key = k2) (old : c.accts k2 = some m1) (new : c'.accts k2 = some m2)
    (bufferPre : Nat) (preBuffer : bufferPre = (mktOf m1).buffer.toNat)
    (effect : ChargeEffect (mktOf m1) (mktOf m2) sf) :
    (ShortfallEvent.mk sf.toNat bufferPre).bufferPre = (trackedMarket c key).buffer.toNat ∧
      (trackedMarket c' key).cumBadDebtPaid =
        (trackedMarket c key).cumBadDebtPaid +
          UInt64.ofNat (ShortfallEvent.mk sf.toNat bufferPre).charge ∧
      trackedMarket c key = mktOf m1 := by
  subst hk
  have pre := LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup old
  have post := LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup new
  rw [preBuffer]
  unfold trackedMarket
  rw [pre, post]
  refine ⟨rfl, ?_, rfl⟩
  have charge : UInt64.ofNat (ShortfallEvent.charge ⟨sf.toNat, (mktOf m1).buffer.toNat⟩) =
      minU sf (mktOf m1).buffer := by
    rw [← UInt64.ofNat_toNat (x := minU sf (mktOf m1).buffer), minU_toNat]
    rfl
  rw [charge]
  exact effect.2

/-- LP cash movements, dust routing and non-bankrupt operations produce zero charges. -/
private theorem extract_zero_charge {c c' : Chain} {key k2 : Pubkey} {m1 m2 : ChainAcct}
    (hk : key = k2) (old : c.accts k2 = some m1) (new : c'.accts k2 = some m2)
    (counter : (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid) :
    (ShortfallEvent.mk 0 (mktOf m1).buffer.toNat).bufferPre = (trackedMarket c key).buffer.toNat ∧
      (trackedMarket c' key).cumBadDebtPaid =
        (trackedMarket c key).cumBadDebtPaid +
          UInt64.ofNat (ShortfallEvent.mk 0 (mktOf m1).buffer.toNat).charge ∧
      (ShortfallEvent.mk 0 (mktOf m1).buffer.toNat).shortfall = 0 := by
  subst hk
  unfold trackedMarket
  rw [LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup old,
    LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup new]
  exact ⟨rfl, by simpa [ShortfallEvent.charge] using counter, rfl⟩

/-- Extract every event directly from its specific compiled execution at the tracked market key. -/
theorem CompiledBufferStep.extract {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    (step : CompiledBufferStep w key c c') : ∃ e, StepExtractedEvent step e := by
  cases step with
  | liquidate bounds inv policy h22 signer scope hs keyEq mode run =>
    obtain ⟨b, m1, m2, old, new, sf, bufferPre, _, preBuffer, effect, origin, -⟩ :=
      CounterLiquidation.compiled_liquidation_charge_effect w bounds inv policy h22 signer scope run
    have hq := extract_bankruptcy_charge keyEq old new bufferPre preBuffer effect
    exact ⟨⟨sf.toNat, bufferPre⟩, hq.1, hq.2.1, b, sf, rfl, hq.2.2.symm ▸ origin⟩
  | clearDeadLeg bounds hs keyEq run =>
    obtain ⟨b, m1, m2, sf, bufferPre, old, new, _, preBuffer, effect, origin⟩ :=
      compiled_clearDeadLeg_charge_effect w bounds run
    have hq := extract_bankruptcy_charge keyEq old new bufferPre preBuffer effect
    exact ⟨⟨sf.toNat, bufferPre⟩, hq.1, hq.2.1, b, sf, rfl, hq.2.2.symm ▸ origin⟩
  | depositBuffer bounds policy hNe22 hs keyEq run =>
    obtain ⟨_, m1, m2, old, new, counter⟩ := compiled_depositBuffer_counter_frame bounds policy hNe22 run
    have hz := extract_zero_charge keyEq old new counter
    exact ⟨⟨0, (mktOf m1).buffer.toNat⟩, hz.1, hz.2.1, hz.2.2⟩
  | withdrawBuffer bounds policy hNe22 hs keyEq run =>
    obtain ⟨_, m1, m2, old, new, counter⟩ := compiled_withdrawBuffer_counter_frame bounds policy hNe22 run
    have hz := extract_zero_charge keyEq old new counter
    exact ⟨⟨0, (mktOf m1).buffer.toNat⟩, hz.1, hz.2.1, hz.2.2⟩
  | resolveMarket bounds hs keyEq run =>
    obtain ⟨_, m1, m2, old, new, counter⟩ := compiled_resolveMarket_counter_frame bounds run
    have hz := extract_zero_charge keyEq old new counter
    exact ⟨⟨0, (mktOf m1).buffer.toNat⟩, hz.1, hz.2.1, hz.2.2⟩
  | nonbankrupt op allowed bounds inv policy h22 signer scope takeover tracked run =>
    have fields := nonbankrupt_ops_never_charge_buffer w op allowed bounds inv policy h22
      signer scope takeover run
    have tracked' := tracked
    unfold TrackedNonbankruptSlot at tracked'
    split at fields
    · rename_i matcher
      rw [ite_eq_left matcher] at tracked'
      obtain ⟨i, hi, inBatch, keyEq⟩ := tracked'
      obtain ⟨k, len, count, -, -, markets⟩ := fields
      have inside : i < k := by simpa only [count] using inBatch
      obtain ⟨m1, m2, old, new, -, counter⟩ := markets i inside
      have hz := extract_zero_charge keyEq old new counter
      exact ⟨⟨0, (mktOf m1).buffer.toNat⟩, hz.1, hz.2.1, hz.2.2⟩
    · rename_i other
      rw [ite_eq_right other] at tracked'
      obtain ⟨hi, keyEq⟩ := tracked'
      obtain ⟨_, m1, m2, old, new, -, counter⟩ := fields
      have hz := extract_zero_charge keyEq old new counter
      exact ⟨⟨0, (mktOf m1).buffer.toNat⟩, hz.1, hz.2.1, hz.2.2⟩

/-- The event is uniquely pinned to this specific compiled execution. -/
noncomputable def CompiledBufferStep.event {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    (step : CompiledBufferStep w key c c') : ShortfallEvent := Classical.choose step.extract

/-- Event values are fixed strictly by this step's execution extraction, including the actual
pre-buffer and exact `TransactionSettlementOrigin` on bankruptcy steps. -/
theorem CompiledBufferStep.event_spec {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    (step : CompiledBufferStep w key c c') : StepExtractedEvent step step.event :=
  Classical.choose_spec step.extract

/-- A trace consists exclusively of actual compiled executions on one tracked market. -/
inductive CompiledBufferTrace (w : TypedWorld) (key : Pubkey) :
    Chain → List ShortfallEvent → Chain → Prop where
  | nil (c : Chain) : CompiledBufferTrace w key c [] c
  | cons {c c' c'' : Chain} {events : List ShortfallEvent}
      (step : CompiledBufferStep w key c c') (tail : CompiledBufferTrace w key c' events c'') :
      CompiledBufferTrace w key c (step.event :: events) c''

/-- The arithmetic certificate is derived from compiled execution at every step. -/
theorem CompiledBufferTrace.counterTrace {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    {events : List ShortfallEvent} (trace : CompiledBufferTrace w key c events c') :
    CounterTrace (trackedMarket c key) events (trackedMarket c' key) := by
  induction trace with
  | nil c => exact .nil _
  | cons step tail ih => exact .cons step.event_spec.2.1 ih

/-- Every recorded shortfall and pre-buffer is strictly tied to its specific execution step. -/
theorem CompiledBufferTrace.provenance {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    {events : List ShortfallEvent} (trace : CompiledBufferTrace w key c events c') :
    ∀ e ∈ events, ∃ (pre post : Chain) (step : CompiledBufferStep w key pre post),
      e = step.event ∧ StepExtractedEvent step e := by
  induction trace with
  | nil c => simp
  | @cons c mid last events step tail ih =>
    intro e member
    rcases List.mem_cons.mp member with same | later
    · subst e
      exact ⟨c, mid, step, rfl, step.event_spec⟩
    · exact ih e later

/-- End-to-end compiled trace accounting, with arbitrary initial debt and exact
unbounded conservation even after the on-chain counter wraps. -/
theorem buffer_shortfall_trace_conservation {w : TypedWorld} {mktKey : Pubkey}
    {c final : Chain} {events : List ShortfallEvent}
    (trace : CompiledBufferTrace w mktKey c events final) (initBadDebt : Nat)
    (initial : (trackedMarket c mktKey).cumBadDebtPaid.toNat = initBadDebt % 2 ^ 64) :
    ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events ∧
      (trackedMarket final mktKey).cumBadDebtPaid.toNat =
        (initBadDebt + ghostBadDebtPaid events) % 2 ^ 64 ∧
      (initBadDebt + ghostBadDebtPaid events < 2 ^ 64 →
        (trackedMarket final mktKey).cumBadDebtPaid.toNat = initBadDebt + ghostBadDebtPaid events) ∧
      ((∀ e ∈ events, e.shortfall ≤ e.bufferPre) →
        ghostBadDebtPaid events = sumGenuineShortfalls events) ∧
      (∀ e ∈ events, ∃ (pre post : Chain) (step : CompiledBufferStep w mktKey pre post),
        e = step.event ∧ StepExtractedEvent step e) := by
  have modular := counterTrace_modular trace.counterTrace initBadDebt initial
  exact ⟨event_trace_conservation events, modular,
    fun bound => modular.trans (Nat.mod_eq_of_lt bound),
    event_trace_sufficient_buffer events, trace.provenance⟩

end Percolator.Verify.TypedBufferShortfallAccounting

#print axioms Percolator.Verify.TypedBufferShortfallAccounting.compiled_bankruptcy_settle_buffer_charge_exact
#print axioms Percolator.Verify.TypedBufferShortfallAccounting.nonbankrupt_ops_never_charge_buffer
#print axioms Percolator.Verify.TypedBufferShortfallAccounting.buffer_shortfall_trace_conservation
open Percolator.Verify.TypedBufferShortfallAccounting in
#print axioms cross_bankruptcy_sibling_lockedMm_isolated_and_order_witness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufferShortfallAccounting."
