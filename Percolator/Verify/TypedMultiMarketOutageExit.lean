/-
  Percolator.Verify.TypedMultiMarketOutageExit -- PDD fix for Issue #44 Finding 1.

  The exiting user's OWN portfolio holds open legs in TWO markets (the wound-down `m0` and a
  stale sibling `m1 ≠ m0`).  This file proves, directly against the compiled `Core.dispatch`:
    (a) the stale sibling leg is refreshed by a permissionless Op 10 (`RefreshLeg`), so freshness
        at `curSlot` is NOT assumed;
    (b) the `m0` wind-down exit runs (Op 14 -> Op 13 -> Op 16);
    (c) the owner withdraws free capital with Op 7 passing `m1` as the trailing account while the
        `m1` leg is still open.
-/
import Percolator.Verify.TypedOutageExit

namespace Percolator.Verify.TypedMultiMarketOutageExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit
open Percolator.TypedAccounts
open Percolator.Core.Kernels.Specs

/-- `syncLegMargins` on an open leg of a zero-effective-position market refreshes the cached margins to
exactly `minMm` (so a later same-slot verification recomputes the same value). -/
theorem sync_run_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + M.minMm
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + M.minMm
                 capital := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := M.minMm, cachedIm := M.minMm, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm M.minMm H.capital H.totalLockedMm := by
  have h0' : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 := Or.inr (Or.inr h0)
  obtain ⟨s', run, spr⟩ := sync_total pf hi curSlot c h0' hMm hIm hlock hcap
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ :=
    syncLegMargins_spec pf hi curSlot s s' c.rd c.rm c.rh c.rl hSp run
  have he := effNat_zero h0'
  have key : ∀ bps : UInt64, newMarginNat L M bps = M.minMm.toNat := by
    intro bps
    unfold newMarginNat
    dsimp only
    rw [he]
    simp only [marginAdlFloorNat, ↓reduceIte]
    by_cases hm : 0 < M.minMm.toNat
    · simp [hs, hr, hm]
    · have : M.minMm.toNat = 0 := by omega
      simp [this]
  have eM : nM = M.minMm := UInt64.toNat_inj.mp (by rw [hnM, key])
  have eI : nI = M.minMm := UInt64.toNat_inj.mp (by rw [hnI, key])
  subst eM; subst eI
  exact ⟨s', run, spr, c.trans cs, hLF⟩

/-- `settleAndRefreshLeg ... (allowBankrupt := false)` (the Op 10 call) on a settled open leg of a
zero-effective-position (stale/abandoned) market. -/
theorem settle_run_f {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot false s = .ok 0 s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + M.minMm
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + M.minMm
                 capital := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := M.minMm, cachedIm := M.minMm, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm M.minMm H.capital H.totalLockedMm := by
  have f := pf.leg hi
  suffices hq : ∃ (b : UInt64) (u : SvmState), Core.Kernels.settleAndRefreshLeg d m p i curSlot false s = .ok b u ∧
      b = 0 ∧ u.stackSp = s.stackSp ∧
      Ctx s0 u d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + M.minMm
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + M.minMm
                 capital := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := M.minMm, cachedIm := M.minMm, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm M.minMm H.capital H.totalLockedMm by
    obtain ⟨b, u, h, rfl, spu, cu, lf⟩ := hq
    exact ⟨u, h, spu, cu, lf⟩
  unfold Core.Kernels.settleAndRefreshLeg
  dsimp only
  qL Leg.get_side_ok_iff L.side
  qL Leg.get_rawBasis_ok_iff L.rawBasis
  qL Leg.get_posPnl_ok_iff L.posPnl
  have hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    exact ⟨hs, hr⟩
  rw [ite_eq_left hc]
  generalize hKS : (if L.side = SIDE_LONG then M.kLong else M.kShort) = K at hk
  have hld : loadU64 m (if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) s = .ok K s := by
    rw [← hKS]
    by_cases hL : L.side = SIDE_LONG
    · have hb : (L.side == SIDE_LONG) = true := beq_iff_eq.mpr hL
      rw [ite_eq_left hb, ite_eq_left hL]
      exact (loadU64_ok_iff ..).mpr ⟨by rw [← c.rm]; rfl, rfl⟩
    · have hb : ¬ (L.side == SIDE_LONG) = true := fun e => hL (beq_iff_eq.mp e)
      rw [ite_eq_right hb, ite_eq_right hL]
      exact (loadU64_ok_iff ..).mpr ⟨by rw [← c.rm]; rfl, rfl⟩
  refine bind_totQ K hld ?_
  qL Leg.get_entryK_ok_iff L.entryK
  have n1 : ¬ (K > L.entryK) := by
    rw [hk]; exact fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _)
  have n2 : ¬ (L.entryK > K) := by
    rw [hk]; exact fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _)
  rw [ite_eq_right n1, ite_eq_right n2]
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c K
  refine bind_totQ () h1 ?_
  rw [hp]
  have rw0 : Core.Kernels.realizeWinnerPnl d m p 0 s1 = .ok 0 s1 := by
    unfold Core.Kernels.realizeWinnerPnl
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  refine bind_totQ 0 rw0 ?_
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 0
  refine bind_totQ () h2 ?_
  have eL : ({ { L with entryK := K } with posPnl := (0 : UInt64) } : Leg) = L := by
    cases L; simp_all
  have c2' := c2.cc rfl rfl rfl eL
  have hSp2 : MathSpecs.StackRoom s2 40 := by
    unfold MathSpecs.StackRoom at hSp ⊢
    rw [sp2, sp1]; exact hSp
  obtain ⟨s', hrun, spr, cs, hLF⟩ := sync_run_exact pf hi curSlot c2' hSp2 hs hr h0 hMm hIm hlock hcap
  refine bind_totQ () hrun ?_
  exact ⟨0, s', rfl, rfl, by rw [spr, sp2, sp1], cs.cc rfl rfl rfl (by rw [hp]), hLF⟩


theorem freeLegIfEmpty_open (p i : UInt64) (s : SvmState) (L : Leg)
    (hL : Leg.read s (Core.Kernels.legPtrAt p i) = L) (hs : L.side ≠ SIDE_FLAT) :
    Core.Kernels.freeLegIfEmpty p i s = .ok () s := by
  unfold Core.Kernels.freeLegIfEmpty
  refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨congrArg Leg.active hL.symm, rfl⟩) ?_
  by_cases hA : (L.active != 0) = true
  · rw [ite_eq_left hA]
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side hL.symm, rfl⟩) ?_
    refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis hL.symm, rfl⟩) ?_
    refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl hL.symm, rfl⟩) ?_
    refine bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨congrArg Leg.lockedMm hL.symm, rfl⟩) ?_
    have hn : ¬ ((L.side == SIDE_FLAT && L.rawBasis == 0 && L.posPnl == 0 && L.lockedMm == 0) = true) := by
      intro h
      have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
      exact hs this
    rw [ite_eq_right hn]; rfl
  · rw [ite_eq_right hA]; rfl

def refreshIx : ByteArray := ⟨#[IxOp.refreshLeg]⟩

theorem op10_refreshLeg_constructive
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨
      (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      let M0 := Market.readBytes m.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = M0 ∧
        PortfolioHeader.readBytes f'.data =
          { h with totalMm := (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0) + M0.minMm
                   totalIm := (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0) + M0.minMm
                   capital := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).2.1
                   totalLockedMm := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).2.2 } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          { l with cachedMm := M0.minMm, cachedIm := M0.minMm, lastRefreshSlot := c.slot, bankruptMark := 0
                   postOracle := (if (M0.lastOracleSlot == c.slot) = true then 1 else 0)
                   lockedMm := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).1 } ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
        LockFacts l.lockedMm M0.minMm h.capital h.totalLockedMm) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] refreshIx pid 3 :=
    mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, op17Metas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let di : Fin 3 := 0
  let mi : Fin 3 := 1
  let fi : Fin 3 := 2
  let dp := b.dataPtr di.val
  let mp := b.dataPtr mi.val
  let fp := b.dataPtr fi.val
  have ndD : b.nonDup di = true := rfl
  have ndM : b.nonDup mi = true := rfl
  have ndF : b.nonDup fi = true := rfl
  have getD : c.accts (b.key di) = some d := hd
  have getM : c.accts (b.key mi) = some m := hm
  have getF : c.accts (b.key fi) = some f := hf
  have wD : metaIsWritable metas (b.key di) = true := by
    simp [metas, op17Metas, di, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wM : metaIsWritable metas (b.key mi) = true := by
    simp [metas, op17Metas, mi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wF : metaIsWritable metas (b.key fi) = true := by
    simp [metas, op17Metas, fi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ownD := owned_magic b (i := di) ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := mi) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := fi) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic ndD (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct di).data.size :=
    by simp only [slot_acct b getD, size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct mi).data.size :=
    by simp only [slot_acct b getM, size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct fi).data.size :=
    by simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD ds
  rw [slot_acct b getD] at preD
  have preM := Market.readBytes_eq_read_pre b ndM ms
  rw [slot_acct b getM] at preM
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := fi) ndF fs
  rw [slot_acct b getF] at preF preLeg
  change PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr fi.val) at preF
  obtain ⟨clk, clock, clockFrame, sp⟩ := clock_sample b
  have dex : Dex.read clk dp = Dex.readBytes d.data :=
    (Dex.read_eq_of_memStackOr dspan clockFrame (by simp)).trans preD.symm
  have market : Market.read clk mp = Market.readBytes m.data :=
    (Market.read_eq_of_memStackOr mspan clockFrame (by simp)).trans preM.symm
  have port : PortfolioHeader.read clk fp = PortfolioHeader.readBytes f.data :=
    (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid
      clockFrame (by simp)).trans preF.symm
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot clk fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    rw [leg_read_of_frame fspan hj clockFrame]
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have find : Core.Kernels.findLegLoop fp (Market.readBytes m.data).marketId 0 clk = .ok idx clk := by
    apply find_leg idxLt (Nat.zero_le _)
    · unfold Core.Kernels.Specs.LegMatch
      change (portfolioLayout.readSlot clk fp idx).active ≠ 0 ∧
        (portfolioLayout.readSlot clk fp idx).marketId = (Market.readBytes m.data).marketId
      rw [leg idx idxLt]
      exact ⟨target.1, target.2.1⟩
    · intro j _ hj matchFound
      have hlt : j.toNat < 8 := by omega
      rcases first j.toNat hj with h | h
      · exact matchFound.1 ((congrArg Leg.active (leg j hlt)).trans h)
      · exact h ((congrArg Leg.marketId (leg j hlt)).symm.trans matchFound.2)
  let slice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat refreshIx.size⟩
  have unpack : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre := by
    unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack unpack3 Input.parseStrict3
    have count : 3 ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]; exact b.hLen
    have parse : Input.parse3 ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre :=
      b.validInput.parse3_valid count
    have a := (AccountView.requireNonDup_ok_iff (b.slotPtr 0) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := di) ndD).2.2.1, rfl⟩
    have m := (AccountView.requireNonDup_ok_iff (b.slotPtr 1) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := mi) ndM).2.2.1, rfl⟩
    have f := (AccountView.requireNonDup_ok_iff (b.slotPtr 2) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := fi) ndF).2.2.1, rfl⟩
    exact bind_step (bind_step parse (bind_step a (bind_step m (bind_step f rfl)))) rfl
  have hMarket : Market.require_dex mp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (Market.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Market.read b.sPre (b.dataPtr mi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preM, linked.1, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have hPortfolio : PortfolioHeader.require_dex fp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (PortfolioHeader.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (PortfolioHeader.read b.sPre (b.dataPtr fi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preF, linked.2, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have mkey := b.lift_read_keyPtr (i := mi) ndM
  have mkeyClock : readPubkey clk (AccountView.keyPtr (b.slotPtr mi.val)) = mktKey := by
    have span := b.keyPtr_spanValid (i := mi) ndM
    have eq := clockFrame.readPubkey_outside span (off := 0) (by decide) (by simp)
    rw [u64_add_0] at eq
    exact eq.trans mkey
  have linkLeg : Leg.require_market (Core.Kernels.legPtrAt fp idx)
      (AccountView.keyPtr (b.slotPtr mi.val)) PErr.marketMismatch clk = .ok () clk := by
    apply (Leg.require_market_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (portfolioLayout.readSlot clk fp idx).market = _
    rw [leg idx idxLt, target.2.2.1, mkeyClock]
  have pf : PFrame dp mp fp :=
    ⟨dspan, mspan, fspan,
      b.lift_disj_data (i := di) (j := mi) (by decide) ndD ndM ds ms,
      b.lift_disj_data (i := di) (j := fi) (by decide) ndD ndF ds fs,
      b.lift_disj_data (i := mi) (j := fi) (by decide) ndM ndF ms fs⟩
  have f0 := pf.leg idxLt
  have c0 : Ctx clk clk dp mp fp (Core.Kernels.legPtrAt fp idx) (Dex.readBytes d.data)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx.toNat) :=
    ⟨dex, market, port, leg idx idxLt, MemStackOr.refl _ _⟩
  have room : MathSpecs.StackRoom clk 40 := by
    unfold MathSpecs.StackRoom
    rw [sp]
    decide
  generalize hL0 : portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize hM0 : Market.readBytes m.data = M0 at *
  generalize hH0 : PortfolioHeader.readBytes f.data = H0 at *
  generalize hD0 : Dex.readBytes d.data = D0 at *
  obtain ⟨sa, hsettle, spa, cs, hLF1⟩ := settle_run_f pf idxLt c.slot c0 room
    target.2.2.2.1 target.2.2.2.2 settled.1 settled.2 zeroOi mmFits imFits lockFits capFits
  have hSpA : MathSpecs.StackRoom sa 40 := by
    unfold MathSpecs.StackRoom at room ⊢
    rw [spa]; exact room
  have legIdx : Leg.read clk (Core.Kernels.legPtrAt fp idx) = L0 :=
    c0.rl
  have openCheck : (L0.side != SIDE_FLAT && decide (L0.rawBasis > 0)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1,
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr target.2.2.2.2)⟩
  have status : (M0.status == STATUS_ACTIVE || M0.status == STATUS_WINDDOWN) = true :=
    (Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr)
  have hfree : Core.Kernels.freeLegIfEmpty fp idx sa = .ok () sa :=
    freeLegIfEmpty_open fp idx sa _ cs.rl (by simpa using target.2.2.2.1)
  have hlen : ¬ (UInt64.ofNat refreshIx.size ≥ 2) := by decide
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO b.sPre = .ok () sa := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step unpack ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := di) ndD wD)
      (bind_step (writable b (i := mi) ndM wM) (bind_step (writable b (i := fi) ndF wF)
        (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step hMarket (bind_step hPortfolio ?_)
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩) ?_
    refine bind_step (guard status) (bind_step clock ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId market.symm, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step linkLeg ?_
    rw [ite_eq_right hlen]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    refine bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) ?_
    exact bind_step hsettle hfree
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () sa := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] refreshIx pid) = _
    rw [route_serialized bounds (by decide)]
    exact hrun
  have hfarr := portfolioLayout.frame_of_spanValid fspan
  have wall := op17_wall_of_ctx f0 cs
  have dirty : MemStackOr b.sPre sa (b.inDirtyDataSlots [0, 1, 2]) :=
    (clockFrame.weaken (fun _ h => h.elim)).trans_same (wall.weaken fun x hx => by
      rcases hx with h | h | h | h
      · have h2 : inSpan (b.dataPtr di.val) Dex.size x := h
        exact ⟨di, by decide, ndD, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h2 : inSpan (b.dataPtr mi.val) Market.size x := h
        exact ⟨mi, by decide, ndM, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' : inSpan fp portfolioLayout.totalSize x :=
          inSpan_mono (Nat.le_refl _) (by
            have : PortfolioHeader.size.toNat ≤ portfolioLayout.totalSize.toNat := by decide
            omega) h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' := op17_leg_in_total hfarr idxLt h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl dirty ndD getD
    (by rw [size.1]; exact Nat.le_refl _) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl dirty ndM getM
    (by rw [size.2.1]; exact Nat.le_refl _) wM
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ := portfolioLayout.readBytes_commitTx b rfl dirty
    ndF getF (by rw [size.2.2]; exact Nat.le_refl _) wF
  refine ⟨sa, dispatch, ?_⟩
  intro post l h M0' 
  refine ⟨⟨d', m', f', hd', hm', hf', dOwn.trans owner.1, mOwn.trans owner.2.1,
    fOwn.trans owner.2.2, dSz, mSz, fSz, ?_, ?_, ?_, ?_, ?_, hLF1⟩, ?_⟩
  · rw [dRead, cs.rd]
  · rw [mRead, cs.rm]
  · have fHdr' : PortfolioHeader.readBytes f'.data = PortfolioHeader.read sa fp := fHdr
    rw [fHdr', cs.rh]
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    change Leg.read sa (Core.Kernels.legPtrAt fp idx) = _
    exact cs.rl
  · intro j hj hne
    have hjn : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hjne : UInt64.ofNat j ≠ idx := fun h => hne (by
      have := congrArg UInt64.toNat h
      rw [hjn] at this
      exact this)
    rw [fSlots j hj]
    change Leg.read sa (Core.Kernels.legPtrAt fp (UInt64.ofNat j)) = _
    rw [Ctx.other_leg pf idxLt (by omega : (UInt64.ofNat j).toNat < 8) (Ne.symm hjne) cs]
    have := leg (UInt64.ofNat j) (by omega)
    rw [hjn] at this
    exact this
  · intro key h1 h2 h3
    apply commitTx_not_writable_eq
    simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]

section Op7Open

theorem op7_core_withdraw_open
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    {trailStart : Ptr} {s : SvmState}
    (hParse      : parseStrict7Trail input PErr.aliasedAccounts s =
                     .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 1, ix, progId) s)
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi      : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP     : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV     : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM     : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD     : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT     : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV     : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM     : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD     : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT     : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD     : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen      : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig   : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr      : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr    : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn     : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic   : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn     : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic   : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex     : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner   : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND      : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem vaultPda = ABI.nonDupMarker)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hDexMint    : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault   : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV    : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign    : s.stackSp.toNat % 8 = 0)
    (hLoop       : ∀ (fc : Ptr) (sF0 : SvmState), fc.toNat = s.stackSp.toNat - 80 →
                     (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = s.mem x) →
                     sF0.readU64 (fc + 0) = progId → sF0.readU64 (fc + 8) = 0 →
                     sF0.readU64 (fc + 16) = 0 → sF0.readU64 (fc + 24) = trailStart →
                     sF0.readU64 (fc + 32) = 1 →
                     Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc s.slot 0 true sF0 = .ok () sF0)
    (hCapGe      : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot    : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk       : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
                     ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe   : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal     : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex)
                     (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hDexSzN : DexOff.size.toNat = 136 := rfl; have hPflSzN : PflOff.size.toNat = 976 := rfl
  have hDDataN := dataPtr_toNat_of_lt (a := dex) (by omega); have hFDataN := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have hVDataN := dataPtr_toNat_of_lt (a := vaultPda) (by omega); have hMDataN := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hTDataN := dataPtr_toNat_of_lt (a := destTok) (by omega)
  -- Step A: clock slot, `freshCtx`, and the (flat) freshness loop.
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkHi⟩ := op7_clock s (by omega) hSpHi hSpAlign
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hClkSp, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  let freshCtx : Ptr := sClk.stackSp - 40
  have hFcNat : freshCtx.toNat = s.stackSp.toNat - 80 := by change (sClk.stackSp - 40).toNat = _; rw [u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega), hClkSpN]; rfl
  let sFc0 : SvmState := { sClk with stackSp := freshCtx }
  let sFc1 := sFc0.writeU64 (freshCtx + 0) progId; let sFc2 := sFc1.writeU64 (freshCtx + 8) 0
  let sFc3 := sFc2.writeU64 (freshCtx + 16) 0; let sFc4 := sFc3.writeU64 (freshCtx + 24) trailStart
  let sFc5 := sFc4.writeU64 (freshCtx + 32) 1
  have hFcOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 40 → (freshCtx + c).toNat = freshCtx.toNat + n := fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hFcHiEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sFc5.mem x = s.mem x := fun x hx => by
    have hOut : ∀ (c : UInt64) (n : Nat), c.toNat = n → n + 8 ≤ 40 → ¬ inSpan (freshCtx + c) 8 x := fun c n hc hn hin => by
      have := hin.2; rw [hFcOff c n hc (by omega)] at this; have : (8 : UInt64).toNat = 8 := rfl; omega
    dsimp only [sFc5, sFc4, sFc3, sFc2, sFc1, sFc0]
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 32 32 rfl (by decide)]; omega) (hOut 32 32 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 24 24 rfl (by decide)]; omega) (hOut 24 24 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 16 16 rfl (by decide)]; omega) (hOut 16 16 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 8  8  rfl (by decide)]; omega) (hOut 8  8  rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 0  0  rfl (by decide)]; omega) (hOut 0  0  rfl (by decide))]
    exact hClkHi x hx
  have fd : ∀ (s0 : SvmState) (offR offW v : UInt64), FieldSpan.disjoint ⟨offR, 8⟩ ⟨offW, 8⟩ = true →
      offR.toNat ≤ 32 → offW.toNat ≤ 32 →
      (s0.writeU64 (freshCtx + offW) v).readU64 (freshCtx + offR) = s0.readU64 (freshCtx + offR) :=
    fun s0 offR offW v hd h1 h2 => readU64_writeU64_field_disj s0 freshCtx offR offW v hd (by omega) (by omega)
  have r0 : sFc5.readU64 (freshCtx + 0) = progId := by
    dsimp only [sFc5, sFc4, sFc3, sFc2, sFc1]
    rw [fd _ 0 32 _ (by decide) (by decide) (by decide), fd _ 0 24 _ (by decide) (by decide) (by decide),
      fd _ 0 16 _ (by decide) (by decide) (by decide), fd _ 0 8 _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have r8 : sFc5.readU64 (freshCtx + 8) = 0 := by
    dsimp only [sFc5, sFc4, sFc3, sFc2]
    rw [fd _ 8 32 _ (by decide) (by decide) (by decide), fd _ 8 24 _ (by decide) (by decide) (by decide),
      fd _ 8 16 _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have r16 : sFc5.readU64 (freshCtx + 16) = 0 := by
    dsimp only [sFc5, sFc4, sFc3]
    rw [fd _ 16 32 _ (by decide) (by decide) (by decide), fd _ 16 24 _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have r24 : sFc5.readU64 (freshCtx + 24) = trailStart := by
    dsimp only [sFc5, sFc4]
    rw [fd _ 24 32 _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have r32 : sFc5.readU64 (freshCtx + 32) = 1 := SvmState.readU64_writeU64_same _ _ _
  obtain ⟨sFresh, hFreshOk, hFreshSpLo, hFreshSpHi, hFreshHiEq, hFreshCpi, hFreshCid, hFreshAl⟩ :
      ∃ sF : SvmState,
        Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 true sFc5 = .ok () sF ∧
        512 ≤ sF.stackSp.toNat ∧ sF.stackSp.toNat ≤ freshCtx.toNat ∧
        (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = sFc5.mem x) ∧
        sF.cpiHandler = sFc5.cpiHandler ∧ sF.callerProgramId = sFc5.callerProgramId ∧
        sF.txDataAllocated = sFc5.txDataAllocated :=
    ⟨sFc5, hLoop freshCtx sFc5 hFcNat hFcHiEq r0 r8 r16 r24 r32, by change 512 ≤ freshCtx.toNat; omega,
      Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl⟩
  have hFreshEqS : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sFresh.mem x = s.mem x := fun x hx => (hFreshHiEq x hx).trans (hFcHiEq x hx)
  -- Step B: Portfolio & DEX accounting writes:
  let freeCap := s.readU64 (AccountView.dataPtr pfl + PflOff.capital); let remFree := freeCap - amount
  let lockedMm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm); let totIm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)
  let totCapDex := s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital); let vBalDex := s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
  have hRdF : ∀ b off : UInt64, STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat + 8 ≤ 2 ^ 64 → sFresh.readU64 (b + off) = s.readU64 (b + off) :=
    fun b off hb hnw => op7_readU64_of_eqHi hFreshEqS (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hRemNat : remFree.toNat = freeCap.toNat - amount.toNat := u64_sub_toNat_noWrap hCapGe
  have hTotGeIm : remFree + lockedMm ≥ totIm := UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap (by rw [hRemNat]; exact hNoOvTot), hRemNat]; exact hImOk)
  let sW1 := sFresh.writeU64 (AccountView.dataPtr pfl + PflOff.capital) remFree
  let sW2 := sW1.writeU64 (AccountView.dataPtr dex + DexOff.totalCapital) (totCapDex - amount)
  let sW3 := sW2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance) (vBalDex - amount)
  have hPflCapN : (AccountView.dataPtr pfl + PflOff.capital).toNat = pfl.toNat + 176 := by have : PflOff.capital.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), hFDataN, this]
  have hDexTCN : (AccountView.dataPtr dex + DexOff.totalCapital).toNat = dex.toNat + 184 := by have : DexOff.totalCapital.toNat = 96 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
  have hDexVBN : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat = dex.toNat + 176 := by have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
  have hW3Out : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x → ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
      sW3.mem x = s.mem x := fun x hx hnp hnt hnv => by
    dsimp only [sW3, sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) hnv, mem_writeU64_outside_span _ _ _ _ (by omega) hnt, mem_writeU64_outside_span _ _ _ _ (by omega) hnp]; exact hFreshEqS x hx
  have hDsz : (88 + DexOff.size).toNat = 224 := (by decide)
  have hPsz : (88 + PflOff.size).toNat = 1064 := (by decide)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hDexNotPflCap : ∀ x, inSpan dex (88 + DexOff.size) x → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x := fun x hx hin => by
    have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
  have hSubTC : Dex.sub_totalCapital (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW1 = .ok (totCapDex - amount) sW2 := by
    have hEq : sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = totCapDex := readU64_eq_of_memEqRange (by omega) fun x hx => by
      dsimp only [sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    refine (subU64At_ok_iff _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, rfl⟩
    · change amount.toNat ≤ (sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat
      rw [hEq]; exact hTotCapGe
    · change totCapDex - amount = sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount
      rw [hEq]
    · change (totCapDex - amount).toNat = (sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - amount.toNat
      rw [hEq]; exact u64_sub_toNat_noWrap hTotCapGe
  have hSubVB : Dex.sub_vaultBalance (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW2 = .ok (vBalDex - amount) sW3 := by
    have hEq : sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = vBalDex := readU64_eq_of_memEqRange (by omega) fun x hx => by
      dsimp only [sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_right (by omega) hx),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    refine (subU64At_ok_iff _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, rfl⟩
    · change amount.toNat ≤ (sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
      rw [hEq]; exact hVaultBalGe
    · change vBalDex - amount = sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount
      rw [hEq]
    · change (vBalDex - amount).toNat = (sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - amount.toNat
      rw [hEq]; exact u64_sub_toNat_noWrap hVaultBalGe
  have hW3EqAcc : ∀ (a : AccountView) (sz : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      ∀ x, inSpan a sz x → sW3.mem x = s.mem x := fun a sz ha hd hp x hx =>
    hW3Out x (by have := hx.1; omega) (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hp with h | h <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega)
  have hW3AccU8 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat < a.toNat + sz.toNat → sW3.mem p = s.mem p := fun a sz p ha hd hp h1 h2 => hW3EqAcc a sz ha hd hp p ⟨h1, h2⟩
  have hW3AccU32 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 4 ≤ a.toNat + sz.toNat → p.toNat + 4 ≤ 2 ^ 64 → sW3.readU32 p = s.readU32 p := fun a sz p ha hd hp h1 h2 hnw =>
    readU32_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩
  have hW3AccU64 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 8 ≤ a.toNat + sz.toNat → p.toNat + 8 ≤ 2 ^ 64 → sW3.readU64 p = s.readU64 p := fun a sz p ha hd hp h1 h2 hnw =>
    readU64_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  have hW3AccPk : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 32 ≤ a.toNat + sz.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sW3 p = readPubkey s p := fun a sz p ha hd hp h1 h2 hnw =>
    readPubkey_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩
  have h253 : ((88 : UInt64) + 165).toNat = 253 := (by decide)
  have h170 : ((88 : UInt64) + 82).toNat = 170 := (by decide)
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have hW3DexKey : accKey sW3 dex = accKey s dex := by
    have hK := keyPtr_toNat_of_lt (a := dex) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hW3Out x (by have := hx.1; omega)
      (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩)
      (inSpan_disjoint_right (by have : (32 : UInt64).toNat = 32 := rfl; omega) hx)
      (inSpan_disjoint_right (by have : (32 : UInt64).toNat = 32 := rfl; omega) hx)
  have hW3TokKey   : accKey sW3 tokProg  = accKey s tokProg  := hW3AccPk tokProg  88         _ hTokHi   hDisjDT hDisjPT (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3VaultKey : accKey sW3 vaultPda = accKey s vaultPda := hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3MintKey  : accKey sW3 mint     = accKey s mint     := hW3AccPk mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3DestKey  : accKey sW3 destTok  = accKey s destTok  := hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3VaultBal : splBalance sW3 vaultPda = splBalance s vaultPda := hW3AccU64 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
  have hW3DestBal  : splBalance sW3 destTok  = splBalance s destTok  := hW3AccU64 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
  have hW3Cpi : sW3.cpiHandler = defaultCpiHandler := hFreshCpi.trans (hClkCpi.trans hCpi)
  have hW3Cid : sW3.callerProgramId = s.callerProgramId := hFreshCid.trans hClkCid
  have hW3Al  : sW3.txDataAllocated = s.txDataAllocated := hFreshAl.trans hClkAl
  -- Step C: Execute constructive SPL `tokenTransferCheckedSigned_succeeds`!
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds_agave (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint) (destTok := destTok) (dex := dex)
      (amount := amount) (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals))
      (bump := s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
      hW3Cpi hFreshSpLo (by have : sFc5.stackSp.toNat = freshCtx.toNat := rfl; change sFresh.stackSp.toNat ≤ _; omega) (by rw [hW3Al]; exact hTxAlloc) (by rw [hW3Cid]; exact hCallerL)
      hDexHi (by omega) hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
      (by rw [hW3AccU8 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; exact hVaultWr)
      (by rw [hW3AccU8 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; exact hDestWr)
      (hW3TokKey.trans hTokId)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hVaultOwn)
      ((hW3AccPk mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hMintOwn)
      ((hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hDestOwn)
      ((hW3AccU64 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hVaultSz)
      ((hW3AccU64 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hMintSz)
      ((hW3AccU64 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hDestSz)
      ((hW3AccU8 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; have : (45 : UInt64).toNat = 45 := rfl; omega)).trans hMintInit)
      ((hW3AccU8 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; have : (44 : UInt64).toNat = 44 := rfl; omega)).trans hMintDec)
      ((hW3AccU8 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; have : (108 : UInt64).toNat = 108 := rfl; omega)).trans hVaultSt)
      ((hW3AccU8 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; have : (108 : UInt64).toNat = 108 := rfl; omega)).trans hDestSt)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by omega) (by omega) (by omega)).trans (hVaultMint.trans hW3MintKey.symm))
      ((hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by omega) (by omega) (by omega)).trans (hDestMint.trans hW3MintKey.symm))
      ((hW3AccU32 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)).trans hVaultNN)
      ((hW3AccU32 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)).trans hDestNN)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega)).trans (hVaultAuth.trans hW3VaultKey.symm))
      (by rw [hW3VaultKey, hW3DestKey]; exact fun h => hDestNeV h.symm)
      (by rw [hW3MintKey, hW3DestKey]; exact hMintNeD)
      hDisjVD (by rw [hW3VaultBal]; exact hSplBal) (by rw [hW3DestBal]; exact hSplNoOv)
      (by rw [hW3DexKey, hW3VaultKey, hW3Cid]; exact hPda)
      (by rw [hW3VaultKey]; exact hPdaOffCurve)
  have hNotSpl : ∀ (a : AccountView) (sz : UInt64), spansDisjoint a sz vaultPda (88 + 165) → spansDisjoint a sz destTok (88 + 165) →
      ∀ x, inSpan a sz x → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x ∧ ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x := fun a sz hv hd x hx => by
    have h64V : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), hVDataN, this]
    have h64D : (AccountView.dataPtr destTok + 64).toNat = destTok.toNat + 152 := by have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), hTDataN, this]
    have hx1 := hx.1; have hx2 := hx.2
    exact ⟨fun hin => by have := hin.1; have := hin.2; rcases hv with h | h <;> omega,
           fun hin => by have := hin.1; have := hin.2; rcases hd with h | h <;> omega⟩
  have hDecEq : sW3.mem (AccountView.dataPtr dex + DexOff.decimals) = s.mem (AccountView.dataPtr dex + DexOff.decimals) := by
    have ha : (AccountView.dataPtr dex + DexOff.decimals).toNat = dex.toNat + 94 := by have : DexOff.decimals.toNat = 6 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩) (fun hin => by have := hin.1; omega) (fun hin => by have := hin.1; omega)
  have hBumpEq : sW3.mem (AccountView.dataPtr dex + DexOff.vaultBump) = s.mem (AccountView.dataPtr dex + DexOff.vaultBump) := by
    have ha : (AccountView.dataPtr dex + DexOff.vaultBump).toNat = dex.toNat + 93 := by have : DexOff.vaultBump.toNat = 5 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩) (fun hin => by have := hin.1; omega) (fun hin => by have := hin.1; omega)
  refine ⟨sCpi, ?_,
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl pfl (88 + PflOff.size) hDisjPV hDisjPD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans
      ((readU64_eq_of_memEqRange (by omega) fun x hx => by
        dsimp only [sW3, sW2]; have hND : ∀ q : Ptr, dex.toNat ≤ q.toNat → q.toNat + 8 ≤ dex.toNat + 224 → ¬ inSpan q 8 x := fun _ hq1 hq2 hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
        rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hND _ (by omega) (by omega)), mem_writeU64_outside_span _ _ _ _ (by omega) (hND _ (by omega) (by omega))]).trans (SvmState.readU64_writeU64_same _ _ _)),
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl dex (88 + DexOff.size) hDisjDV hDisjDD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans
      ((readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_left (by omega) hx)).trans (SvmState.readU64_writeU64_same _ _ _)),
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl dex (88 + DexOff.size) hDisjDV hDisjDD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans (SvmState.readU64_writeU64_same _ _ _),
    by change splBalance sCpi vaultPda = _; rw [hCpiVBal, hW3VaultBal],
    by change splBalance sCpi destTok = _; rw [hCpiDBal, hW3DestBal],
    fun x hx hnp hnt hnv hnvb hndb => (hCpiFrame x hx hnvb hndb).trans (hW3Out x hx hnp hnt hnv)⟩
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) ?_)
  refine bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) ?_)
  refine bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic)) ?_
  refine bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) ?_)
  refine bind_step (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault) ?_
  refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)
  rw [hAmtLoad]
  refine op7_req (by simp [hAmtPos]) (bind_step hClkOk ?_)
  refine bind_step ((stackAlloc_ok_iff 40 freshCtx sClk sFc0).mpr ⟨rfl, rfl⟩) ?_
  refine op7_st64 (op7_st64 (op7_st64 (op7_st64 (op7_st64 (bind_step hFreshOk (op7_ld64 ?_))))))
  have hRdP (off : UInt64) (h : off.toNat + 8 ≤ 976) :
      sFresh.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) :=
    hRdF _ off (by omega) (by omega)
  have hRdD (off : UInt64) (h : off.toNat + 8 ≤ 136) :
      sFresh.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) :=
    hRdF _ off (by omega) (by omega)
  refine bind_step ((checkedSub64_ok_iff ..).mpr ⟨?_, rfl, ?_, rfl⟩) ?_
  · change amount.toNat ≤ (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
    rw [hRdP _ (by decide)]; exact hCapGe
  · change (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount).toNat =
      (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat
    rw [hRdP _ (by decide)]; exact hRemNat
  have hCapF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.capitalOff) = freeCap :=
    hRdP _ (by decide)
  have hLmF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.totalLockedMmOff) = lockedMm :=
    hRdP _ (by decide)
  have hImF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.totalImOff) = totIm :=
    hRdP _ (by decide)
  rw [hCapF]
  unfold PortfolioHeader.get_totalLockedMm
  refine op7_ld64 ?_
  rw [hLmF]
  refine bind_step ((checkedAdd64_ok_iff ..).mpr ⟨?_, rfl, u64_add_toNat_noWrap ?_, rfl⟩) ?_
  · rw [hRemNat]; exact hNoOvTot
  · rw [hRemNat]; exact hNoOvTot
  unfold PortfolioHeader.get_totalIm
  refine op7_ld64 ?_
  rw [hImF]
  refine op7_req (by simpa using hTotGeIm) ?_
  unfold PortfolioHeader.set_capital
  refine op7_st64 ?_
  refine bind_step hSubTC (bind_step hSubVB ?_)
  unfold Dex.get_decimals Dex.get_vaultBump
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.decimalsOff) = s.mem (AccountView.dataPtr dex + DexOff.decimals) from hDecEq]
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.vaultBumpOff) = s.mem (AccountView.dataPtr dex + DexOff.vaultBump) from hBumpEq]
  exact hCpiRun

end Op7Open

section OpenLoop

/-- The Op 7 freshness loop over a portfolio whose only open leg (slot `i0`) passes every check:
the loop is a read-only walk. -/
theorem op7_openLoop (p ctx slot : UInt64) (s : SvmState) (i0 : UInt64) (hi0 : i0.toNat < 8)
    (flat : ∀ j : UInt64, j.toNat < 8 → j ≠ i0 →
      (Leg.read s (Core.Kernels.legPtrAt p j)).active = 0 ∨
      (Leg.read s (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT)
    (act : (Leg.read s (Core.Kernels.legPtrAt p i0)).active ≠ 0)
    (side : (Leg.read s (Core.Kernels.legPtrAt p i0)).side ≠ SIDE_FLAT)
    (fresh : (Leg.read s (Core.Kernels.legPtrAt p i0)).lastRefreshSlot = slot)
    (bk : (Leg.read s (Core.Kernels.legPtrAt p i0)).bankruptMark = 0)
    (lk : (Leg.read s (Core.Kernels.legPtrAt p i0)).cachedMm.toNat ≤
      (Leg.read s (Core.Kernels.legPtrAt p i0)).lockedMm.toNat)
    (ctxNe : ctx ≠ 0)
    (hv : Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p i0) ctx slot true s = .ok () s) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true s = .ok () s := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    have hGe : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by change 8 ≤ idx.toNat; omega)
    unfold Core.Kernels.checkAllLegsFreshLoop
    simp only [hGe, ↓reduceDIte]
    rfl
  | succ k ih =>
    intro idx hk
    have hLt : idx.toNat < 8 := by omega
    have hNotGe : ¬ idx ≥ MAX_LEGS := fun h => by
      have := UInt64.le_iff_toNat_le.mp h
      change 8 ≤ idx.toNat at this
      omega
    have hAdd : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64; omega)
    have next := ih (idx + 1) (by omega)
    unfold Core.Kernels.checkAllLegsFreshLoop
    simp only [hNotGe, ↓reduceDIte]
    refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    by_cases hi : idx = i0
    · subst hi
      have hA : ((Leg.read s (Core.Kernels.legPtrAt p idx)).active != 0) = true := bne_iff_ne.mpr act
      rw [ite_eq_left hA]
      refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      have hS : ((Leg.read s (Core.Kernels.legPtrAt p idx)).side != SIDE_FLAT) = true := bne_iff_ne.mpr side
      rw [ite_eq_left hS]
      refine bind_step ((Leg.get_lastRefreshSlot_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step (guard (beq_iff_eq.mpr fresh)) ?_
      simp only [ite_true]
      refine bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step (guard (by
        rw [Bool.and_eq_true]
        exact ⟨beq_iff_eq.mpr bk, decide_eq_true (UInt64.le_iff_toNat_le.mpr lk)⟩)) ?_
      have hc : (ctx != 0) = true := bne_iff_ne.mpr ctxNe
      rw [ite_eq_left hc]
      exact bind_step hv next
    · rcases flat idx hLt hi with h | h
      · rw [h]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next
      · by_cases hA : ((Leg.read s (Core.Kernels.legPtrAt p idx)).active != 0) = true
        · rw [ite_eq_left hA]
          refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
          rw [h]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next
        · rw [ite_eq_right hA]
          exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next

end OpenLoop

section VerifyOpen

/-- A side-selected 64-bit load is the side-selected field. -/
theorem load_sideSel (s : SvmState) (mData : Ptr) (side : UInt8) (offL offS vL vS : UInt64)
    (hL : s.readU64 (mData + offL) = vL) (hS : s.readU64 (mData + offS) = vS) :
    loadU64 mData (if (side == SIDE_LONG) = true then offL else offS) s =
      .ok (if side = SIDE_LONG then vL else vS) s := by
  by_cases h : side = SIDE_LONG
  · have hb : (side == SIDE_LONG) = true := beq_iff_eq.mpr h
    rw [ite_eq_left hb, ite_eq_left h]
    exact (loadU64_ok_iff ..).mpr ⟨hL.symm, rfl⟩
  · have hb : ¬ (side == SIDE_LONG) = true := fun e => h (beq_iff_eq.mp e)
    rw [ite_eq_right hb, ite_eq_right h]
    exact (loadU64_ok_iff ..).mpr ⟨hS.symm, rfl⟩

theorem cmaf_zero (a b c d e : UInt64) (s : SvmState) :
    Core.Kernels.computeMarginWithAdlFloor 0 a b c d e s = .ok 0 s := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl

theorem verifyLegFreshAgainstMkt_open (pfl lp mkt progId slot : UInt64) (s : SvmState)
    (L : Leg) (M : Market)
    (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hOwn : accOwner s mkt = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET) (hbk : L.bankruptMark = 0)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort))
    (horac : M.lastOracleSlot ≠ slot ∨ L.postOracle = 1)
    (hr : 0 < L.rawBasis.toNat)
    (hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hcm : L.cachedMm = M.minMm) :
    Core.Kernels.verifyLegFreshAgainstMkt pfl lp mkt progId slot true s = .ok () s := by
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) ?_
  unfold AccountView.dataLen
  refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step (guard (beq_iff_eq.mpr hLen)) ?_
  refine bind_step ((Market.get_magic_ok_iff ..).mpr ⟨congrArg Market.magic hM.symm, rfl⟩) ?_
  refine bind_step (guard (beq_iff_eq.mpr hMagic)) ?_
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side hL.symm, rfl⟩) ?_
  refine bind_step (load_sideSel s _ L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
    (by rw [← hM]; rfl) (by rw [← hM]; rfl)) ?_
  refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK hL.symm, rfl⟩) ?_
  refine bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨congrArg Leg.bankruptMark hL.symm, rfl⟩) ?_
  have hbt : (L.bankruptMark == 0 || true) = true := by simp
  rw [ite_eq_left hbt]
  refine bind_step (guard (beq_iff_eq.mpr hbk)) ?_
  refine bind_step (guard (beq_iff_eq.mpr hk)) ?_
  refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨congrArg Market.lastOracleSlot hM.symm, rfl⟩) ?_
  refine bind_step ((Leg.get_postOracle_ok_iff ..).mpr ⟨congrArg Leg.postOracle hL.symm, rfl⟩) ?_
  refine bind_step (guard (by
    rcases horac with h | h
    · simp [h]
    · simp [h])) ?_
  refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis hL.symm, rfl⟩) ?_
  refine bind_step (load_sideSel s _ L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
    (by rw [← hM]; rfl) (by rw [← hM]; rfl)) ?_
  refine bind_step (load_sideSel s _ L.side Market.rawBasisLongOff Market.rawBasisShortOff
    M.rawBasisLong M.rawBasisShort (by rw [← hM]; rfl) (by rw [← hM]; rfl)) ?_
  refine bind_step ((Market.get_markPrice_ok_iff ..).mpr ⟨congrArg Market.markPrice hM.symm, rfl⟩) ?_
  refine bind_step ((Market.get_mmBps_ok_iff ..).mpr ⟨congrArg Market.mmBps hM.symm, rfl⟩) ?_
  refine bind_step ((Market.get_minMm_ok_iff ..).mpr ⟨congrArg Market.minMm hM.symm, rfl⟩) ?_
  rw [hoi]
  refine bind_step (effQ_zero_oi _ _ _) ?_
  refine bind_step (cmaf_zero _ _ _ _ _ _) ?_
  refine bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨congrArg Leg.cachedMm hL.symm, rfl⟩) ?_
  refine guard ?_
  rw [hcm]
  have hr' : decide (L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hr)
  by_cases hm0 : (0 : UInt64) < M.minMm
  · have : (decide (L.rawBasis > 0) && decide ((0 : UInt64) < M.minMm)) = true := by simp [hr', hm0]
    simp [this]
  · have hz : M.minMm = 0 := by
      apply UInt64.toNat_inj.mp
      have := mt UInt64.lt_iff_toNat_lt.mpr hm0
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
    simp [hz]

theorem findMktInTrailLoop_first (mkt lpKey : UInt64) (s : SvmState)
    (hND : s.mem mkt = ABI.nonDupMarker)
    (hKey : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    Core.Kernels.findMktInTrailLoop mkt lpKey 1 s = .ok mkt s := by
  have hpos : (1 : UInt64) > 0 := UInt64.lt_iff_toNat_lt.mpr (by decide)
  unfold Core.Kernels.findMktInTrailLoop
  simp only [hpos, ↓reduceDIte]
  refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  have hND' : s.readU8 mkt = ABI.nonDupMarker := hND
  rw [hND', ite_eq_left (beq_self_eq_true _)]
  refine bind_step ((pubkeyEq_ok_iff _ _ true _ _).mpr ⟨(decide_eq_true hKey).symm, rfl⟩) ?_
  exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

theorem verifyLegMktFresh_open (pfl lp ctx slot progId mkt : UInt64) (s : SvmState)
    (L : Leg) (M : Market)
    (c0 : s.readU64 (ctx + 0) = progId) (c8 : s.readU64 (ctx + 8) = 0)
    (c16 : s.readU64 (ctx + 16) = 0) (c24 : s.readU64 (ctx + 24) = mkt)
    (c32 : s.readU64 (ctx + 32) = 1)
    (hND : s.mem mkt = ABI.nonDupMarker) (hMktNe : mkt ≠ 0)
    (hKey : readPubkey s (AccountView.keyPtr mkt) = readPubkey s (lp + Leg.marketOff))
    (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hOwn : accOwner s mkt = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET) (hbk : L.bankruptMark = 0)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort))
    (horac : M.lastOracleSlot ≠ slot ∨ L.postOracle = 1)
    (hr : 0 < L.rawBasis.toNat)
    (hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hcm : L.cachedMm = M.minMm) :
    Core.Kernels.verifyLegMktFresh pfl lp ctx slot true s = .ok () s := by
  unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId Core.Kernels.FreshCtx.get_mktArr
    Core.Kernels.FreshCtx.get_nArr Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
  refine op7_ld64 ?_
  refine op7_ld64 ?_
  refine op7_ld64 ?_
  refine op7_ld64 ?_
  refine op7_ld64 ?_
  have e0 : s.readU64 (ctx + Core.Kernels.FreshCtx.progIdOff) = progId := c0
  have e8 : s.readU64 (ctx + Core.Kernels.FreshCtx.mktArrOff) = 0 := c8
  have e16 : s.readU64 (ctx + Core.Kernels.FreshCtx.nArrOff) = 0 := c16
  have e24 : s.readU64 (ctx + Core.Kernels.FreshCtx.trailStartOff) = mkt := c24
  have e32 : s.readU64 (ctx + Core.Kernels.FreshCtx.trailCntOff) = 1 := c32
  rw [e0, e8, e16, e24, e32]
  have hn : ¬ ((0 : UInt64) > 0) := fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _)
  rw [ite_eq_right hn]
  refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  dsimp only
  have hz : ¬ ((0 : UInt64) != 0) = true := by simp
  rw [ite_eq_right hz, ite_eq_left (show (1 : UInt64) > 0 from UInt64.lt_iff_toNat_lt.mpr (by decide))]
  refine bind_step (findMktInTrailLoop_first mkt _ s hND hKey) ?_
  refine bind_step (guard (bne_iff_ne.mpr hMktNe)) ?_
  exact verifyLegFreshAgainstMkt_open pfl lp mkt progId slot s L M hL hM hOwn hLen hMagic hbk hk horac hr hoi hcm

end VerifyOpen

theorem progIdPtr_range {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ixData : ByteArray}
    (hB : AgaveTxBounds c metas signers ixData) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 +
      UInt64.ofNat ixData.size).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 +
      UInt64.ofNat ixData.size).toNat + 32 ≤ 2 ^ 64 := by
  have hNoWrap := hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  have hA8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hP : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 +
      UInt64.ofNat ixData.size).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ixData.size := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hA8]; omega), hA8]
  rw [hP]
  exact ⟨by omega, by omega⟩

def withdrawOpenMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey : Pubkey) :
    List TxAccMeta :=
  withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey ++ [⟨mktKey, false⟩]

theorem leg_read_readSlot (s : SvmState) (p j : UInt64) :
    Leg.read s (Core.Kernels.legPtrAt p j) = portfolioLayout.readSlot s p j := rfl

theorem op7_hLoop (s : SvmState) (pflAcc mktAcc : AccountView) (progId : Ptr) (mktKey : Pubkey)
    (idx : UInt64) (idxLt : idx.toNat < 8) (legs : UInt64 → Leg) (M : Market)
    (fspan : SpanValid (AccountView.dataPtr pflAcc) portfolioLayout.totalSize)
    (m1span : SpanValid (AccountView.dataPtr mktAcc) Market.size)
    (hLegS : ∀ j : UInt64, j.toNat < 8 →
      Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pflAcc) j) = legs j)
    (hMs : Market.read s (AccountView.dataPtr mktAcc) = M)
    (hHi : STACK_MEM_HI.toNat ≤ mktAcc.toNat) (hNW : mktAcc.toNat + 88 + Market.size.toNat + 10240 < 2 ^ 64)
    (hND : s.mem mktAcc = ABI.nonDupMarker)
    (hKeyS : readPubkey s (AccountView.keyPtr mktAcc) = mktKey)
    (hOwnS : accOwner s mktAcc = readPubkey s progId)
    (hLenS : s.readU64 (mktAcc + ABI.accDataLenOffset) = Market.size)
    (hProg : ACC_MEM_LO.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (hMagic : M.magic = MAGIC_MARKET)
    (flat8 : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      (legs j).active = 0 ∨ (legs j).side = SIDE_FLAT)
    (openLeg : let l := legs idx
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = mktKey ∧ l.lastRefreshSlot = s.slot ∧
        l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧
        l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
        (M.lastOracleSlot ≠ s.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
        (if l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hSpLo : 1024 ≤ s.stackSp.toNat) :
    ∀ (fc : Ptr) (sF0 : SvmState), fc.toNat = s.stackSp.toNat - 80 →
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = s.mem x) →
      sF0.readU64 (fc + 0) = progId →
      sF0.readU64 (fc + 8) = 0 → sF0.readU64 (fc + 16) = 0 → sF0.readU64 (fc + 24) = mktAcc →
      sF0.readU64 (fc + 32) = 1 →
      Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pflAcc) fc s.slot 0 true sF0 =
        .ok () sF0 := by
  intro fc sF0 hfc hAg r0 r8 r16 r24 r32
  have hfarr := portfolioLayout.frame_of_spanValid fspan
  have hLegEq : ∀ j : UInt64, j.toNat < 8 →
      Leg.read sF0 (Core.Kernels.legPtrAt (AccountView.dataPtr pflAcc) j) = legs j := fun j hj => by
    have hj' : j.toNat < portfolioLayout.count.toNat := by
      have : portfolioLayout.count.toNat = 8 := by decide
      omega
    have hSpan := portfolioLayout.slot_spanValid hfarr hj'
    have e1 : Leg.read sF0 (Core.Kernels.legPtrAt (AccountView.dataPtr pflAcc) j) =
        Leg.read s (Core.Kernels.legPtrAt (AccountView.dataPtr pflAcc) j) :=
      Leg.read_eq_of_mem_agree hSpan (fun x hx => (hAg x (Nat.le_trans hSpan.1 hx.1)).symm)
    exact e1.trans (hLegS j hj)
  have hMarEq : Market.read sF0 (AccountView.dataPtr mktAcc) = M :=
    (Market.read_eq_of_mem_agree m1span (fun x hx => (hAg x (Nat.le_trans m1span.1 hx.1)).symm)).trans hMs
  obtain ⟨hOpAct, hOpSide, hOpMkt, hOpFresh, hOpBk, hOpLk, hOpCm, hOpK, hOpOrac, hOpR, hOpOi⟩ := openLeg
  refine op7_openLoop (AccountView.dataPtr pflAcc) fc s.slot sF0 idx idxLt
    (fun j hj hne => by rw [hLegEq j hj]; exact flat8 j hj hne)
    (by rw [hLegEq idx idxLt]; exact hOpAct) (by rw [hLegEq idx idxLt]; exact hOpSide)
    (by rw [hLegEq idx idxLt]; exact hOpFresh) (by rw [hLegEq idx idxLt]; exact hOpBk)
    (by rw [hLegEq idx idxLt]; exact hOpLk)
    (fun h => by rw [h] at hfc; have : (0 : UInt64).toNat = 0 := rfl; omega) ?_ 8 0 rfl
  refine verifyLegMktFresh_open _ _ fc s.slot _ mktAcc sF0 _ _ r0 r8 r16 r24 r32
    ((hAg _ hHi).trans hND) ?_ ?_ (hLegEq idx idxLt) hMarEq ?_ ?_ hMagic
    hOpBk hOpK hOpOrac hOpR hOpOi hOpCm
  · intro h
    have h1 := hHi
    rw [h] at h1
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h2 : STACK_MEM_HI.toNat = 0x300000000 := by decide
    omega
  · have hk7 : SpanValid (AccountView.keyPtr mktAcc) 32 := by
      have hKI := keyPtr_toNat_of_lt (a := mktAcc) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact ⟨by omega, by omega⟩
    have e : readPubkey sF0 (AccountView.keyPtr mktAcc) = readPubkey s (AccountView.keyPtr mktAcc) :=
      readPubkey_eq_of_memEqRange (by have := hk7.2; have : (32 : UInt64).toNat = 32 := rfl; omega)
        (fun x hx => hAg x (Nat.le_trans hk7.1 hx.1))
    have kL : readPubkey sF0 (Core.Kernels.legPtrAt (AccountView.dataPtr pflAcc) idx + Leg.marketOff) =
        mktKey := (congrArg Leg.market (hLegEq idx idxLt)).trans hOpMkt
    exact (e.trans hKeyS).trans kL.symm
  · have hHA : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have o1 : accOwner sF0 mktAcc = accOwner s mktAcc := by
      have hO := ownerPtr_toNat_of_lt (a := mktAcc) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact readPubkey_eq_of_memEqRange (by rw [hO]; omega)
        (fun x hx => hAg x (by have := hx.1; rw [hO] at this; omega))
    have o2 : readPubkey sF0 progId = readPubkey s progId :=
      readPubkey_eq_of_memEqRange hProg.2 (fun x hx => hAg x (by have := hx.1; omega))
    exact (o1.trans hOwnS).trans o2.symm
  · have hOff : (mktAcc + ABI.accDataLenOffset).toNat = mktAcc.toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    have e1 : sF0.readU64 (mktAcc + ABI.accDataLenOffset) = s.readU64 (mktAcc + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hAg x (by have := hx.1; omega))
    rw [e1]; exact hLenS

section Op7Open2

theorem op7_withdraw_open_constructive
    (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey : Pubkey)
    (d f dst mnt vlt m1 : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c
      (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] ix)
    (distinct : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, mktKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt) (hm1 : c.accts mktKey = some m1)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat)
    (owner : d.owner = pid ∧ f.owner = pid)
    (m1own : m1.owner = pid) (m1sz : m1.data.size = Market.size.toNat)
    (m1magic : (Market.readBytes m1.data).magic = MAGIC_MARKET)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey ∧
      (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (tokId : tokKey = splTokenProgId)
    (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (dexVault : (Dex.readBytes d.data).vaultPda = vaultKey)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (flat8 : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT)
    (openLeg : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m1.data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = mktKey ∧ l.lastRefreshSlot = c.slot ∧
        l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧
        l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
        (M.lastOracleSlot ≠ c.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
        (if l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (capGe : amount.toNat ≤ (PortfolioHeader.readBytes f.data).capital.toNat)
    (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (vaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals)
    (vaultSt : byteArrayRead vlt.data 108 = 1) (destSt : byteArrayRead dst.data 108 = 1)
    (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat)
    (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump)
      (pubkeyToBytes pid) = pubkeyToBytes vaultKey)
    (offCurve : ConcreteIsOffCurvePda vaultKey) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c
        (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] ix pid) =
        .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c
          (commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey)
            [ownerKey] t) [ownerKey]) ∧
      (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
        (commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey)
          [ownerKey] t).accts key = c.accts key) ∧
      (let post := commitTx c
        (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] t
      ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
        post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
        d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
        d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
        vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
        (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
        (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          (PortfolioHeader.readBytes f.data).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount) := by
  let metas := withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey
  have hnodup : (metas.map TxAccMeta.key).Nodup := distinct
  have hlen8 : metas.length = 8 := rfl
  let b : TxSlotBundle c metas [ownerKey] ix pid 8 :=
    mkStrictBundle bounds (by omega) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [ownerKey] hnodup j.val (by have := j.isLt; omega))
  let b7 : TxSlotBundle c metas [ownerKey] ix pid 7 :=
    mkStrictBundle bounds (by omega) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [ownerKey] hnodup j.val (by have := j.isLt; omega))
  have nd : ∀ i : Fin 8, b.nonDup i = true := fun _ => rfl
  have g0 : c.accts (b.key (0 : Fin 8)) = some d := hd
  have g1 : c.accts (b.key (1 : Fin 8)) = some f := hf
  have g3 : c.accts (b.key (3 : Fin 8)) = some dst := hdst
  have g4 : c.accts (b.key (4 : Fin 8)) = some mnt := hmnt
  have g5 : c.accts (b.key (5 : Fin 8)) = some vlt := hvlt
  have a0 : b.acct 0 = d := slot_acct b g0
  have a1 : b.acct 1 = f := slot_acct b g1
  have a3 : b.acct 3 = dst := slot_acct b g3
  have a4 : b.acct 4 = mnt := slot_acct b g4
  have a5 : b.acct 5 = vlt := slot_acct b g5
  obtain ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8⟩ := slot_basic b (nd 0)
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8⟩ := slot_basic b (nd 1)
  obtain ⟨hO1, hO2, hO3, hO4, hO5, hO6, hO7, hO8⟩ := slot_basic b (nd 2)
  obtain ⟨hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8⟩ := slot_basic b (nd 3)
  obtain ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8⟩ := slot_basic b (nd 4)
  obtain ⟨hV1, hV2, hV3, hV4, hV5, hV6, hV7, hV8⟩ := slot_basic b (nd 5)
  obtain ⟨hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8⟩ := slot_basic b (nd 6)
  rw [a0] at hD2 hD5 hD6
  rw [a1] at hF2 hF5 hF6
  rw [a3] at hT2 hT5 hT6
  rw [a4] at hM2 hM5 hM6
  rw [a5] at hV2 hV5 hV6
  have hTot : portfolioLayout.totalSize.toNat = 976 := by decide
  have hDsz : Dex.size.toNat = 136 := rfl
  have hParse := parse7_exists b7 (fun _ => rfl)
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by rw [a0, size.1]; exact Nat.le_refl _
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 1).data.size := by
    rw [a1, size.2]; exact Nat.le_refl _
  have preD := Dex.readBytes_eq_read_pre b (nd 0) ds
  rw [a0] at preD
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := 1) (nd 1) fs
  rw [a1] at preF preLeg
  change PortfolioHeader.readBytes f.data =
    PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) at preF
  change Dex.readBytes d.data = Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) at preD
  have preLeg' : ∀ j : UInt64, j.toNat < 8 →
      portfolioLayout.readSlotBytes f.data j.toNat =
        portfolioLayout.readSlot b.sPre (AccountView.dataPtr (b.slotPtr 1)) j := fun j hj => by
    have := preLeg j.toNat (by have : portfolioLayout.count.toNat = 8 := by decide
                               omega)
    rwa [UInt64.ofNat_toNat] at this
  have hStackHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have fsz : f.data.size = 976 := by rw [size.2, hTot]
  have dsz : d.data.size = 136 := by rw [size.1, hDsz]
  have vsz := splSz.1
  have msz := splSz.2.1
  have tsz := splSz.2.2
  -- Memory-reading facts for `Dex` / `PortfolioHeader`.
  have hDexMagic : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 0) + DexOff.magic) = MAGIC_DEX := by
    have := magic.1; rw [preD] at this; exact this
  have hPflMagic : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 1) + PflOff.magic) =
      MAGIC_PORTFOLIO := by
    have := magic.2; rw [preF] at this; exact this
  have hPflDex : accKey b.sPre (b.slotPtr 0) =
      readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + PflOff.dex) := by
    have := linked.1; rw [preF] at this
    exact hD4.trans this.symm
  have hPflOwner : accKey b.sPre (b.slotPtr 2) =
      readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + PflOff.owner) := by
    have := linked.2; rw [preF] at this
    exact hO4.trans this.symm
  have hDexMint : accKey b.sPre (b.slotPtr 4) =
      readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 0) + DexOff.quoteMint) := by
    have := dexMint; rw [preD] at this
    exact hM4.trans this.symm
  have hDexVault : accKey b.sPre (b.slotPtr 5) =
      readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultPda) := by
    have := dexVault; rw [preD] at this
    exact hV4.trans this.symm
  -- Trailing sibling market (slot 7) and the portfolio frame.
  have g7 : c.accts (b.key (7 : Fin 8)) = some m1 := hm1
  have a7 : b.acct 7 = m1 := slot_acct b g7
  obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7, hQ8⟩ := slot_basic b (nd 7)
  rw [a7] at hQ2 hQ5 hQ6
  have hQ2' : (b.slotPtr 7).toNat + 88 + Market.size.toNat + 10240 < 2 ^ 64 := by rw [← m1sz]; exact hQ2
  have ownM1 := owned_magic b (i := 7) (nd 7) g7 m1own m1sz (by decide) m1magic (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, m1span⟩ := b.lift_checkOwnedMagic (nd 7) (by decide) ownM1
  have ms7 : Market.size.toNat ≤ (b.acct 7).data.size := by rw [a7, m1sz]; exact Nat.le_refl _
  have preM1 := Market.readBytes_eq_read_pre b (nd 7) ms7
  rw [a7] at preM1
  have ownF1 := owned_magic b (i := 1) (nd 1) g1 owner.2 size.2 (by decide) magic.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic (nd 1) (by decide) ownF1
  have hfarr := portfolioLayout.frame_of_spanValid fspan
  have hProg := progIdPtr_range bounds
  have hkey7 : b.key (7 : Fin 8) = mktKey := by
    simp [metas, withdrawOpenMetas, withdrawMetas, TxSlotBundle.key, TxSlotBundle.accMeta]
    rfl
  have hKey7 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 7)) = mktKey :=
    (b.lift_read_keyPtr (nd 7)).trans hkey7
  have hOwn7 : accOwner b.sPre (b.slotPtr 7) = readPubkey b.sPre b.progIdPtr :=
    hQ5.trans (m1own.trans b.lift_progId.symm)
  have hLoop := op7_hLoop b.sPre (b.slotPtr 1) (b.slotPtr 7)
    (afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) mktKey idx idxLt
    (fun j => portfolioLayout.readSlotBytes f.data j.toNat) (Market.readBytes m1.data)
    fspan m1span (fun j hj => (leg_read_readSlot _ _ _).trans (preLeg' j hj).symm) preM1.symm hQ1 hQ2' hQ3
    hKey7 hOwn7
    (by rw [show b.sPre.readU64 (b.slotPtr 7 + ABI.accDataLenOffset) = _ from hQ6, m1sz, UInt64.ofNat_toNat])
    hProg m1magic flat8 openLeg
    (by change 1024 ≤ (serializeTx c metas [ownerKey] ix pid).stackSp.toNat
        rw [(serializeTx_stack_aligned c metas [ownerKey] ix pid).1]; decide)

  have hCapGe : amount.toNat ≤
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital)).toNat := by
    have := capGe; rw [preF] at this; exact this
  have hNoOvTot : ((b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital)).toNat -
        amount.toNat) +
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
    have := noOv; rw [preF] at this; exact this
  have hImOk : (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.totalIm)).toNat ≤
      ((b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital)).toNat -
        amount.toNat) +
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.totalLockedMm)).toNat := by
    have := imOk; rw [preF] at this; exact this
  have hTotCapGe : amount.toNat ≤
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital)).toNat := by
    have := totCapGe; rw [preD] at this; exact this
  have hVaultBalGe : amount.toNat ≤
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance)).toNat := by
    have := vaultBalGe; rw [preD] at this; exact this
  have kD : accKey b.sPre (b.slotPtr 0) = dexKey := hD4
  have kM : accKey b.sPre (b.slotPtr 4) = mintKey := hM4
  have kV : accKey b.sPre (b.slotPtr 5) = vaultKey := hV4
  have sB5 : splBalance b.sPre (b.slotPtr 5) = vlt.splAmount :=
    slot_splAmt b (nd 5) g5 (by rw [vsz]; decide)
  have sB3 : splBalance b.sPre (b.slotPtr 3) = dst.splAmount :=
    slot_splAmt b (nd 3) g3 (by rw [tsz]; decide)
  have e44 : (44 : UInt64).toNat = 44 := rfl
  have e45 : (45 : UInt64).toNat = 45 := rfl
  have e108 : (108 : UInt64).toNat = 108 := rfl
  have e109 : (109 : UInt64).toNat = 109 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have hMintDec : b.sPre.mem (AccountView.dataPtr (b.slotPtr 4) + 44) =
      b.sPre.mem (AccountView.dataPtr (b.slotPtr 0) + DexOff.decimals) := by
    have r := slot_rd8 b (nd 4) g4 44 (by rw [msz]; decide)
    have h1 := mintDec; rw [preD] at h1
    have h2 : byteArrayRead mnt.data (44 : UInt64).toNat =
        (Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0))).decimals := by rw [e44]; exact h1
    have h3 := dex_decimals_eq b.sPre (AccountView.dataPtr (b.slotPtr 0))
    exact (r.trans h2).trans h3
  have hMintInit : b.sPre.mem (AccountView.dataPtr (b.slotPtr 4) + 45) = 1 := by
    have r := slot_rd8 b (nd 4) g4 45 (by rw [msz]; decide)
    exact r.trans (by rw [e45]; exact mintInit)
  have hVaultSt : b.sPre.mem (AccountView.dataPtr (b.slotPtr 5) + 108) = 1 := by
    have r := slot_rd8 b (nd 5) g5 108 (by rw [vsz]; decide)
    exact r.trans (by rw [e108]; exact vaultSt)
  have hDestSt : b.sPre.mem (AccountView.dataPtr (b.slotPtr 3) + 108) = 1 := by
    have r := slot_rd8 b (nd 3) g3 108 (by rw [tsz]; decide)
    exact r.trans (by rw [e108]; exact destSt)
  have hVaultNN : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 5) + 109) = 0 := by
    have r := slot_rd32 b (nd 5) g5 109 (by rw [vsz]; decide)
    exact r.trans (by rw [e109]; exact vaultNN)
  have hDestNN : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) = 0 := by
    have r := slot_rd32 b (nd 3) g3 109 (by rw [tsz]; decide)
    exact r.trans (by rw [e109]; exact destNN)
  have hVaultMint : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 5)) =
      accKey b.sPre (b.slotPtr 4) := by
    have r := slot_rdPk b (nd 5) g5 0 (by rw [vsz]; decide)
    rw [kM]
    have r' : readPubkey b.sPre (b.dataPtr 5 + 0) = mintKey := r.trans (by rw [e0]; exact vaultMint)
    rw [u64_add_0] at r'
    exact r'
  have hDestMint : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 3)) =
      accKey b.sPre (b.slotPtr 4) := by
    have r := slot_rdPk b (nd 3) g3 0 (by rw [tsz]; decide)
    rw [kM]
    have r' : readPubkey b.sPre (b.dataPtr 3 + 0) = mintKey := r.trans (by rw [e0]; exact destMint)
    rw [u64_add_0] at r'
    exact r'
  have hVaultAuth : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 5) + 32) =
      accKey b.sPre (b.slotPtr 5) := by
    have r := slot_rdPk b (nd 5) g5 32 (by rw [vsz]; decide)
    rw [kV]
    exact r.trans (by rw [e32]; exact vaultAuth)
  have hSplBal : amount.toNat ≤ (splBalance b.sPre (b.slotPtr 5)).toNat := by
    rw [sB5]; exact splBal
  have hSplNoOv : (splBalance b.sPre (b.slotPtr 3)).toNat + amount.toNat < 2 ^ 64 := by
    rw [sB3]; exact splNoOv
  have hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey b.sPre (b.slotPtr 0))
      (b.sPre.mem (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBump)))
      b.sPre.callerProgramId = pubkeyToBytes (accKey b.sPre (b.slotPtr 5)) := by
    have := pda; rw [preD, dex_bump_eq] at this
    rw [kD, kV]; exact this
  -- Stack / allocator / caller facts.
  have hSpAl := (serializeTx_stack_aligned c metas [ownerKey] ix pid)
  have hSpLo : 1024 ≤ b.sPre.stackSp.toNat := by
    change 1024 ≤ (serializeTx c metas [ownerKey] ix pid).stackSp.toNat
    rw [hSpAl.1]; decide
  have hSpHi : b.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    change (serializeTx c metas [ownerKey] ix pid).stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [hSpAl.1]; decide
  have hCallerL : b.sPre.callerProgramId.length = 32 := by
    change (pubkeyToBytes pid).length = 32
    simp only [pubkeyToBytes, List.length_append]
    have h8 : ∀ w : UInt64, (u64ToLeBytes w).length = 8 := fun _ => rfl
    rw [h8, h8, h8, h8]
  -- Account geometry.
  have nb0 : (b.slotPtr 0).toNat + 88 + d.data.size + 10240 < 2 ^ 64 := hD2
  have nb1 : (b.slotPtr 1).toNat + 88 + f.data.size + 10240 < 2 ^ 64 := hF2
  have nb3 : (b.slotPtr 3).toNat + 88 + dst.data.size + 10240 < 2 ^ 64 := hT2
  have nb4 : (b.slotPtr 4).toNat + 88 + mnt.data.size + 10240 < 2 ^ 64 := hM2
  have nb5 : (b.slotPtr 5).toNat + 88 + vlt.data.size + 10240 < 2 ^ 64 := hV2
  have nb6 : (b.slotPtr 6).toNat + 88 + (b.acct 6).data.size + 10240 < 2 ^ 64 := hK2
  have nwD : (b.slotPtr 0).toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDexSz]; omega
  have nwF : (b.slotPtr 1).toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64 := by rw [hPflSz]; omega
  have nwK : (b.slotPtr 6).toNat + 88 < 2 ^ 64 := by omega
  have nwV : (b.slotPtr 5).toNat + 88 + 165 < 2 ^ 64 := by omega
  have nwM : (b.slotPtr 4).toNat + 88 + 82 < 2 ^ 64 := by omega
  have nwT : (b.slotPtr 3).toNat + 88 + 165 < 2 ^ 64 := by omega
  have dis : ∀ {i j : Fin 8} {szi szj : UInt64}, i ≠ j →
      szi.toNat ≤ (b.acct i).data.size → szj.toNat ≤ (b.acct j).data.size →
      spansDisjoint (b.slotPtr i.val) (88 + szi) (b.slotPtr j.val) (88 + szj) :=
    fun hne hi hj => slot_disj88 b hne (nd _) (nd _) hi hj
  have s0 : (0 : UInt64).toNat ≤ (b.acct 6).data.size := Nat.zero_le _
  have sz0 : DexOff.size.toNat ≤ (b.acct 0).data.size := by rw [a0, dsz]; omega
  have sz1 : PflOff.size.toNat ≤ (b.acct 1).data.size := by rw [a1, fsz]; omega
  have sz5 : (165 : UInt64).toNat ≤ (b.acct 5).data.size := by rw [a5, vsz]; decide
  have sz4 : (82 : UInt64).toNat ≤ (b.acct 4).data.size := by rw [a4, msz]; decide
  have sz3 : (165 : UInt64).toNat ≤ (b.acct 3).data.size := by rw [a3, tsz]; decide
  have hDisjDP := dis (i := 0) (j := 1) (by decide) sz0 sz1
  have hDisjDV := dis (i := 0) (j := 5) (by decide) sz0 sz5
  have hDisjDM := dis (i := 0) (j := 4) (by decide) sz0 sz4
  have hDisjDD := dis (i := 0) (j := 3) (by decide) sz0 sz3
  have hDisjDT : spansDisjoint (b.slotPtr 0) (88 + DexOff.size) (b.slotPtr 6) 88 := by
    have := dis (i := 0) (j := 6) (by decide) sz0 s0
    rwa [UInt64.add_zero] at this
  have hDisjPV := dis (i := 1) (j := 5) (by decide) sz1 sz5
  have hDisjPM := dis (i := 1) (j := 4) (by decide) sz1 sz4
  have hDisjPD := dis (i := 1) (j := 3) (by decide) sz1 sz3
  have hDisjPT : spansDisjoint (b.slotPtr 1) (88 + PflOff.size) (b.slotPtr 6) 88 := by
    have := dis (i := 1) (j := 6) (by decide) sz1 s0
    rwa [UInt64.add_zero] at this
  have hDisjVD : spansDisjoint (AccountView.dataPtr (b.slotPtr 5) + 64) 8
      (AccountView.dataPtr (b.slotPtr 3) + 64) 8 :=
    data_field_disj b (i := 5) (j := 3) (by decide) (nd _) (nd _) (oi := 64) (oj := 64) (wi := 8)
      (wj := 8) (by rw [a5, vsz]; decide) (by rw [a3, tsz]; decide)
  -- Instruction data.
  have hIxSz : ix.size < 2 ^ 64 := by have := bounds.2.2; omega
  have hIxLen : (UInt64.ofNat ix.size) ≥ 9 := by
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxSz]; exact ixLen
  have hAmtLoad : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = amount := by
    have := serializeTx_ix_readU64 (s := b.sPre) (off := 1) bounds (fun _ _ => rfl) (by omega)
    rw [show (UInt64.ofNat 1) = 1 from rfl] at this
    exact this.trans ixAmt
  -- Flags, owners, lengths.
  have wr : ∀ k, (k = dexKey ∨ k = pflKey ∨ k = destKey ∨ k = vaultKey) →
      metaIsWritable metas k = true := fun k hk => by
    rcases hk with rfl | rfl | rfl | rfl <;> simp [metaIsWritable, metas, withdrawOpenMetas, withdrawMetas]
  have hOwnerSig : b.sPre.mem (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 :=
    hO7.mpr (List.mem_singleton_self _)
  have hDexWr : b.sPre.mem (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 :=
    hD8.mpr (wr _ (Or.inl rfl))
  have hPflWr : b.sPre.mem (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 :=
    hF8.mpr (wr _ (Or.inr (Or.inl rfl)))
  have hDestWr : b.sPre.mem (b.slotPtr 3 + ABI.accIsWritableOffset) ≠ 0 :=
    hT8.mpr (wr _ (Or.inr (Or.inr (Or.inl rfl))))
  have hVaultWr : b.sPre.mem (b.slotPtr 5 + ABI.accIsWritableOffset) ≠ 0 :=
    hV8.mpr (wr _ (Or.inr (Or.inr (Or.inr rfl))))
  have hDexOwn : accOwner b.sPre (b.slotPtr 0) =
      readPubkey b.sPre (afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) :=
    hD5.trans (owner.1.trans b.lift_progId.symm)
  have hPflOwn : accOwner b.sPre (b.slotPtr 1) =
      readPubkey b.sPre (afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) :=
    hF5.trans (owner.2.trans b.lift_progId.symm)
  have hDexLen : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = DexOff.size := by
    rw [show b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = _ from hD6, size.1,
      UInt64.ofNat_toNat]
  have hPflLen : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PflOff.size := by
    rw [show b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = _ from hF6, size.2,
      UInt64.ofNat_toNat]
    decide
  have hVaultSz : b.sPre.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = 165 := by
    rw [show b.sPre.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = _ from hV6, vsz]; rfl
  have hMintSz : b.sPre.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = 82 := by
    rw [show b.sPre.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = _ from hM6, msz]; rfl
  have hDestSz : b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
    rw [show b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = _ from hT6, tsz]; rfl
  have hTokId : accKey b.sPre (b.slotPtr 6) = splTokenProgId := hK4.trans tokId
  have hVaultOwn : accOwner b.sPre (b.slotPtr 5) = splTokenProgId := hV5.trans splOwn.1
  have hMintOwn : accOwner b.sPre (b.slotPtr 4) = splTokenProgId := hM5.trans splOwn.2.1
  have hDestOwn : accOwner b.sPre (b.slotPtr 3) = splTokenProgId := hT5.trans splOwn.2.2
  have kT : accKey b.sPre (b.slotPtr 3) = destKey := hT4
  have hDestNeV : accKey b.sPre (b.slotPtr 3) ≠ accKey b.sPre (b.slotPtr 5) := by
    rw [kT, kV]; intro h; subst h; simp at distinct
  have hMintNeD : accKey b.sPre (b.slotPtr 4) ≠ accKey b.sPre (b.slotPtr 3) := by
    rw [kT, kM]; intro h; subst h; simp at distinct
  have hTxAlloc : b.sPre.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
    change (0 : _) ≤ _; decide
  obtain ⟨s', hH, hCap', hTC', hVB', hSv', hSd', hFr⟩ := op7_core_withdraw_open
    (input := ACC_MEM_LO) (dex := b.slotPtr 0)
    (pfl := b.slotPtr 1) (owner := b.slotPtr 2) (destTok := b.slotPtr 3) (mint := b.slotPtr 4)
    (vaultPda := b.slotPtr 5) (tokProg := b.slotPtr 6)
    (ix := { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size })
    (progId := afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size)
    (amount := amount) (trailStart := b.slotPtr 7) (s := b.sPre)
    hParse rfl hSpLo hSpHi hTxAlloc hCallerL hD1 nwD hF1 nwF hK1 nwK hV1 nwV hM1 nwM hT1 nwT
    hDisjDP hDisjDV hDisjDM hDisjDD hDisjDT hDisjPV hDisjPM hDisjPD hDisjPT hDisjVD
    hIxLen hAmtLoad (UInt64.lt_iff_toNat_lt.mpr amtPos) hOwnerSig hDexWr hPflWr hVaultWr hDestWr
    hDexOwn hDexLen hDexMagic hPflOwn hPflLen hPflMagic hPflDex hPflOwner hK3 hM3 hV3 hTokId
    hDexMint hDexVault hDestNeV hMintNeD hSpAl.2 hLoop hCapGe hNoOvTot hImOk hTotCapGe
    hVaultBalGe hVaultOwn hMintOwn hDestOwn hVaultSz hMintSz hDestSz hMintInit hMintDec
    hVaultSt hDestSt hVaultMint hDestMint hVaultNN hDestNN hVaultAuth hSplBal hSplNoOv hPda
    (by rw [kV]; exact offCurve)
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () s' := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerKey] ix pid) = _
    rw [route_serialized bounds (by omega), ixOp]
    unfold TypedChainComposition.route
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    exact hH
  have disp' : Core.dispatch ACC_MEM_LO
      (serializeTx c metas [ownerKey] ix pid) = .ok () s' := disp
  have hDirty : MemStackOr b.sPre s' (b.inDirtyDataSlots [0, 1, 3, 5]) := by
    intro x hx
    have hx' : ¬ x.toNat < STACK_MEM_HI.toNat ∧ ¬ b.inDirtyDataSlots [0, 1, 3, 5] x := by
      unfold stackOrRegion at hx; exact not_or.mp hx
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := by omega
    refine hFr x hHi ?_ ?_ ?_ ?_ ?_
    · exact fun h => hx'.2 (span_dirty b (i := 1) (by decide) (nd _) (by rw [a1, fsz]; decide) h)
    · exact fun h => hx'.2 (span_dirty b (i := 0) (by decide) (nd _) (by rw [a0, dsz]; decide) h)
    · exact fun h => hx'.2 (span_dirty b (i := 0) (by decide) (nd _) (by rw [a0, dsz]; decide) h)
    · exact fun h => hx'.2 (span_dirty b (i := 5) (by decide) (nd _) (by rw [a5, vsz]; decide) h)
    · exact fun h => hx'.2 (span_dirty b (i := 3) (by decide) (nd _) (by rw [a3, tsz]; decide) h)
  refine ⟨s', disp', ?_, ?_, ?_⟩
  · intro isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard h
    exact agaveStep_of_dispatch_ok bounds disp' (fun k hk => by
      rw [List.mem_singleton.mp hk]; exact h)
  · intro key h1 h2 h3 h4
    apply commitTx_not_writable_eq
    simp [withdrawOpenMetas, withdrawMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1),
      beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3), beq_false_of_ne (Ne.symm h4)]
  · obtain ⟨d', hd', dOwn, dSz, -, -, -, -, dU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites (s0 := b.sPre) rfl hDirty (nd 0) g0
        (wr _ (Or.inl rfl))
    obtain ⟨f', hf', fOwn, fSz, -, -, -, -, fU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites (s0 := b.sPre) rfl hDirty (nd 1) g1
        (wr _ (Or.inr (Or.inl rfl)))
    obtain ⟨v', hv', vOwn, vSz, -, -, -, -, vU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites (s0 := b.sPre) rfl hDirty (nd 5) g5
        (wr _ (Or.inr (Or.inr (Or.inr rfl))))
    obtain ⟨t', ht', tOwn, tSz, -, -, -, -, tU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites (s0 := b.sPre) rfl hDirty (nd 3) g3
        (wr _ (Or.inr (Or.inr (Or.inl rfl))))
    have eTC := dU64 DexOff.totalCapital.toNat (by rw [dsz]; decide)
    have eVB := dU64 DexOff.vaultBalance.toNat (by rw [dsz]; decide)
    have eCap := fU64 PflOff.capital.toNat (by rw [fsz]; decide)
    have eV := vU64 64 (by rw [vsz]; decide)
    have eT := tU64 64 (by rw [tsz]; decide)
    rw [UInt64.ofNat_toNat] at eTC eVB eCap
    refine ⟨d', f', v', t', hd', hf', hv', ht', dOwn.trans owner.1, fOwn.trans owner.2, vOwn, tOwn,
      dSz, fSz, vSz, tSz, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (Dex.readBytes d'.data).totalCapital = s'.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) := eTC
      have h2 : (Dex.readBytes d.data).totalCapital = b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) := by rw [preD]; rfl
      rw [h1, h2]; exact hTC'
    · have h1 : (Dex.readBytes d'.data).vaultBalance = s'.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) := eVB
      have h2 : (Dex.readBytes d.data).vaultBalance = b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) := by rw [preD]; rfl
      rw [h1, h2]; exact hVB'
    · have h1 : (PortfolioHeader.readBytes f'.data).capital = s'.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) := eCap
      have h2 : (PortfolioHeader.readBytes f.data).capital = b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) := by rw [preF]; rfl
      rw [h1, h2]; exact hCap'
    · have h1 : v'.splAmount = splBalance s' (b.slotPtr 5) := eV
      rw [h1, hSv', sB5]
    · have h1 : t'.splAmount = splBalance s' (b.slotPtr 3) := eT
      rw [h1, hSd', sB3]

end Op7Open2

/-- Portfolio header right after the Op 10 refresh of open leg `l` of a zero-effective-position market
record with floor `minMm`. -/
def refreshedH (H : PortfolioHeader) (l : Leg) (minMm : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ l.cachedMm then H.totalMm - l.cachedMm else 0) + minMm
           totalIm := (if H.totalIm ≥ l.cachedIm then H.totalIm - l.cachedIm else 0) + minMm
           capital := (lockRebal l.lockedMm minMm H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal l.lockedMm minMm H.capital H.totalLockedMm).2.2 }

/-- Leg record right after the Op 10 refresh. -/
def refreshedL (l : Leg) (M : Market) (H : PortfolioHeader) (slot : UInt64) : Leg :=
  { l with cachedMm := M.minMm, cachedIm := M.minMm, lastRefreshSlot := slot, bankruptMark := 0
           postOracle := (if (M.lastOracleSlot == slot) = true then 1 else 0)
           lockedMm := (lockRebal l.lockedMm M.minMm H.capital H.totalLockedMm).1 }

section Steps10
variable {pid : Pubkey} {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

theorem step10
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨
      (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ c2, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c2 ∧
      ChainDataBounded c2 ∧ c2.slot = c.slot ∧
      (∃ d' m' f', c2.accts dexKey = some d' ∧ c2.accts mktKey = some m' ∧
        c2.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = Market.readBytes m.data ∧
        PortfolioHeader.readBytes f'.data =
          refreshedH (PortfolioHeader.readBytes f.data)
            (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data).minMm ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          refreshedL (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
            (PortfolioHeader.readBytes f.data) c.slot ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c2.accts key = c.accts key := by
  have hB : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx :=
    bounds_of_cdb c _ _ hc (by simp [op17Metas]) (by decide)
  obtain ⟨t, hOk, hpost, hrest⟩ := op10_refreshLeg_constructive c pid dexKey mktKey pflKey d m f hB
    distinct hd hm hf owner size magic linked live idx idxLt first target settled zeroOi mmFits imFits
    lockFits capFits
  refine ⟨commitTx c (op17Metas dexKey mktKey pflKey) [] t,
    ProgramAgaveTrace.single (agaveStep_of_dispatch_ok hB hOk (fun _ h => by cases h)), ?_, rfl,
    ?_, hrest⟩
  · obtain ⟨d', m', f', hd', hm', hf', _, _, _, sd, sm, sf, _⟩ := hpost
    exact cdb_update3 hc hd hm hf hd' hm' hf' sd sm sf hrest
  · obtain ⟨d', m', f', hd', hm', hf', o1, o2, o3, sd, sm, sf, rd, rm, rh, rl, ro, -⟩ := hpost
    exact ⟨d', m', f', hd', hm', hf', o1, o2, o3, sd, sm, sf, rd, rm, rh, rl, ro⟩

end Steps10

section Stage
variable {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

theorem multiMarket_refresh_stage
    (c : Chain) (pid dexKey mktKey sibKey pflKey : Pubkey)
    (d m sb f : ChainAcct)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, sibKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hsb : c.accts sibKey = some sb)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (sbown : sb.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (sbsz : sb.data.size = Market.size.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (sbmagic : (Market.readBytes sb.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (sblinked : (Market.readBytes sb.data).dex = dexKey)
    -- the wound-down market `mktKey` and the user's leg in it (slot `idx0`)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (idx0 : UInt64) (idx0Lt : idx0.toNat < 8)
    (first0 : ∀ j < idx0.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target0 : let l := portfolioLayout.readSlotBytes f.data idx0.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled0 : let l := portfolioLayout.readSlotBytes f.data idx0.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rbEq : (portfolioLayout.readSlotBytes f.data idx0.toNat).rawBasis =
      (if (portfolioLayout.readSlotBytes f.data idx0.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort))
    (rbOther : (if (portfolioLayout.readSlotBytes f.data idx0.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisShort else (Market.readBytes m.data).rawBasisLong) = 0)
    (legsOne : (Market.readBytes m.data).activeLegs = 1)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (mmFits0 : let l := portfolioLayout.readSlotBytes f.data idx0.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits0 : let l := portfolioLayout.readSlotBytes f.data idx0.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits0 : (portfolioLayout.readSlotBytes f.data idx0.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits0 : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    -- the sibling market `sibKey` (different market, any oracle age) and the user's leg in it (slot `idx1`)
    (sbLive : (Market.readBytes sb.data).status = STATUS_ACTIVE ∨
      (Market.readBytes sb.data).status = STATUS_WINDDOWN)
    (idx1 : UInt64) (idx1Lt : idx1.toNat < 8) (ne01 : idx1 ≠ idx0)
    (first1 : ∀ j < idx1.toNat, j ≠ idx0.toNat → let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes sb.data).marketId)
    (target1 : let l := portfolioLayout.readSlotBytes f.data idx1.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes sb.data).marketId ∧ l.market = sibKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled1 : let l := portfolioLayout.readSlotBytes f.data idx1.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes sb.data).kLong
        else (Market.readBytes sb.data).kShort) ∧ l.posPnl = 0)
    (zeroOi1 : let l := portfolioLayout.readSlotBytes f.data idx1.toNat
      (if l.side = SIDE_LONG then (Market.readBytes sb.data).oiLong
        else (Market.readBytes sb.data).oiShort) = 0)
    (mmFits1 : let l := portfolioLayout.readSlotBytes f.data idx1.toNat
      let h := clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat)
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes sb.data).minMm.toNat < 2 ^ 64)
    (imFits1 : let l := portfolioLayout.readSlotBytes f.data idx1.toNat
      let h := clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat)
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes sb.data).minMm.toNat < 2 ^ 64)
    (lockFits1 : (portfolioLayout.readSlotBytes f.data idx1.toNat).lockedMm.toNat ≤
      (clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx0.toNat)).totalLockedMm.toNat)
    (capFits1 : (clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx0.toNat)).capital.toNat +
      (clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx0.toNat)).totalLockedMm.toNat < 2 ^ 64) :
    ∃ c3 c4, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c3 c4 ∧
      ChainDataBounded c4 ∧ c4.slot = c.slot ∧
      (∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ sibKey → key ≠ pflKey → c4.accts key = c.accts key) ∧
      ∃ d4 m4 sb4 f4, c4.accts dexKey = some d4 ∧ c4.accts mktKey = some m4 ∧
        c4.accts sibKey = some sb4 ∧ c4.accts pflKey = some f4 ∧
        d4.owner = pid ∧ sb4.owner = pid ∧ f4.owner = pid ∧
        d4.data.size = d.data.size ∧ sb4.data.size = sb.data.size ∧ f4.data.size = f.data.size ∧
        Dex.readBytes d4.data = Dex.readBytes d.data ∧
        Market.readBytes sb4.data = Market.readBytes sb.data ∧
        Market.readBytes m4.data = resolvedM (clearedM (windM (Market.readBytes m.data))
          (portfolioLayout.readSlotBytes f.data idx0.toNat)) ∧
        PortfolioHeader.readBytes f4.data =
          refreshedH (clearedH (PortfolioHeader.readBytes f.data)
            (portfolioLayout.readSlotBytes f.data idx0.toNat)) (portfolioLayout.readSlotBytes f.data idx1.toNat)
            (Market.readBytes sb.data).minMm ∧
        portfolioLayout.readSlotBytes f4.data idx1.toNat =
          refreshedL (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data)
            (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat))
            c.slot ∧
        portfolioLayout.readSlotBytes f4.data idx0.toNat = Core.Kernels.Specs.zeroLeg ∧
        (∀ j, j < 8 → j ≠ idx0.toNat → j ≠ idx1.toNat →
          portfolioLayout.readSlotBytes f4.data j = portfolioLayout.readSlotBytes f.data j) := by

  have nd := distinct
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
    List.nodup_nil, and_true] at nd
  have dist3 : [dexKey, mktKey, pflKey].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
      List.nodup_nil, and_true]; grind
  have dist3' : [dexKey, sibKey, pflKey].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
      List.nodup_nil, and_true]; grind
  have hdm : dexKey ≠ mktKey := by grind
  have hdf : dexKey ≠ pflKey := by grind
  have hmf : mktKey ≠ pflKey := by grind
  have hds : dexKey ≠ sibKey := by grind
  have hms : mktKey ≠ sibKey := by grind
  have hsf : sibKey ≠ pflKey := by grind
  -- (b) Op 14 → Op 13 → Op 16 on the wound-down market `mktKey`
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3,
      rf3, rz3, ro3⟩ :=
    prefixClear (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c pid dexKey mktKey pflKey d m f hc dist3 hd hm hf owner
      size magic linked active stale idx0 idx0Lt first0 target0 settled0 ol os rbEq rbOther legsOne pnl
      mmFits0 imFits0 lockFits0 capFits0
  have hsb3 : c3.accts sibKey = some sb := by rw [fr3 sibKey (Ne.symm hds) (Ne.symm hms) hsf]; exact hsb
  have sl3' : ∀ j, j < 8 → j ≠ idx0.toNat →
      portfolioLayout.readSlotBytes f3.data j = portfolioLayout.readSlotBytes f.data j := ro3
  have ne10 : idx1.toNat ≠ idx0.toNat := fun e => ne01 (UInt64.toNat_inj.mp e)
  have hL1 : portfolioLayout.readSlotBytes f3.data idx1.toNat =
      portfolioLayout.readSlotBytes f.data idx1.toNat := sl3' _ idx1Lt ne10
  have hH3 : PortfolioHeader.readBytes f3.data =
      clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat) := rf3
  -- (a) permissionless Op 10 refresh of the sibling leg
  obtain ⟨c4, tr4, cdb4, sl4, ⟨d4, sb4, f4, hd4, hsb4, hf4, od4, osb4, of4, sd4, ssb4, sf4, rd4, rsb4,
      rh4, rl4, ro4⟩, fr4⟩ :=
    step10 (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c3 pid dexKey sibKey pflKey d3 sb f3 cdb3 dist3' hd3 hsb3 hf3
      ⟨od3, sbown, of3⟩ ⟨sd3.trans size.1, sbsz, sf3.trans size.2.2⟩
      ⟨by rw [rd3]; exact magic.1, sbmagic, by rw [hH3]; exact magic.2.2⟩
      ⟨sblinked, by rw [hH3]; exact linked.2⟩ sbLive idx1 idx1Lt
      (fun j hj => by
        by_cases hji : j = idx0.toNat
        · subst hji; exact Or.inl (by rw [rz3]; rfl)
        · rw [sl3' j (by omega) hji]; exact first1 j hj hji)
      (by rw [hL1]; exact target1) (by rw [hL1]; exact settled1) (by rw [hL1]; exact zeroOi1)
      (by rw [hL1, hH3]; exact mmFits1) (by rw [hL1, hH3]; exact imFits1)
      (by rw [hL1, hH3]; exact lockFits1) (by rw [hH3]; exact capFits1)
  have rdd4 : Dex.readBytes d4.data = Dex.readBytes d.data := rd4.trans rd3
  have rh4' : PortfolioHeader.readBytes f4.data =
      refreshedH (clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx0.toNat)) (portfolioLayout.readSlotBytes f.data idx1.toNat)
        (Market.readBytes sb.data).minMm := by rw [rh4, hH3, hL1]
  have rl4' : portfolioLayout.readSlotBytes f4.data idx1.toNat =
      refreshedL (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data)
        (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat))
        c.slot := by
    rw [rl4, hH3, hL1, sl3]
  have slc : c4.slot = c.slot := sl4.trans sl3
  refine ⟨c3, c4, tr3, tr4, cdb4, slc, ?_, d4, m3, sb4, f4, hd4, ?_, hsb4, hf4, od4, osb4, of4,
    sd4.trans sd3, ssb4, sf4.trans sf3, rdd4, rsb4, rm3, rh4', rl4', ?_, ?_⟩
  · intro key h1 h2 h3 h4
    rw [fr4 key h1 h3 h4, fr3 key h1 h2 h4]
  · rw [fr4 mktKey hdm.symm hms hmf]; exact hm3
  · rw [ro4 idx0.toNat idx0Lt (fun e => ne01 (UInt64.toNat_inj.mp e).symm)]; exact rz3
  · intro j hj h0 h1
    rw [ro4 j hj h1, sl3' j hj h0]


end Stage

/-- The refreshed sibling leg satisfies every Op 7 open-leg freshness precondition. -/
theorem refreshedL_open (L : Leg) (M : Market) (H : PortfolioHeader) (slot slot4 : UInt64)
    (sibKey : Pubkey) (h4 : slot = slot4)
    (hact : L.active ≠ 0) (hside : L.side ≠ SIDE_FLAT) (hmk : L.market = sibKey)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort))
    (hr : 0 < L.rawBasis.toNat)
    (hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hlk : M.minMm.toNat ≤ (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).1.toNat) :
    let l := refreshedL L M H slot
    l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = sibKey ∧ l.lastRefreshSlot = slot4 ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧
      l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ slot4 ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      (if l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 := by
  refine ⟨hact, hside, hmk, h4, rfl, hlk, rfl, hk, ?_, hr, hoi⟩
  by_cases h : (M.lastOracleSlot == slot) = true
  · right
    show (if (M.lastOracleSlot == slot) = true then (1 : UInt8) else 0) = 1
    simp [h]
  · left
    rw [← h4]
    exact fun e => h (by simp [e])

theorem distinct9 (dexKey mktKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey : Pubkey)
    (h : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, sibKey].Nodup) :
    [dexKey, mktKey, pflKey, sibKey].Nodup ∧
    [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, sibKey].Nodup ∧
    (destKey ≠ dexKey ∧ destKey ≠ mktKey ∧ destKey ≠ sibKey ∧ destKey ≠ pflKey) ∧
    (mintKey ≠ dexKey ∧ mintKey ≠ mktKey ∧ mintKey ≠ sibKey ∧ mintKey ≠ pflKey) ∧
    (vaultKey ≠ dexKey ∧ vaultKey ≠ mktKey ∧ vaultKey ≠ sibKey ∧ vaultKey ≠ pflKey) ∧
    (mktKey ≠ dexKey ∧ mktKey ≠ pflKey ∧ mktKey ≠ destKey ∧ mktKey ≠ vaultKey) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
    List.nodup_nil, and_true] at h ⊢
  grind

section Main
variable {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

/-- Byte-level hypotheses on the two markets and the user's two-leg portfolio (wound-down market in slot
`idx0`, stale sibling market in slot `idx1`).  Nothing here says the sibling leg is fresh at `slot`. -/
def TwoMktHyps (slot : UInt64) (mktKey sibKey : Pubkey) (mD sD fD : ByteArray)
    (idx0 idx1 : UInt64) (amount : UInt64) : Prop :=
  ((Market.readBytes mD).status = STATUS_ACTIVE) ∧
  ((Market.readBytes mD).lastOracleSlot.toNat +
        (Market.readBytes mD).maxStaleness.toNat < slot.toNat) ∧
  (idx0.toNat < 8) ∧
  (∀ j < idx0.toNat, let l := portfolioLayout.readSlotBytes fD j;
        l.active = 0 ∨ l.marketId ≠ (Market.readBytes mD).marketId) ∧
  (let l := portfolioLayout.readSlotBytes fD idx0.toNat;
        l.active ≠ 0 ∧ l.marketId = (Market.readBytes mD).marketId ∧ l.market = mktKey ∧
          l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat) ∧
  (let l := portfolioLayout.readSlotBytes fD idx0.toNat;
        l.entryK = (if l.side = SIDE_LONG then (Market.readBytes mD).kLong
          else (Market.readBytes mD).kShort) ∧ l.posPnl = 0) ∧
  ((Market.readBytes mD).oiLong = 0) ∧
  ((Market.readBytes mD).oiShort = 0) ∧
  ((portfolioLayout.readSlotBytes fD idx0.toNat).rawBasis =
        (if (portfolioLayout.readSlotBytes fD idx0.toNat).side = SIDE_LONG
          then (Market.readBytes mD).rawBasisLong else (Market.readBytes mD).rawBasisShort)) ∧
  ((if (portfolioLayout.readSlotBytes fD idx0.toNat).side = SIDE_LONG
          then (Market.readBytes mD).rawBasisShort else (Market.readBytes mD).rawBasisLong) = 0) ∧
  ((Market.readBytes mD).activeLegs = 1) ∧
  ((Market.readBytes mD).totalPosPnl ≠ 0) ∧
  (let l := portfolioLayout.readSlotBytes fD idx0.toNat;
        let h := PortfolioHeader.readBytes fD;
        (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
          (Market.readBytes mD).minMm.toNat < 2 ^ 64) ∧
  (let l := portfolioLayout.readSlotBytes fD idx0.toNat;
        let h := PortfolioHeader.readBytes fD;
        (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
          (Market.readBytes mD).minMm.toNat < 2 ^ 64) ∧
  ((portfolioLayout.readSlotBytes fD idx0.toNat).lockedMm.toNat ≤
        (PortfolioHeader.readBytes fD).totalLockedMm.toNat) ∧
  ((PortfolioHeader.readBytes fD).capital.toNat +
        (PortfolioHeader.readBytes fD).totalLockedMm.toNat < 2 ^ 64) ∧
  ((Market.readBytes sD).status = STATUS_ACTIVE ∨
        (Market.readBytes sD).status = STATUS_WINDDOWN) ∧
  (idx1.toNat < 8) ∧
  (idx1 ≠ idx0) ∧
  (∀ j < idx1.toNat, j ≠ idx0.toNat → let l := portfolioLayout.readSlotBytes fD j;
        l.active = 0 ∨ l.marketId ≠ (Market.readBytes sD).marketId) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat;
        l.active ≠ 0 ∧ l.marketId = (Market.readBytes sD).marketId ∧ l.market = sibKey ∧
          l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat;
        l.entryK = (if l.side = SIDE_LONG then (Market.readBytes sD).kLong
          else (Market.readBytes sD).kShort) ∧ l.posPnl = 0) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat;
        (if l.side = SIDE_LONG then (Market.readBytes sD).oiLong
          else (Market.readBytes sD).oiShort) = 0) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat;
        let h := clearedH (PortfolioHeader.readBytes fD) (portfolioLayout.readSlotBytes fD idx0.toNat);
        (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
          (Market.readBytes sD).minMm.toNat < 2 ^ 64) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat;
        let h := clearedH (PortfolioHeader.readBytes fD) (portfolioLayout.readSlotBytes fD idx0.toNat);
        (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
          (Market.readBytes sD).minMm.toNat < 2 ^ 64) ∧
  ((portfolioLayout.readSlotBytes fD idx1.toNat).lockedMm.toNat ≤
        (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)).totalLockedMm.toNat) ∧
  ((clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)).capital.toNat +
        (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)).totalLockedMm.toNat < 2 ^ 64) ∧
  ((Market.readBytes sD).minMm.toNat ≤
        (lockRebal (portfolioLayout.readSlotBytes fD idx1.toNat).lockedMm
          (Market.readBytes sD).minMm
          (clearedH (PortfolioHeader.readBytes fD)
            (portfolioLayout.readSlotBytes fD idx0.toNat)).capital
          (clearedH (PortfolioHeader.readBytes fD)
            (portfolioLayout.readSlotBytes fD idx0.toNat)).totalLockedMm).1.toNat) ∧
  (∀ j < 8, j ≠ idx0.toNat → j ≠ idx1.toNat →
        (portfolioLayout.readSlotBytes fD j).active = 0 ∨
        (portfolioLayout.readSlotBytes fD j).side = SIDE_FLAT) ∧
  (amount.toNat ≤ (refreshedH (clearedH (PortfolioHeader.readBytes fD)
        (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
        (Market.readBytes sD).minMm).capital.toNat) ∧
  (((refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).capital.toNat - amount.toNat) +
        (refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).totalLockedMm.toNat < 2 ^ 64) ∧
  ((refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).totalIm.toNat ≤
        ((refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).capital.toNat - amount.toNat) +
        (refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).totalLockedMm.toNat)

/-- **Issue #44 Finding 1.**  The exiting user's own portfolio `f` holds an open leg in the wound-down market
`mktKey` (slot `idx0`) AND an open leg in a *different, possibly stale* sibling market `sibKey` (slot
`idx1`), violating `SingleMktPflInv`.  Nothing assumes the sibling leg is already refreshed at the current
slot.  The trace is Op 14 → Op 13 (clears the `mktKey` leg) → Op 16 (resolve `mktKey`), then the
permissionless Op 10 (no signer) refreshes the stale sibling leg, then Op 7 withdraws free capital passing
`sibKey` as the trailing account while the sibling leg is still open.  The sibling leg must be settled
(`entryK = kSide`, `posPnl = 0`) in a market with zero open interest on its side, and the freed lock must
cover `minMm` (`lockOk`); the portfolio has exactly these two open legs. -/
theorem multiMarket_withdraw_stale_sibling_ok
    (c : Chain) (pid dexKey mktKey sibKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m sb f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, sibKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hsb : c.accts sibKey = some sb)
    (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (sbown : sb.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (sbsz : sb.data.size = Market.size.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (sbmagic : (Market.readBytes sb.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (sblinked : (Market.readBytes sb.data).dex = dexKey)
    (pflOwner : (PortfolioHeader.readBytes f.data).owner = ownerKey)
    -- the wound-down market `mktKey` and the user's leg in it (slot `idx0`)
    -- the sibling market `sibKey` (different market, any oracle age) and the user's leg in it (slot `idx1`)
    (idx0 idx1 : UInt64)
    (hyp : TwoMktHyps c.slot mktKey sibKey m.data sb.data f.data idx0 idx1 amount)
    -- the withdrawal (Op 7, `sibKey` passed as trailing account)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
     :
    ∃ c3 c4 t,
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c3 c4 ∧
      c4.slot = c.slot ∧
      -- (a) the sibling leg is refreshed *by the trace* (not assumed), and is still open afterwards
      (∃ f4, c4.accts pflKey = some f4 ∧
        portfolioLayout.readSlotBytes f4.data idx1.toNat =
          refreshedL (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data)
            (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat))
            c.slot ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).lastRefreshSlot = c.slot ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).active ≠ 0 ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).side ≠ SIDE_FLAT) ∧
      -- (c) Op 7 with `sibKey` trailing succeeds on the compiled `Core.dispatch`
      Core.dispatch ACC_MEM_LO (serializeTx c4
        (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] ix pid) =
        .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (commitTx c4 (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey)
          [ownerKey] t) ∧
      -- (b) the wound-down market ends `Resolved`, and the withdrawal moves exactly `amount`
      let post := commitTx c4
        (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] t
      ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
        Market.readBytes m'.data = resolvedM (clearedM (windM (Market.readBytes m.data))
          (portfolioLayout.readSlotBytes f.data idx0.toNat)) ∧
        (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          (refreshedH (clearedH (PortfolioHeader.readBytes f.data)
            (portfolioLayout.readSlotBytes f.data idx0.toNat)) (portfolioLayout.readSlotBytes f.data idx1.toNat)
            (Market.readBytes sb.data).minMm).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  obtain ⟨active, stale, idx0Lt, first0, target0, settled0, ol, os, rbEq, rbOther, legsOne, pnl, mmFits0,
    imFits0, lockFits0, capFits0, sbLive, idx1Lt, ne01, first1, target1, settled1, zeroOi1, mmFits1, imFits1,
    lockFits1, capFits1, lockOk, otherFlat, capGe, noOv, imOk⟩ := hyp
  obtain ⟨dist4, dist8, ⟨dne1, dne2, dne3, dne4⟩, ⟨mne1, mne2, mne3, mne4⟩, ⟨vne1, vne2, vne3, vne4⟩,
    ⟨kne1, kne2, kne3, kne4⟩⟩ :=
    distinct9 dexKey mktKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey distinct
  obtain ⟨c3, c4, tr3, tr4, cdb4, slc, fr4, d4, m4, sb4, f4, hd4, hm4, hsb4, hf4, od4, osb4, of4, sd4,
      ssb4, sf4, rdd4, rsb4, rm4, rh4', rl4', rz4, ro4⟩ :=
    multiMarket_refresh_stage (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c pid dexKey mktKey sibKey pflKey d m sb f hc dist4 hd hm hsb hf
      owner sbown size sbsz magic sbmagic linked sblinked active stale idx0 idx0Lt first0 target0
      settled0 ol os rbEq rbOther legsOne pnl mmFits0 imFits0 lockFits0 capFits0 sbLive idx1 idx1Lt ne01
      first1 target1 settled1 zeroOi1 mmFits1 imFits1 lockFits1 capFits1
  obtain ⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn,
    splSz, mintInit, mintDec, vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth,
    splBal, splNoOv, pda, offCurve⟩ := spl
  have hB : AgaveTxBounds c4
      (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] ix :=
    agaveTxBounds_of_chainDataBounded c4 _ [ownerKey] ix cdb4
      (by simp only [withdrawOpenMetas, withdrawMetas, List.length_append, List.length_cons,
        List.length_nil]; decide) ixSz
  have hdst4 : c4.accts destKey = some dst := by
    rw [fr4 destKey dne1 dne2 dne3 dne4]; exact hdst
  have hmnt4 : c4.accts mintKey = some mnt := by
    rw [fr4 mintKey mne1 mne2 mne3 mne4]; exact hmnt
  have hvlt4 : c4.accts vaultKey = some vlt := by
    rw [fr4 vaultKey vne1 vne2 vne3 vne4]; exact hvlt
  have hop := refreshedL_open (portfolioLayout.readSlotBytes f.data idx1.toNat)
    (Market.readBytes sb.data)
    (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat))
    c.slot c4.slot sibKey slc.symm target1.1 target1.2.2.2.1 target1.2.2.1 settled1.1 target1.2.2.2.2
    zeroOi1 lockOk
  obtain ⟨t, hOk, -, fr7, post7⟩ := op7_withdraw_open_constructive c4 pid dexKey pflKey ownerKey destKey
    mintKey vaultKey tokKey sibKey d4 f4 dst mnt vlt sb4 ix amount hB dist8 hd4 hf4 hdst4 hmnt4 hvlt4 hsb4
    ixOp ixLen ixAmt amtPos ⟨od4, of4⟩ osb4 (ssb4.trans sbsz) (by rw [rsb4]; exact sbmagic)
    ⟨sd4.trans size.1, sf4.trans size.2.2⟩
    ⟨by rw [rdd4]; exact magic.1, by rw [rh4']; exact magic.2.2⟩
    ⟨by rw [rh4']; exact linked.2, by rw [rh4']; exact pflOwner⟩ tokId
    (by rw [rdd4]; exact dexMint) (by rw [rdd4]; exact dexVault)
    idx1 idx1Lt
    (fun j hj hne => by
      have hne' : j.toNat ≠ idx1.toNat := fun e => hne (UInt64.toNat_inj.mp e)
      by_cases hj0 : j = idx0
      · subst hj0; exact Or.inl (by rw [rz4]; rfl)
      · have hne0 : j.toNat ≠ idx0.toNat := fun e => hj0 (UInt64.toNat_inj.mp e)
        rw [ro4 j.toNat hj hne0 hne']; exact otherFlat j.toNat hj hne0 hne')
    (by rw [rl4', rsb4]; exact hop)
    (by rw [rh4']; exact capGe) (by rw [rh4']; exact noOv) (by rw [rh4']; exact imOk)
    (by rw [rdd4]; exact totCapGe) (by rw [rdd4]; exact vaultBalGe) splOwn splSz mintInit
    (by rw [rdd4]; exact mintDec) vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth splBal
    splNoOv (by rw [rdd4]; exact pda) offCurve
  have step := agaveStep_of_dispatch_ok (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) hB hOk
    (fun k hk => by rw [List.mem_singleton] at hk; subst hk; exact hSign)
  obtain ⟨d', f', vlt', dst', hd', hf', hv', hs', -, -, -, -, -, -, -, -, tc, -, cap, va, da⟩ := post7
  refine ⟨c3, c4, t, tr3, tr4, slc, ⟨f4, hf4, rl4', ?_, ?_, ?_⟩, hOk,
    ProgramAgaveTrace.trans tr3 (ProgramAgaveTrace.trans tr4 (ProgramAgaveTrace.single step)),
    m4, d', f', vlt', dst', ?_, hd', hf', hv', hs', rm4, ?_, ?_, va, da⟩
  · rw [rl4']; exact hop.2.2.2.1.trans slc
  · rw [rl4']; exact hop.1
  · rw [rl4']; exact hop.2.1
  · rw [fr7 mktKey kne1 kne2 kne3 kne4]; exact hm4
  · rw [tc, rdd4]
  · rw [cap, rh4']

end Main

/-! ### Concrete two-leg witness (the multi-market hypotheses are inhabited, not vacuous) -/

section Witness

/-- Market `m0` (`marketId = 1`), 464 bytes: ACTIVE, `lastOracleSlot = 10`, `maxStaleness = 100`,
`dex = witKeyDex`, `oiLong = oiShort = 0`, `rawBasisLong = 5`, `kLong = 50`, `activeLegs = 1`, `totalPosPnl = 7`, `minMm = 3`. -/
def witM0 : ByteArray := ByteArray.mk #[
    77, 75, 84, 80, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Sibling market `m1` (`marketId = 2`), 464 bytes: ACTIVE with a STALE oracle (`lastOracleSlot = 20`,
`maxStaleness = 100`), `dex = witKeyDex`, zero open interest, `rawBasisLong = 9`, `kLong = 60`, `activeLegs = 1`, `minMm = 4`. -/
def witM1 : ByteArray := ByteArray.mk #[
    77, 75, 84, 80, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The user's 976-byte portfolio (`magic = MAGIC_PORTFOLIO`, `dex = witKeyDex`, `owner = witKeyOwner`,
`capital = 1000`, `totalLockedMm = 6`, `totalMm = totalIm = 3`).
Slot 0 (offset 144) = open long in `m0` (`marketId = 1`, `rawBasis = 5`, `entryK = 50`, `lockedMm = 2`,
`lastRefreshSlot = 900`); slot 1 (offset 248) = open long in the stale sibling `m1` (`marketId = 2`,
`rawBasis = 9`, `entryK = 60`, `cachedMm = cachedIm = 1`, `lockedMm = 4`, `lastRefreshSlot = 500`, i.e. NOT
fresh at slot 1000); slots 2..7 empty. -/
def witP : ByteArray := ByteArray.mk #[
    80, 70, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0,
    3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    5, 0, 0, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
    2, 0, 0, 0, 0, 0, 0, 0, 132, 3, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0,
    2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 244, 1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def witKeyDex : Pubkey := ⟨9, 0, 0, 0⟩
def witKeyOwner : Pubkey := ⟨8, 0, 0, 0⟩
def witKeyM0 : Pubkey := ⟨1, 0, 0, 0⟩
def witKeyM1 : Pubkey := ⟨2, 0, 0, 0⟩

theorem wit_active :
    (Market.readBytes witM0).status = STATUS_ACTIVE := by decide +kernel

theorem wit_stale :
    (Market.readBytes witM0).lastOracleSlot.toNat +
            (Market.readBytes witM0).maxStaleness.toNat < (1000 : UInt64).toNat := by decide +kernel

theorem wit_idx0Lt :
    (0 : UInt64).toNat < 8 := by decide +kernel

theorem wit_first0 :
    ∀ j < (0 : UInt64).toNat, let l := portfolioLayout.readSlotBytes witP j;
            l.active = 0 ∨ l.marketId ≠ (Market.readBytes witM0).marketId := by decide +kernel

theorem wit_target0 :
    let l := portfolioLayout.readSlotBytes witP (0 : UInt64).toNat;
            l.active ≠ 0 ∧ l.marketId = (Market.readBytes witM0).marketId ∧ l.market = witKeyM0 ∧
              l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat := by decide +kernel

theorem wit_settled0 :
    let l := portfolioLayout.readSlotBytes witP (0 : UInt64).toNat;
            l.entryK = (if l.side = SIDE_LONG then (Market.readBytes witM0).kLong
              else (Market.readBytes witM0).kShort) ∧ l.posPnl = 0 := by decide +kernel

theorem wit_ol :
    (Market.readBytes witM0).oiLong = 0 := by decide +kernel

theorem wit_os :
    (Market.readBytes witM0).oiShort = 0 := by decide +kernel

theorem wit_rbEq :
    (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat).rawBasis =
            (if (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat).side = SIDE_LONG
              then (Market.readBytes witM0).rawBasisLong else (Market.readBytes witM0).rawBasisShort) := by decide +kernel

theorem wit_rbOther :
    (if (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat).side = SIDE_LONG
              then (Market.readBytes witM0).rawBasisShort else (Market.readBytes witM0).rawBasisLong) = 0 := by decide +kernel

theorem wit_legsOne :
    (Market.readBytes witM0).activeLegs = 1 := by decide +kernel

theorem wit_pnl :
    (Market.readBytes witM0).totalPosPnl ≠ 0 := by decide +kernel

theorem wit_mmFits0 :
    let l := portfolioLayout.readSlotBytes witP (0 : UInt64).toNat;
            let h := PortfolioHeader.readBytes witP;
            (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
              (Market.readBytes witM0).minMm.toNat < 2 ^ 64 := by decide +kernel

theorem wit_imFits0 :
    let l := portfolioLayout.readSlotBytes witP (0 : UInt64).toNat;
            let h := PortfolioHeader.readBytes witP;
            (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
              (Market.readBytes witM0).minMm.toNat < 2 ^ 64 := by decide +kernel

theorem wit_lockFits0 :
    (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat).lockedMm.toNat ≤
            (PortfolioHeader.readBytes witP).totalLockedMm.toNat := by decide +kernel

theorem wit_capFits0 :
    (PortfolioHeader.readBytes witP).capital.toNat +
            (PortfolioHeader.readBytes witP).totalLockedMm.toNat < 2 ^ 64 := by decide +kernel

theorem wit_sbLive :
    (Market.readBytes witM1).status = STATUS_ACTIVE ∨
            (Market.readBytes witM1).status = STATUS_WINDDOWN := by decide +kernel

theorem wit_idx1Lt :
    (1 : UInt64).toNat < 8 := by decide +kernel

theorem wit_ne01 :
    (1 : UInt64) ≠ (0 : UInt64) := by decide +kernel

theorem wit_first1 :
    ∀ j < (1 : UInt64).toNat, j ≠ (0 : UInt64).toNat → let l := portfolioLayout.readSlotBytes witP j;
            l.active = 0 ∨ l.marketId ≠ (Market.readBytes witM1).marketId := by decide +kernel

theorem wit_target1 :
    let l := portfolioLayout.readSlotBytes witP (1 : UInt64).toNat;
            l.active ≠ 0 ∧ l.marketId = (Market.readBytes witM1).marketId ∧ l.market = witKeyM1 ∧
              l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat := by decide +kernel

theorem wit_settled1 :
    let l := portfolioLayout.readSlotBytes witP (1 : UInt64).toNat;
            l.entryK = (if l.side = SIDE_LONG then (Market.readBytes witM1).kLong
              else (Market.readBytes witM1).kShort) ∧ l.posPnl = 0 := by decide +kernel

theorem wit_zeroOi1 :
    let l := portfolioLayout.readSlotBytes witP (1 : UInt64).toNat;
            (if l.side = SIDE_LONG then (Market.readBytes witM1).oiLong
              else (Market.readBytes witM1).oiShort) = 0 := by decide +kernel

theorem wit_mmFits1 :
    let l := portfolioLayout.readSlotBytes witP (1 : UInt64).toNat;
            let h := clearedH (PortfolioHeader.readBytes witP) (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat);
            (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
              (Market.readBytes witM1).minMm.toNat < 2 ^ 64 := by decide +kernel

theorem wit_imFits1 :
    let l := portfolioLayout.readSlotBytes witP (1 : UInt64).toNat;
            let h := clearedH (PortfolioHeader.readBytes witP) (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat);
            (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
              (Market.readBytes witM1).minMm.toNat < 2 ^ 64 := by decide +kernel

theorem wit_lockFits1 :
    (portfolioLayout.readSlotBytes witP (1 : UInt64).toNat).lockedMm.toNat ≤
            (clearedH (PortfolioHeader.readBytes witP)
              (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)).totalLockedMm.toNat := by decide +kernel

theorem wit_capFits1 :
    (clearedH (PortfolioHeader.readBytes witP)
              (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)).capital.toNat +
            (clearedH (PortfolioHeader.readBytes witP)
              (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)).totalLockedMm.toNat < 2 ^ 64 := by decide +kernel

theorem wit_lockOk :
    (Market.readBytes witM1).minMm.toNat ≤
            (lockRebal (portfolioLayout.readSlotBytes witP (1 : UInt64).toNat).lockedMm
              (Market.readBytes witM1).minMm
              (clearedH (PortfolioHeader.readBytes witP)
                (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)).capital
              (clearedH (PortfolioHeader.readBytes witP)
                (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)).totalLockedMm).1.toNat := by decide +kernel

theorem wit_otherFlat :
    ∀ j < 8, j ≠ (0 : UInt64).toNat → j ≠ (1 : UInt64).toNat →
            (portfolioLayout.readSlotBytes witP j).active = 0 ∨
            (portfolioLayout.readSlotBytes witP j).side = SIDE_FLAT := by decide +kernel

theorem wit_capGe :
    (100 : UInt64).toNat ≤ (refreshedH (clearedH (PortfolioHeader.readBytes witP)
            (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)) (portfolioLayout.readSlotBytes witP (1 : UInt64).toNat)
            (Market.readBytes witM1).minMm).capital.toNat := by decide +kernel

theorem wit_noOv :
    ((refreshedH (clearedH (PortfolioHeader.readBytes witP)
              (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)) (portfolioLayout.readSlotBytes witP (1 : UInt64).toNat)
              (Market.readBytes witM1).minMm).capital.toNat - (100 : UInt64).toNat) +
            (refreshedH (clearedH (PortfolioHeader.readBytes witP)
              (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)) (portfolioLayout.readSlotBytes witP (1 : UInt64).toNat)
              (Market.readBytes witM1).minMm).totalLockedMm.toNat < 2 ^ 64 := by decide +kernel

theorem wit_imOk :
    (refreshedH (clearedH (PortfolioHeader.readBytes witP)
              (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)) (portfolioLayout.readSlotBytes witP (1 : UInt64).toNat)
              (Market.readBytes witM1).minMm).totalIm.toNat ≤
            ((refreshedH (clearedH (PortfolioHeader.readBytes witP)
              (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)) (portfolioLayout.readSlotBytes witP (1 : UInt64).toNat)
              (Market.readBytes witM1).minMm).capital.toNat - (100 : UInt64).toNat) +
            (refreshedH (clearedH (PortfolioHeader.readBytes witP)
              (portfolioLayout.readSlotBytes witP (0 : UInt64).toNat)) (portfolioLayout.readSlotBytes witP (1 : UInt64).toNat)
              (Market.readBytes witM1).minMm).totalLockedMm.toNat := by decide +kernel

theorem wit_sizes : witM0.size = Market.size.toNat ∧ witM1.size = Market.size.toNat ∧
    witP.size = portfolioLayout.totalSize.toNat := by decide +kernel

theorem wit_magics : (Market.readBytes witM0).magic = MAGIC_MARKET ∧
    (Market.readBytes witM1).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes witP).magic = MAGIC_PORTFOLIO := by decide +kernel

theorem wit_links : (Market.readBytes witM0).dex = witKeyDex ∧ (Market.readBytes witM1).dex = witKeyDex ∧
    (PortfolioHeader.readBytes witP).dex = witKeyDex ∧
    (PortfolioHeader.readBytes witP).owner = witKeyOwner := by decide +kernel

theorem wit_distinct : [witKeyDex, witKeyM0, witKeyM1, witKeyOwner].Nodup := by decide +kernel

/-- **Non-vacuity.**  The byte-level hypotheses `TwoMktHyps` of
`multiMarket_withdraw_stale_sibling_ok` are satisfied by a concrete portfolio holding TWO open legs in two
different markets (so `SingleMktPflInv` fails), where the sibling leg is stale (last refreshed at slot 500,
not the current slot 1000) and the sibling market's oracle is stale. -/
theorem twoMarket_witness :
    TwoMktHyps 1000 witKeyM0 witKeyM1 witM0 witM1 witP 0 1 100 ∧
    (let a := portfolioLayout.readSlotBytes witP 0
     let b := portfolioLayout.readSlotBytes witP 1
     a.active ≠ 0 ∧ a.side ≠ SIDE_FLAT ∧ b.active ≠ 0 ∧ b.side ≠ SIDE_FLAT ∧
       a.marketId ≠ b.marketId ∧ a.market ≠ b.market) ∧
    (portfolioLayout.readSlotBytes witP 1).lastRefreshSlot ≠ 1000 ∧
    (Market.readBytes witM1).lastOracleSlot.toNat + (Market.readBytes witM1).maxStaleness.toNat < 1000 ∧
    -- the same bytes meet the theorem's remaining account-level hypotheses (sizes, magics, dex/owner links)
    (witM0.size = Market.size.toNat ∧ witM1.size = Market.size.toNat ∧
      witP.size = portfolioLayout.totalSize.toNat) ∧
    ((Market.readBytes witM0).magic = MAGIC_MARKET ∧ (Market.readBytes witM1).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes witP).magic = MAGIC_PORTFOLIO) ∧
    ((Market.readBytes witM0).dex = witKeyDex ∧ (Market.readBytes witM1).dex = witKeyDex ∧
      (PortfolioHeader.readBytes witP).dex = witKeyDex ∧
      (PortfolioHeader.readBytes witP).owner = witKeyOwner) ∧
    [witKeyDex, witKeyM0, witKeyM1, witKeyOwner].Nodup := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, wit_sizes, wit_magics, wit_links,
    wit_distinct⟩
  exact ⟨wit_active, wit_stale, wit_idx0Lt, wit_first0, wit_target0, wit_settled0, wit_ol, wit_os,
    wit_rbEq, wit_rbOther, wit_legsOne, wit_pnl, wit_mmFits0, wit_imFits0, wit_lockFits0, wit_capFits0,
    wit_sbLive, wit_idx1Lt, wit_ne01, wit_first1, wit_target1, wit_settled1, wit_zeroOi1, wit_mmFits1,
    wit_imFits1, wit_lockFits1, wit_capFits1, wit_lockOk, wit_otherFlat, wit_capGe, wit_noOv, wit_imOk⟩

end Witness

end Percolator.Verify.TypedMultiMarketOutageExit
