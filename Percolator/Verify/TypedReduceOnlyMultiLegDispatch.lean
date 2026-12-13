import LeanSVM.Verify.ConstructiveCpiFwd
import Percolator.Verify.TypedReduceOnlyOffMark
import Percolator.Verify.TypedLiqMultiLegExists

/-!
Constructive multi-leg IM admission and off-mark reducing closes for issue #118.
The locked traversal covers every open slot. Settlement, bilateral reduction, and spread
transfer reuse the off-mark proof decomposition. The op 23 factorization exposes its actual
syscall, stack setup, response validation, argument stores, and reducing Core invocation.
-/

namespace Percolator.Verify.TypedReduceOnlyMultiLegDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedCompanionSuite Percolator.Verify.TypedReduceOnlyAdmission
open Percolator.Verify.TypedReduceOnlyForwardPrefix Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedLiqForwardHelpers hiding settledLeg
open Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1Exists (foreign_leg hdr_pfl Below)
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMultiMarketOutageExit

open LeanSVM.CPI
open Percolator.Verify.TypedReduceOnlyOffMark

theorem checkAllLegsFreshLoop_locked_compose (p freshCtx curSlot idx : UInt64) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s) (nonzero : freshCtx ≠ 0)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot)
    (locked : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm)
    (live : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT →
      ∃ u, verifyLegMktFresh p (legPtrAt p j) freshCtx curSlot true t = .ok () u ∧ P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p freshCtx curSlot idx true s = .ok () t ∧ P (max idx.toNat 8) t := by
  rw [checkAllLegsFreshLoop]
  by_cases hi : idx ≥ MAX_LEGS
  · simp only [hi, ↓reduceDIte]
    exact ⟨s, rfl, (Nat.max_eq_left (ge8_of_ge hi)).symm ▸ initial⟩
  · simp only [hi, ↓reduceDIte]
    have h8 := lt8_of_not_ge hi
    have hn := succ_toNat h8
    have next (t) (ht : P (idx.toNat + 1) t) :=
      checkAllLegsFreshLoop_locked_compose p freshCtx curSlot (idx + 1) t P (hn.symm ▸ ht) nonzero
        (fun j u hj hj8 hu => skip j u (by omega) hj8 hu)
        (fun j u hj hj8 hu => fresh j u (by omega) hj8 hu)
        (fun j u hj hj8 hu => locked j u (by omega) hj8 hu)
        (fun j u hj hj8 hu => live j u (by omega) hj8 hu)
    have endIdx : max (idx + 1).toNat 8 = max idx.toNat 8 := by omega
    by_cases ha : (Leg.read s (legPtrAt p idx)).active = 0
    · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
      refine ⟨t, ?_, endIdx ▸ post⟩
      change s.readU8 _ = 0 at ha
      have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := by
        rw [ha]
        decide
      svm_fwd using [run]
    · by_cases hs : (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT
      · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
        refine ⟨t, ?_, endIdx ▸ post⟩
        change s.readU8 _ ≠ 0 at ha
        change s.readU8 _ = SIDE_FLAT at hs
        have hab := bne_iff_ne.mpr ha
        have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := by
          rw [hs]
          decide
        svm_fwd using [run]
      · have hl := locked idx s (Nat.le_refl _) h8 initial ha hs
        have hb := beq_iff_eq.mpr hl.1
        have hk := decide_eq_true hl.2
        change (s.readU8 _ == 0) = true at hb
        change decide (s.readU64 _ ≥ s.readU64 _) = true at hk
        have hlock : (s.readU8 (legPtrAt p idx + Leg.bankruptMarkOff) == 0 &&
            decide (s.readU64 (legPtrAt p idx + Leg.lockedMmOff) ≥
              s.readU64 (legPtrAt p idx + Leg.cachedMmOff))) = true :=
          (Bool.and_eq_true _ _).mpr ⟨hb, hk⟩
        have stamp := fresh idx s (Nat.le_refl _) h8 initial ha hs
        obtain ⟨u, check, hu⟩ := live idx s (Nat.le_refl _) h8 initial ha hs
        obtain ⟨t, run, post⟩ := next u hu
        refine ⟨t, ?_, endIdx ▸ post⟩
        change s.readU8 _ ≠ 0 at ha
        change s.readU8 _ ≠ SIDE_FLAT at hs
        change s.readU64 _ = curSlot at stamp
        have hab := bne_iff_ne.mpr ha
        have hsb := bne_iff_ne.mpr hs
        have htb := beq_iff_eq.mpr stamp
        have hcb := bne_iff_ne.mpr nonzero
        svm_fwd using [check, run]
termination_by 8 - idx.toNat
decreasing_by
  have h8 := lt8_of_not_ge hi
  have _hn := succ_toNat h8
  omega

/-- The locked verifier writes only below its entry stack pointer. -/
theorem verifyLegMktFresh_locked_below {p lp ctx slot : Ptr} {s t : SvmState}
    (room : StackRoom s 40) (run : verifyLegMktFresh p lp ctx slot true s = .ok () t) :
    Below s t (fun _ => False) := by
  have frame : AccountFrameAuto.StepFrame (fun _ => False) 40 s t := by
    unfold verifyLegMktFresh verifyLegFreshAgainstMkt at run
    svm_symexec +split run using [TypedTradeAndLiqSpecs.findMktInArrLoop_pure,
      TypedTradeAndLiqSpecs.findMktInTrailLoop_readback, effQtyCeil, Specs.margin_frame,
      Specs.ceilSat_frame]
    all_goals
      subst_vars
      first
      | exact by svm_step_compose
      | exact AccountFrameAuto.StepFrame.refl _ _ _
  exact ⟨frame.mem, frame.spLe⟩

/-- Locked data for every open slot, stable under the verifier's arithmetic stack writes.
No restriction is placed on how many sibling legs are open. -/
def LockedPortfolio (p ctx cur : Ptr) (s : SvmState) : Prop :=
  s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
  ∀ t, Below s t (fun _ => False) → ∀ j : UInt64, j.toNat < 8 →
    let l := Leg.read t (legPtrAt p j)
    l.active ≠ 0 → l.side ≠ SIDE_FLAT →
    l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm ∧
    ∃ sup : SuppliedLiveLeg p (legPtrAt p j) ctx cur t,
      l.cachedIm.toNat = newMarginNat l (Market.read t (AccountView.dataPtr sup.market))
        (Market.read t (AccountView.dataPtr sup.market)).imBps

/-- Construct the locked traversal for an arbitrary subset of the eight slots. -/
theorem checkAllLegsFreshLoop_multi_locked_exists (p ctx cur : Ptr) (s : SvmState)
    (nz : ctx ≠ 0) (room : StackRoom s 320) (h : LockedPortfolio p ctx cur s) :
    ∃ t, checkAllLegsFreshLoop p ctx cur 0 true s = .ok () t ∧ MemStackOr s t (fun _ => False) := by
  let P (n : Nat) (t : SvmState) :=
    Below s t (fun _ => False) ∧ StackRoom t ((8 - n) * 40)
  obtain ⟨t, run, post⟩ := checkAllLegsFreshLoop_locked_compose p ctx cur 0 s P
    ⟨⟨fun _ hx => rfl, Nat.le_refl _⟩, room⟩ nz
    (fun j t _ _ ht => ⟨ht.1, ht.2.mono (by omega)⟩)
    (fun j t _ hj ht ha hs => (h.2 t ht.1 j hj ha hs).1)
    (fun j t _ hj ht ha hs => ⟨(h.2 t ht.1 j hj ha hs).2.1, (h.2 t ht.1 j hj ha hs).2.2.1⟩)
    (fun j t _ hj ht ha hs => by
      obtain ⟨sup, im⟩ := (h.2 t ht.1 j hj ha hs).2.2.2
      obtain ⟨u, check, step⟩ := verifyLegMktFresh_locked_exists sup (ht.2.mono (by omega)) im
      refine ⟨u, check, ht.1.trans (verifyLegMktFresh_locked_below (ht.2.mono (by omega)) check), ?_⟩
      exact step.1.room_after (ht.2.mono (by omega)))
  exact ⟨t, run, post.1.1.to_memStackOr room.2⟩

/-- Portfolio IM admission with any `k ≤ 8` open legs, using the locked traversal. -/
theorem requirePortfolioIm_multi_exists (p ctx cur : Ptr) (s : SvmState)
    (vp : SpanValid p PflOff.size) (nz : ctx ≠ 0) (room : StackRoom s 320)
    (h : LockedPortfolio p ctx cur s)
    (fit : (PortfolioHeader.read s p).capital.toNat +
      (PortfolioHeader.read s p).totalLockedMm.toNat < 2 ^ 64)
    (cover : (PortfolioHeader.read s p).totalIm.toNat ≤
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat) :
    ∃ t, requirePortfolioIm p ctx cur s = .ok () t ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨t, loop, mem⟩ := checkAllLegsFreshLoop_multi_locked_exists p ctx cur s nz room h
  have rh := PortfolioHeader.read_eq_of_memStackOr (SpanValid.mono (by decide) vp) mem (fun _ _ hf => hf)
  refine ⟨t, ?_, mem⟩
  unfold requirePortfolioIm
  refine bind_step loop (bind_step (fieldRun PortfolioHeader.capital rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm rh) (bind_step (checkedAdd64_succeeds _ _ t fit)
    (bind_step (fieldRun PortfolioHeader.totalIm rh) (guard ?_)))))
  simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fit] using cover

structure MultiOffMarkHyps (needRoom : Nat) (reqMode : UInt8) (d m pL pS args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  mktKey : Ptr
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  allowWide : UInt8
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  room : MathSpecs.StackRoom s needRoom
  align : s.stackSp.toNat % 8 = 0
  modeRead : reqMode = 1 → s.readU8 (args + TradeArgs.modeOff) = 1
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cL : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL
  cS : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  findL : findLegLoop pL M.marketId 0 s = .ok slotL s
  findS : findLegLoop pS M.marketId 0 s = .ok slotS s
  mktKeyL : LL.market = readPubkey s mktKey
  mktKeyS : LS.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  actL : LL.active ≠ 0
  actS : LS.active ≠ 0
  sideL : LL.side = SIDE_LONG
  sideS : LS.side = SIDE_SHORT
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  qtyPos : 0 < qty.toNat
  leL : qty ≤ LL.rawBasis
  leS : qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
  multiGateL : execPrice ≠ 0 → execPrice < M.markPrice →
    let Hpost := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : execPrice ≠ 0 → execPrice > M.markPrice →
    let Hpost := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
        Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pS freshCtx s.slot t

abbrev MultiMode1Hyps := MultiOffMarkHyps 576 1
abbrev MultiNettedHyps (d m pBuyer pSeller args : Ptr) (s : SvmState) :=
  MultiOffMarkHyps 616 4 d m pSeller pBuyer args s

theorem tradeCore_mode1_multi_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : MultiMode1Hyps d m pL pS args s) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty) := by
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  have hMd := H.modeRead rfl
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  have hStOk : (H.M.status == STATUS_ACTIVE || H.M.status == STATUS_WINDDOWN) = true := by
    rcases H.statusOk with h | h
    · simp [h]
    · simp [h]
  obtain ⟨rClk, sCk, hClkExec, hrClk, spCk⟩ := fwd_getClockSlot s (H.room.mono (by omega)) H.align
  subst hrClk
  have hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk := by
    unfold LeanSVM.getClockSlot at hClkExec
    obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp hClkExec.run
    obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
    exact bind_step a (bind_step r (bind_step (guard chk)
      (by simpa only [LeanSVM.loadU64, u64_add_0] using next)))
  have hCkMem : MemStackOr s sCk (fun _ => False) := hClkExec.mem
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hCkStep : StackStep s sCk 40 := by
    unfold StackStep
    have hSubCk : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        have := H.room.1
        rw [h40]
        omega))
    rw [spCk, hSubCk]
    omega
  have roomCk : MathSpecs.StackRoom sCk 536 := hCkStep.room_after (H.room.mono (by omega))
  have hFindL_ck : findLegLoop pL H.M.marketId 0 sCk = .ok H.slotL sCk :=
    findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
      hCkMem x (fun hF => hF.elim (fun hlt =>
        absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findL
  have hFindS_ck : findLegLoop pS H.M.marketId 0 sCk = .ok H.slotS sCk :=
    findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
      hCkMem x (fun hF => hF.elim (fun hlt =>
        absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findS
  have cLCk : Ctx s sCk d m pL (legPtrAt pL H.slotL) H.D H.M H.HL H.LL := H.cL.stackOnly fL hCkMem
  have cSCk : Ctx s sCk d m pS (legPtrAt pS H.slotS) H.D H.M H.HS H.LS := H.cS.stackOnly fS hCkMem
  have cLCk0 : Ctx sCk sCk d m pL (legPtrAt pL H.slotL) H.D H.M H.HL H.LL :=
    ⟨cLCk.rd, cLCk.rm, cLCk.rh, cLCk.rl, MemStackOr.refl _ _⟩
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leL)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leS)
  obtain ⟨s2, nML0, nIL0, hSetL, spSetL, _, _, c2L⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfL H.hiL s.slot false cLCk0 (roomCk.mono (by omega))
      (Or.inl H.sideL) hRawL H.entryL H.pnlL H.fitsSettleL
  have c2S : Ctx s2 s2 d m pS (legPtrAt pS H.slotS) H.D H.M H.HS H.LS :=
    quad_transport_other_pfl qf H.hiS H.hiL c2L ⟨cSCk.rd, cSCk.rm, cSCk.rh, cSCk.rl, MemStackOr.refl _ _⟩
  have room2 : MathSpecs.StackRoom s2 496 := spSetL.room_after (roomCk.mono (by omega))
  obtain ⟨s3, nMS0, nIS0, hSetS, spSetS, _, _, c3S⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfS H.hiS s.slot false c2S (room2.mono (by omega))
      (Or.inr H.sideS) hRawS H.entryS H.pnlS H.fitsSettleS
  have c2L0 : Ctx s2 s2 d m pL (legPtrAt pL H.slotL) H.D H.M
      (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) :=
    ⟨c2L.rd, c2L.rm, c2L.rh, c2L.rl, MemStackOr.refl _ _⟩
  have c3L : Ctx s3 s3 d m pL (legPtrAt pL H.slotL) H.D H.M
      (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) :=
    quad_transport_other_pfl qf.swap H.hiL H.hiS c3S c2L0
  have hWck2_op := op17_wall_of_ctx fL c2L
  have hW23_op := op17_wall_of_ctx fS c3S
  have hW12 : MemStackOr s s2 (QuadWall d m pL pS) :=
    (MemStackOr.weaken (fun _ h => h.elim) hCkMem).trans_same
      (MemStackOr.weaken (fun _ h => by
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (hdr_pfl h)))
        · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL H.hiL h)))) hWck2_op)
  have hW23 : MemStackOr s2 s3 (QuadWall d m pL pS) :=
    MemStackOr.weaken (fun _ h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (hdr_pfl h)))
      · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS H.hiS h)))) hW23_op
  have hW03 : MemStackOr s s3 (QuadWall d m pL pS) := hW12.trans_same hW23
  have room3 : MathSpecs.StackRoom s3 456 := spSetS.room_after (room2.mono (by omega))
  have hCapL : sideCapAndRedU64 H.M.oiLong H.M.rawBasisLong (settledLeg H.HL H.LL H.M s.slot).rawBasis H.qty s3 =
      .ok H.qty s3 := by
    rw [← H.noAdlL]
    exact sideCapAndRedU64_noAdl_ok H.M.oiLong H.LL.rawBasis H.qty s3 H.qtyPos H.leL H.mktL
  have hCapS : sideCapAndRedU64 H.M.oiShort H.M.rawBasisShort (settledLeg H.HS H.LS H.M s.slot).rawBasis H.qty s3 =
      .ok H.qty s3 := by
    rw [← H.noAdlS]
    exact sideCapAndRedU64_noAdl_ok H.M.oiShort H.LS.rawBasis H.qty s3 H.qtyPos H.leS H.mktS
  have hRL_eq : (settledLeg H.HL H.LL H.M s.slot).rawBasis = H.LL.rawBasis := rfl
  have hRS_eq : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.LS.rawBasis := rfl
  have hCntL' : (settledLeg H.HL H.LL H.M s.slot).rawBasis = H.qty → 1 ≤ H.M.activeLegs.toNat := H.cntL
  have hCntS' : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.qty →
      1 ≤ (debitedMkt H.M (settledLeg H.HL H.LL H.M s.slot) H.qty).activeLegs.toNat := by
    intro hEq
    have := H.cntS hEq
    simpa only [debitedMkt, hRL_eq] using this
  have hSideNeL : (settledLeg H.HL H.LL H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideL, SIDE_LONG, SIDE_FLAT]
  have hSideNeS : (settledLeg H.HS H.LS H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideS, SIDE_SHORT, SIDE_FLAT]
  have c3S0 : Ctx s3 s3 d m pS (legPtrAt pS H.slotS) H.D H.M
      (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) :=
    ⟨c3S.rd, c3S.rm, c3S.rh, c3S.rl, MemStackOr.refl _ _⟩
  obtain ⟨s4, hBilat, spBilat, hW34, hBilL, hBilS, c4L, c4S⟩ :=
    bilateralReduceCore_noAdl_exists qf H.hiL H.hiS H.qty s.slot c3L c3S0 (room3.mono (by omega))
      hSideNeL hSideNeS H.noAdlL H.noAdlS H.qtyPos H.leL H.leS H.mktL H.mktS
      hCntL' hCntS' H.fullMmL H.fullImL H.fullMmS H.fullImS H.fitsRedL H.fitsRedS
  have hW04 : MemStackOr s s4 (QuadWall d m pL pS) := hW03.trans_same hW34
  have room4 : MathSpecs.StackRoom s4 376 := spBilat.room_after (room3.mono (by omega))
  have hM3_eq : debitedMkt (debitedMkt (baseRedMkt H.M H.qty)
      (settledLeg H.HL H.LL H.M s.slot) H.qty) (settledLeg H.HS H.LS H.M s.slot) H.qty =
      reducedMkt H.M H.LL H.LS H.qty := by
    simp only [reducedMkt, debitedMkt, hRL_eq, hRS_eq]
  have hM3_mark : (reducedMkt H.M H.LL H.LS H.qty).markPrice = H.M.markPrice := by
    simp only [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hM3_im : (reducedMkt H.M H.LL H.LS H.qty).imBps = H.M.imBps := by
    simp only [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hM3_mm : (reducedMkt H.M H.LL H.LS H.qty).mmBps = H.M.mmBps := by
    simp only [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hM3_or : (reducedMkt H.M H.LL H.LS H.qty).lastOracleSlot = H.M.lastOracleSlot := by
    simp only [reducedMkt, debitedMkt, baseRedMkt]
    split
    · split
      · rfl
      · rfl
    · split
      · rfl
      · rfl
  have hM2_nm (bps : UInt64) : newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty)
      (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty) bps =
      newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty) (reducedMkt H.M H.LL H.LS H.qty) bps := by
    have h1 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).oiLong =
        (reducedMkt H.M H.LL H.LS H.qty).oiLong := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h2 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).oiShort =
        (reducedMkt H.M H.LL H.LS H.qty).oiShort := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h3 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).rawBasisLong =
        (reducedMkt H.M H.LL H.LS H.qty).rawBasisLong := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h4 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).rawBasisShort =
        (reducedMkt H.M H.LL H.LS H.qty).rawBasisShort := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h5 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).markPrice =
        (reducedMkt H.M H.LL H.LS H.qty).markPrice := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    have h6 : (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty).minMm =
        (reducedMkt H.M H.LL H.LS H.qty).minMm := by
      simp only [reducedMkt, debitedMkt, hRL_eq]
      split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
    unfold newMarginNat effNat marginAdlFloorNat adlDustNat
    simp only [h1, h2, h3, h4, h5, h6]
  have c4L' : Ctx s4 s4 d m pL (legPtrAt pL H.slotL) H.D (reducedMkt H.M H.LL H.LS H.qty)
      (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) (reducedMkt H.M H.LL H.LS H.qty) H.qty)
      (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
        (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
    refine ⟨c4L.rd, c4L.rm.trans hM3_eq, ?_, ?_, MemStackOr.refl _ _⟩
    · refine c4L.rh.trans ?_
      simp [reducedHdr, hM3_mm, hM3_im, hM2_nm]
    · refine c4L.rl.trans ?_
      simp [reducedLeg, hM3_mm, hM3_im, hM2_nm, hM3_or]
  have c4S' : Ctx s4 s4 d m pS (legPtrAt pS H.slotS) H.D (reducedMkt H.M H.LL H.LS H.qty)
      (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) (reducedMkt H.M H.LL H.LS H.qty) H.qty)
      (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
        (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
    refine ⟨c4S.rd, c4S.rm.trans hM3_eq, ?_, ?_, MemStackOr.refl _ _⟩
    · refine c4S.rh.trans ?_
      simp [reducedHdr, hM3_eq, hM3_mm, hM3_im]
    · refine c4S.rl.trans ?_
      simp [reducedLeg, hM3_eq, hM3_mm, hM3_im, hM3_or]
  have hClamp' : (H.allowWide == 0) = true → H.execPrice ≠ 0 →
      H.execPrice ≠ (reducedMkt H.M H.LL H.LS H.qty).markPrice →
      (reducedMkt H.M H.LL H.LS H.qty).mmBps ≤ (reducedMkt H.M H.LL H.LS H.qty).imBps ∧
      floorMulDiv (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat
        ((reducedMkt H.M H.LL H.LS H.qty).imBps - (reducedMkt H.M H.LL H.LS H.qty).mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat H.execPrice.toNat (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat ≤
        coreMaxSlipNat (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat
          (reducedMkt H.M H.LL H.LS H.qty).imBps.toNat (reducedMkt H.M H.LL H.LS H.qty).mmBps.toNat := by
    intro hA h0 hNe
    rw [hM3_mark] at hNe
    rw [hM3_mark, hM3_im, hM3_mm]
    exact H.clampOk (beq_iff_eq.mp hA) h0 hNe
  obtain ⟨s5, hSpr, spSpr, hW45, hSprS, hSprL, c5S, c5L⟩ :=
    applyExecSpread_exists qf.swap H.hiS H.hiL H.qty H.execPrice (H.allowWide == 0) c4S' c4L'
      (room4.mono (by omega)) hClamp' (hM3_mark ▸ H.sprBound)
      (fun h0 hgt => by
        rw [hM3_mark] at *
        exact H.payS h0 hgt)
      (fun h0 hgt => by
        rw [hM3_mark] at *
        exact H.recvL h0 hgt)
      (fun h0 hlt => by
        rw [hM3_mark] at *
        exact H.payL h0 hlt)
      (fun h0 hlt => by
        rw [hM3_mark] at *
        exact H.recvS h0 hlt)
  have hW05 : MemStackOr s s5 (QuadWall d m pL pS) :=
    hW04.trans_same (MemStackOr.weaken (fun _ h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))) hW45)
  have hB05 : Below s s5 (QuadWall d m pL pS) := by
    have bClk := getClockSlot_belowSp (H.room.mono (by omega)) hClkExec.run
    have bL := settleAndRefreshLeg_belowSp qf.pfL H.hiL (roomCk.mono (by omega)) hSetL
    have bS := settleAndRefreshLeg_belowSp qf.pfS H.hiS (room2.mono (by omega)) hSetS
    have bB := bilateralReduceCore_belowSp qf H.hiL H.hiS (room3.mono (by omega)) hBilat
    have bX := applyExecSpread_belowSp qf.swap (room4.mono (by omega)) hSpr
    exact ((((Below.weaken (fun _ h => h.elim) ⟨bClk.1, bClk.2⟩).trans
      (Below.weaken (fun _ => wall_of_triL) ⟨bL.1, bL.2⟩)).trans
      (Below.weaken (fun _ => wall_of_triS) ⟨bS.1, bS.2⟩)).trans
      (Below.weaken (fun _ h => h) ⟨bB.mem, bB.stack.2⟩)).trans
      (Below.weaken (fun _ => wall_swap) ⟨bX.mem, bX.stack.2⟩)
  have hOtherL5 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
      Leg.read s5 (legPtrAt pL j) = Leg.read s (legPtrAt pL j) := by
    intro j hj hneJ
    have h01 := Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCkMem fun _ _ h => h
    have h12 := Ctx.other_leg qf.pfL H.hiL hj hneJ.symm c2L
    have h23 := foreign_leg qf.swap H.hiS hj hW23_op
    exact (hSprL j hj).trans ((hBilL j hj hneJ).trans (h23.trans (h12.trans h01)))
  have hOtherS5 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
      Leg.read s5 (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := by
    intro j hj hneJ
    have h01 := Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h
    have h12 := foreign_leg qf H.hiL hj hWck2_op
    have h23 := Ctx.other_leg qf.pfS H.hiS hj hneJ.symm c3S
    exact (hSprS j hj).trans ((hBilS j hj hneJ).trans (h23.trans (h12.trans h01)))
  have room5 : MathSpecs.StackRoom s5 360 := spSpr.room_after (room4.mono (by omega))
  have hImStep : ∃ s6, (if (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true then
        if H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice then requirePortfolioIm pS H.freshCtx s.slot
        else requirePortfolioIm pL H.freshCtx s.slot
      else pure ()) s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False) ∧
      Market.read s6 m = reducedMkt H.M H.LL H.LS H.qty ∧
      Leg.read s6 (legPtrAt pL H.slotL) =
        reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot ∧
      Leg.read s6 (legPtrAt pS H.slotS) =
        reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot := by
    by_cases hOff : (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true
    · obtain ⟨h0b, hmb⟩ := Bool.and_eq_true _ _ |>.mp hOff
      have h0 : H.execPrice ≠ 0 := bne_iff_ne.mp h0b
      have hne : H.execPrice ≠ H.M.markPrice := hM3_mark ▸ bne_iff_ne.mp hmb
      have hNz : H.freshCtx ≠ 0 := H.freshNz h0 hne
      simp only [hOff, ↓reduceIte]
      by_cases hGt : H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice
      · simp only [hGt, ↓reduceIte]
        have hGt' : H.execPrice > H.M.markPrice := hM3_mark ▸ hGt
        have hCondFalse : ¬ (H.execPrice = 0 ∨ H.execPrice = H.M.markPrice) := not_or.mpr ⟨h0, hne⟩
        have c5S_0 := c5S
        rw [hM3_mark] at c5S_0
        have c5S' : Ctx s5 s5 d m pS (legPtrAt pS H.slotS) H.D (reducedMkt H.M H.LL H.LS H.qty)
            { reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty with
              capital := (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
                UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
            (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
              (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
          simpa only [hCondFalse, hGt', ↓reduceIte] using c5S_0
        obtain ⟨fit, cover, live⟩ := H.multiGateS h0 hGt' s5 hB05 c5S'.rh c5S'.rl c5S'.rm hOtherS5
        obtain ⟨s6, hReqIm, hM6⟩ := requirePortfolioIm_multi_exists pS H.freshCtx s.slot s5
          qf.pfS.vp hNz (room5.mono (by omega)) live
          (by rw [c5S'.rh]
              exact fit)
          (by rw [c5S'.rh]
              exact cover)
        exact ⟨s6, hReqIm, hM6,
          (Market.read_eq_of_memStackOr fS.vm hM6 fun _ _ h => h).trans c5S.rm,
          (Leg.read_eq_of_memStackOr fL.vl hM6 fun _ _ h => h).trans c5L.rl,
          (Leg.read_eq_of_memStackOr fS.vl hM6 fun _ _ h => h).trans c5S.rl⟩
      · have hLt' : H.execPrice < H.M.markPrice := by
          have := UInt64.not_lt.mp hGt
          rw [hM3_mark] at this
          have := UInt64.le_iff_toNat_le.mp this
          have hneN : H.execPrice.toNat ≠ H.M.markPrice.toNat := fun e => hne (UInt64.toNat_inj.mp e)
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        simp only [hGt, ↓reduceIte]
        have hNotGt' : ¬ H.execPrice > H.M.markPrice := by
          rw [← hM3_mark]
          exact hGt
        have hCondFalse : ¬ (H.execPrice = 0 ∨ H.execPrice = H.M.markPrice) := not_or.mpr ⟨h0, hne⟩
        have c5L_0 := c5L
        rw [hM3_mark] at c5L_0
        have c5L' : Ctx s5 s5 d m pL (legPtrAt pL H.slotL) H.D (reducedMkt H.M H.LL H.LS H.qty)
            { reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty with
              capital := (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
                (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
                UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
            (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
              (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) := by
          simpa only [hCondFalse, hNotGt', ↓reduceIte] using c5L_0
        obtain ⟨fit, cover, live⟩ := H.multiGateL h0 hLt' s5 hB05 c5L'.rh c5L'.rl c5L'.rm hOtherL5
        obtain ⟨s6, hReqIm, hM6⟩ := requirePortfolioIm_multi_exists pL H.freshCtx s.slot s5
          qf.pfL.vp hNz (room5.mono (by omega)) live
          (by rw [c5L'.rh]
              exact fit)
          (by rw [c5L'.rh]
              exact cover)
        exact ⟨s6, hReqIm, hM6,
          (Market.read_eq_of_memStackOr fL.vm hM6 fun _ _ h => h).trans c5L.rm,
          (Leg.read_eq_of_memStackOr fL.vl hM6 fun _ _ h => h).trans c5L.rl,
          (Leg.read_eq_of_memStackOr fS.vl hM6 fun _ _ h => h).trans c5S.rl⟩
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s5, rfl, MemStackOr.refl s5 _, c5S.rm, c5L.rl, c5S.rl⟩
  obtain ⟨s6, hImRun, hM56, hM6, hL6, hS6⟩ := hImStep
  obtain ⟨s7, hFreeL⟩ := op17_freeLeg_total pL H.slotL s6
  obtain ⟨wL7, zL7, kL7, _, _, _, hM7⟩ := freeLegIfEmpty_spec qf.pfL H.slotL H.hiL s6 s7 hFreeL
  obtain ⟨s8, hFreeS⟩ := op17_freeLeg_total pS H.slotS s7
  obtain ⟨wS8, zS8, kS8, _, _, _, hM8⟩ := freeLegIfEmpty_spec qf.pfS H.slotS H.hiS s7 s8 hFreeS
  have hW56 : MemStackOr s5 s6 (QuadWall d m pL pS) := MemStackOr.weaken (fun _ h => h.elim) hM56
  have hL7_pfl : MemStackOr s6 s7 (inSpan pL PflOff.size) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      have hg0 : g = ⟨0, Leg.size⟩ := List.mem_singleton.mp hg
      rw [hg0] at hx
      exact legPtrAt_inSpan_pfl qf.pfL H.hiL (by simpa [inFieldSpan] using hx)) wL7
  have hS8_pfl : MemStackOr s7 s8 (inSpan pS PflOff.size) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      have hg0 : g = ⟨0, Leg.size⟩ := List.mem_singleton.mp hg
      rw [hg0] at hx
      exact legPtrAt_inSpan_pfl qf.pfS H.hiS (by simpa [inFieldSpan] using hx)) wS8
  have hW67 : MemStackOr s6 s7 (QuadWall d m pL pS) :=
    MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inl h))) hL7_pfl
  have hW78 : MemStackOr s7 s8 (QuadWall d m pL pS) :=
    MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inr h))) hS8_pfl
  have hW08 : MemStackOr s s8 (QuadWall d m pL pS) :=
    ((hW05.trans_same hW56).trans_same hW67).trans_same hW78
  have hS7_eq : Leg.read s7 (legPtrAt pS H.slotS) = Leg.read s6 (legPtrAt pS H.slotS) :=
    Leg.read_eq_of_memStackOr fS.vl hL7_pfl fun _ hx h =>
      not_inSpan_of_spansDisjoint qf.disjLS (legPtrAt_inSpan_pfl qf.pfS H.hiS hx) h
  have hL8_eq : Leg.read s8 (legPtrAt pL H.slotL) = Leg.read s7 (legPtrAt pL H.slotL) :=
    Leg.read_eq_of_memStackOr fL.vl hS8_pfl fun _ hx h =>
      not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) (legPtrAt_inSpan_pfl qf.pfL H.hiL hx) h
  have hLock0 (oldLock cap tot : UInt64) : (lockRebal oldLock 0 cap tot).1 = 0 := by
    unfold lockRebal
    by_cases hPos : oldLock > 0
    · simp [hPos]
    · have hZero : oldLock = 0 := UInt64.toNat_inj.mp (by
        have hLe := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
        have hz : (0 : UInt64).toNat = 0 := rfl
        omega)
      simp [hZero]
  have hReqMktL : Leg.require_market (legPtrAt pL H.slotL) H.mktKey PErr.marketMismatch sCk = .ok () sCk := by
    refine (Leg.require_market_ok_iff ..).mpr ⟨?_, rfl⟩
    have hm1 := hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
    rw [u64_add_0] at hm1
    exact (congrArg Leg.market cLCk.rl).trans (H.mktKeyL.trans hm1.symm)
  have hReqMktS : Leg.require_market (legPtrAt pS H.slotS) H.mktKey PErr.marketMismatch sCk = .ok () sCk := by
    refine (Leg.require_market_ok_iff ..).mpr ⟨?_, rfl⟩
    have hm1 := hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
    rw [u64_add_0] at hm1
    exact (congrArg Leg.market cSCk.rl).trans (H.mktKeyS.trans hm1.symm)
  have hRunCore : tradeCore d m pL pS args s = .ok () s8 := by
    unfold tradeCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      unfold TradeArgs.get_mktKey loadU64 rawLoadU64
      rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
      simp [hMk]) ?_
    refine bind_step (show TradeArgs.get_mode args s = .ok 1 s from by
      unfold TradeArgs.get_mode loadU8 rawLoadU8
      simp [hMd]) ?_
    refine bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
      unfold TradeArgs.get_allowWideClose loadU8 rawLoadU8
      simp [hAw]) ?_
    refine bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
      unfold TradeArgs.get_qty loadU64 rawLoadU64
      simp [hQy]) ?_
    refine bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
      unfold TradeArgs.get_execPrice loadU64 rawLoadU64
      simp [hPx]) ?_
    refine bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
      unfold TradeArgs.get_freshCtx loadU64 rawLoadU64
      simp [hFc]) ?_
    refine bind_step (guard hQpos) (bind_step (fieldRun Market.status H.cL.rm) ?_)
    refine bind_step hClk (bind_step (fieldRun Market.marketId cLCk.rm) ?_)
    have hMd0' : ((1 : UInt8) == 0) = false := rfl
    have hMd1' : ((1 : UInt8) == 1) = true := rfl
    simp only [hMd0', Bool.false_eq_true, ↓reduceIte, hMd1']
    refine bind_step (guard hStOk) (bind_step hFindL_ck (bind_step hFindS_ck ?_))
    have hSlotsOk : decide (H.slotL < MAX_LEGS && H.slotS < MAX_LEGS) = true := by
      simp [UInt64.lt_iff_toNat_lt, H.hiL, H.hiS, c_max]
    refine bind_step (guard hSlotsOk) (bind_step hReqMktL (bind_step hReqMktS ?_))
    refine bind_step (fieldRun Leg.side cLCk.rl) (bind_step (fieldRun Leg.side cSCk.rl) ?_)
    refine bind_step (guard (by
      rw [H.sideL, H.sideS]
      rfl)) ?_
    refine bind_step hSetL (bind_step hSetS ?_)
    refine bind_step (fieldRun Market.oiLong c3L.rm) (bind_step (fieldRun Market.oiShort c3L.rm) ?_)
    refine bind_step (fieldRun Leg.rawBasis c3L.rl) (bind_step (fieldRun Leg.rawBasis c3S.rl) ?_)
    refine bind_step (fieldRun Market.rawBasisLong c3L.rm) (bind_step (fieldRun Market.rawBasisShort c3L.rm) ?_)
    refine bind_step hCapL (bind_step hCapS (bind_step hBilat (bind_step hSpr ?_)))
    refine bind_step (fieldRun Market.markPrice c5S.rm) ?_
    by_cases hOff : (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true
    · simp only [hOff, ↓reduceIte] at hImRun ⊢
      by_cases hGt : H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice
      · simp only [hGt, ↓reduceIte] at hImRun ⊢
        exact bind_step hImRun (bind_step hFreeL hFreeS)
      · simp only [hGt, ↓reduceIte] at hImRun ⊢
        exact bind_step hImRun (bind_step hFreeL hFreeS)
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte] at hImRun ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hImRun
      exact bind_step hFreeL hFreeS
  refine ⟨s8, hRunCore, hW08, hM8.trans (hM7.trans hM6), ?_, ?_, ?_, ?_⟩
  · intro hEqL
    rw [hL8_eq]
    refine zL7 ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hL6, reducedLeg, debitedLeg, settledLeg, hEqL.symm, H.actL]
    · simp [hL6, reducedLeg, debitedLeg, settledLeg, hEqL.symm]
    · simp [hL6, reducedLeg, debitedLeg, settledLeg, hEqL.symm]
    · simp [hL6, reducedLeg, debitedLeg, settledLeg, hEqL.symm, H.pnlL]
    · have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty)
          (reducedMkt H.M H.LL H.LS H.qty) (reducedMkt H.M H.LL H.LS H.qty).mmBps) = 0 := by
        simp [debitedLeg, settledLeg, hEqL.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
      simp [hL6, reducedLeg, hNm0, hLock0]
  · intro hLtL
    have hNeL' : H.LL.rawBasis ≠ H.qty := fun e =>
      Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLtL) (congrArg UInt64.toNat e.symm)
    have hKeep : s7 = s6 := kL7 (fun h => by
      have hrb : (Leg.read s6 (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty := by
        simp [hL6, reducedLeg, debitedLeg, hRL_eq, ite_eq_right hNeL']
      rw [h.2.2.1] at hrb
      have : 0 < (H.LL.rawBasis - H.qty).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ H.leL]
        have := UInt64.lt_iff_toNat_lt.mp hLtL
        omega
      rw [← hrb] at this
      simp at this)
    rw [hL8_eq, hKeep, hL6]
    simp [reducedLeg, debitedLeg, hRL_eq, ite_eq_right hNeL']
  · intro hEqS
    refine zS8 ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hS7_eq, hS6, reducedLeg, debitedLeg, settledLeg, hEqS.symm, H.actS]
    · simp [hS7_eq, hS6, reducedLeg, debitedLeg, settledLeg, hEqS.symm]
    · simp [hS7_eq, hS6, reducedLeg, debitedLeg, settledLeg, hEqS.symm]
    · simp [hS7_eq, hS6, reducedLeg, debitedLeg, settledLeg, hEqS.symm, H.pnlS]
    · have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg (settledLeg H.HS H.LS H.M s.slot) H.qty)
          (reducedMkt H.M H.LL H.LS H.qty) (reducedMkt H.M H.LL H.LS H.qty).mmBps) = 0 := by
        simp [debitedLeg, settledLeg, hEqS.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
      simp [hS7_eq, hS6, reducedLeg, hNm0, hLock0]
  · intro hLtS
    have hNeS' : H.LS.rawBasis ≠ H.qty := fun e =>
      Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLtS) (congrArg UInt64.toNat e.symm)
    have hKeep : s8 = s7 := kS8 (fun h => by
      have hrb : (Leg.read s7 (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty := by
        simp [hS7_eq, hS6, reducedLeg, debitedLeg, hRS_eq, ite_eq_right hNeS']
      rw [h.2.2.1] at hrb
      have : 0 < (H.LS.rawBasis - H.qty).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ H.leS]
        have := UInt64.lt_iff_toNat_lt.mp hLtS
        omega
      rw [← hrb] at this
      simp at this)
    rw [hKeep, hS7_eq, hS6]
    simp [reducedLeg, debitedLeg, hRS_eq, ite_eq_right hNeS']

private theorem stack_writeU64_memStackOr {s : SvmState} {addr v : UInt64}
    (hNw : addr.toNat + 8 ≤ 2 ^ 64) (hHi : addr.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    MemStackOr s (s.writeU64 addr v) (fun _ => False) := by
  intro x hx
  have hgt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  exact mem_writeU64_outside_span s addr x v hNw (fun hIn => Nat.not_le_of_lt (Nat.lt_of_lt_of_le hIn.2 hHi) hgt)

private theorem stack_writeU8_memStackOr {s : SvmState} {addr : UInt64} {v : UInt8}
    (hHi : addr.toNat < STACK_MEM_HI.toNat) :
    MemStackOr s (s.writeU8 addr v) (fun _ => False) := by
  intro x hx
  have hgt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  have hne : x ≠ addr := fun e => by
    rw [e] at hgt
    exact Nat.not_le_of_lt hHi hgt
  exact mem_writeU8_ne s addr x v hne

theorem tradeNettedCore_reducing_multi_exists {d m pBuyer pSeller args : Ptr}
    (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    (H : MultiNettedHyps d m pBuyer pSeller args s) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pSeller H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pSeller H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pBuyer H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer H.slotS)).rawBasis = H.LS.rawBasis - H.qty) := by
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leL)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leS)
  have hCapB : legCloseCapU64 m pBuyer H.M.marketId SIDE_SHORT s = .ok H.LS.rawBasis s :=
    legCloseCapU64_noAdl_ok H.hiS H.cS SIDE_SHORT (Or.inr rfl) H.findS H.sideS hRawS
      (by simpa [show ¬ SIDE_SHORT = SIDE_LONG by decide] using H.noAdlS)
      (by simpa [show ¬ SIDE_SHORT = SIDE_LONG by decide] using H.mktS)
  have hCapS : legCloseCapU64 m pSeller H.M.marketId SIDE_LONG s = .ok H.LL.rawBasis s :=
    legCloseCapU64_noAdl_ok H.hiL H.cL SIDE_LONG (Or.inl rfl) H.findL H.sideL hRawL
      (by simpa using H.noAdlL) (by simpa using H.mktL)
  have hMin : H.qty ≤ (if H.LS.rawBasis < H.LL.rawBasis then H.LS.rawBasis else H.LL.rawBasis) := by
    by_cases h : H.LS.rawBasis < H.LL.rawBasis
    · simp only [h, ↓reduceIte]
      exact H.leS
    · simp only [h, ↓reduceIte]
      exact H.leL
  have hCBoth : (if H.qty < (if H.LS.rawBasis < H.LL.rawBasis then H.LS.rawBasis else H.LL.rawBasis)
      then H.qty else (if H.LS.rawBasis < H.LL.rawBasis then H.LS.rawBasis else H.LL.rawBasis)) = H.qty := by
    by_cases h : H.qty < (if H.LS.rawBasis < H.LL.rawBasis then H.LS.rawBasis else H.LL.rawBasis)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact UInt64.le_antisymm (UInt64.not_lt.mp h) hMin
  have hCBothPos : decide (H.qty > 0) = true := hQpos
  have h40_al : ((TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hAllocExec := fwd_stackAlloc TradeArgs.size s (by
    rw [h40_al, h40n]
    exact H.room.mono (by omega))
  rw [h40_al] at hAllocExec
  let subArgs := s.stackSp - 40
  let s1 := { s with stackSp := subArgs }
  have hAlloc : stackAlloc TradeArgs.size s = .ok subArgs s1 := hAllocExec.run
  have hSp1 : s1.stackSp = subArgs := rfl
  have hSpNat : subArgs.toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by
      have := H.room.1
      rw [h40n]
      omega), h40n]
  have hRoom1 : MathSpecs.StackRoom s1 576 := by
    have := H.room.1
    have := H.room.2
    exact ⟨by
      rw [hSpNat]
      omega, by
      rw [hSpNat]
      omega⟩
  have hAlign1 : s1.stackSp.toNat % 8 = 0 := by
    rw [hSpNat]
    have := H.align
    have := H.room.1
    omega
  have hNoWrapSub : subArgs.toNat + 40 ≤ 2 ^ 64 := by
    have := H.room.1
    have := H.room.2
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega
  have hSubHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := H.room.1
    have := H.room.2
    rw [hSpNat]
    omega
  have h0_off : TradeArgs.mktKeyOff = 0 := rfl
  have h8_off : TradeArgs.modeOff = 8 := rfl
  have h9_off : TradeArgs.allowWideCloseOff = 9 := rfl
  have h16_off : TradeArgs.qtyOff = 16 := rfl
  have h24_off : TradeArgs.execPriceOff = 24 := rfl
  have h32_off : TradeArgs.freshCtxOff = 32 := rfl
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h9n : (9 : UInt64).toNat = 9 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨s2, s3, s4, s5, s6, s7, hStep1, hStep2, hStep3, hStep4, hStep5, hStep6,
      hMem17, hBel17, hSp7, hSlot7, hRdMk, hRdMd, hRdAw, hRdQy, hRdPx, hRdFc⟩ :
      ∃ t2 t3 t4 t5 t6 t7 : SvmState,
        TradeArgs.set_mktKey subArgs H.mktKey s1 = .ok () t2 ∧
        TradeArgs.set_execPrice subArgs H.execPrice t2 = .ok () t3 ∧
        TradeArgs.set_freshCtx subArgs H.freshCtx t3 = .ok () t4 ∧
        TradeArgs.set_mode subArgs 1 t4 = .ok () t5 ∧
        TradeArgs.set_allowWideClose subArgs H.allowWide t5 = .ok () t6 ∧
        TradeArgs.set_qty subArgs H.qty t6 = .ok () t7 ∧
        MemStackOr s1 t7 (fun _ => False) ∧
        HandlerAuto.MemBelowBoundOr s.stackSp.toNat s1 t7 (fun _ => False) ∧
        t7.stackSp = s1.stackSp ∧ t7.slot = s.slot ∧
        t7.readU64 (subArgs + TradeArgs.mktKeyOff) = H.mktKey ∧
        t7.readU8 (subArgs + TradeArgs.modeOff) = 1 ∧
        t7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = H.allowWide ∧
        t7.readU64 (subArgs + TradeArgs.qtyOff) = H.qty ∧
        t7.readU64 (subArgs + TradeArgs.execPriceOff) = H.execPrice ∧
        t7.readU64 (subArgs + TradeArgs.freshCtxOff) = H.freshCtx := by
    let s2 := s1.writeU64 (subArgs + 0) H.mktKey
    let s3 := s2.writeU64 (subArgs + 24) H.execPrice
    let s4 := s3.writeU64 (subArgs + 32) H.freshCtx
    let s5 := s4.writeU8 (subArgs + 8) 1
    let s6 := s5.writeU8 (subArgs + 9) H.allowWide
    let s7 := s6.writeU64 (subArgs + 16) H.qty
    have hW12 : MemStackOr s1 s2 (fun _ => False) := stack_writeU64_memStackOr
      (by
        rw [u64_add_0]
        omega)
      (by
        rw [u64_add_0]
        omega)
    have hW23 : MemStackOr s2 s3 (fun _ => False) := stack_writeU64_memStackOr
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h24n]
          omega), h24n]
        omega)
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h24n]
          omega), h24n]
        omega)
    have hW34 : MemStackOr s3 s4 (fun _ => False) := stack_writeU64_memStackOr
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h32n]
          omega), h32n]
        omega)
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h32n]
          omega), h32n]
        omega)
    have hW45 : MemStackOr s4 s5 (fun _ => False) := stack_writeU8_memStackOr (by
      rw [u64_add_toNat_noWrap (by
        rw [h8n]
        omega), h8n]
      omega)
    have hW56 : MemStackOr s5 s6 (fun _ => False) := stack_writeU8_memStackOr (by
      rw [u64_add_toNat_noWrap (by
        rw [h9n]
        omega), h9n]
      omega)
    have hW67 : MemStackOr s6 s7 (fun _ => False) := stack_writeU64_memStackOr
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h16n]
          omega), h16n]
        omega)
      (by
        rw [u64_add_toNat_noWrap (by
          rw [h16n]
          omega), h16n]
        omega)
    have hSubSp : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
      have := H.room.1
      omega
    have hB12 := below_writeU64_at (s := s1) (a := subArgs) (c := 0) (v := H.mktKey) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB23 := below_writeU64_at (s := s2) (a := subArgs) (c := 24) (v := H.execPrice) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB34 := below_writeU64_at (s := s3) (a := subArgs) (c := 32) (v := H.freshCtx) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB45 := below_writeU8_at (s := s4) (a := subArgs) (c := 8) (v := 1) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB56 := below_writeU8_at (s := s5) (a := subArgs) (c := 9) (v := H.allowWide) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    have hB67 := below_writeU64_at (s := s6) (a := subArgs) (c := 16) (v := H.qty) (b := s.stackSp.toNat)
      (by decide) hSubSp hNoWrapSub
    refine ⟨s2, s3, s4, s5, s6, s7, rfl, rfl, rfl, rfl, rfl, rfl,
      ((((hW12.trans_same hW23).trans_same hW34).trans_same hW45).trans_same hW56).trans_same hW67,
      ((((hB12.trans_same hB23).trans_same hB34).trans_same hB45).trans_same hB56).trans_same hB67,
      rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU64 (subArgs + 0) = H.mktKey
      rw [readU64_writeU64_field_disj s6 subArgs 0 16 H.qty (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h16n]
          omega)]
      rw [readU64_writeU8_field_disj s5 subArgs 0 9 H.allowWide (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h9n]
          omega)]
      rw [readU64_writeU8_field_disj s4 subArgs 0 8 1 (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h8n]
          omega)]
      rw [readU64_writeU64_field_disj s3 subArgs 0 32 H.freshCtx (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h32n]
          omega)]
      rw [readU64_writeU64_field_disj s2 subArgs 0 24 H.execPrice (by decide)
        (by
          rw [h0n]
          omega)
        (by
          rw [h24n]
          omega)]
      exact SvmState.readU64_writeU64_same _ _ _
    · rw [h8_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU8 (subArgs + 8) = 1
      rw [readU8_writeU64_field_disj s6 subArgs 8 16 H.qty (by decide)
        (by
          rw [h8n]
          omega)
        (by
          rw [h16n]
          omega)]
      have hNe89 : subArgs + 8 ≠ subArgs + 9 := fun e => by
        have ha : (subArgs + 8).toNat = subArgs.toNat + 8 := u64_add_toNat_noWrap (by
          rw [h8n]
          omega)
        have hb : (subArgs + 9).toNat = subArgs.toNat + 9 := u64_add_toNat_noWrap (by
          rw [h9n]
          omega)
        have e' := congrArg UInt64.toNat e
        rw [ha, hb] at e'
        omega
      change (s5.writeU8 (subArgs + 9) H.allowWide).mem (subArgs + 8) = 1
      rw [mem_writeU8_ne s5 (subArgs + 9) (subArgs + 8) H.allowWide hNe89]
      exact mem_writeU8_same s4 (subArgs + 8) 1
    · rw [h9_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU8 (subArgs + 9) = H.allowWide
      rw [readU8_writeU64_field_disj s6 subArgs 9 16 H.qty (by decide)
        (by
          rw [h9n]
          omega)
        (by
          rw [h16n]
          omega)]
      exact mem_writeU8_same s5 (subArgs + 9) H.allowWide
    · exact SvmState.readU64_writeU64_same _ _ _
    · rw [h24_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU64 (subArgs + 24) = H.execPrice
      rw [readU64_writeU64_field_disj s6 subArgs 24 16 H.qty (by decide)
        (by
          rw [h24n]
          omega)
        (by
          rw [h16n]
          omega)]
      rw [readU64_writeU8_field_disj s5 subArgs 24 9 H.allowWide (by decide)
        (by
          rw [h24n]
          omega)
        (by
          rw [h9n]
          omega)]
      rw [readU64_writeU8_field_disj s4 subArgs 24 8 1 (by decide)
        (by
          rw [h24n]
          omega)
        (by
          rw [h8n]
          omega)]
      rw [readU64_writeU64_field_disj s3 subArgs 24 32 H.freshCtx (by decide)
        (by
          rw [h24n]
          omega)
        (by
          rw [h32n]
          omega)]
      exact SvmState.readU64_writeU64_same _ _ _
    · rw [h32_off]
      change (s6.writeU64 (subArgs + 16) H.qty).readU64 (subArgs + 32) = H.freshCtx
      rw [readU64_writeU64_field_disj s6 subArgs 32 16 H.qty (by decide)
        (by
          rw [h32n]
          omega)
        (by
          rw [h16n]
          omega)]
      rw [readU64_writeU8_field_disj s5 subArgs 32 9 H.allowWide (by decide)
        (by
          rw [h32n]
          omega)
        (by
          rw [h9n]
          omega)]
      rw [readU64_writeU8_field_disj s4 subArgs 32 8 1 (by decide)
        (by
          rw [h32n]
          omega)
        (by
          rw [h8n]
          omega)]
      exact SvmState.readU64_writeU64_same _ _ _
  have hMem01 : MemStackOr s s1 (fun _ => False) := fun _ _ => rfl
  have hMem07 : MemStackOr s s7 (fun _ => False) := hMem01.trans_same hMem17
  have hMemB07 : HandlerAuto.MemBelowSpOr s s7 (QuadWall d m pSeller pBuyer) :=
    (HandlerAuto.MemBelowBoundOr.weaken (fun _ h => h.elim) (show HandlerAuto.MemBelowBoundOr s.stackSp.toNat s s1
      (fun _ => False) from fun _ _ => rfl)).trans_same (hBel17.weaken (fun _ h => h.elim))
  have hSp7le : s7.stackSp.toNat ≤ s.stackSp.toNat := by
    rw [hSp7, hSp1, hSpNat]
    omega
  have cL7_0 := H.cL.stackOnly fL hMem07
  have cL7 : Ctx s7 s7 d m pSeller (legPtrAt pSeller H.slotL) H.D H.M H.HL H.LL :=
    ⟨cL7_0.rd, cL7_0.rm, cL7_0.rh, cL7_0.rl, MemStackOr.refl _ _⟩
  have cS7_0 := H.cS.stackOnly fS hMem07
  have cS7 : Ctx s7 s7 d m pBuyer (legPtrAt pBuyer H.slotS) H.D H.M H.HS H.LS :=
    ⟨cS7_0.rd, cS7_0.rm, cS7_0.rh, cS7_0.rl, MemStackOr.refl _ _⟩
  have hMk7 : readPubkey s7 H.mktKey = readPubkey s H.mktKey := by
    have eq := hMem07.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
    rw [u64_add_0] at eq
    exact eq
  let hSub : MultiMode1Hyps d m pSeller pBuyer subArgs s7 :=
    { D := H.D
      M := H.M
      HL := H.HL
      HS := H.HS
      LL := H.LL
      LS := H.LS
      slotL := H.slotL
      slotS := H.slotS
      mktKey := H.mktKey
      qty := H.qty
      execPrice := H.execPrice
      freshCtx := H.freshCtx
      allowWide := H.allowWide
      hiL := H.hiL
      hiS := H.hiS
      room := ⟨by
        rw [hSp7]
        exact hRoom1.1, by
        rw [hSp7]
        exact hRoom1.2⟩
      align := by
        rw [hSp7]
        exact hAlign1
      modeRead := fun _ => hRdMd
      argsRead := ⟨hRdMk, hRdAw, hRdQy, hRdPx, hRdFc⟩
      cL := cL7
      cS := cS7
      statusOk := H.statusOk
      findL := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
        hMem07 x (fun hF => hF.elim (fun hlt => absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id))
        H.findL
      findS := findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
        hMem07 x (fun hF => hF.elim (fun hlt => absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id))
        H.findS
      mktKeyL := by rw [hMk7, H.mktKeyL]
      mktKeyS := by rw [hMk7, H.mktKeyS]
      mktKeyValid := H.mktKeyValid
      mktKeyNotStack := H.mktKeyNotStack
      actL := H.actL
      actS := H.actS
      sideL := H.sideL
      sideS := H.sideS
      entryL := H.entryL
      entryS := H.entryS
      pnlL := H.pnlL
      pnlS := H.pnlS
      noAdlL := H.noAdlL
      noAdlS := H.noAdlS
      qtyPos := H.qtyPos
      leL := H.leL
      leS := H.leS
      mktL := H.mktL
      mktS := H.mktS
      cntL := H.cntL
      cntS := H.cntS
      fitsSettleL := H.fitsSettleL
      fitsSettleS := H.fitsSettleS
      fullMmL := hSlot7 ▸ H.fullMmL
      fullImL := hSlot7 ▸ H.fullImL
      fullMmS := hSlot7 ▸ H.fullMmS
      fullImS := hSlot7 ▸ H.fullImS
      fitsRedL := hSlot7 ▸ H.fitsRedL
      fitsRedS := hSlot7 ▸ H.fitsRedS
      clampOk := H.clampOk
      sprBound := H.sprBound
      payS := hSlot7 ▸ H.payS
      recvL := hSlot7 ▸ H.recvL
      payL := hSlot7 ▸ H.payL
      recvS := hSlot7 ▸ H.recvS
      freshNz := H.freshNz
      multiGateL := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
        have hg := H.multiGateL h0 hCmp t (Below.trans ⟨hMemB07, hSp7le⟩ hMemT)
        rw [hSlot7] at hPt hLt ⊢
        apply hg hPt hLt hMt
        intro j hj hNe
        exact (hSib j hj hNe).trans
          (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hMem07 (fun _ _ hf => hf))
      multiGateS := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
        have hg := H.multiGateS h0 hCmp t (Below.trans ⟨hMemB07, hSp7le⟩ hMemT)
        rw [hSlot7] at hPt hLt ⊢
        apply hg hPt hLt hMt
        intro j hj hNe
        exact (hSib j hj hNe).trans
          (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem07 (fun _ _ hf => hf)) }
  obtain ⟨sPost, hCoreRun, hWallPost, hPostM, hPostL0, hPostL1, hPostS0, hPostS1⟩ :=
    tradeCore_mode1_multi_exists qf hSub
  have hGt0 : H.qty > 0 := UInt64.lt_iff_toNat_lt.mpr H.qtyPos
  have hRemZero : ¬ (H.qty - H.qty > 0) := by
    rw [UInt64.sub_self]
    decide
  have hRunNetted : tradeNettedCore d m pBuyer pSeller args s = .ok () sPost := by
    unfold tradeNettedCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      unfold TradeArgs.get_mktKey loadU64 rawLoadU64
      rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
      simp [hMk]) ?_
    refine bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
      unfold TradeArgs.get_allowWideClose loadU8 rawLoadU8
      simp [hAw]) ?_
    refine bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
      unfold TradeArgs.get_qty loadU64 rawLoadU64
      simp [hQy]) ?_
    refine bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
      unfold TradeArgs.get_execPrice loadU64 rawLoadU64
      simp [hPx]) ?_
    refine bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
      unfold TradeArgs.get_freshCtx loadU64 rawLoadU64
      simp [hFc]) ?_
    refine bind_step (guard hQpos) ?_
    refine bind_step (fieldRun Market.marketId H.cL.rm) ?_
    refine bind_step hCapB ?_
    refine bind_step hCapS ?_
    rw [hCBoth]
    refine bind_step hAlloc ?_
    refine bind_step hStep1 ?_
    refine bind_step hStep2 ?_
    refine bind_step hStep3 ?_
    simp only [hGt0, ↓reduceIte]
    refine bind_step hStep4 ?_
    refine bind_step hStep5 ?_
    refine bind_step hStep6 ?_
    refine bind_step hCoreRun ?_
    simp only [hRemZero, ↓reduceIte]
    rfl
  exact ⟨sPost, hRunNetted, (MemStackOr.weaken (fun _ h => h.elim) hMem07).trans_same hWallPost,
    hPostM, hPostL0, hPostL1, hPostS0, hPostS1⟩



/-- Exact stack serialization before the matcher syscall. -/
def matcherCpiWire (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr)
    (packedMeta : UInt64) : SolanaM (Ptr × Ptr × UInt64) := do
  let nInfos := packedMeta &&& 3
  let reqLen := packedMeta >>> 8
  let buf   ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 88
  writeMeta metas matcherCtx 1 0
  writeAccountInfo infos matcherCtx
  if nInfos >= 2 then
    writeMeta (metas + 16) extraAcc 0 0
    writeAccountInfo (infos + 56) extraAcc
  if nInfos == 3 then
    writeMeta (metas + 32) lpPfl 0 0
    writeAccountInfo (infos + 112) lpPfl
  writeInstruction buf (AccountView.keyPtr matcherProg) metas nInfos reqPtr reqLen
  pure (buf, infos, nInfos)

/-- Values carried across the actual matcher CPI in op 23. -/
structure MatcherFront where
  dData : Ptr
  takerData : Ptr
  lpData : Ptr
  mcData : Ptr
  reqSeq : UInt64
  n : UInt64
  k : UInt64
  ixPtr : Ptr
  progId : Ptr
  mktArr : Ptr
  afterMkts : Ptr
  ctxBuf : Ptr
  wire : Ptr × Ptr × UInt64

/-- Compiled op 23 prefix, ending immediately before its external syscall. -/
def matcherFront (input : Ptr) : SolanaM MatcherFront := do
  let (n, _, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 20) Err.invalidInstructionData
  let k8 ← loadU8 ix.ptr 1
  let k := k8.toUInt64
  SolanaM.require (k >= 1 && k <= MAX_LEGS) PErr.invalidParams
  SolanaM.require (n >= 6 + k) Err.notEnoughAccountKeys
  SolanaM.require (ix.len >= 2 + k * 18) Err.invalidInstructionData

  let (dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, _, _) ←
    TradeWithMatcherPrefixAccs.unpack input
  let mkt0 ← AccountView.nextCursor matcherCtx
  requireSigner takerOwner
  requireWritable dex
  requireWritable takerPfl
  requireWritable lpPfl
  requireWritable matcherCtx
  requireKeyNe (AccountView.keyPtr takerPfl) (AccountView.keyPtr lpPfl) PErr.aliasedAccounts
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic takerPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  checkOwnedMagic lpPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

  let dData     := AccountView.dataPtr dex
  let takerData := AccountView.dataPtr takerPfl
  let lpData    := AccountView.dataPtr lpPfl
  PortfolioHeader.require_dex takerData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex lpData    (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_owner takerData (AccountView.keyPtr takerOwner) PErr.ownerMismatch

  -- Pin LP-authorized `matcherCtx` owned by executable external `matcherProg != progId`!
  SolanaM.require (!(← pubkeyIsZero (PortfolioHeader.ptr_matcherCtx lpData))) PErr.invalidMatcher
  PortfolioHeader.require_matcherCtx lpData (AccountView.keyPtr matcherCtx) PErr.invalidMatcher
  SolanaM.require (← AccountView.isExecutable matcherProg) PErr.invalidMatcher
  requireKeyNe (AccountView.keyPtr matcherProg) progId PErr.invalidMatcher
  requireKeyEq (AccountView.ownerPtr matcherCtx) (AccountView.keyPtr matcherProg) PErr.invalidMatcher
  SolanaM.require ((← AccountView.dataLen matcherCtx) >= 16 + k * 16) PErr.invalidMatcher

  let mcData  := AccountView.dataPtr matcherCtx
  let preSeq  ← MatcherRetHeader.get_seq mcData
  let reqSeq  := preSeq + 1
  let curSlot ← Core.Kernels.getClockSlot

  let mktArr  ← stackAlloc 64
  let reqBuf  ← stackAlloc 416
  let ctxBuf  ← stackAlloc 56
  storeU8  reqBuf 0  2
  storeU8  reqBuf 1  k8
  storeU64 reqBuf 8  (← PortfolioHeader.get_capital lpData)
  storeU64 reqBuf 16 curSlot
  storeU64 reqBuf 24 reqSeq
  storeU64 ctxBuf 0  (AccountView.keyPtr dex)
  storeU64 ctxBuf 8  progId
  storeU64 ctxBuf 16 ix.ptr
  storeU64 ctxBuf 24 mktArr
  storeU64 ctxBuf 32 reqBuf
  storeU64 ctxBuf 40 k
  storeU64 ctxBuf 48 curSlot

  let afterMkts ← _root_.Percolator.Core.TradeAndLiqOps.prepMatcherOffersLoop mkt0 ctxBuf 0
  let reqLen := 32 + k * 48
  let wire ← if n >= 7 + k then do
      SolanaM.require (← isNonDupAcc afterMkts) PErr.aliasedAccounts
      matcherCpiWire matcherProg matcherCtx afterMkts lpPfl reqBuf ((reqLen <<< 8) ||| 3)
    else matcherCpiWire matcherProg matcherCtx 0 0 reqBuf ((reqLen <<< 8) ||| 1)
  pure ⟨dData, takerData, lpData, mcData, reqSeq, n, k, ix.ptr, progId, mktArr, afterMkts, ctxBuf, wire⟩

/-- The stack-backed freshness context and argument buffer allocated after matcher validation. -/
def matcherBackSetup (f : MatcherFront) : SolanaM Unit := do
  let trailCnt := if f.n > 6 + f.k then f.n - (6 + f.k) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0  f.progId
  storeU64 freshCtx 8  f.mktArr
  storeU64 freshCtx 16 f.k
  storeU64 freshCtx 24 f.afterMkts
  storeU64 freshCtx 32 trailCnt
  let argsBuf ← stackAlloc 40
  storeU64 argsBuf 32 freshCtx
  storeU64 f.ctxBuf 0  f.ixPtr
  storeU64 f.ctxBuf 8  f.mktArr
  storeU64 f.ctxBuf 16 f.mcData
  storeU64 f.ctxBuf 24 f.k
  storeU64 f.ctxBuf 32 argsBuf

/-- Setup writes the freshness pointer into the newly allocated argument buffer. -/
theorem matcherBackSetup_fresh {f : MatcherFront} {s t : SvmState}
    (room : StackRoom s 80) (above : s.stackSp.toNat ≤ f.ctxBuf.toNat)
    (ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64)
    (run : matcherBackSetup f s = .ok () t) :
    t.readU64 ((s.stackSp - 40 - 40) + 32) = s.stackSp - 40 := by
  have lo := room.1
  have hi := room.2
  have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have le40 : (40 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by
    change 40 ≤ s.stackSp.toNat
    omega)
  have sub40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ le40
  have leNext : (40 : UInt64) ≤ s.stackSp - 40 := UInt64.le_iff_toNat_le.mpr (by
    change 40 ≤ (s.stackSp - 40).toNat
    rw [sub40]
    omega)
  have sub80 : (s.stackSp - 40 - 40).toNat = s.stackSp.toNat - 80 := by
    rw [UInt64.toNat_sub_of_le _ _ leNext, sub40]
    change s.stackSp.toNat - 40 - 40 = s.stackSp.toNat - 80
    omega
  have nw : (s.stackSp - 40 - 40).toNat + (32 : UInt64).toNat < 2 ^ 64 := by
    change (s.stackSp - 40 - 40).toNat + 32 < 2 ^ 64
    rw [sub80]
    omega
  have addr : ((s.stackSp - 40 - 40) + 32).toNat = s.stackSp.toNat - 80 + 32 := by
    rw [u64_add_toNat_noWrap nw, sub80]
    rfl
  have away (u : SvmState) (off : UInt64) (v : UInt64) (small : off.toNat + 8 ≤ 40) :
      (u.writeU64 (f.ctxBuf + off) v).readU64 ((s.stackSp - 40 - 40) + 32) =
        u.readU64 ((s.stackSp - 40 - 40) + 32) := by
    have add : (f.ctxBuf + off).toNat = f.ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    apply readU64_writeU64_disjoint_span
    · rw [add]
      omega
    · rw [addr]
      have := room.1
      have := room.2
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega
    · right
      rw [addr, add]
      have := room.1
      change s.stackSp.toNat - 80 + 32 + 8 ≤ f.ctxBuf.toNat + off.toNat
      omega
  unfold matcherBackSetup at run
  svm_symexec run
  subst_vars
  rw [away _ 32 _ (by decide), away _ 24 _ (by decide), away _ 16 _ (by decide),
    away _ 8 _ (by decide), away _ 0 _ (by decide)]
  exact SvmState.readU64_writeU64_same _ _ _

/-- The five disjoint stores initialize the freshness record exactly. -/
theorem matcherFreshStores_words (f : MatcherFront) (s : SvmState) (base : Ptr)
    (fits : base.toNat + 40 ≤ 2 ^ 64) :
    let u := ((((s.writeU64 (base + 0) f.progId).writeU64 (base + 8) f.mktArr).writeU64
      (base + 16) f.k).writeU64 (base + 24) f.afterMkts).writeU64 (base + 32)
        (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)
    u.readU64 (base + 0) = f.progId ∧ u.readU64 (base + 8) = f.mktArr ∧
      u.readU64 (base + 16) = f.k ∧ u.readU64 (base + 24) = f.afterMkts ∧
      u.readU64 (base + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [readU64_writeU64_field_disj _ base 0 32 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    rw [readU64_writeU64_field_disj _ base 0 24 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    rw [readU64_writeU64_field_disj _ base 0 16 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    rw [readU64_writeU64_field_disj _ base 0 8 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  ·
    rw [readU64_writeU64_field_disj _ base 8 32 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    rw [readU64_writeU64_field_disj _ base 8 24 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    rw [readU64_writeU64_field_disj _ base 8 16 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  ·
    rw [readU64_writeU64_field_disj _ base 16 32 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    rw [readU64_writeU64_field_disj _ base 16 24 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  ·
    rw [readU64_writeU64_field_disj _ base 24 32 _ (by decide)
      (by simp only [UInt64.reduceToNat]
          omega)
      (by simp only [UInt64.reduceToNat]
          omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  ·
    exact SvmState.readU64_writeU64_same _ _ _

/-- The two allocations leave the initialized freshness words above the loop stack. -/
theorem matcherBackSetup_initialized {f : MatcherFront} {s t : SvmState}
    (room : StackRoom s 80) (above : s.stackSp.toNat ≤ f.ctxBuf.toNat)
    (ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64)
    (arrayAbove : s.stackSp.toNat ≤ f.mktArr.toNat)
    (arrayCtx : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat)
    (run : matcherBackSetup f s = .ok () t) :
    t.stackSp.toNat ≤ (s.stackSp - 40).toNat ∧
    HandlerAuto.MemBelowBoundOr f.mktArr.toNat s t (fun _ => False) ∧
    (t.readU64 ((s.stackSp - 40) + 0) = f.progId ∧
      t.readU64 ((s.stackSp - 40) + 8) = f.mktArr ∧
      t.readU64 ((s.stackSp - 40) + 16) = f.k ∧
      t.readU64 ((s.stackSp - 40) + 24) = f.afterMkts ∧
      t.readU64 ((s.stackSp - 40) + 32) =
        (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) := by
  have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have sub40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ s.stackSp.toNat
      have := room.1
      omega))
  have sub80 : (s.stackSp - 40 - 40).toNat = s.stackSp.toNat - 80 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ (s.stackSp - 40).toNat
      have := room.1
      omega)), sub40]
    change s.stackSp.toNat - 40 - 40 = s.stackSp.toNat - 80
    omega
  have freshHi : (s.stackSp - 40).toNat + 40 ≤ 2 ^ 64 := by
    have := room.2
    omega
  have argsHi : (s.stackSp - 40 - 40).toNat + 40 ≤ 2 ^ 64 := by
    omega
  have away (u : SvmState) (a b : Ptr) (v : UInt64)
      (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
      (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
      (u.writeU64 a v).readU64 b = u.readU64 b :=
    readU64_writeU64_disjoint_span u a b v ha hb hd
  have addFresh (off : UInt64) (h : off.toNat + 8 ≤ 40) :
      ((s.stackSp - 40) + off).toNat = s.stackSp.toNat - 40 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), sub40]
  have addArgs : ((s.stackSp - 40 - 40) + 32).toNat = s.stackSp.toNat - 80 + 32 := by
    rw [u64_add_toNat_noWrap (by
      change (s.stackSp - 40 - 40).toNat + 32 < 2 ^ 64
      omega), sub80]
    rfl
  have addCtx (off : UInt64) (h : off.toNat + 8 ≤ 40) :
      (f.ctxBuf + off).toNat = f.ctxBuf.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have awayCtx (u : SvmState) (offR offW v : UInt64)
      (hr : offR.toNat + 8 ≤ 40) (hw : offW.toNat + 8 ≤ 40) :
      (u.writeU64 (f.ctxBuf + offW) v).readU64 ((s.stackSp - 40) + offR) =
        u.readU64 ((s.stackSp - 40) + offR) := by
    apply away
    · rw [addCtx _ hw]
      omega
    · rw [addFresh _ hr]
      omega
    · right
      rw [addCtx _ hw, addFresh _ hr]
      have := room.1
      omega
  have awayArgs (u : SvmState) (off : UInt64) (v : UInt64) (hr : off.toNat + 8 ≤ 40) :
      (u.writeU64 ((s.stackSp - 40 - 40) + 32) v).readU64 ((s.stackSp - 40) + off) =
        u.readU64 ((s.stackSp - 40) + off) := by
    apply away
    · rw [addArgs]
      omega
    · rw [addFresh _ hr]
      omega
    · left
      rw [addArgs, addFresh _ hr]
      have := room.1
      omega
  have readStack (u : SvmState) (stackPtr a : Ptr) :
      (SymExec.withStackSp u stackPtr).readU64 a = u.readU64 a := rfl
  unfold matcherBackSetup at run
  svm_symexec run
  subst_vars
  simp only [writeU64_stackSp, SymExec.withStackSp_stackSp] at hframe halloc_1 ⊢
  refine ⟨?_, ?_, ?_⟩
  · change (s.stackSp - 40 - 40).toNat ≤ (s.stackSp - 40).toNat
    omega
  · intro x hx
    apply hframe.mem x
    intro h
    rcases h with h | h
    · exact hx (Or.inl (Nat.lt_of_lt_of_le h arrayAbove))
    · have lo : f.mktArr.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h => hx (Or.inl h))
      have af0 := addFresh 0 (by decide)
      have af8 := addFresh 8 (by decide)
      have af16 := addFresh 16 (by decide)
      have af24 := addFresh 24 (by decide)
      have af32 := addFresh 32 (by decide)
      have ac0 := addCtx 0 (by decide)
      have ac8 := addCtx 8 (by decide)
      have ac16 := addCtx 16 (by decide)
      have ac24 := addCtx 24 (by decide)
      have ac32 := addCtx 32 (by decide)
      simp only [UInt64.reduceToNat] at *
      rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      all_goals
        rw [SymExec.WSpan.iff_inSpanNat (by omega)] at h
        simp only [inSpanNat] at h
        omega
  · have words := matcherFreshStores_words f (SymExec.withStackSp s (s.stackSp - 40))
      (s.stackSp - 40) freshHi
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [awayCtx _ _ 32 _ (by decide) (by decide), awayCtx _ _ 24 _ (by decide) (by decide),
        awayCtx _ _ 16 _ (by decide) (by decide), awayCtx _ _ 8 _ (by decide) (by decide),
        awayCtx _ _ 0 _ (by decide) (by decide), awayArgs _ _ _ (by decide), readStack]
    · exact words.1
    · exact words.2.1
    · exact words.2.2.1
    · exact words.2.2.2.1
    · exact words.2.2.2.2

theorem cpiCallMatcher_factor (program context extra lp req : Ptr) (packed : UInt64) :
    cpiCallMatcher program context extra lp req packed = (do
      let wire ← matcherCpiWire program context extra lp req packed
      let rc ← sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0
      SolanaM.require (rc == 0) rc) := by
  simp only [cpiCallMatcher, matcherCpiWire, bind_assoc, TypedLiqPhases.ite_bind_solana, pure_bind]

/-- Source-level factorization retains the actual compiled op 23 entry point. -/
theorem handleTradeWithMatcher_factor (input : Ptr) :
    handleTradeWithMatcher input = (do
      let f ← matcherFront input
      let rc ← sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0
      SolanaM.require (rc == 0) rc
      validateMatcherHeader f.mcData f.reqSeq
      matcherBackSetup f
      settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0) := by
  simp only [matcherFront, bind_assoc]
  unfold handleTradeWithMatcher
  simp only [cpiCallMatcher_factor, matcherBackSetup, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana]

/-- Read-only offer decoding, before validating the response or writing trade arguments. -/
structure MatcherOffer where
  k : UInt64
  ixPtr : Ptr
  mktArr : Ptr
  mcData : Ptr
  argsBuf : Ptr
  mkt : AccountView
  mode : UInt8
  takerIsLong : UInt8
  maxQty : UInt64
  limitPrice : UInt64

def matcherOfferRead (ctx : Ptr) (i : UInt64) : SolanaM MatcherOffer := do
  let k ← loadU64 ctx 24
  let ixPtr ← loadU64 ctx 0
  let mktArr ← loadU64 ctx 8
  let mcData ← loadU64 ctx 16
  let argsBuf ← loadU64 ctx 32
  let mkt ← loadU64 mktArr (i * 8)
  let ixOff := 2 + i * 18
  let mode ← loadU8 ixPtr ixOff
  let takerIsLong ← loadU8 ixPtr (ixOff + 1)
  let maxQty ← loadU64 ixPtr (ixOff + 2)
  let limitPrice ← loadU64 ixPtr (ixOff + 10)
  pure ⟨k, ixPtr, mktArr, mcData, argsBuf, mkt, mode, takerIsLong, maxQty, limitPrice⟩

def matcherOfferWrite (o : MatcherOffer) (px fq : UInt64) : SolanaM Unit := do
  storeU64 o.argsBuf 0 (AccountView.keyPtr o.mkt)
  storeU64 o.argsBuf 8 o.mode.toUInt64
  storeU8 o.argsBuf 9 (if o.limitPrice != 0 then 1 else 0)
  storeU64 o.argsBuf 16 fq
  storeU64 o.argsBuf 24 px

/-- Argument stores determine the response price and fill and preserve the freshness pointer. -/
theorem matcherOfferWrite_facts {o : MatcherOffer} {px fq : UInt64} {s t : SvmState} {bound : Nat}
    (limit : o.limitPrice = 0) (mode : o.mode = 4)
    (fits : o.argsBuf.toNat + 40 ≤ bound) (hi : bound ≤ STACK_MEM_HI.toNat)
    (run : matcherOfferWrite o px fq s = .ok () t) :
    HandlerAuto.MemBelowBoundOr bound s t (fun _ => False) ∧
    t.stackSp = s.stackSp ∧ t.slot = s.slot ∧
    t.readU64 (o.argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr o.mkt ∧
    t.readU8 (o.argsBuf + TradeArgs.allowWideCloseOff) = 0 ∧
    t.readU64 (o.argsBuf + TradeArgs.qtyOff) = fq ∧
    t.readU64 (o.argsBuf + TradeArgs.execPriceOff) = px ∧
    t.readU64 (o.argsBuf + TradeArgs.freshCtxOff) =
      s.readU64 (o.argsBuf + TradeArgs.freshCtxOff) := by
  have nw : o.argsBuf.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans fits hi) (by decide)
  unfold matcherOfferWrite at run
  rw [limit, mode] at run
  simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at run
  svm_symexec run
  subst_vars
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((below_writeU64_at (by decide) fits nw).trans_same
      (below_writeU64_at (by decide) fits nw)).trans_same
      (below_writeU8_at (by decide) fits nw)).trans_same
      (below_writeU64_at (by decide) fits nw)).trans_same
      (below_writeU64_at (by decide) fits nw)
  · simp only [TradeArgs.mktKeyOff]
    rw [readU64_writeU64_field_disj _ o.argsBuf 0 24 px
      (by decide)
      (by change o.argsBuf.toNat + 0 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 24 + 8 ≤ 2 ^ 64
          omega)]
    rw [readU64_writeU64_field_disj _ o.argsBuf 0 16 fq
      (by decide)
      (by change o.argsBuf.toNat + 0 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 16 + 8 ≤ 2 ^ 64
          omega)]
    rw [readU64_writeU8_field_disj _ o.argsBuf 0 9 0
      (by decide)
      (by change o.argsBuf.toNat + 0 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 9 + 1 ≤ 2 ^ 64
          omega)]
    rw [readU64_writeU64_field_disj _ o.argsBuf 0 8 (4 : UInt8).toUInt64
      (by decide)
      (by change o.argsBuf.toNat + 0 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 8 + 8 ≤ 2 ^ 64
          omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [TradeArgs.allowWideCloseOff]
    rw [readU8_writeU64_field_disj _ o.argsBuf 9 24 px
      (by decide)
      (by change o.argsBuf.toNat + 9 + 1 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 24 + 8 ≤ 2 ^ 64
          omega)]
    rw [readU8_writeU64_field_disj _ o.argsBuf 9 16 fq
      (by decide)
      (by change o.argsBuf.toNat + 9 + 1 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 16 + 8 ≤ 2 ^ 64
          omega)]
    exact mem_writeU8_same _ _ _
  · simp only [TradeArgs.qtyOff]
    rw [readU64_writeU64_field_disj _ o.argsBuf 16 24 px
      (by decide)
      (by change o.argsBuf.toNat + 16 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 24 + 8 ≤ 2 ^ 64
          omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [TradeArgs.execPriceOff]
    exact SvmState.readU64_writeU64_same _ _ _
  · simp only [TradeArgs.freshCtxOff]
    rw [readU64_writeU64_field_disj _ o.argsBuf 32 24 px
      (by decide)
      (by change o.argsBuf.toNat + 32 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 24 + 8 ≤ 2 ^ 64
          omega)]
    rw [readU64_writeU64_field_disj _ o.argsBuf 32 16 fq
      (by decide)
      (by change o.argsBuf.toNat + 32 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 16 + 8 ≤ 2 ^ 64
          omega)]
    rw [readU64_writeU8_field_disj _ o.argsBuf 32 9 0
      (by decide)
      (by change o.argsBuf.toNat + 32 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 9 + 1 ≤ 2 ^ 64
          omega)]
    rw [readU64_writeU64_field_disj _ o.argsBuf 32 8 (4 : UInt8).toUInt64
      (by decide)
      (by change o.argsBuf.toNat + 32 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 8 + 8 ≤ 2 ^ 64
          omega)]
    rw [readU64_writeU64_field_disj _ o.argsBuf 32 0 (AccountView.keyPtr o.mkt)
      (by decide)
      (by change o.argsBuf.toNat + 32 + 8 ≤ 2 ^ 64
          omega)
      (by change o.argsBuf.toNat + 0 + 8 ≤ 2 ^ 64
          omega)]

/-- One mode-4 offer composes the response validator, actual argument stores, and Core. -/
theorem settleMatcherOffersLoop_one {d taker lp ctx : Ptr} {s u v : SvmState} {o : MatcherOffer}
    {px fq : UInt64}
    (read : matcherOfferRead ctx 0 s = .ok o s)
    (count : o.k = 1) (mode : o.mode = 4) (side : o.takerIsLong = 1)
    (leg : validateMatcherLeg (o.mcData + 16) o.maxQty o.limitPrice 1 s = .ok (px, fq) s)
    (write : matcherOfferWrite o px fq s = .ok () u)
    (core : tradeNettedCore d (AccountView.dataPtr o.mkt) taker lp o.argsBuf u = .ok () v)
    (tail : v.readU64 (ctx + 24) = 1) :
    settleMatcherOffersLoop d taker lp ctx 0 s = .ok () v := by
  unfold matcherOfferRead at read
  svm_symexec read
  subst o
  dsimp only at count mode side leg write core
  unfold matcherOfferWrite at write
  have next : settleMatcherOffersLoop d taker lp ctx 1 v = .ok () v := by
    rw [settleMatcherOffersLoop]
    simp only [show (1 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte]
    refine bind_step (show loadU64 ctx 24 v = .ok 1 v from
      congrArg (fun x => SvmStep.ok x v) tail) ?_
    simp only [UInt64.lt_irrefl, ↓reduceIte]
    rfl
  rw [settleMatcherOffersLoop]
  simp only [show (0 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte]
  have positive : (0 : UInt64) < s.readU64 (ctx + 24) := by
    rw [count]
    decide
  refine bind_step rfl ?_
  simp only [positive, ↓reduceIte]
  iterate 9 refine bind_step rfl ?_
  simp only [mode, side]
  refine bind_step (by simpa only [show (0 : UInt64) * 16 = 0 from rfl, u64_add_0,
    show ((4 : UInt8) != 1 && (1 : UInt8) != 0 || (4 : UInt8) == 1 && (1 : UInt8) == 0) = true
      from rfl, ↓reduceIte] using leg) ?_
  simpa only [bind_assoc, mode, side, show ((4 : UInt8) == 4) = true from rfl,
    show ((1 : UInt8) != 0) = true from rfl, ↓reduceIte, show (0 : UInt64) + 1 = 1 from rfl] using
    (bind_step (k := fun _ => do
      tradeNettedCore d (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + 0 * 8)))
        taker lp (s.readU64 (ctx + 32))
      settleMatcherOffersLoop d taker lp ctx 1) write (bind_step core next))

/-- The actual syscall's decoded invocation. -/
def matcherInvocation (s : SvmState) (wire : Ptr × Ptr × UInt64) : CpiInvocation :=
  decodeCpiInvocation s.mem wire.1 wire.2.1 wire.2.2 0 0
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges

/-- Agave syscall guards, separated from the compiled matcher computation. -/
structure MatcherCpiReady (s : SvmState) (wire : Ptr × Ptr × UInt64) (proposal : Ptr → UInt8) : Prop where
  ix : wire.1 ≠ 0
  infos : wire.2.2 = 0 ∨ wire.2.1 ≠ 0
  len : wire.2.2 ≤ 255
  privileges : cpiPrivilegesValid s.mem (matcherInvocation s wire) = true
  accounts : cpiAccountInfosValid (matcherInvocation s wire) = true
  baseline : s.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true
  committed : cpiModeOf s (matcherInvocation s wire) = .committed →
    cpiCommittedWritebackOk s.mem proposal (matcherInvocation s wire) = true
  lens : cpiDataLensValid s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos = true
  noWrap : s.txDataAllocated ≤ s.txDataAllocated +
    cpiTotalDataIncrease s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos
  budget : s.txDataAllocated +
    cpiTotalDataIncrease s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos ≤
      MAX_TX_DATA_ALLOC

theorem matcherCpi_exists {s : SvmState} {wire : Ptr × Ptr × UInt64} {proposal : Ptr → UInt8}
    (ready : MatcherCpiReady s wire proposal)
    (call : s.cpiHandler s.mem (matcherInvocation s wire) = (0, proposal)) :
    ∃ t, sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0 s = .ok 0 t := by
  exact ⟨_, ConstructiveCpiFwd.sysInvokeSignedC_succeeds _ _ _ _ _ s _ proposal
    ready.ix ready.infos ready.len rfl ready.privileges ready.accounts ready.baseline call
    ready.committed ready.lens ready.noWrap ready.budget⟩

/-- Derive the bridge from the syscall's real writable-window masking. The compiled matcher
writes the context, while portfolio and market bytes outside that footprint stay unchanged. -/
theorem matcherCpi_writeback_agree {s tM sC : SvmState} {wire : Ptr × Ptr × UInt64}
    {ctx pfl m : Ptr}
    (run : sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0 s = .ok 0 sC)
    (call : s.cpiHandler s.mem (matcherInvocation s wire) = (0, tM.mem))
    (frame : MemStackOr s tM (inSpan ctx AmmOff.size))
    (outside : ∀ x, (inSpan pfl PflOff.size x ∨ inSpan m MktOff.size x ∨
        inSpan (AccountView.keyPtr (pfl - ABI.accDataOffset)) 32 x) →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan ctx AmmOff.size x)
    (window : ∀ off : UInt64, off.toNat < 32 →
      cpiAddrWritable s.mem tM.mem (matcherInvocation s wire) (ctx + off)
        (cpiModeOf s (matcherInvocation s wire)) = true) :
    MatcherCoreAgree ctx ctx pfl m tM sC := by
  obtain ⟨_, _, _, proposal, handler, _, _, _, _, writeback, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s sC run
  change s.cpiHandler s.mem (matcherInvocation s wire) = (0, proposal) at handler
  have eq := (Prod.mk.inj (handler.symm.trans call)).2
  subst proposal
  have preserved (x : Ptr) (hx : inSpan pfl PflOff.size x ∨ inSpan m MktOff.size x ∨
      inSpan (AccountView.keyPtr (pfl - ABI.accDataOffset)) 32 x) : sC.mem x = tM.mem x := by
    obtain ⟨above, disjoint⟩ := outside x hx
    have before := frame x (not_or.mpr ⟨Nat.not_lt.mpr above, disjoint⟩)
    rw [writeback]
    split
    · rfl
    · exact before.symm
  refine ⟨fun x hx => preserved x (Or.inl hx), fun x hx => preserved x (Or.inr (Or.inl hx)),
    fun x hx => preserved x (Or.inr (Or.inr hx)), ?_⟩
  intro off hoff
  change sC.mem (ctx + off) = tM.mem (ctx + off)
  rw [writeback]
  exact ite_eq_left (window off hoff)

/-- Live Oracle AMM input data for a mode-4 reducing quote. -/
structure ReducingMatcher (s : SvmState) where
  ctx : Ptr
  slotPtr : Ptr
  pfl : Ptr
  feed : AccountView
  reqSeq : UInt64
  mid : UInt64
  maxQty : UInt64
  mark : UInt64
  imBps : UInt64
  mmBps : UInt64
  mSlot : UInt64
  nAllowed : UInt64
  takerIsLong : UInt8
  ramping : UInt8
  st : SvmState
  legSlot : UInt64
  feedP : UInt64
  feedC : UInt64
  imMm : mmBps ≤ imBps
  slip : coreMaxSlipNat mark.toNat imBps.toNat mmBps.toNat < mark.toNat
  hyps : QuoteHyps ctx slotPtr pfl feed reqSeq mid maxQty mark (imBps - mmBps) mSlot nAllowed
    4 takerIsLong ramping s st legSlot feedP feedC

def ReducingMatcher.quote {s : SvmState} (q : ReducingMatcher s) : SolanaM Unit :=
  oracleAmmQuoteBody q.ctx q.slotPtr q.pfl q.feed q.reqSeq q.mid q.maxQty q.mark
    (q.imBps - q.mmBps) q.mSlot q.nAllowed 4 q.takerIsLong q.ramping

/-- Execute compiled matcher code as the CPI callback, retaining its exact memory proposal. -/
def oracleQuoteResult (quote : SolanaM Unit) (s : SvmState) : UInt64 × (Ptr → UInt8) :=
  match quote s with
  | .ok () t => (0, t.mem)
  | .err e _ => (e, s.mem)

/-- CPI callback evaluating compiled Oracle AMM code on the supplied caller memory. -/
def oracleMatcherCpiHandler (quote : SolanaM Unit) (seed : SvmState)
    (mem : Ptr → UInt8) (_inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  oracleQuoteResult quote { seed with mem := mem }

/-- The range established by the compiled quote, used only to state pre-CPI capacity. -/
def MatcherQuoteRange (M : Market) (maxQty qty px : UInt64) : Prop :=
  0 < qty.toNat ∧ qty.toNat ≤ maxQty.toNat ∧ 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧
    absDiffNat px.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat

/-- Core data checked before CPI. Financial capacity covers every positive fill up to the request.
The response price, fill, argument reads, and clamp are established by execution. -/
structure MatcherPreCoreHyps (d m pL pS mktKey freshCtx ctx : Ptr)
    (maxQty : UInt64) (f : MatcherFront) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  cL : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL
  cS : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  findL : findLegLoop pL M.marketId 0 s = .ok slotL s
  findS : findLegLoop pS M.marketId 0 s = .ok slotS s
  mktKeyL : LL.market = readPubkey s mktKey
  mktKeyS : LS.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  actL : LL.active ≠ 0
  actS : LS.active ≠ 0
  sideL : LL.side = SIDE_LONG
  sideS : LS.side = SIDE_SHORT
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  leL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → qty ≤ LL.rawBasis
  leS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullMmS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsRedL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  sprBound : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  multiGateL : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice < M.markPrice →
    let Hpost := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧
        t.readU64 (freshCtx + 8) = f.mktArr ∧ t.readU64 (freshCtx + 16) = f.k ∧
        t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : ∀ (qty execPrice : UInt64),
    MatcherQuoteRange M maxQty qty execPrice → execPrice ≠ 0 → execPrice > M.markPrice →
    let Hpost := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧
        t.readU64 (freshCtx + 8) = f.mktArr ∧ t.readU64 (freshCtx + 16) = f.k ∧
        t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
        Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pS freshCtx s.slot t
  arrayAbove : s.stackSp.toNat ≤ f.mktArr.toNat
  arraySetupAbove : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat
  arrayHi : f.mktArr.toNat + f.k.toNat * 8 ≤ STACK_MEM_HI.toNat
  freshNz : freshCtx ≠ 0
  disjoint : ∀ x, QuadWall d m pL pS x → ¬ inSpan ctx AmmOff.size x
  keyDisjoint : ∀ x, inSpan mktKey 32 x → ¬ inSpan ctx AmmOff.size x

/-- A key outside the response and stack survives CPI and the caller's stack stores. -/
theorem matcher_key_preserved {s t : SvmState} {key ctx : Ptr}
    (valid : SpanValid key 32) (mem : MemStackOr s t (inSpan ctx AmmOff.size))
    (outside : ∀ x, inSpan key 32 x → ¬ inSpan ctx AmmOff.size x) :
    readPubkey t key = readPubkey s key := by
  have eq := mem.readPubkey_outside valid (off := 0) (by decide)
    (fun x hx => outside x (by simpa only [u64_add_0] using hx))
  simpa only [u64_add_0] using eq

/-- Certificates for the caller's stack setup, offer decoding, and actual argument stores.
These contain no portfolio, price-clamp, or post-CPI Core hypotheses.
The last field frames the loop count across a successful Core invocation. -/
structure MatcherTailReady (f : MatcherFront) (sC : SvmState) (px fq : UInt64) where
  sLoop : SvmState
  sCore : SvmState
  offer : MatcherOffer
  setup : matcherBackSetup f sC = .ok () sLoop
  frame : MemStackOr sC sLoop (fun _ => False)
  read : matcherOfferRead f.ctxBuf 0 sLoop = .ok offer sLoop
  count : offer.k = 1
  mode : offer.mode = 4
  side : offer.takerIsLong = 1
  context : offer.mcData = f.mcData
  limit : offer.limitPrice = 0
  write : matcherOfferWrite offer px fq sLoop = .ok () sCore
  quad : QuadFrame f.dData (AccountView.dataPtr offer.mkt) f.lpData f.takerData
  stackLe : sLoop.stackSp.toNat ≤ sC.stackSp.toNat
  room : StackRoom sLoop 616
  align : sLoop.stackSp.toNat % 8 = 0
  slot : sLoop.slot = sC.slot
  argsBound : offer.argsBuf.toNat + 40 ≤ sC.stackSp.toNat
  argsBase : offer.argsBuf = sC.stackSp - 40 - 40
  ctxAbove : sC.stackSp.toNat ≤ f.ctxBuf.toNat
  ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64
  loopFrame : ∀ t, tradeNettedCore f.dData (AccountView.dataPtr offer.mkt)
    f.takerData f.lpData offer.argsBuf sCore = .ok () t → t.readU64 (f.ctxBuf + 24) = 1

/-- Compiled Oracle AMM quote, actual CPI writeback, multi-leg reducing Core, op 23, and dispatch.
The wire/setup certificates describe the surrounding ABI operations. No matcher/Core agreement,
IM execution, core execution, handler execution, or dispatch execution is assumed. -/
theorem dispatch_matcher_reducing_multi_exists {input : Ptr} {s sM sQuote : SvmState} {f : MatcherFront}
    (front : matcherFront input s = .ok f sM) (q : ReducingMatcher sQuote)
    (entryMem : sQuote.mem = sM.mem)
    (context : f.mcData = q.ctx) (sequence : f.reqSeq = q.reqSeq)
    (ctxSpan : SpanValid q.ctx AmmOff.size)
    (handler : sM.cpiHandler = oracleMatcherCpiHandler q.quote sQuote)
    (ready : ∀ tM, q.quote sQuote = .ok () tM → MatcherCpiReady sM f.wire tM.mem)
    (mCore : Ptr)
    (outside : ∀ x, (inSpan q.pfl PflOff.size x ∨ inSpan mCore MktOff.size x ∨
        inSpan (AccountView.keyPtr (q.pfl - ABI.accDataOffset)) 32 x) →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan q.ctx AmmOff.size x)
    (window : ∀ tM, q.quote sQuote = .ok () tM → ∀ off : UInt64, off.toNat < 32 →
      cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) (q.ctx + off)
        (cpiModeOf sM (matcherInvocation sM f.wire)) = true)
    (arrayWindow : ∀ tM, q.quote sQuote = .ok () tM → ∀ x : Ptr,
      f.mktArr.toNat ≤ x.toNat → x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
      cpiAddrWritable sM.mem tM.mem (matcherInvocation sM f.wire) x
        (cpiModeOf sM (matcherInvocation sM f.wire)) = false)
    (market : AccountView) (freshCtx : Ptr)
    (pre : MatcherPreCoreHyps f.dData mCore f.lpData f.takerData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty f sM)
    (link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧ q.takerIsLong = 1)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ tail : MatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))), tail.offer.maxQty = q.maxQty ∧
        tail.offer.mkt = market ∧ AccountView.dataPtr tail.offer.mkt = mCore )
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ tM sC t, q.quote sQuote = .ok () tM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      MatcherCoreAgree q.ctx q.ctx q.pfl mCore tM sC ∧
      handleTradeWithMatcher input s = .ok () t ∧ Core.dispatch input s = .ok () t ∧
      ∃ tail : MatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
        tradeNettedCore f.dData (AccountView.dataPtr tail.offer.mkt)
          f.takerData f.lpData tail.offer.argsBuf tail.sCore = .ok () t ∧
        Market.read t (AccountView.dataPtr tail.offer.mkt) =
          reducedMkt pre.M pre.LL pre.LS (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))) := by
  obtain ⟨tM, quote, quoteFrame, fill, pos, maxP, divergence, magic, status, seq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard q.imMm q.hyps q.slip
      (fun h => absurd h (by decide))
  change q.quote sQuote = .ok () tM at quote
  have call : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, tM.mem) := by
    rw [handler]
    simp only [oracleMatcherCpiHandler, ← entryMem]
    rw [oracleQuoteResult, quote]
  obtain ⟨sC, syscall⟩ := matcherCpi_exists (ready tM quote) call
  have callbackFrame : MemStackOr sM tM (inSpan q.ctx AmmOff.size) := by
    intro x hx
    exact (quoteFrame x hx).trans (congrFun entryMem x)
  have agree := matcherCpi_writeback_agree syscall call callbackFrame outside (window tM quote)
  have hdr := validateMatcherHeader_of_oracleAmm
    ((agree.response_readU32 AmmOff.magic (by decide)).trans magic)
    ((agree.response_readU32 AmmOff.status (by decide)).trans status)
    ((agree.response_readU64 AmmOff.seq (by decide)).trans seq)
  obtain ⟨tail, maxQty, offerMarket, dataMarket⟩ := prepare tM sC quote syscall
  have facts := amm_reducing_facts sQuote q.pfl q.legSlot 4 q.takerIsLong q.hyps.hk q.hyps.hRed
  have fillPos : 0 < (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat := by
    rw [fill]
    simp only [execQty, ammInvOf, q.hyps.hk, ↓reduceIte]
    exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨q.hyps.hq, q.hyps.hmf⟩, facts.2⟩
  have fillMax : (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ q.maxQty.toNat := by
    rw [fill]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have pxRead := rd64 tail.frame ctxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)
  have fqRead := rd64 tail.frame ctxSpan
    (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)
  have leg := validateMatcherLeg_of_oracleAmm (d := q.ctx) (t := tail.sLoop) (maxQty := q.maxQty)
    (limitPrice := 0) (takerIsBuying := 1)
  rw [pxRead, fqRead, agree.response_readU64 AmmOff.quotesBase (by decide),
    agree.response_readU64 (AmmOff.quotesBase + 8) (by decide)] at leg
  have leg := leg ⟨pos, maxP⟩ ⟨fillPos, fillMax⟩ (fun h => absurd rfl h)
  let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
  let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
  have range : MatcherQuoteRange pre.M q.maxQty fq px := by
    rw [MatcherQuoteRange, mark, im, mm]
    exact ⟨fillPos, fillMax, pos, maxP, divergence⟩
  obtain ⟨_, _, _, proposal, callback, spC, _, _, slotC, writeback, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC syscall
  change sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, proposal) at callback
  have proposalEq := (Prod.mk.inj (callback.symm.trans call)).2
  subst proposal
  have cpiFrame : MemStackOr sM sC (inSpan q.ctx AmmOff.size) := by
    intro x hx
    rw [writeback]
    split
    · exact callbackFrame x hx
    · rfl
  obtain ⟨writeBelow, spWrite, slotWrite, rdMk, rdAw, rdQty, rdPx, rdFresh⟩ :=
    matcherOfferWrite_facts tail.limit tail.mode tail.argsBound (spC ▸ stackRoom.2) tail.write
  have cRoom : StackRoom sC 80 := by
    constructor
    · rw [spC]
      exact stackRoom.1
    · rw [spC]
      exact stackRoom.2
  have freshRead : tail.sLoop.readU64 (tail.offer.argsBuf + TradeArgs.freshCtxOff) = freshCtx := by
    rw [tail.argsBase, TradeArgs.freshCtxOff, freshPtr, ← spC]
    exact matcherBackSetup_fresh cRoom tail.ctxAbove tail.ctxHi tail.setup
  have writeFrame : MemStackOr tail.sLoop tail.sCore (fun _ => False) := by
    intro x hx
    apply writeBelow x
    intro h
    exact h.elim (fun hlt => hx (Or.inl (Nat.lt_of_lt_of_le hlt (spC ▸ stackRoom.2)))) False.elim
  have mem : MemStackOr sM tail.sCore (inSpan q.ctx AmmOff.size) :=
    cpiFrame.trans_same ((tail.frame.trans_same writeFrame).weaken (fun _ h => h.elim))
  have spLe : tail.sCore.stackSp.toNat ≤ sM.stackSp.toNat := by
    rw [spWrite, ← spC]
    exact tail.stackLe
  have slotEq : tail.sCore.slot = sM.slot := slotWrite.trans (tail.slot.trans slotC)
  have pf := tail.quad
  rw [dataMarket] at pf
  obtain ⟨loopFresh, arraySetup, initialized⟩ := matcherBackSetup_initialized cRoom
    tail.ctxAbove tail.ctxHi (spC ▸ pre.arrayAbove) pre.arraySetupAbove tail.setup
  have freshNat : freshCtx.toNat = sC.stackSp.toNat - 40 := by
    rw [freshPtr, ← spC]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ sC.stackSp.toNat
      have := cRoom.1
      omega))
  have argsNat : tail.offer.argsBuf.toNat = sC.stackSp.toNat - 80 := by
    rw [tail.argsBase, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ (sC.stackSp - 40).toNat
      rw [← spC] at freshPtr
      have h := freshPtr ▸ freshNat
      have := cRoom.1
      omega))]
    have h : (sC.stackSp - 40).toNat = sC.stackSp.toNat - 40 := by
      simpa only [freshPtr, ← spC] using freshNat
    rw [h]
    change sC.stackSp.toNat - 40 - 40 = sC.stackSp.toNat - 80
    omega
  have freshHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := cRoom.1
    have := cRoom.2
    omega
  have freshLe : tail.sCore.stackSp.toNat ≤ freshCtx.toNat := by
    rw [spWrite, freshPtr, ← spC]
    exact loopFresh
  have tightWrite := (matcherOfferWrite_facts tail.limit tail.mode
    (bound := freshCtx.toNat) (by
      rw [argsNat, freshNat]
      have := cRoom.1
      omega)
    (by omega) tail.write).1
  have freshAdd (off : UInt64) (h : off.toNat + 8 ≤ 40) :
      (freshCtx + off).toNat = freshCtx.toNat + off.toNat :=
    u64_add_toNat_noWrap (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega)
  have freshWords (t : SvmState) (ht : Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData)) :
      t.readU64 (freshCtx + 0) = f.progId ∧
      t.readU64 (freshCtx + 8) = f.mktArr ∧ t.readU64 (freshCtx + 16) = f.k ∧
      t.readU64 (freshCtx + 24) = f.afterMkts ∧
      t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0) := by
    have eq (off : UInt64) (h : off.toNat + 8 ≤ 40) :
        t.readU64 (freshCtx + off) = tail.sLoop.readU64 (freshCtx + off) := by
      have addr := freshAdd off h
      exact (TypedLiqMode1Exists.cell_eq ht (by omega) (by omega)
        (fun _ hx => TypedLiqMode1Exists.stack_not_wall pf hx)).trans
        (tightWrite.readU64_eq_of_disj (by omega) (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega) (fun _ _ h => h.elim))
    rw [eq 0 (by decide), eq 8 (by decide), eq 16 (by decide), eq 24 (by decide), eq 32 (by decide)]
    simpa only [freshPtr, ← spC] using initialized
  have arrayWords (t : SvmState) (ht : Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData))
      (i : Nat) (hi : i < f.k.toNat) :
      t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
        sM.readU64 (f.mktArr + UInt64.ofNat (i * 8)) := by
    have bound := pre.arrayHi
    have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have offNat : (UInt64.ofNat (i * 8)).toNat = i * 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have addr : (f.mktArr + UInt64.ofNat (i * 8)).toNat = f.mktArr.toNat + i * 8 := by
      rw [u64_add_toNat_noWrap (by omega), offNat]
    have afterCore := TypedLiqMode1Exists.cell_eq ht
      (c := f.mktArr + UInt64.ofNat (i * 8))
      (by
        have := pre.arrayAbove
        omega) (by omega) (fun _ hx => TypedLiqMode1Exists.stack_not_wall pf hx)
    have afterWrite := writeBelow.readU64_eq_of_disj
      (p := f.mktArr + UInt64.ofNat (i * 8))
      (by
        have := pre.arrayAbove
        rw [spC]
        omega) (by omega) (fun _ _ h => h.elim)
    have afterSetup := arraySetup.readU64_eq_of_disj
      (p := f.mktArr + UInt64.ofNat (i * 8))
      (by omega) (by omega) (fun _ _ h => h.elim)
    have afterCpi : sC.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
        sM.readU64 (f.mktArr + UInt64.ofNat (i * 8)) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      rw [writeback]
      have writable := arrayWindow tM quote x
        (by simp only [inSpan, UInt64.reduceToNat, addr] at hx
            omega)
        (by simp only [inSpan, UInt64.reduceToNat, addr] at hx
            omega)
      dsimp only [matcherInvocation] at writable
      rw [writable]
      rfl
    exact afterCore.trans (afterWrite.trans (afterSetup.trans afterCpi))
  have stackFrame := tail.frame.trans_same writeFrame
  have memP (x) (hx : QuadWall f.dData mCore f.lpData f.takerData x) :
      tail.sCore.mem x = sM.mem x := by
    have above : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h =>
      (TypedLiqMode1Exists.stack_not_wall pf h) hx)
    have afterSetup : tail.sCore.mem x = sC.mem x :=
      stackFrame x (not_or.mpr ⟨Nat.not_lt.mpr above, id⟩)
    have before : tM.mem x = sM.mem x :=
      callbackFrame x (not_or.mpr ⟨Nat.not_lt.mpr above, pre.disjoint x hx⟩)
    rcases hx with hd | hm | hp | ht
    · exact mem x (not_or.mpr ⟨Nat.not_lt.mpr above, pre.disjoint x (Or.inl hd)⟩)
    · exact afterSetup.trans ((agree.2.1 x hm).trans before)
    · rw [← link.1] at hp
      exact afterSetup.trans ((agree.1 x hp).trans before)
    · exact mem x (not_or.mpr ⟨Nat.not_lt.mpr above,
        pre.disjoint x (Or.inr (Or.inr (Or.inr ht)))⟩)
  have legL (j : UInt64) (hj : j.toNat < 8) :
      Leg.read tail.sCore (legPtrAt f.lpData j) = Leg.read sM (legPtrAt f.lpData j) :=
    Leg.read_eq_of_mem_agree (pf.pfL.leg hj).vl
      (fun x hx => (memP x (Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl pf.pfL hj hx))))).symm)
  have legS (j : UInt64) (hj : j.toNat < 8) :
      Leg.read tail.sCore (legPtrAt f.takerData j) = Leg.read sM (legPtrAt f.takerData j) :=
    Leg.read_eq_of_mem_agree (pf.pfS.leg hj).vl
      (fun x hx => (memP x (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl pf.pfS hj hx))))).symm)
  have rdD : Dex.read tail.sCore f.dData = Dex.read sM f.dData :=
    Dex.read_eq_of_mem_agree pf.pfL.vd
    (fun x hx => (memP x (Or.inl hx)).symm)
  have rdM : Market.read tail.sCore mCore = Market.read sM mCore :=
    Market.read_eq_of_mem_agree pf.pfL.vm
    (fun x hx => (memP x (Or.inr (Or.inl hx))).symm)
  have rdHL : PortfolioHeader.read tail.sCore f.lpData = PortfolioHeader.read sM f.lpData :=
    PortfolioHeader.read_eq_of_mem_agree
      (SpanValid.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat from by decide) pf.pfL.vp)
    (fun x hx => (memP x (Or.inr (Or.inr (Or.inl (hdr_pfl hx))))).symm)
  have rdHS : PortfolioHeader.read tail.sCore f.takerData = PortfolioHeader.read sM f.takerData :=
    PortfolioHeader.read_eq_of_mem_agree
      (SpanValid.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat from by decide) pf.pfS.vp)
    (fun x hx => (memP x (Or.inr (Or.inr (Or.inr (hdr_pfl hx))))).symm)
  have keyEq := matcher_key_preserved pre.mktKeyValid mem pre.keyDisjoint
  let coreHyps : MultiNettedHyps f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.sCore := by
    refine
      { D := pre.D
        M := pre.M
        HL := pre.HL
        HS := pre.HS
        LL := pre.LL
        LS := pre.LS
        slotL := pre.slotL
        slotS := pre.slotS
        mktKey := AccountView.keyPtr market
        qty := fq
        execPrice := px
        freshCtx := freshCtx
        allowWide := 0
        hiL := pre.hiL
        hiS := pre.hiS
        room := by
          constructor
          · change 616 ≤ tail.sCore.stackSp.toNat
            rw [spWrite]
            exact tail.room.1
          · change tail.sCore.stackSp.toNat ≤ STACK_MEM_HI.toNat
            rw [spWrite]
            exact tail.room.2
        align := by
          rw [spWrite]
          exact tail.align
        modeRead := fun h => by cases h
        argsRead := ⟨by simpa only [offerMarket] using rdMk, rdAw, rdQty, rdPx,
          rdFresh.trans freshRead⟩
        cL := by
          rw [dataMarket]
          exact ⟨rdD.trans pre.cL.rd, rdM.trans pre.cL.rm, rdHL.trans pre.cL.rh,
          (legL _ pre.hiL).trans pre.cL.rl, MemStackOr.refl _ _⟩
        cS := by
          rw [dataMarket]
          exact ⟨rdD.trans pre.cS.rd, rdM.trans pre.cS.rm, rdHS.trans pre.cS.rh,
          (legS _ pre.hiS).trans pre.cS.rl, MemStackOr.refl _ _⟩
        findL := findLegLoop_of_mem_agree pf.pfL pre.M.marketId 0
          (fun x hx => memP x (Or.inr (Or.inr (Or.inl hx)))) pre.findL
        findS := findLegLoop_of_mem_agree pf.pfS pre.M.marketId 0
          (fun x hx => memP x (Or.inr (Or.inr (Or.inr hx)))) pre.findS
        mktKeyL := pre.mktKeyL.trans keyEq.symm
        mktKeyS := pre.mktKeyS.trans keyEq.symm
        qtyPos := fillPos
        clampOk := fun _ _ _ => by
          rw [mark, im, mm]
          refine ⟨q.imMm, ?_, divergence⟩
          rw [UInt64.toNat_sub_of_le _ _ q.imMm]
          exact Nat.lt_trans q.slip q.mark.toNat_lt
        freshNz := fun _ _ => pre.freshNz
        statusOk := pre.statusOk
        mktKeyValid := pre.mktKeyValid
        mktKeyNotStack := pre.mktKeyNotStack
        actL := pre.actL
        actS := pre.actS
        sideL := pre.sideL
        sideS := pre.sideS
        entryL := pre.entryL
        entryS := pre.entryS
        pnlL := pre.pnlL
        pnlS := pre.pnlS
        noAdlL := pre.noAdlL
        noAdlS := pre.noAdlS
        leL := pre.leL fq px range
        leS := pre.leS fq px range
        mktL := pre.mktL
        mktS := pre.mktS
        cntL := pre.cntL fq px range
        cntS := pre.cntS fq px range
        fitsSettleL := pre.fitsSettleL
        fitsSettleS := pre.fitsSettleS
        fullMmL := slotEq ▸ (pre.fullMmL fq px range)
        fullImL := slotEq ▸ (pre.fullImL fq px range)
        fullMmS := slotEq ▸ (pre.fullMmS fq px range)
        fullImS := slotEq ▸ (pre.fullImS fq px range)
        fitsRedL := slotEq ▸ (pre.fitsRedL fq px range)
        fitsRedS := slotEq ▸ (pre.fitsRedS fq px range)
        sprBound := pre.sprBound fq px range
        payS := slotEq ▸ (pre.payS fq px range)
        recvL := slotEq ▸ (pre.recvL fq px range)
        payL := slotEq ▸ (pre.payL fq px range)
        recvS := slotEq ▸ (pre.recvS fq px range)
        multiGateL := fun h0 hCmp t ht hp hl hm hs => by
          rw [dataMarket] at ht hm
          have hg := pre.multiGateL fq px range h0 hCmp t
            ⟨mem.weaken (fun _ h => Or.inr h) |>.trans_same
              ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
              Nat.le_trans ht.2 spLe⟩
          rw [slotEq] at hp hl ⊢
          apply hg (freshWords t ht) (arrayWords t ht) hp hl hm
          intro j hj hn
          exact (hs j hj hn).trans (legL j hj)
        multiGateS := fun h0 hCmp t ht hp hl hm hs => by
          rw [dataMarket] at ht hm
          have hg := pre.multiGateS fq px range h0 hCmp t
            ⟨mem.weaken (fun _ h => Or.inr h) |>.trans_same
              ((ht.1.to_memStackOr (Nat.le_trans spLe stackRoom.2)).weaken (fun _ h => Or.inl h)),
              Nat.le_trans ht.2 spLe⟩
          rw [slotEq] at hp hl ⊢
          apply hg (freshWords t ht) (arrayWords t ht) hp hl hm
          intro j hj hn
          exact (hs j hj hn).trans (legS j hj) }
  obtain ⟨t, core, _, postM, _, _, _, _⟩ := tradeNettedCore_reducing_multi_exists tail.quad coreHyps
  have loop := settleMatcherOffersLoop_one tail.read tail.count tail.mode tail.side
    (by simpa only [tail.context, context, maxQty, tail.limit, AmmOff.quotesBase] using leg)
    tail.write core (tail.loopFrame t core)
  have hHandler : handleTradeWithMatcher input s = .ok () t := by
    rw [handleTradeWithMatcher_factor]
    refine bind_step front (bind_step syscall (bind_step (guard (by decide)) ?_))
    refine bind_step (by simpa only [context, sequence] using hdr) (bind_step tail.setup loop)
  have dispatch : Core.dispatch input s = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  exact ⟨tM, sC, t, quote, syscall, agree, hHandler, dispatch, tail, core, postM⟩

#print axioms requirePortfolioIm_multi_exists
#print axioms tradeNettedCore_reducing_multi_exists
#print axioms dispatch_matcher_reducing_multi_exists

end Percolator.Verify.TypedReduceOnlyMultiLegDispatch

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedReduceOnlyMultiLegDispatch."
