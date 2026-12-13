import Percolator.Verify.TypedAdlBilateralReduce
import Percolator.Verify.TypedReduceOnlyMultiLegDispatch

/-!
Post-ADL (`oi ≤ rawBasis`) multi-leg reducing-close hypothesis bundle (`AdlMultiHyps`) for
both `mode = 1` (`tradeCore`) and `mode = 4` (`tradeNettedCore`), plus stack-bounded `Below`
multi-leg IM admission (`requirePortfolioIm_multi_below`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedAdlTradeHyps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness (kSideOf SyncFits)
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedLiqMode1Helpers (verifyLegMktFresh_locked_exists)
open Percolator.Verify.TypedTradeWire3 (QuadWall)

/-- Multi-leg IM admission returning both `Below`, `StackStep s t 320`, and `MemStackOr`. -/
theorem requirePortfolioIm_multi_below (p ctx cur : Ptr) (s : SvmState)
    (vp : SpanValid p PflOff.size) (nz : ctx ≠ 0) (room : StackRoom s 320)
    (h : LockedPortfolio p ctx cur s)
    (fit : (PortfolioHeader.read s p).capital.toNat +
      (PortfolioHeader.read s p).totalLockedMm.toNat < 2 ^ 64)
    (cover : (PortfolioHeader.read s p).totalIm.toNat ≤
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat) :
    ∃ t, requirePortfolioIm p ctx cur s = .ok () t ∧
      Below s t (fun _ => False) ∧ StackStep s t 320 ∧ MemStackOr s t (fun _ => False) := by
  let P (n : Nat) (t : SvmState) :=
    Below s t (fun _ => False) ∧ StackStep s t (n * 40) ∧ StackRoom t ((8 - n) * 40)
  obtain ⟨t, loop, post⟩ := checkAllLegsFreshLoop_locked_compose p ctx cur 0 s P
    ⟨⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, ⟨Nat.sub_le _ _, Nat.le_refl _⟩, room⟩ nz
    (fun j t _ hj ht => ⟨ht.1, ⟨by
      have := ht.2.1.1
      omega, ht.2.1.2⟩, ht.2.2.mono (by omega)⟩)
    (fun j t _ hj ht ha hs => (h.2 t ht.1 j hj ha hs).1)
    (fun j t _ hj ht ha hs => ⟨(h.2 t ht.1 j hj ha hs).2.1, (h.2 t ht.1 j hj ha hs).2.2.1⟩)
    (fun j t _ hj ht ha hs => by
      obtain ⟨sup, im⟩ := (h.2 t ht.1 j hj ha hs).2.2.2
      obtain ⟨u, check, step⟩ := verifyLegMktFresh_locked_exists sup (ht.2.2.mono (by omega)) im
      have hStep : StackStep s u ((j.toNat + 1) * 40) := by
        have h1 := ht.2.1.1
        have h2 := ht.2.1.2
        have h3 := step.1.1
        have h4 := step.1.2
        exact ⟨by omega, Nat.le_trans h4 h2⟩
      refine ⟨u, check, ht.1.trans (verifyLegMktFresh_locked_below (ht.2.2.mono (by omega)) check),
        hStep, step.1.room_after (ht.2.2.mono (by omega))⟩)
  have mem : MemStackOr s t (fun _ => False) := post.1.1.to_memStackOr room.2
  have rh := PortfolioHeader.read_eq_of_memStackOr (SpanValid.mono (by decide) vp) mem (fun _ _ hf => hf)
  refine ⟨t, ?_, post.1, post.2.1, mem⟩
  unfold requirePortfolioIm
  refine bind_step loop (bind_step (fieldRun PortfolioHeader.capital rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm rh) (bind_step (checkedAdd64_succeeds _ _ t fit)
    (bind_step (fieldRun PortfolioHeader.totalIm rh) (guard ?_)))))
  simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fit] using cover

/-- Complete post-ADL (`oi ≤ rawBasis`), arbitrary-`allowWide`, multi-leg reducing-close hypotheses
    for `tradeCore` (`mode = 1`) and `tradeNettedCore` (`mode = 4`). -/
structure AdlMultiHyps (needRoom : Nat) (reqMode : UInt8) (d m pL pS args : Ptr) (s : SvmState) where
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
  room : StackRoom s needRoom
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
  oiLPos : 0 < M.oiLong.toNat
  oiSPos : 0 < M.oiShort.toNat
  adlL : M.oiLong ≤ M.rawBasisLong
  adlS : M.oiShort ≤ M.rawBasisShort
  mktL : LL.rawBasis ≤ M.rawBasisLong
  mktS : LS.rawBasis ≤ M.rawBasisShort
  qtyPos : 0 < qty.toNat
  leL : qty ≤ sideCapVal M.oiLong M.rawBasisLong LL.rawBasis
  leS : qty ≤ sideCapVal M.oiShort M.rawBasisShort LS.rawBasis
  remPosL : LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty > 0 →
    0 < (legCloseCapVal (LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
      (M.oiLong - qty) (M.rawBasisLong - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).toNat
  remPosS : LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty > 0 →
    0 < (legCloseCapVal (LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)
      (M.oiShort - qty) (M.rawBasisShort - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)).toNat
  cntL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    1 ≤ M.activeLegs.toNat
  cntS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    1 ≤ (debitedMkt M LL (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settledLeg HL LL M s.slot)
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty))
    (debitedMkt (baseRedMktAdl M qty (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
      (settledLeg HL LL M s.slot) (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty))
    (settledHdr HL LL M)
  fitsRedS : SyncFits (debitedLeg (settledLeg HS LS M s.slot)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
    (reducedMktAdl M LL LS qty (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
    (settledHdr HS LS M)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤
      coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMktAdl M LL LS qty (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
          (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
        (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdrAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot)
      (reducedMktAdl M LL LS qty (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
        (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMktAdl M LL LS qty (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
          (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
        (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdrAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot)
      (reducedMktAdl M LL LS qty (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
        (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
  multiGateL : execPrice ≠ 0 → execPrice < M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M3 := reducedMktAdl M LL LS qty redL redS
    let Hpost := { reducedHdrAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot) M3 redL with
      capital := (reducedHdrAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot) M3 redL).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLegAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot) M3 redL s.slot →
      Market.read t m = M3 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : execPrice ≠ 0 → execPrice > M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M3 := reducedMktAdl M LL LS qty redL redS
    let Hpost := { reducedHdrAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot) M3 redS with
      capital := (reducedHdrAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot) M3 redS).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLegAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot) M3 redS s.slot →
      Market.read t m = M3 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pS freshCtx s.slot t

abbrev AdlMultiMode1Hyps := AdlMultiHyps 640 1
abbrev AdlMultiNettedHyps (d m pBuyer pSeller args : Ptr) (s : SvmState) :=
  AdlMultiHyps 704 4 d m pSeller pBuyer args s

end Percolator.Verify.TypedAdlTradeHyps

#print axioms Percolator.Verify.TypedAdlTradeHyps.requirePortfolioIm_multi_below
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAdlTradeHyps."
