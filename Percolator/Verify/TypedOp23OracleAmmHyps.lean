import Percolator.Verify.TypedOp23OracleAmmQuote

/-!
Pre-CPI Core data bundle (`AdlMatcherPreCoreHyps`) for post-ADL Op 23 reducing closes (`oi ≤ rawBasis`),
covering both reducing modes (`mode = 1` and `mode = 4`), both taker directions (`offerLongPfl` /
`offerShortPfl`), and any satisfied `limitPrice`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23OracleAmmHyps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.WireAuto Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedOp23OracleAmmQuote

/-- Pre-CPI Core data for a post-ADL reducing close (`oi ≤ rawBasis`), parameterized by the
    Long-holder portfolio `pL = offerLongPfl taker lp mode takerIsLong` and Short-holder portfolio
    `pS = offerShortPfl taker lp mode takerIsLong`, covering both taker directions and modes 1/4. -/
structure AdlMatcherPreCoreHyps (d m pL pS mktKey freshCtx ctx : Ptr)
    (maxQty limitPrice : UInt64) (mode takerIsLong : UInt8) (f : MatcherFront) (s : SvmState) where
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
  adlL : 0 < M.oiLong.toNat ∧ M.oiLong ≤ M.rawBasisLong
  adlS : 0 < M.oiShort.toNat ∧ M.oiShort ≤ M.rawBasisShort
  mktL : LL.rawBasis ≤ M.rawBasisLong
  mktS : LS.rawBasis ≤ M.rawBasisShort
  leL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    qty ≤ sideCapVal M.oiLong M.rawBasisLong LL.rawBasis
  leS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    qty ≤ sideCapVal M.oiShort M.rawBasisShort LS.rawBasis
  remPosL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    0 < (LL.rawBasis - redL).toNat →
    0 < (legCloseCapVal (LL.rawBasis - redL) (M.oiLong - qty) (M.rawBasisLong - redL)).toNat
  remPosS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    0 < (LS.rawBasis - redS).toNat →
    0 < (legCloseCapVal (LS.rawBasis - redS) (M.oiShort - qty) (M.rawBasisShort - redS)).toNat
  cntL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty → 1 ≤ M.activeLegs.toNat
  cntS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    LS.rawBasis = redS → 1 ≤ (debitedMkt M LL redL).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullMmS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fitsRedL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    SyncFits (debitedLeg (settledLeg HL LL M s.slot) redL)
      (debitedMkt (baseRedMktAdl M qty redL redS) (settledLeg HL LL M s.slot) redL)
      (settledHdr HL LL M)
  fitsRedS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    SyncFits (debitedLeg (settledLeg HS LS M s.slot) redS)
      (reducedMktAdl M LL LS qty redL redS) (settledHdr HS LS M)
  sprBound : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice > M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMktAdl M LL LS qty redL redS) redS).capital.toNat
  recvL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice > M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    (reducedHdrAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot)
      (reducedMktAdl M LL LS qty redL redS) redL).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice < M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMktAdl M LL LS qty redL redS) redL).capital.toNat
  recvS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice < M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    (reducedHdrAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot)
      (reducedMktAdl M LL LS qty redL redS) redS).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  multiGateL : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice < M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M3 := reducedMktAdl M LL LS qty redL redS
    let Hpost := { reducedHdrAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot) M3 redL with
      capital := (reducedHdrAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot) M3 redL).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
        t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLegAdl (settledHdr HL LL M) (settledLeg HL LL M s.slot) M3 redL s.slot →
      Market.read t m = M3 →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : ∀ (qty execPrice : UInt64),
    AdlQuoteRange M maxQty limitPrice qty execPrice mode takerIsLong →
    execPrice ≠ 0 → execPrice > M.markPrice →
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M3 := reducedMktAdl M LL LS qty redL redS
    let Hpost := { reducedHdrAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot) M3 redS with
      capital := (reducedHdrAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot) M3 redS).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, (MemStackOr s t (fun x => QuadWall d m pL pS x ∨ inSpan ctx AmmOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat) →
      (t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
        t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
        t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) →
      (∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) =
          s.readU64 (f.mktArr + UInt64.ofNat (i * 8))) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLegAdl (settledHdr HS LS M) (settledLeg HS LS M s.slot) M3 redS s.slot →
      Market.read t m = M3 →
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

/-- Every `AdlMatcherPreCoreHyps` allows post-ADL markets with `0 < oi ≤ rawBasis` on both sides. -/
theorem AdlMatcherPreCoreHyps.oi_le_rawBasis {d m pL pS mktKey freshCtx ctx maxQty limitPrice : Ptr}
    {mode takerIsLong : UInt8} {f : MatcherFront} {s : SvmState}
    (h : AdlMatcherPreCoreHyps d m pL pS mktKey freshCtx ctx maxQty limitPrice mode takerIsLong f s) :
    0 < h.M.oiLong.toNat ∧ h.M.oiLong ≤ h.M.rawBasisLong ∧
    0 < h.M.oiShort.toNat ∧ h.M.oiShort ≤ h.M.rawBasisShort :=
  ⟨h.adlL.1, h.adlL.2, h.adlS.1, h.adlS.2⟩

end Percolator.Verify.TypedOp23OracleAmmHyps

#print axioms Percolator.Verify.TypedOp23OracleAmmHyps.AdlMatcherPreCoreHyps.oi_le_rawBasis
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23OracleAmmHyps."
