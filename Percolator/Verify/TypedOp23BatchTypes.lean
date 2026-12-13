import Percolator.Verify.TypedMatcherBatchLoop

/-!
Shared structures and unified core-offer execution (`dispatchOfferCore_adl_exists`) for
multi-market (`k ≥ 1`, `1 ≤ k ≤ 8`) Op 23 reducing closes across modes 1 and 4, both taker
directions, any satisfied `limitPrice`, and post-ADL markets (`oi ≤ rawBasis`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23BatchTypes

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedAdlTradeCore Percolator.Verify.TypedAdlNettedCore
open Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)

/-- Exact post-state of `matcherOfferWrite o px fq s` (five pure stack writes). -/
def writeOfferState (o : MatcherOffer) (px fq : UInt64) (s : SvmState) : SvmState :=
  ((((s.writeU64 (o.argsBuf + 0) (AccountView.keyPtr o.mkt)).writeU64
    (o.argsBuf + 8) o.mode.toUInt64).writeU8
    (o.argsBuf + 9) (if o.limitPrice != 0 then 1 else 0)).writeU64
    (o.argsBuf + 16) fq).writeU64 (o.argsBuf + 24) px

theorem matcherOfferWrite_eq_state (o : MatcherOffer) (px fq : UInt64) (s : SvmState) :
    matcherOfferWrite o px fq s = .ok () (writeOfferState o px fq s) := rfl

/-- Unified post-ADL multi-leg Core execution for both `mode = 1` (`tradeCore`) and
    `mode = 4` (`tradeNettedCore`), in both taker directions (`takerIsLong = 0` or `≠ 0`). -/
theorem dispatchOfferCore_adl_exists {d m taker lp args : Ptr} {mode takerIsLong : UInt8}
    {s : SvmState} (hMode : mode = 1 ∨ mode = 4)
    (qf : QuadFrame d m (offerLongPfl taker lp mode takerIsLong)
      (offerShortPfl taker lp mode takerIsLong))
    (H : AdlMultiHyps 704 mode d m (offerLongPfl taker lp mode takerIsLong)
      (offerShortPfl taker lp mode takerIsLong) args s) :
    let pL := offerLongPfl taker lp mode takerIsLong
    let pS := offerShortPfl taker lp mode takerIsLong
    let redL := sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
    let redS := sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
    ∃ sPost, dispatchOfferCore d m taker lp args mode takerIsLong s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Below s sPost (QuadWall d m pL pS) ∧
      StackStep s sPost 704 ∧
      Market.read sPost m = reducedMktAdl H.M H.LL H.LS H.qty redL redS ∧
      (redL = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (redL < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - redL) ∧
      (redS = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (redS < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - redS) := by
  rcases hMode with rfl | rfl
  · let hM1 : AdlMultiMode1Hyps d m (offerLongPfl taker lp 1 takerIsLong)
        (offerShortPfl taker lp 1 takerIsLong) args s :=
      { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS,
        slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty,
        execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide,
        hiL := H.hiL, hiS := H.hiS, room := H.room.mono (by decide), align := H.align,
        modeRead := H.modeRead, argsRead := H.argsRead, cL := H.cL, cS := H.cS,
        statusOk := H.statusOk, findL := H.findL, findS := H.findS,
        mktKeyL := H.mktKeyL, mktKeyS := H.mktKeyS, mktKeyValid := H.mktKeyValid,
        mktKeyNotStack := H.mktKeyNotStack, actL := H.actL, actS := H.actS,
        sideL := H.sideL, sideS := H.sideS, entryL := H.entryL, entryS := H.entryS,
        pnlL := H.pnlL, pnlS := H.pnlS, oiLPos := H.oiLPos, oiSPos := H.oiSPos,
        adlL := H.adlL, adlS := H.adlS, mktL := H.mktL, mktS := H.mktS,
        qtyPos := H.qtyPos, leL := H.leL, leS := H.leS,
        remPosL := H.remPosL, remPosS := H.remPosS, cntL := H.cntL, cntS := H.cntS,
        fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS,
        fullMmL := H.fullMmL, fullImL := H.fullImL, fullMmS := H.fullMmS, fullImS := H.fullImS,
        fitsRedL := H.fitsRedL, fitsRedS := H.fitsRedS, clampOk := H.clampOk,
        sprBound := H.sprBound, payS := H.payS, recvL := H.recvL,
        payL := H.payL, recvS := H.recvS, freshNz := H.freshNz,
        multiGateL := H.multiGateL, multiGateS := H.multiGateS }
    obtain ⟨sPost, hRun, hMem, hBel, hSp, hM, hL0, hL1, hS0, hS1⟩ :=
      tradeCore_mode1_adl_multi_exists qf hM1
    have hSp704 : StackStep s sPost 704 :=
      ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hSp.1, hSp.2⟩
    simpa only [dispatchOfferCore, show ((1 : UInt8) == 4) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] using
      ⟨sPost, hRun, hMem, hBel, hSp704, hM, hL0, hL1, hS0, hS1⟩
  · obtain ⟨sPost, hRun, hMem, hBel, hSp, hM, hL0, hL1, hS0, hS1⟩ :=
      tradeNettedCore_adl_multi_exists qf H
    simpa only [dispatchOfferCore, show ((4 : UInt8) == 4) = true from rfl, ↓reduceIte] using
      ⟨sPost, hRun, hMem, hBel, hSp, hM, hL0, hL1, hS0, hS1⟩

/-- Per-offer post-ADL outcome recorded at step `i` of a `k`-offer batch (`Prop`-valued). -/
def BatchOfferOutcome (taker lp : Ptr) (o : MatcherOffer) (px fq : UInt64)
    (sPre sPost : SvmState) : Prop :=
  (o.mode = 1 ∨ o.mode = 4) ∧
  offerLimitOk px o.limitPrice o.mode o.takerIsLong ∧
  0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧
  0 < fq.toNat ∧ fq.toNat ≤ o.maxQty.toNat ∧
  ∃ (M : Market) (LL LS : Leg) (slotL slotS : UInt64),
    slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
    M.oiLong ≤ M.rawBasisLong ∧ M.oiShort ≤ M.rawBasisShort ∧
    Market.read sPre (AccountView.dataPtr o.mkt) = M ∧
    Leg.read sPre (legPtrAt (offerLongPfl taker lp o.mode o.takerIsLong) slotL) = LL ∧
    Leg.read sPre (legPtrAt (offerShortPfl taker lp o.mode o.takerIsLong) slotS) = LS ∧
    Market.read sPost (AccountView.dataPtr o.mkt) =
      reducedMktAdl M LL LS fq (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)
        (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq) ∧
    (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq = LL.rawBasis →
      Leg.read sPost (legPtrAt (offerLongPfl taker lp o.mode o.takerIsLong) slotL) = zeroLeg) ∧
    (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq < LL.rawBasis →
      (Leg.read sPost (legPtrAt (offerLongPfl taker lp o.mode o.takerIsLong) slotL)).rawBasis =
        LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq) ∧
    (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq = LS.rawBasis →
      Leg.read sPost (legPtrAt (offerShortPfl taker lp o.mode o.takerIsLong) slotS) = zeroLeg) ∧
    (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq < LS.rawBasis →
      (Leg.read sPost (legPtrAt (offerShortPfl taker lp o.mode o.takerIsLong) slotS)).rawBasis =
        LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq)

/-- Pre-execution step data at iteration `i < k` of a multi-market op 23 reducing batch.
    Contains NO Core execution, NO loop execution, and NO dispatch execution. -/
structure BatchStepReady (f : MatcherFront) (i : UInt64) (sI : SvmState) where
  o : MatcherOffer
  read : matcherOfferRead f.ctxBuf i sI = .ok o sI
  count : o.k = f.k
  context : o.mcData = f.mcData
  modeOk : o.mode = 1 ∨ o.mode = 4
  pxRange : 0 < (sI.readU64 (f.mcData + 16 + i * 16)).toNat ∧
    (sI.readU64 (f.mcData + 16 + i * 16)).toNat ≤ MAX_PRICE.toNat
  fqRange : 0 < (sI.readU64 (f.mcData + 16 + i * 16 + 8)).toNat ∧
    (sI.readU64 (f.mcData + 16 + i * 16 + 8)).toNat ≤ o.maxQty.toNat
  limitOk : offerLimitOk (sI.readU64 (f.mcData + 16 + i * 16)) o.limitPrice o.mode o.takerIsLong
  argsBound : o.argsBuf.toNat + 40 ≤ f.ctxBuf.toNat
  stackHi : sI.stackSp.toNat ≤ STACK_MEM_HI.toNat
  quad : QuadFrame f.dData (AccountView.dataPtr o.mkt)
    (offerLongPfl f.takerData f.lpData o.mode o.takerIsLong)
    (offerShortPfl f.takerData f.lpData o.mode o.takerIsLong)
  coreHyps : AdlMultiHyps 704 o.mode f.dData (AccountView.dataPtr o.mkt)
    (offerLongPfl f.takerData f.lpData o.mode o.takerIsLong)
    (offerShortPfl f.takerData f.lpData o.mode o.takerIsLong) o.argsBuf
    (writeOfferState o (sI.readU64 (f.mcData + 16 + i * 16))
      (sI.readU64 (f.mcData + 16 + i * 16 + 8)) sI)
  hypsQty : coreHyps.qty = sI.readU64 (f.mcData + 16 + i * 16 + 8)

/-- Exact deterministic reachability along iterations `0..j-1` of the Op 23 batch loop from
    `sLoop`. At `j = 0` only `sLoop` is reachable, and at `j + 1` only the exact post-state of
    iteration `j` is reachable. Prevents vacuous quantification over unreachable states. -/
inductive BatchReachable (f : MatcherFront) (sLoop : SvmState) : Nat → SvmState → Prop where
  | base : BatchReachable f sLoop 0 sLoop
  | step {j : Nat} {sI u sN : SvmState} {o : MatcherOffer} {px fq : UInt64} :
      BatchReachable f sLoop j sI →
      matcherOfferRead f.ctxBuf (UInt64.ofNat j) sI = .ok o sI →
      validateMatcherLeg (o.mcData + 16 + UInt64.ofNat j * 16) o.maxQty o.limitPrice
        (if offerTakerBuys o.mode o.takerIsLong then 1 else 0) sI = .ok (px, fq) sI →
      matcherOfferWrite o px fq sI = .ok () u →
      dispatchOfferCore f.dData (AccountView.dataPtr o.mkt) f.takerData f.lpData
        o.argsBuf o.mode o.takerIsLong u = .ok () sN →
      BatchReachable f sLoop (j + 1) sN

end Percolator.Verify.TypedOp23BatchTypes

#print axioms Percolator.Verify.TypedOp23BatchTypes.matcherOfferWrite_eq_state
#print axioms Percolator.Verify.TypedOp23BatchTypes.dispatchOfferCore_adl_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23BatchTypes."
