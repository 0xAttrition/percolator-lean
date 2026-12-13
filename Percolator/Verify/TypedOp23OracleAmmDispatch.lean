import Percolator.Verify.TypedOp23OracleAmmBridge

/-!
**Issue #140 Headline B**: End-to-end composition of compiled `OracleAmmMatcher.oracleAmmQuoteBody`,
real `sysInvokeSignedC` CPI writeback (`MatcherCoreAgree` derived, zero assumed `hLink`),
`validateMatcherHeader`, `matcherBackSetup`, `validateMatcherLeg`, `matcherOfferWrite`,
post-ADL multi-leg `tradeCore` (`mode = 1`) / `tradeNettedCore` (`mode = 4`), `handleTradeWithMatcher`
(op 23), `Core.dispatch`, and `Core.entrypoint` — across BOTH taker directions, BOTH modes 1 and 4,
ANY satisfied `limitPrice`, and post-ADL markets (`oi ≤ rawBasis`, including active ADL on mode 1),
with zero assumed `loopFrame`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23OracleAmmDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedEntrypointDispatch Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchTypes
open Percolator.Verify.TypedOp23BatchDispatch Percolator.Verify.TypedOp23OracleAmmQuote
open Percolator.Verify.TypedOp23OracleAmmHyps Percolator.Verify.TypedOp23OracleAmmBridge

/-- Exact serialized `mktFlags` byte written by `prepMatcherOffersLoop` into offer byte `2`
    (bit 0: non-active or stale oracle, bit 1: ADL active, bit 2: same-slot oracle). -/
def marketRampingFlags (M : Market) (curSlot : UInt64) : UInt8 :=
  (if M.status != STATUS_ACTIVE ||
      (curSlot >= M.lastOracleSlot && curSlot - M.lastOracleSlot > M.maxStaleness)
    then 1 else 0) |||
  (if M.adlLong < ADL_ONE || M.adlShort < ADL_ONE then 2 else 0) |||
  (if M.lastOracleSlot == curSlot then 4 else 0)

/-- **Issue #140 Headline B (Compiled Oracle AMM + Op 23 / `Core.dispatch` / `Core.entrypoint`)**:
    For ANY reducing `AdlReducingMatcher` (`mode = 1` OR `mode = 4`, taker-buys closing short OR
    taker-sells closing long, ANY `limitPrice` satisfied by the quote, post-ADL `oi ≤ rawBasis`,
    including active ADL `(q.ramping &&& 2) ≠ 0` on `mode = 1`), linked to the actual LP portfolio
    (`q.pfl = f.lpData`), market id (`pre.M.marketId = q.mid`), and serialized market flags byte
    (`q.ramping = marketRampingFlags pre.M sM.slot`), compiled `OracleAmmMatcher`, real
    `sysInvokeSignedC` writeback, `handleTradeWithMatcher`, `Core.dispatch`, and `Core.entrypoint`
    all succeed and commit the exact post-ADL reduced market and leg states. -/
theorem dispatch_oracleAmm_reducing_adl_exists {input : Ptr} {s sM sQuote : SvmState}
    {f : MatcherFront} (front : matcherFront input s = .ok f sM) (q : AdlReducingMatcher sQuote)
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
    (pre : AdlMatcherPreCoreHyps f.dData mCore
      (offerLongPfl f.takerData f.lpData q.mode q.takerIsLong)
      (offerShortPfl f.takerData f.lpData q.mode q.takerIsLong)
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice q.mode q.takerIsLong f sM)
    (link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧
      q.ramping = marketRampingFlags pre.M sM.slot)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ tail : AdlMatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
        tail.offer.mode = q.mode ∧ tail.offer.takerIsLong = q.takerIsLong ∧
        tail.offer.maxQty = q.maxQty ∧ tail.offer.limitPrice = q.limitPrice ∧
        tail.offer.mkt = market ∧ AccountView.dataPtr tail.offer.mkt = mCore)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ tM sC t, q.quote sQuote = .ok () tM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      MatcherCoreAgree q.ctx q.ctx f.lpData mCore tM sC ∧
      handleTradeWithMatcher input s = .ok () t ∧
      Core.dispatch input s = .ok () t ∧
      Core.entrypoint input s = (0, t) ∧
      let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
      let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
      let redL := sideRedVal pre.M.oiLong pre.M.rawBasisLong pre.LL.rawBasis fq
      let redS := sideRedVal pre.M.oiShort pre.M.rawBasisShort pre.LS.rawBasis fq
      let pL := offerLongPfl f.takerData f.lpData q.mode q.takerIsLong
      let pS := offerShortPfl f.takerData f.lpData q.mode q.takerIsLong
      ∃ tail : AdlMatcherTailReady f sC px fq,
        dispatchOfferCore f.dData mCore f.takerData f.lpData tail.offer.argsBuf
          q.mode q.takerIsLong tail.sCore = .ok () t ∧
        Market.read t mCore = reducedMktAdl pre.M pre.LL pre.LS fq redL redS ∧
        (redL = pre.LL.rawBasis → Leg.read t (legPtrAt pL pre.slotL) = zeroLeg) ∧
        (redL < pre.LL.rawBasis →
          (Leg.read t (legPtrAt pL pre.slotL)).rawBasis = pre.LL.rawBasis - redL) ∧
        (redS = pre.LS.rawBasis → Leg.read t (legPtrAt pS pre.slotS) = zeroLeg) ∧
        (redS < pre.LS.rawBasis →
          (Leg.read t (legPtrAt pS pre.slotS)).rawBasis = pre.LS.rawBasis - redS) := by
  obtain ⟨tM, quote, quoteFrame, fillPos, fillMax, _, pos, maxP, limOk, divOk, magic, status, seq⟩ :=
    q.exec_ok
  have call : sM.cpiHandler sM.mem (matcherInvocation sM f.wire) = (0, tM.mem) := by
    rw [handler]
    simp only [oracleMatcherCpiHandler, ← entryMem]
    rw [oracleQuoteResult, quote]
  obtain ⟨sC, syscall⟩ := matcherCpi_exists (ready tM quote) call
  have callbackFrame : MemStackOr sM tM (inSpan q.ctx AmmOff.size) := fun x hx =>
    (quoteFrame x hx).trans (congrFun entryMem x)
  have agree := matcherCpi_writeback_agree syscall call callbackFrame outside (window tM quote)
  have hdr := validateMatcherHeader_of_oracleAmm
    ((agree.response_readU32 AmmOff.magic (by decide)).trans magic)
    ((agree.response_readU32 AmmOff.status (by decide)).trans status)
    ((agree.response_readU64 AmmOff.seq (by decide)).trans seq)
  obtain ⟨tail, hModeEq, hSideEq, maxQtyEq, hLimEq, offerMarket, dataMarket⟩ :=
    prepare tM sC quote syscall
  let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
  let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
  have pxLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16) = px := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 = q.ctx + AmmOff.quotesBase := by
      rw [tail.context, context]
      change q.ctx + 16 + 0 * 16 = q.ctx + 16
      simp
    rw [h0, rd64 tail.frame ctxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact agree.response_readU64 AmmOff.quotesBase (by decide)
  have fqLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16 + 8) = fq := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 + 8 = q.ctx + (AmmOff.quotesBase + 8) := by
      rw [tail.context, context]
      change q.ctx + 16 + 0 * 16 + 8 = q.ctx + (16 + 8)
      rw [UInt64.zero_mul, u64_add_0, UInt64.add_assoc]
    rw [h0, rd64 tail.frame ctxSpan
      (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact agree.response_readU64 (AmmOff.quotesBase + 8) (by decide)
  have hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop := by
    have hG := validateMatcherLeg_general (mcData := tail.offer.mcData) (i := 0)
      (maxQty := tail.offer.maxQty) (limitPrice := tail.offer.limitPrice)
      (mode := tail.offer.mode) (takerIsLong := tail.offer.takerIsLong) (s := tail.sLoop)
      (by rw [pxLoop]
          exact ⟨pos, maxP⟩)
      (by rw [fqLoop, maxQtyEq]
          exact ⟨fillPos, fillMax⟩)
      (by rw [pxLoop, hLimEq, hModeEq, hSideEq]
          exact limOk)
    simpa only [pxLoop, fqLoop] using hG
  have range : AdlQuoteRange pre.M q.maxQty q.limitPrice fq px q.mode q.takerIsLong := by
    rw [AdlQuoteRange, mark, im, mm]
    exact ⟨fillPos, fillMax, pos, maxP, limOk, divOk⟩
  obtain ⟨coreHyps, hMEq, hLEq, hSEq, hSlL, hSlS, hQEq, _⟩ :=
    build_adlMultiHyps_postCpi q mCore market freshCtx callbackFrame call syscall
      (arrayWindow tM quote) pre mark im mm stackRoom freshPtr tail hModeEq hSideEq hLimEq
      offerMarket dataMarket range
  obtain ⟨t, hCore, _, hBel, _, hPostM, hL0, hL1, hS0, hS1⟩ :=
    dispatchOfferCore_adl_exists tail.modeOk tail.quad coreHyps
  have hKLoop : tail.sLoop.readU64 (f.ctxBuf + 24) = 1 :=
    (matcherOfferRead_k tail.read).trans tail.count
  have hKDone : t.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved tail.quad (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write hBel).trans hKLoop
  have hDone : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 1 t = .ok () t :=
    settleMatcherOffersLoop_done (k := 1) hKDone
  have hLoop : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 tail.sLoop =
      .ok () t :=
    settleMatcherOffersLoop_step (i := 0)
      (by rw [tail.count]
          decide)
      (by rw [tail.count]
          decide)
      tail.read tail.modeOk hLeg tail.write hCore hDone
  have hHandler : handleTradeWithMatcher input s = .ok () t := by
    rw [handleTradeWithMatcher_factor]
    refine bind_step front (bind_step syscall (bind_step (guard (by decide)) ?_))
    refine bind_step (by simpa only [context, sequence] using hdr) (bind_step tail.setup hLoop)
  have hDisp : Core.dispatch input s = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  have hEntry : Core.entrypoint input s = (0, t) := (entry_ok_iff .percolator).mpr hDisp
  rw [dataMarket, hModeEq, hSideEq] at hCore
  rw [hMEq, hLEq, hSEq, hQEq] at hPostM
  rw [dataMarket] at hPostM
  rw [hMEq, hLEq, hSlL, hQEq] at hL0 hL1
  rw [hModeEq, hSideEq] at hL0 hL1
  rw [hMEq, hSEq, hSlS, hQEq] at hS0 hS1
  rw [hModeEq, hSideEq] at hS0 hS1
  exact ⟨tM, sC, t, quote, syscall, link.1 ▸ agree, hHandler, hDisp, hEntry,
    tail, hCore, hPostM, hL0, hL1, hS0, hS1⟩

/-- Transport `AdlMatcherPreCoreHyps` across equal `(pL, pS, mode, takerIsLong)` preserving fields. -/
theorem adlPre_cast {d m pL1 pL2 pS1 pS2 mktKey freshCtx ctx maxQty limitPrice : Ptr}
    {m1 m2 t1 t2 : UInt8} {f : MatcherFront} {s : SvmState}
    (hpL : pL1 = pL2) (hpS : pS1 = pS2) (hm : m1 = m2) (ht : t1 = t2)
    (pre : AdlMatcherPreCoreHyps d m pL2 pS2 mktKey freshCtx ctx maxQty limitPrice m2 t2 f s) :
    ∃ hPre : AdlMatcherPreCoreHyps d m pL1 pS1 mktKey freshCtx ctx maxQty limitPrice m1 t1 f s,
      hPre.M = pre.M ∧ hPre.LL = pre.LL ∧ hPre.LS = pre.LS ∧
      hPre.slotL = pre.slotL ∧ hPre.slotS = pre.slotS := by
  subst hpL
  subst hpS
  subst hm
  subst ht
  exact ⟨pre, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedOp23OracleAmmDispatch

#print axioms Percolator.Verify.TypedOp23OracleAmmDispatch.dispatch_oracleAmm_reducing_adl_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23OracleAmmDispatch."
