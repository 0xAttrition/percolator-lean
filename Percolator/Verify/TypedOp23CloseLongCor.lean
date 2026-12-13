import Percolator.Verify.TypedOp23OracleAmmDispatch

/-!
Explicit named corollaries of `dispatch_oracleAmm_reducing_adl_exists` for **closing a Long**
(taker sells to close Long) at Op 23 / `Core.dispatch` / `Core.entrypoint` for ANY satisfied
`limitPrice` and post-ADL markets (`0 < oi ≤ rawBasis`):
1. `dispatch_oracleAmm_close_long_mode4_exists`: `mode = 4` (`tradeNettedCore`)
2. `dispatch_oracleAmm_close_long_mode1_adl_exists`: `mode = 1` (`tradeCore`, active ADL allowed)
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23CloseLongCor

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.CPI Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmHyps
open Percolator.Verify.TypedOp23OracleAmmDispatch

/-- **Close Long, Mode 4, Post-ADL, Any Satisfied `limitPrice`**:
    Taker sells to close a Long leg (`q.mode = 4`, `q.takerIsLong = 0`), executing compiled
    `OracleAmmMatcher`, real `sysInvokeSignedC`, `tradeNettedCore f.dData mCore f.lpData f.takerData`,
    `handleTradeWithMatcher`, `Core.dispatch`, and `Core.entrypoint`. -/
theorem dispatch_oracleAmm_close_long_mode4_exists {input : Ptr} {s sM sQuote : SvmState}
    {f : MatcherFront} (front : matcherFront input s = .ok f sM) (q : AdlReducingMatcher sQuote)
    (hMode : q.mode = 4) (hDir : q.takerIsLong = 0) (entryMem : sQuote.mem = sM.mem)
    (context : f.mcData = q.ctx) (sequence : f.reqSeq = q.reqSeq)
    (ctxSpan : SpanValid q.ctx AmmOff.size)
    (handler : sM.cpiHandler = oracleMatcherCpiHandler q.quote sQuote)
    (ready : ∀ tM, q.quote sQuote = .ok () tM → MatcherCpiReady sM f.wire tM.mem) (mCore : Ptr)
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
    (pre : AdlMatcherPreCoreHyps f.dData mCore f.takerData f.lpData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice 4 0 f sM)
    (link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧
      q.ramping = marketRampingFlags pre.M sM.slot)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ tail : AdlMatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
        tail.offer.mode = 4 ∧ tail.offer.takerIsLong = 0 ∧
        tail.offer.maxQty = q.maxQty ∧ tail.offer.limitPrice = q.limitPrice ∧
        tail.offer.mkt = market ∧ AccountView.dataPtr tail.offer.mkt = mCore)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ tM sC t, q.quote sQuote = .ok () tM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      MatcherCoreAgree q.ctx q.ctx f.lpData mCore tM sC ∧
      handleTradeWithMatcher input s = .ok () t ∧ Core.dispatch input s = .ok () t ∧
      Core.entrypoint input s = (0, t) ∧
      let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
      let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
      let redL := sideRedVal pre.M.oiLong pre.M.rawBasisLong pre.LL.rawBasis fq
      let redS := sideRedVal pre.M.oiShort pre.M.rawBasisShort pre.LS.rawBasis fq
      ∃ tail : AdlMatcherTailReady f sC px fq,
        tradeNettedCore f.dData mCore f.lpData f.takerData tail.offer.argsBuf tail.sCore = .ok () t ∧
        Market.read t mCore = reducedMktAdl pre.M pre.LL pre.LS fq redL redS ∧
        (redL = pre.LL.rawBasis → Leg.read t (legPtrAt f.takerData pre.slotL) = zeroLeg) ∧
        (redL < pre.LL.rawBasis →
          (Leg.read t (legPtrAt f.takerData pre.slotL)).rawBasis = pre.LL.rawBasis - redL) := by
  obtain ⟨hPre, hMk, hLL, hLS, hSl, _⟩ := adlPre_cast
    (show offerLongPfl f.takerData f.lpData q.mode q.takerIsLong = f.takerData by
      rw [hMode, hDir]
      rfl)
    (show offerShortPfl f.takerData f.lpData q.mode q.takerIsLong = f.lpData by
      rw [hMode, hDir]
      rfl) hMode hDir pre
  obtain ⟨tM, sC, t, hq, hsys, hAg, hH, hD, hE, tail, hCore, hM, hL0, hL1, _, _⟩ :=
    dispatch_oracleAmm_reducing_adl_exists front q entryMem context sequence ctxSpan handler ready
      mCore outside window arrayWindow market freshCtx hPre
      ⟨link.1, hMk ▸ link.2.1, hMk ▸ link.2.2⟩ (hMk ▸ mark) (hMk ▸ im) (hMk ▸ mm)
      stackRoom freshPtr
      (fun tM sC h1 h2 => by
        obtain ⟨tl, hm, hs, hmx, hlm, hmk, hdm⟩ := prepare tM sC h1 h2
        exact ⟨tl, hm.trans hMode.symm, hs.trans hDir.symm, hmx, hlm, hmk, hdm⟩)
      parse len opcode
  rw [hMk, hLL, hLS] at hM
  rw [hMk, hLL, hSl, hMode, hDir] at hL0 hL1
  rw [hMode, hDir] at hCore
  exact ⟨tM, sC, t, hq, hsys, hAg, hH, hD, hE, tail, hCore, hM, hL0, hL1⟩

/-- **Close Long, Mode 1, Active-ADL Allowed, Any Satisfied `limitPrice`**:
    Taker sells to close a Long leg (`q.mode = 1`, `q.takerIsLong = 1`), executing compiled
    `OracleAmmMatcher` (including active ADL `(q.ramping &&& 2) ≠ 0`), real `sysInvokeSignedC`,
    `tradeCore f.dData mCore f.takerData f.lpData`, `handleTradeWithMatcher`, `Core.dispatch`,
    and `Core.entrypoint`. -/
theorem dispatch_oracleAmm_close_long_mode1_adl_exists {input : Ptr} {s sM sQuote : SvmState}
    {f : MatcherFront} (front : matcherFront input s = .ok f sM) (q : AdlReducingMatcher sQuote)
    (hMode : q.mode = 1) (hDir : q.takerIsLong = 1) (entryMem : sQuote.mem = sM.mem)
    (context : f.mcData = q.ctx) (sequence : f.reqSeq = q.reqSeq)
    (ctxSpan : SpanValid q.ctx AmmOff.size)
    (handler : sM.cpiHandler = oracleMatcherCpiHandler q.quote sQuote)
    (ready : ∀ tM, q.quote sQuote = .ok () tM → MatcherCpiReady sM f.wire tM.mem) (mCore : Ptr)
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
    (pre : AdlMatcherPreCoreHyps f.dData mCore f.takerData f.lpData
      (AccountView.keyPtr market) freshCtx q.ctx q.maxQty q.limitPrice 1 1 f sM)
    (link : q.pfl = f.lpData ∧ pre.M.marketId = q.mid ∧
      q.ramping = marketRampingFlags pre.M sM.slot)
    (mark : pre.M.markPrice = q.mark) (im : pre.M.imBps = q.imBps) (mm : pre.M.mmBps = q.mmBps)
    (stackRoom : StackRoom sM 80) (freshPtr : freshCtx = sM.stackSp - 40)
    (prepare : ∀ tM sC, q.quote sQuote = .ok () tM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      ∃ tail : AdlMatcherTailReady f sC (tM.readU64 (q.ctx + AmmOff.quotesBase))
          (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))),
        tail.offer.mode = 1 ∧ tail.offer.takerIsLong = 1 ∧
        tail.offer.maxQty = q.maxQty ∧ tail.offer.limitPrice = q.limitPrice ∧
        tail.offer.mkt = market ∧ AccountView.dataPtr tail.offer.mkt = mCore)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ tM sC t, q.quote sQuote = .ok () tM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      MatcherCoreAgree q.ctx q.ctx f.lpData mCore tM sC ∧
      handleTradeWithMatcher input s = .ok () t ∧ Core.dispatch input s = .ok () t ∧
      Core.entrypoint input s = (0, t) ∧
      let px := tM.readU64 (q.ctx + AmmOff.quotesBase)
      let fq := tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))
      let redL := sideRedVal pre.M.oiLong pre.M.rawBasisLong pre.LL.rawBasis fq
      let redS := sideRedVal pre.M.oiShort pre.M.rawBasisShort pre.LS.rawBasis fq
      ∃ tail : AdlMatcherTailReady f sC px fq,
        tradeCore f.dData mCore f.takerData f.lpData tail.offer.argsBuf tail.sCore = .ok () t ∧
        Market.read t mCore = reducedMktAdl pre.M pre.LL pre.LS fq redL redS ∧
        (redL = pre.LL.rawBasis → Leg.read t (legPtrAt f.takerData pre.slotL) = zeroLeg) ∧
        (redL < pre.LL.rawBasis →
          (Leg.read t (legPtrAt f.takerData pre.slotL)).rawBasis = pre.LL.rawBasis - redL) := by
  obtain ⟨hPre, hMk, hLL, hLS, hSl, _⟩ := adlPre_cast
    (show offerLongPfl f.takerData f.lpData q.mode q.takerIsLong = f.takerData by
      rw [hMode, hDir]
      rfl)
    (show offerShortPfl f.takerData f.lpData q.mode q.takerIsLong = f.lpData by
      rw [hMode, hDir]
      rfl) hMode hDir pre
  obtain ⟨tM, sC, t, hq, hsys, hAg, hH, hD, hE, tail, hCore, hM, hL0, hL1, _, _⟩ :=
    dispatch_oracleAmm_reducing_adl_exists front q entryMem context sequence ctxSpan handler ready
      mCore outside window arrayWindow market freshCtx hPre
      ⟨link.1, hMk ▸ link.2.1, hMk ▸ link.2.2⟩ (hMk ▸ mark) (hMk ▸ im) (hMk ▸ mm)
      stackRoom freshPtr
      (fun tM sC h1 h2 => by
        obtain ⟨tl, hm, hs, hmx, hlm, hmk, hdm⟩ := prepare tM sC h1 h2
        exact ⟨tl, hm.trans hMode.symm, hs.trans hDir.symm, hmx, hlm, hmk, hdm⟩)
      parse len opcode
  rw [hMk, hLL, hLS] at hM
  rw [hMk, hLL, hSl, hMode, hDir] at hL0 hL1
  rw [hMode, hDir] at hCore
  exact ⟨tM, sC, t, hq, hsys, hAg, hH, hD, hE, tail, hCore, hM, hL0, hL1⟩

end Percolator.Verify.TypedOp23CloseLongCor

#print axioms Percolator.Verify.TypedOp23CloseLongCor.dispatch_oracleAmm_close_long_mode4_exists
#print axioms Percolator.Verify.TypedOp23CloseLongCor.dispatch_oracleAmm_close_long_mode1_adl_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23CloseLongCor."
