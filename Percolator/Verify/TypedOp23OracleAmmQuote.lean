import Percolator.Verify.TypedOp23BatchDispatch

/-!
General compiled Oracle AMM reducing quote execution and `k = 1` tail setup certificate for
Op 23 (`TradeWithMatcher`). Supports BOTH reducing modes (`mode = 1` and `mode = 4`), BOTH taker
directions (taker-buys closing short AND taker-sells closing long), ANY `limitPrice` satisfied by
the compiled quote, and post-ADL markets (including active ADL `(ramping &&& 2) ≠ 0` on `mode = 1`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23OracleAmmQuote

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator Percolator.OracleAmmMatcher
open Percolator.OracleAdapter Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedCompanionSuite
open Percolator.Verify.TypedReduceOnlyAdmission Percolator.Verify.TypedReduceOnlyForwardPrefix
open Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMatcherBatchLoop

/-- Quote range established by compiled `OracleAmmMatcher` on a reducing close.
    When `limitPrice = 0`, Core's `PErr.execPriceClamp` divergence guard applies.
    When `limitPrice ≠ 0`, Core sets `allowWideClose = 1` and skips the divergence clamp. -/
def AdlQuoteRange (M : Market) (maxQty limitPrice qty px : UInt64) (mode takerIsLong : UInt8) :
    Prop :=
  0 < qty.toNat ∧ qty.toNat ≤ maxQty.toNat ∧ 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧
    offerLimitOk px limitPrice mode takerIsLong ∧
    (limitPrice = 0 →
      absDiffNat px.toNat M.markPrice.toNat ≤
        coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat)

/-- General live Oracle AMM input data for a reducing quote in `mode = 1` or `mode = 4`,
    either taker direction (`takerIsLong = 0` or `≠ 0`), any satisfied `limitPrice`, and
    post-ADL markets (including active ADL `(ramping &&& 2) ≠ 0` when `mode = 1`). -/
structure AdlReducingMatcher (s : SvmState) where
  ctx : Ptr
  slotPtr : Ptr
  pfl : Ptr
  feed : AccountView
  reqSeq : UInt64
  mid : UInt64
  maxQty : UInt64
  limitPrice : UInt64
  mark : UInt64
  imBps : UInt64
  mmBps : UInt64
  mSlot : UInt64
  nAllowed : UInt64
  mode : UInt8
  takerIsLong : UInt8
  ramping : UInt8
  st : SvmState
  legSlot : UInt64
  feedP : UInt64
  feedC : UInt64
  imMm : mmBps ≤ imBps
  slip : limitPrice = 0 → coreMaxSlipNat mark.toNat imBps.toNat mmBps.toNat < mark.toNat
  mode1Div : mode = 1 → limitPrice = 0 →
    absDiffNat (quotedReducingExecPrice ctx slotPtr pfl mark (imBps - mmBps)
      mode takerIsLong ramping s legSlot feedP feedC).toNat mark.toNat ≤
      coreMaxSlipNat mark.toNat imBps.toNat mmBps.toNat
  limitSat : offerLimitOk
    (quotedReducingExecPrice ctx slotPtr pfl mark (imBps - mmBps)
      mode takerIsLong ramping s legSlot feedP feedC)
    limitPrice mode takerIsLong
  hyps : QuoteHyps ctx slotPtr pfl feed reqSeq mid maxQty mark (imBps - mmBps) mSlot nAllowed
    mode takerIsLong ramping s st legSlot feedP feedC

def AdlReducingMatcher.quote {s : SvmState} (q : AdlReducingMatcher s) : SolanaM Unit :=
  oracleAmmQuoteBody q.ctx q.slotPtr q.pfl q.feed q.reqSeq q.mid q.maxQty q.mark
    (q.imBps - q.mmBps) q.mSlot q.nAllowed q.mode q.takerIsLong q.ramping

/-- Compiled `oracleAmmQuoteBody` succeeds on any `AdlReducingMatcher` (`mode = 1` or `4`,
    both taker directions, any satisfied `limitPrice`, active ADL allowed in `mode = 1`). -/
theorem AdlReducingMatcher.exec_ok {s : SvmState} (q : AdlReducingMatcher s) :
    ∃ tM, q.quote s = .ok () tM ∧ MemStackOr s tM (inSpan q.ctx AmmOff.size) ∧
      0 < (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ∧
      (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ q.maxQty.toNat ∧
      (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ ammInvOf s q.pfl q.legSlot ∧
      0 < (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat ∧
      (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat ∧
      offerLimitOk (tM.readU64 (q.ctx + AmmOff.quotesBase)) q.limitPrice q.mode q.takerIsLong ∧
      (q.limitPrice = 0 →
        absDiffNat (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat q.mark.toNat ≤
          coreMaxSlipNat q.mark.toNat q.imBps.toNat q.mmBps.toNat) ∧
      tM.readU32 (q.ctx + AmmOff.magic) = MAGIC_MRET ∧
      tM.readU32 (q.ctx + AmmOff.status) = 0 ∧
      tM.readU64 (q.ctx + AmmOff.seq) = q.reqSeq := by
  obtain ⟨tM, run, mem, pxEq, fillEq, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_reducing_price_exists q.hyps
  have facts := amm_reducing_facts s q.pfl q.legSlot q.mode q.takerIsLong q.hyps.hk q.hyps.hRed
  have fillPos : 0 < (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat := by
    rw [fillEq]
    simp only [execQty, ammInvOf, q.hyps.hk, ↓reduceIte]
    exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨q.hyps.hq, q.hyps.hmf⟩, facts.2⟩
  have fillMax : (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ q.maxQty.toNat := by
    rw [fillEq]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have fillInv : (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤
      ammInvOf s q.pfl q.legSlot := by
    rw [fillEq]
    exact Nat.min_le_right _ _
  have hPadNat : (UInt64.ofNat (confPadNat q.feedC (s.readU64 (q.ctx + AmmOff.confMultBps)))).toNat =
      confPadNat q.feedC (s.readU64 (q.ctx + AmmOff.confMultBps)) := Nat.mod_eq_of_lt q.hyps.cpb
  have hMdNat : (UInt64.ofNat (floorMulDiv q.mark.toNat (q.imBps - q.mmBps).toNat
      BPS_DEN.toNat)).toNat =
      floorMulDiv q.mark.toNat (q.imBps - q.mmBps).toNat BPS_DEN.toNat :=
    Nat.mod_eq_of_lt q.hyps.mmb
  have hRsBound : floorMulDiv
      (if s.readU64 (q.pfl + PflOff.headerSize + q.legSlot * PflOff.legStride + LegOff.rawBasis) <
          s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)
        then s.readU64 (q.pfl + PflOff.headerSize + q.legSlot * PflOff.legStride + LegOff.rawBasis)
        else s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)).toNat
      (s.readU64 (q.ctx + AmmOff.maxSkewBps)).toNat
      (s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)).toNat < 2 ^ 64 := by
    have le : (if s.readU64 (q.pfl + PflOff.headerSize + q.legSlot * PflOff.legStride +
          LegOff.rawBasis) < s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)
        then s.readU64 (q.pfl + PflOff.headerSize + q.legSlot * PflOff.legStride + LegOff.rawBasis)
        else s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)).toNat ≤
        (s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)).toNat := by
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    exact Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le)
      (s.readU64 (q.ctx + AmmOff.maxSkewBps)).toNat_lt
  have hRsNat : (UInt64.ofNat (floorMulDiv
      (if s.readU64 (q.pfl + PflOff.headerSize + q.legSlot * PflOff.legStride + LegOff.rawBasis) <
          s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)
        then s.readU64 (q.pfl + PflOff.headerSize + q.legSlot * PflOff.legStride + LegOff.rawBasis)
        else s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)).toNat
      (s.readU64 (q.ctx + AmmOff.maxSkewBps)).toNat
      (s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)).toNat)).toNat =
      floorMulDiv
      (if s.readU64 (q.pfl + PflOff.headerSize + q.legSlot * PflOff.legStride + LegOff.rawBasis) <
          s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)
        then s.readU64 (q.pfl + PflOff.headerSize + q.legSlot * PflOff.legStride + LegOff.rawBasis)
        else s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)).toNat
      (s.readU64 (q.ctx + AmmOff.maxSkewBps)).toNat
      (s.readU64 (q.slotPtr + AmmSlotOff.maxInvQty)).toNat := Nat.mod_eq_of_lt hRsBound
  have hP := q.hyps.hpx _ _ _ hPadNat hMdNat hRsNat
  have hDiv : q.limitPrice = 0 →
      absDiffNat (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat q.mark.toNat ≤
        coreMaxSlipNat q.mark.toNat q.imBps.toNat q.mmBps.toNat := by
    intro h0
    obtain ⟨tM', run', _, _, _, _, hD, _, _, _⟩ :=
      oracleAmmQuoteBody_reducing_within_core_guard q.imMm q.hyps (q.slip h0) (fun hm => by
        have hd := q.mode1Div hm h0
        simpa only [quotedReducingExecPrice, hm, reducingBandValue,
          show ((1 : UInt8) == 1) = true from rfl, ↓reduceIte] using hd)
    have hEq : tM' = tM := by
      have h := run'.symm.trans run
      injection h
    exact hEq ▸ hD
  refine ⟨tM, run, mem, fillPos, fillMax, fillInv, pxEq ▸ hP.2.2.2.1, pxEq ▸ hP.2.2.2.2,
    pxEq ▸ q.limitSat, hDiv, hMag, hSt, hSeq⟩

/-- Caller stack setup, offer decoding, and argument stores for a single-offer (`k = 1`) Oracle AMM
    reducing close in `mode = 1` or `mode = 4`, either taker direction, and any `limitPrice`.
    Zero `loopFrame` assumption: loop-count preservation is derived automatically from `Below`. -/
structure AdlMatcherTailReady (f : MatcherFront) (sC : SvmState) (px fq : UInt64) where
  sLoop : SvmState
  sCore : SvmState
  offer : MatcherOffer
  setup : matcherBackSetup f sC = .ok () sLoop
  frame : MemStackOr sC sLoop (fun _ => False)
  read : matcherOfferRead f.ctxBuf 0 sLoop = .ok offer sLoop
  count : offer.k = 1
  modeOk : offer.mode = 1 ∨ offer.mode = 4
  context : offer.mcData = f.mcData
  write : matcherOfferWrite offer px fq sLoop = .ok () sCore
  quad : QuadFrame f.dData (AccountView.dataPtr offer.mkt)
    (offerLongPfl f.takerData f.lpData offer.mode offer.takerIsLong)
    (offerShortPfl f.takerData f.lpData offer.mode offer.takerIsLong)
  stackLe : sLoop.stackSp.toNat ≤ sC.stackSp.toNat
  room : StackRoom sLoop 704
  align : sLoop.stackSp.toNat % 8 = 0
  slot : sLoop.slot = sC.slot
  argsBound : offer.argsBuf.toNat + 40 ≤ sC.stackSp.toNat
  argsBase : offer.argsBuf = sC.stackSp - 40 - 40
  ctxAbove : sC.stackSp.toNat ≤ f.ctxBuf.toNat
  ctxHi : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat

/-- `matcherOfferRead` directly pins `s.readU64 (ctx + 24) = o.k`. -/
theorem matcherOfferRead_k {ctx i : Ptr} {o : MatcherOffer} {s : SvmState}
    (h : matcherOfferRead ctx i s = .ok o s) : s.readU64 (ctx + 24) = o.k := by
  unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h
  exact congrArg MatcherOffer.k h.1

end Percolator.Verify.TypedOp23OracleAmmQuote

#print axioms Percolator.Verify.TypedOp23OracleAmmQuote.AdlReducingMatcher.exec_ok
#print axioms Percolator.Verify.TypedOp23OracleAmmQuote.matcherOfferRead_k
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23OracleAmmQuote."
