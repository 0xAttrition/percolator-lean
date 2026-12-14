import Percolator.Verify.TypedOpenOwnerScopedHistory
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedReduceOnlyOffMark
import Percolator.Verify.TypedOp23OracleAmmDispatch
import Percolator.Verify.TypedVaultLpOracleAmmWriteback

/-!
LP-side fill price bounds via compiled `OracleAmmMatcher` and Core Op 23 (Issue #131, Astra 6.3
Finding #5).

Eliminates any assumed `hAgree` bridge: uses `oracleMatcherCpi_writeback32` to derive the executed
compiled `handleOracleAmmQuote` post-state `tQuote` AND its 32-byte `sysInvokeSignedC` writeback
into `settlePre`, unified with Core's `AuthorizedMatcherBand` (`limitPrice = 0` mark-clamped path),
explicit-limit `MatcherLimitRule`, and compiled `OracleAmmMatcher` quote bounds.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmBound

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.OracleAmmMatcher
open Percolator.OracleAdapter Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedHistory Percolator.Verify.TypedOracleAmmSpecs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedOp23OracleAmmDispatch
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedCompanionSuite
open Percolator.Verify.TypedReduceOnlyAdmission Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyForwardPrefix Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmWriteback

/-- Exact unification of `TypedOpenOwnerScopedNi.priceDistance` and
`TypedReduceOnlyOffMark.absDiffNat`. -/
theorem priceDistance_eq_absDiffNat (a b : UInt64) :
    priceDistance a b = absDiffNat a.toNat b.toNat := by
  unfold priceDistance absDiffNat
  split
  · split
    · omega
    · rfl
  · split
    · rfl
    · omega

/-- Exact unification of `coreMaxSlipNat` and Core's `applyExecSpread` band denominator when
`mmBps ≤ imBps`. -/
theorem coreMaxSlipNat_eq_band (markP imBps mmBps : UInt64) (hLe : mmBps ≤ imBps) :
    coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat =
      markP.toNat * (imBps - mmBps).toNat / BPS_DEN.toNat := by
  unfold coreMaxSlipNat floorMulDiv
  rw [UInt64.toNat_sub_of_le _ _ hLe]

/-- Explicit characterization of BOTH Core Op 23 execution-price paths at visited leg `i`:
1. Unconditional sanity `0 < execPrice ≤ MAX_PRICE`.
2. Zero-limit (`limitPrice = 0`, `allowWideClose = 0`): mark-clamped within
   `⌊markPrice * (imBps - mmBps) / BPS_DEN⌋`.
3. Explicit-limit (`limitPrice ≠ 0`, `allowWideClose = 1` wide-close): directional limit
   enforced (`takerBuys → execPrice ≤ limitPrice`, `¬ takerBuys → limitPrice ≤ execPrice`). -/
def LpFillLimitCharacterization (s : SvmState) (ctx : Ptr) (i : UInt64) (M : Market) : Prop :=
  0 < (matcherPrice s ctx i).toNat ∧
  matcherPrice s ctx i ≤ MAX_PRICE ∧
  (matcherLimit s ctx i = 0 →
    priceDistance (matcherPrice s ctx i) M.markPrice ≤
      M.markPrice.toNat * (M.imBps - M.mmBps).toNat / BPS_DEN.toNat) ∧
  (matcherLimit s ctx i ≠ 0 →
    (matcherBuy s ctx i ≠ 0 → matcherPrice s ctx i ≤ matcherLimit s ctx i) ∧
    (matcherBuy s ctx i = 0 → matcherLimit s ctx i ≤ matcherPrice s ctx i))

/-- Every visited leg of a concrete Core Op 23 fill satisfies `LpFillLimitCharacterization`, with
`ctx + 16 = b.dataPtr 5`, `ctx + 24 = k` (`1 ≤ k ≤ 8`), and leg `0` guaranteed executed. -/
theorem concreteMatcherFillRules_characterization {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c metas signers ix pid 6} {post : SvmState}
    (rules : ConcreteMatcherFillRules b post) :
    ∃ (settlePre : SvmState) (ctx : Ptr) (k : UInt64),
      k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64 ∧ 1 ≤ k.toNat ∧ k.toNat ≤ 8 ∧
      settlePre.readU64 (ctx + 16) = b.dataPtr 5 ∧
      settlePre.readU64 (ctx + 24) = k ∧
      settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx 0 settlePre = .ok () post ∧
      LpFillLimitCharacterization settlePre ctx 0
        (Market.read settlePre (AccountView.dataPtr (settlePre.readU64 (settlePre.readU64 (ctx + 8) + 0 * 8)))) ∧
      ∀ (i : UInt64) (s : SvmState),
        MatcherLoopVisit (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx settlePre i s →
        i < MAX_LEGS ∧ i < s.readU64 (ctx + 24) →
        LpFillLimitCharacterization s ctx i
          (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8)))) := by
  obtain ⟨settlePre, ctx, k, hkIx, ⟨hLo, hHi⟩, _, _, hC16, hC24, _, hLoop, hEach⟩ := rules
  have hChar : ∀ (i : UInt64) (s : SvmState),
      MatcherLoopVisit (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx settlePre i s →
      i < MAX_LEGS ∧ i < s.readU64 (ctx + 24) →
      LpFillLimitCharacterization s ctx i
        (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8)))) := by
    intro i s hVis hBnd
    obtain ⟨⟨hPos, hMax, hBuy, hSell⟩, hBand, _⟩ := hEach i s hVis hBnd
    exact ⟨hPos, hMax, hBand, fun hNe => ⟨hBuy hNe, hSell hNe⟩⟩
  have hLeg0 : LpFillLimitCharacterization settlePre ctx 0
      (Market.read settlePre (AccountView.dataPtr (settlePre.readU64 (settlePre.readU64 (ctx + 8) + 0 * 8)))) :=
    hChar 0 settlePre .start ⟨by decide, by
      rw [hC24]
      exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hLo)⟩
  exact ⟨settlePre, ctx, k, hkIx, hLo, hHi, hC16, hC24, hLoop, hLeg0, hChar⟩

/-- Pinned compiled `OracleAmmMatcher.handleOracleAmmQuote` postcondition for an LP portfolio key:
magic, status, sequence echo, fill cap `fillQty ≤ maxQty`, LP portfolio binding, and pinned live
oracle feed validation (`feedAccount` and `feedOwner`). -/
def OracleAmmPinnedQuoteBound (input : Ptr) (sQuote tQuote : SvmState) (lpPflKey : Pubkey) : Prop :=
  ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr)
    (reqSeq maxQty : UInt64),
    Input.parseStrict3 input PErr.aliasedAccounts sQuote = .ok (ctx, feedAcc, lpPfl, ix, progId) sQuote ∧
    d = AccountView.dataPtr ctx ∧
    reqSeq = sQuote.readU64 (ix.ptr + 24) ∧
    maxQty = sQuote.readU64 (ix.ptr + 32 + 16) ∧
    sQuote.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
    readPubkey sQuote (d + AmmOff.lpPfl) = lpPflKey ∧
    (SpanValid d AmmOff.size →
      tQuote.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      tQuote.readU32 (d + AmmOff.status) = 0 ∧
      tQuote.readU64 (d + AmmOff.seq) = reqSeq ∧
      tQuote.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty ∧
      ∃ (s0 s1 : SvmState) (mSlot nAllowed : UInt64) (ft : UInt8) (pin : Bool)
        (maxAge curSlot curTs price conf : UInt64),
        nAllowed = (sQuote.readU8 (d + AmmOff.allowedCount)).toUInt64 ∧
        1 ≤ nAllowed.toNat ∧ nAllowed ≤ MAX_LEGS ∧ mSlot < nAllowed ∧
        parseOracleFeed feedAcc
          (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount)
          (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner)
          (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedId)
          ft pin false maxAge curSlot curTs s0 = .ok (price, conf) s1 ∧
        readPubkey s0 (AccountView.keyPtr feedAcc) =
          readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount) ∧
        readPubkey s0 (AccountView.ownerPtr feedAcc) =
          readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner))

/-- Derive `OracleAmmPinnedQuoteBound` directly from compiled `handleOracleAmmQuote`. -/
theorem oracleAmm_pinned_quote_bound {input : Ptr} {sQuote tQuote : SvmState} {lpPflKey : Pubkey}
    (hRun : handleOracleAmmQuote input sQuote = .ok () tQuote)
    (hLpKey : ∀ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts sQuote = .ok (ctx, feedAcc, lpPfl, ix, progId) sQuote →
      readPubkey sQuote (AccountView.keyPtr lpPfl) = lpPflKey) :
    OracleAmmPinnedQuoteBound input sQuote tQuote lpPflKey := by
  obtain ⟨ctx, feedAcc, lpPfl, ix, progId, d, reqSeq, maxQty,
    hParse, hD, hSeq, hMax, hMag, hLpEq, hPost⟩ :=
    oracleAmm_match_bounds_and_return_header hRun
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, d, reqSeq, maxQty,
    hParse, hD, hSeq, hMax, hMag, hLpEq.symm.trans (hLpKey _ _ _ _ _ hParse), hPost⟩

/-- Composed LP-side Core Op 23 + compiled `OracleAmmMatcher.handleOracleAmmQuote` bound via REAL
`sysInvokeSignedC` CPI execution (`oracleAmmCpiHandler`) and derived 32-byte writeback into
`settlePre` — ZERO assumed `hAgree`! -/
theorem composed_oracleAmm_core_lp_fill_rules {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {ammInput : Ptr} {sSeed : SvmState}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (absent : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId (oracleAmmCpiHandler ammInput sSeed))
    (b : TxSlotBundle c metas signers ix w.progId 6) (target : pKey = b.key 3)
    (hLen5Max : ((mkCanonBundle (progId := w.progId) bounds b.hLen).acct 5).data.size ≤
      MAX_ACCOUNT_DATA_LEN.toNat)
    (coreRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId
        (oracleAmmCpiHandler ammInput sSeed)) = .ok () post)
    (hAmmCtx : ∀ (sM : SvmState) (f : MatcherFront)
        (ctxAcc feedAcc lpPfl : AccountView) (ix' : LeanSVM.ByteSlice) (progId : Ptr),
      matcherFront ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId
          (oracleAmmCpiHandler ammInput sSeed)) = .ok f sM →
      Input.parseStrict3 ammInput PErr.aliasedAccounts { sSeed with mem := sM.mem } =
        .ok (ctxAcc, feedAcc, lpPfl, ix', progId) { sSeed with mem := sM.mem } →
      ctxAcc.dataPtr = (mkCanonBundle (progId := w.progId) bounds b.hLen).dataPtr 5 ∧
      SpanValid ctxAcc.dataPtr AmmOff.size ∧
      readPubkey { sSeed with mem := sM.mem } (AccountView.keyPtr ctxAcc) =
        (mkCanonBundle (progId := w.progId) bounds b.hLen).key 5 ∧
      readPubkey { sSeed with mem := sM.mem } (AccountView.keyPtr lpPfl) = pKey) :
    let bC := mkCanonBundle (progId := w.progId) bounds b.hLen
    (pflOf pre).matcherCtx ≠ Pubkey.zero ∧
    ConcreteMatcherFillRules bC post ∧
    ∃ (f : MatcherFront) (sM sC settlePre tQuote : SvmState) (ctxAcc : AccountView)
      (reqSeq maxQty : UInt64),
      matcherFront ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId
          (oracleAmmCpiHandler ammInput sSeed)) = .ok f sM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      handleOracleAmmQuote ammInput { sSeed with mem := sM.mem } = .ok () tQuote ∧
      matcherBackSetup f sC = .ok () settlePre ∧
      settleMatcherOffersLoop (bC.dataPtr 0) (bC.dataPtr 1) (bC.dataPtr 3) f.ctxBuf 0 settlePre =
        .ok () post ∧
      OracleAmmPinnedQuoteBound ammInput { sSeed with mem := sM.mem } tQuote pKey ∧
      f.k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64 ∧ 1 ≤ f.k.toNat ∧ f.k.toNat ≤ 8 ∧
      settlePre.readU64 (f.ctxBuf + 16) = bC.dataPtr 5 ∧ settlePre.readU64 (f.ctxBuf + 24) = f.k ∧
      ctxAcc.dataPtr = bC.dataPtr 5 ∧
      readPubkey { sSeed with mem := sM.mem } (AccountView.keyPtr ctxAcc) = bC.key 5 ∧
      (∀ off : UInt64, off.toNat < 32 →
        settlePre.readU8 (bC.dataPtr 5 + off) = tQuote.readU8 (ctxAcc.dataPtr + off)) ∧
      settlePre.readU32 (bC.dataPtr 5 + AmmOff.magic) = MAGIC_MRET ∧
      settlePre.readU32 (bC.dataPtr 5 + AmmOff.status) = 0 ∧
      settlePre.readU64 (bC.dataPtr 5 + AmmOff.seq) = reqSeq ∧
      matcherPrice settlePre f.ctxBuf 0 = tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase) ∧
      settlePre.readU64 (settlePre.readU64 (f.ctxBuf + 16) + 16 + 8) =
        tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8) ∧
      (tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8)).toNat ≤ maxQty.toNat ∧
      MatcherLimitRule settlePre f.ctxBuf 0 ∧
      ∀ (i : UInt64) (s : SvmState),
        MatcherLoopVisit (bC.dataPtr 0) (bC.dataPtr 1) (bC.dataPtr 3) f.ctxBuf settlePre i s →
        i < MAX_LEGS ∧ i < s.readU64 (f.ctxBuf + 24) →
        MatcherLimitRule s f.ctxBuf i := by
  obtain ⟨hEnabled, hRules⟩ :=
    open_owner_scoped_step_matcher_rules portfolio lookup absent bounds policy b target coreRun
  obtain ⟨f, sM, sC, settlePre, tQuote, hFront, hSys, hAmmRun, hBack, hLoop,
    hFk, hKLo, hKHi, hC16, hC24, hWrite32⟩ :=
    oracleMatcherCpi_writeback32 bounds b.hLen hLen5Max coreRun
  have hPinned := oracleAmm_pinned_quote_bound hAmmRun (fun ctxA feedA lpA ixA pA hP =>
    (hAmmCtx sM f ctxA feedA lpA ixA pA hFront hP).2.2.2)
  obtain ⟨ctxAcc, feedAcc, lpPfl, ix', progId, d, reqSeq, maxQty,
    hParse, hD, _, _, _, _, hSpanTail⟩ := id hPinned
  obtain ⟨hPtrEq, hSpan, hCtxKey, _⟩ := hAmmCtx sM f ctxAcc feedAcc lpPfl ix' progId hFront hParse
  obtain ⟨hMag, hStat, hSeq, hQtyLe, _⟩ := hSpanTail (hD.symm ▸ hSpan)
  have hResp : ∀ off : UInt64, off.toNat < 32 →
      settlePre.readU8 ((mkCanonBundle (progId := w.progId) bounds b.hLen).dataPtr 5 + off) =
        tQuote.readU8 (ctxAcc.dataPtr + off) := fun off hOff =>
    hPtrEq.symm ▸ hWrite32 off hOff
  have hMagC := (resp32_readU32 hResp AmmOff.magic (by decide)).trans (hD ▸ hMag)
  have hStatC := (resp32_readU32 hResp AmmOff.status (by decide)).trans (hD ▸ hStat)
  have hSeqC := (resp32_readU64 hResp AmmOff.seq (by decide)).trans (hD ▸ hSeq)
  have hPxC : matcherPrice settlePre f.ctxBuf 0 = tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase) := by
    unfold matcherPrice
    rw [hC16]
    simpa only [AmmOff.quotesBase, UInt64.zero_mul, u64_add_0] using
      resp32_readU64 hResp 16 (by decide)
  have hQtyC : settlePre.readU64 (settlePre.readU64 (f.ctxBuf + 16) + 16 + 8) =
      tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8) := by
    rw [hC16]
    have h24 : (16 : UInt64) + 8 = 24 := rfl
    simpa only [AmmOff.quotesBase, u64_add_assoc, h24] using resp32_readU64 hResp 24 (by decide)
  have hLimAll : ∀ (i : UInt64) (s : SvmState),
      MatcherLoopVisit ((mkCanonBundle (progId := w.progId) bounds b.hLen).dataPtr 0)
        ((mkCanonBundle (progId := w.progId) bounds b.hLen).dataPtr 1)
        ((mkCanonBundle (progId := w.progId) bounds b.hLen).dataPtr 3) f.ctxBuf settlePre i s →
      i < MAX_LEGS ∧ i < s.readU64 (f.ctxBuf + 24) → MatcherLimitRule s f.ctxBuf i := fun i s hV hG =>
    matcher_fill_actual_limit (matcherLoopVisit_run hLoop hV) hG
  have hLim0 : MatcherLimitRule settlePre f.ctxBuf 0 :=
    hLimAll 0 settlePre .start ⟨by decide, by
      rw [hC24]
      exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hKLo)⟩
  exact ⟨hEnabled, hRules, f, sM, sC, settlePre, tQuote, ctxAcc, reqSeq, maxQty,
    hFront, hSys, hAmmRun, hBack, hLoop, hPinned, hFk, hKLo, hKHi, hC16, hC24,
    hPtrEq, hCtxKey, hResp, hMagC, hStatC, hSeqC, hPxC, hQtyC,
    UInt64.le_iff_toNat_le.mp (hD ▸ hQtyLe), hLim0, hLimAll⟩

/-- Compiled `OracleAmmMatcher.oracleAmmQuoteBody` reducing fill obeys Core's exact mark-divergence
band `priceDistance px markP ≤ markP * (imBps - mmBps) / BPS_DEN` unconditionally in `mode = 4`
(even when `limitPrice ≠ 0`!), and under Core's divergence guard in `mode = 1`. -/
theorem oracleAmm_reducing_fill_price_band {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP
      (imBps - mmBps) mSlot nAllowed mode takerIsLong isRamping s st k feedP feedC)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (hMode1 : mode = 1 →
      let buying := isBuyingB mode takerIsLong
      let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))
      let ammInv := s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
      let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let maxSkew := s.readU64 (d + AmmOff.maxSkewBps)
      let redSp := s.readU64 (d + AmmOff.reduceSpreadBps)
      let effInv := if ammInv < maxInv then ammInv else maxInv
      let rs := UInt64.ofNat (floorMulDiv effInv.toNat maxSkew.toNat maxInv.toNat)
      let refP := redRef buying markP feedP pad
      let skew := redSkew isRamping rs maxSkew
      absDiffNat (reducingRawValue buying refP skew redSp).toNat
        markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps)
      mSlot nAllowed mode takerIsLong isRamping s = .ok () t ∧
      0 < (t.readU64 (d + AmmOff.quotesBase)).toNat ∧
      (t.readU64 (d + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat ∧
      priceDistance (t.readU64 (d + AmmOff.quotesBase)) markP ≤
        markP.toNat * (imBps - mmBps).toNat / BPS_DEN.toNat ∧
      t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      t.readU32 (d + AmmOff.status) = 0 ∧
      t.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨t, hRun, _, _, hPos, hMax, hDiff, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard hImMm H hMdLt hMode1
  rw [← priceDistance_eq_absDiffNat, coreMaxSlipNat_eq_band markP imBps mmBps hImMm] at hDiff
  exact ⟨t, hRun, hPos, hMax, hDiff, hMag, hSt, hSeq⟩

#print axioms priceDistance_eq_absDiffNat
#print axioms coreMaxSlipNat_eq_band
#print axioms concreteMatcherFillRules_characterization
#print axioms oracleAmm_pinned_quote_bound
#print axioms composed_oracleAmm_core_lp_fill_rules
#print axioms oracleAmm_reducing_fill_price_band

end Percolator.Verify.TypedVaultLpOracleAmmBound

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmBound."
