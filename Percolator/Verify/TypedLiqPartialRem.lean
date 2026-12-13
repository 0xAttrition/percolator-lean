/-
  Issue #137 Part 1: Partial-liquidation remainder rule directly on compiled `handleLiquidate`.
  For every successful compiled `handleLiquidate` (classic SPL and Token-2022) with
  `rawClose < rawB`, proves `shortfall = 0`, `mode = 1`, all five remainder guards
  (`remCap > 0`, `remEff > 0`, `postAvail > 0`, `postEq ≥ remMm`, `remMm ≥ minMm`), exact
  post-state equity `≥ cachedMm'`, isolated-firewall self-sufficiency (`cachedMm' ≤ lockedMm' + posPnl'`),
  and exact `commitTx` account readback.
-/
import Percolator.Verify.TypedLiqPrefix
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqTailPost Percolator.Verify.TypedLiqFeeCpi
open Percolator.Verify.TypedLiqPrefix

namespace Percolator.Verify.TypedLiqPartialRem

/-- Post-state summary of a compiled partial liquidation (`rawClose < rawB`) on `commitTx`. -/
structure PartialLiqPost {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (b : TxSlotBundle c metas sg ix pid 7) (sPost : SvmState)
    (slotIdx rawB rawClose : UInt64) (side : UInt8) : Prop where
  hi         : slotIdx.toNat < 8
  openSide   : side ≠ SIDE_FLAT
  partialLt  : rawClose.toNat < rawB.toNat
  mktEq      : mktOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 1)) =
    Market.read sPost (b.dataPtr 1)
  pflEq      : pflOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) =
    PortfolioHeader.read sPost (b.dataPtr 2)
  legEq      : legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) slotIdx.toNat =
    Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)
  mfe        : MarginFieldsEq (mktOf (b.acct 1)) (Market.read sPost (b.dataPtr 1))
  mktIdEq    : (Market.read sPost (b.dataPtr 1)).marketId = (mktOf (b.acct 1)).marketId
  legSide    : (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).side = side
  legRaw     : (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis = rawB - rawClose
  legEntryK  : (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).entryK =
    sideK side (Market.read sPost (b.dataPtr 1))
  remCapPos  : 0 < legCloseCapNat (rawB - rawClose).toNat
    (sideOi side (Market.read sPost (b.dataPtr 1))).toNat
    (sideRaw side (Market.read sPost (b.dataPtr 1))).toNat
  remEffPos  : 0 < effQtyCeilNat (rawB - rawClose).toNat
    (sideOi side (Market.read sPost (b.dataPtr 1))).toNat
    (sideRaw side (Market.read sPost (b.dataPtr 1))).toNat
  postAvail  : 0 < (PortfolioHeader.read sPost (b.dataPtr 2)).capital.toNat +
    (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat
  remMmGeMin : (Market.read sPost (b.dataPtr 1)).minMm.toNat ≤
    (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).cachedMm.toNat
  mmSynced   : (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).cachedMm.toNat =
    newMarginNat (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx))
      (Market.read sPost (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)).mmBps
  postEqGe   : (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).cachedMm.toNat ≤
    (PortfolioHeader.read sPost (b.dataPtr 2)).capital.toNat +
    (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat +
    (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).posPnl.toNat
  firewallGe : (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).cachedMm.toNat ≤
    (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat +
    (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).posPnl.toNat
  firstLeg   : ∀ j : Nat, j < slotIdx.toNat →
    (legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) j).active = 0 ∨
    (legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) j).marketId ≠
      (Market.read sPost (b.dataPtr 1)).marketId
  legActive  : (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 ∧
    (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).marketId =
      (Market.read sPost (b.dataPtr 1)).marketId

/-- **Issue #137 Part 1 (compiled `handleLiquidate`, both SPL and Token-2022):**
    For every successful compiled `handleLiquidate` with `rawClose < rawB` (partial liquidation),
    proves `shortfall = 0`, `mode = 1`, all five remainder guards (`remCap > 0`, `remEff > 0`,
    `postAvail > 0`, `postEq ≥ remMm`, `remMm ≥ minMm`), post-state equity `≥ cachedMm'`,
    isolated-firewall self-sufficiency (`cachedMm' ≤ lockedMm' + posPnl'`), and `commitTx`
    account readback. Every existential witness is deterministically bound by `LiqCallBound`. -/
theorem handleLiquidate_partial_post_healthy {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas sg ix pid 7) (slice : LeanSVM.ByteSlice) (mode side : UInt8)
      (reqQty rawB slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState),
      LiqCallBound hCpi b slice mode side reqQty rawB slotIdx curSlot mid shortfall sIn sSettle ∧
      let H_s := PortfolioHeader.read sSettle (b.dataPtr 2)
      let L_s := Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)
      let rawClose := liqRawClose shortfall H_s.capital L_s.lockedMm reqQty rawB
      slotIdx.toNat < 8 ∧
      (rawClose.toNat < rawB.toNat →
        shortfall = 0 ∧ mode = 1 ∧ PartialLiqPost b sPost slotIdx rawB rawClose side) := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pidPtr, mode, side, n, reqQty,
      rawB, slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh,
      hU, hN, hModeL, hReqL, hDMP, hMD, hPD, hVM, _, hi, hSideNe, hRawPos, _, hClock, hIn,
      hMid, hLoc, hSideIn, hRawIn, hSettle, hFr, hStAll, hMPFr, hPostFresh⟩ :=
    handleLiquidate_to_postFresh hSp0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  refine ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
    ⟨hU, hModeL, hReqL, hClock, hMid, hLoc, hSideIn, hRawIn, hSettle⟩, hi, fun hPartial => ?_⟩
  have hSf0 : shortfall = 0 := liqRawClose_lt_shortfall_zero hPartial
  let rc := liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB
  have hRemPos : 0 < (rawB - rc).toNat := by
    rw [MathAuto.toNat_sub_eq (Nat.le_of_lt hPartial)]
    omega
  have hSpFr : StackRoom sFresh 64 := StackStep.room_after (k := 336) (hSp0.mono (by omega)) hStAll
  obtain ⟨hCapFitS, hModeOrSf, liqFee, _, _, sFeeIn, sFee, _, _, hRemOk, hStFee, hMPFee,
      hFeeBlk, hTail⟩ :=
    liqPostFresh_partial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSpFr pf.vm hRemPos hPostFresh
  have hMode1 : mode = 1 := hModeOrSf.elim id fun h => by
    rw [hSf0, UInt64.toNat_zero] at h
    omega
  subst hMode1
  have hSpIn : StackRoom sIn 128 :=
    StackStep.room_after (need := 128) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hLocSpec := findLegLoop_spec (h := hLoc)
  have hA := hLocSpec.2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  have hLocMid : (Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx)).marketId = mid :=
    hLocSpec.2.elim (·.2.2.1.2) fun h => absurd (h.1 ▸ hi) (by decide)
  have hLocPrev : ∀ j : Nat, j < slotIdx.toNat →
      (Leg.read sIn (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).active = 0 ∨
      (Leg.read sIn (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).marketId ≠ mid := fun j hj => by
    have hju : (UInt64.ofNat j).toNat < slotIdx.toNat := by
      rw [ofNat_toNat' (Nat.lt_trans hj hi)]
      exact hj
    have hNm := hLocSpec.2.elim (fun hc => hc.2.2.2 (UInt64.ofNat j) (Nat.zero_le _) hju) fun h =>
      absurd (h.1 ▸ hi) (by decide)
    by_cases h0 : (Leg.read sIn (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).active = 0
    · exact Or.inl h0
    · exact Or.inr fun hEq => hNm ⟨h0, hEq⟩
  have hMIn : Market.read sIn (b.dataPtr 1) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ hx => hx)
  have hMidEq : mid = (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).marketId := by
    rw [← hMIn]
    exact ((Market.get_marketId_ok_iff ..).mp hMid).1
  have hSideEqIn : (Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx)).side = side :=
    ((Leg.get_side_ok_iff ..).mp hSideIn).1.symm
  have hRawEqIn : (Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis = rawB :=
    ((Leg.get_rawBasis_ok_iff ..).mp hRawIn).1.symm
  have hSetProps := settleAndRefreshLeg_margin_and_settled pf hi (hSpIn.mono (by omega)) hSettle
  obtain ⟨hSetAct, hSetMid, hSetOth⟩ := settleAndRefreshLeg_leg_id pf hi (hSpIn.mono (by omega)) hSettle
  have hMemFrFee : MemStackOr sSettle sFeeIn (fun _ => False) :=
    MemStackOr.trans_same hFr.1 hStFee.2.1
  have hMFr : Market.read sFresh (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm hFr.1 (fun _ _ hx => hx)
  have hMFeeIn : Market.read sFeeIn (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm hMemFrFee (fun _ _ hx => hx)
  obtain ⟨hHdrFeeIn, hLegFeeIn⟩ := pfl_read_frame pf hMemFrFee (fun _ _ hx => hx)
  obtain ⟨c2, _, _⟩ := o13_settle_cert pf hi (hSpIn.mono (by omega)) hA hSettle
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMemFrFee)
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  have roomFeeIn : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hStFee.1)
  have hLeAvail : liqFee.toNat ≤ (PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat := by
    have := hRemOk.availSub
    rwa [MathAuto.toNat_add_eq hCapFitS] at this
  have feeOut := liqFeeBlock_dmp_preserve b accounts pf hnd hPol hNe22 hVM hi
    (congrArg PortfolioHeader.capital hHdrFeeIn)
    (congrArg Leg.lockedMm (hLegFeeIn slotIdx hi)) hLeAvail prefixFrame
    (hMPFr.trans hMPFee) roomFeeIn hFeeBlk
  obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ :=
    liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
  have hds53 : ∀ j ∈ ([5, 3] : List Nat), j = 3 ∨ j = 5 := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have agree6 := agree6_of_feeFoot hnd hds53 feeOut.feeFoot
  have hLen := b.hLen
  have feeHdr0 : AccMemUnchanged (b.sPreCpi hCpi) sFee (b.slotPtr 0) 88 := fun _ hx =>
    (mem_clean feeOut.feeFoot (by omega) (b.hNonDup 0 (hnd 0)) (by decide) (Or.inr rfl)
      (Nat.le_add_right 88 _) hx).symm
  obtain ⟨b8, rfl, ts⟩ := TypedLiqEnv4.takeover_accounts b.hB hCpi b hnd agree6
    (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr0).1 hN hn9 pf
    (size_le accounts.hD accounts.szD) (size_le accounts.hM accounts.szM)
    (size_le accounts.hP accounts.szP) hlq hG
  have hLSetEk : (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).entryK =
      sideK side (Market.read sSettle (b.dataPtr 1)) := by
    have h1 := hSetProps.2.2.2.1 (hSideEqIn ▸ hSideNe) (hRawEqIn ▸ hRawPos)
    dsimp only [TxSlotBundle.dataPtr] at hSideEqIn ⊢
    rw [hSideEqIn] at h1
    exact h1.trans (hSetProps.1.sideK_eq side).symm
  have hLFeeSide : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).side = side :=
    feeOut.sideEq.trans ((congrArg Leg.side (hLegFeeIn slotIdx hi)).trans (hSetProps.2.1.trans hSideEqIn))
  have hLFeeRaw : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis = rawB :=
    feeOut.rawEq.trans ((congrArg Leg.rawBasis (hLegFeeIn slotIdx hi)).trans (hSetProps.2.2.1.trans hRawEqIn))
  have hLFeeEk : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).entryK =
      sideK side (Market.read sFee (b.dataPtr 1)) := by
    have h1 := feeOut.ekEq
    have h2 := hLegFeeIn slotIdx hi
    have h3 := feeOut.mktEq
    dsimp only [TxSlotBundle.dataPtr] at h1 h2 h3 hMFeeIn hLSetEk ⊢
    rw [h1, h2, h3, hMFeeIn]
    exact hLSetEk
  have hLFeePnl : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).posPnl =
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).posPnl :=
    feeOut.pnlEq.trans (congrArg Leg.posPnl (hLegFeeIn slotIdx hi))
  have hCapFitFee : (PortfolioHeader.read sFee (b.dataPtr 2)).capital.toNat +
      (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat < 2 ^ 64 := by
    have := feeOut.capLeg
    omega
  have hPostM1 := mode1Rest_partial_post pf hi ts.frame feeOut.roomFee
    (hLFeeSide ▸ hSideNe) (hLFeeRaw ▸ hPartial) hCapFitFee rest
  obtain ⟨hM1Act, hM1Mid, hM1Oth⟩ := mode1Rest_partial_leg_id pf hi ts.frame feeOut.roomFee
    (hLFeeSide ▸ hSideNe) (hLFeeRaw ▸ hPartial) rest
  have hMPreEq : mktOf (b.acct 1) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) := by
    have h1 : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) :=
      (TxBuilderAuto.readStruct b (hnd 1) (svm_codec Market) (size_le accounts.hM accounts.szM)).symm
    exact h1.trans (dmp_mkt_mem (serializeTxWithCpi_mem c metas sg ix pid hCpi) _).symm
  have hMfeAll : MarginFieldsEq (mktOf (b.acct 1)) (Market.read sPost (b.dataPtr 1)) := by
    rw [hMPreEq, ← hMIn]
    exact hSetProps.1.trans ((hMFeeIn.symm.trans feeOut.mktEq.symm) ▸ hPostM1.1)
  have hMfeFrPost : MarginFieldsEq (Market.read sFresh (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) := by
    rw [hMFr, ← hMFeeIn, ← feeOut.mktEq]
    exact hPostM1.1
  have hAvailSubNat : ((PortfolioHeader.read sSettle (b.dataPtr 2)).capital +
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm - liqFee).toNat =
      (PortfolioHeader.read sFee (b.dataPtr 2)).capital.toNat +
      (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat := by
    have hSub := MathAuto.toNat_sub_eq hRemOk.availSub
    have hAdd := MathAuto.toNat_add_eq hCapFitS
    have hFee := feeOut.capLeg
    dsimp only [TxSlotBundle.dataPtr] at hSub hAdd hFee ⊢
    omega
  have hOiEq : sideOi side (Market.read sPost (b.dataPtr 1)) =
      sideOi side (Market.read sFresh (b.dataPtr 1)) := by
    simp only [sideOi, hMfeFrPost.oiLong, hMfeFrPost.oiShort]
  have hRawSEq : sideRaw side (Market.read sPost (b.dataPtr 1)) =
      sideRaw side (Market.read sFresh (b.dataPtr 1)) := by
    simp only [sideRaw, hMfeFrPost.rawBasisLong, hMfeFrPost.rawBasisShort]
  have hMFrFee : Market.read sFresh (b.dataPtr 1) = Market.read sFee (b.dataPtr 1) :=
    hMFr.trans (hMFeeIn.symm.trans feeOut.mktEq.symm)
  have hRemRawEq : rawB - rc = (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis - rc :=
    congrArg (· - rc) hLFeeRaw.symm
  have hRemMinFee := hRemOk.remMmGeMin
  have hRemEqFee := hRemOk.postEqGe
  dsimp only [TxSlotBundle.dataPtr] at hMFrFee hLFeeSide hRemRawEq hLFeePnl hAvailSubNat hRemMinFee hRemEqFee
  rw [hMFrFee, ← hLFeeSide, hRemRawEq] at hRemMinFee hRemEqFee
  rw [hAvailSubNat, ← hLFeePnl] at hRemEqFee
  obtain ⟨hPostEq, hFireGe⟩ := hPostM1.2.2.2.2.2.2.2.2.2 hRemMinFee hRemEqFee
  have hCmEq := hPostM1.2.2.2.2.2.2.1 hRemMinFee
  have hU2 := (TypedLiqId.mode1_rest pf hi ts.frame feeOut.roomFee rest).1
  obtain ⟨oQ, eQ, typed, _, _⟩ := ts.account
  have hz7 : (c.acctOrEmpty (metas[7]'(Nat.lt_of_lt_of_le (by decide) b8.hLen)).key).data.size =
      PflOff.size.toNat :=
    AgaveAuto.acctOrEmpty_eq_of_lookup eQ ▸ (portfolioLayout_totalSize ▸ typed.2.1)
  have victimDirt {x : Ptr} (hx : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
      DirtyData b ([0, 1, 2] ++ [7]) x :=
    let ⟨j, hj, mem, nj, lo, hi'⟩ := dirty_lift (pflFoot_inDirty b hnd accounts hx)
    ⟨j, hj, List.mem_append_left [7] mem, nj, lo, hi'⟩
  have tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
    hU2.2.2.2.weaken fun x hx => hx.elim victimDirt fun h => h.elim (victimDirt ∘ Or.inl) fun h =>
      h.elim (victimDirt ∘ Or.inr ∘ Or.inl) (span7_dirty b8 ts.canonical hz7)
  have hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
      (fun x => (DirtyData b ([0, 1, 2] ++ [7]) x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat) :=
    (feeOut.feeFoot.trans tailFoot).weaken fun _ h => h.elim
      (Or.imp_left (Or.imp_left fun ⟨j, hj, m, nj, s1, s2⟩ =>
        ⟨j, hj, List.mem_append_left [7] m, nj, s1, s2⟩)) (Or.inl ∘ Or.inl)
  obtain ⟨hMktRd, hPflRd, hLegRdAll⟩ := commit_readback_mkt_pfl b accounts hnd hAllMem
  have hMidPostEq : (Market.read sPost (b.dataPtr 1)).marketId = mid :=
    hMfeAll.marketId.trans (hMPreEq ▸ hMidEq.symm)
  refine ⟨hSf0, rfl, hi, hSideNe, hPartial, hMktRd, hPflRd,
    by simpa only [UInt64.ofNat_toNat] using hLegRdAll slotIdx.toNat hi,
    hMfeAll, hMfeAll.marketId, hPostM1.2.1.trans hLFeeSide,
    hPostM1.2.2.1.trans (congrArg (· - rc) hLFeeRaw),
    hPostM1.2.2.2.1.trans (hLFeeEk.trans (hPostM1.1.sideK_eq side).symm),
    hOiEq ▸ hRawSEq ▸ hRemOk.remCapPos, hOiEq ▸ hRawSEq ▸ hRemOk.remEffPos,
    (hPostM1.2.2.2.2.2.2.2.1.trans hAvailSubNat.symm).symm ▸ hRemOk.postAvail,
    hPostM1.1.minMm.symm ▸ hCmEq.symm ▸ hRemMinFee,
    hPostM1.2.2.2.2.2.1, hPostEq, hFireGe, ?_, ?_⟩
  · intro j hj
    have hj8 : j < 8 := Nat.lt_trans hj hi
    have hju8 : (UInt64.ofNat j).toNat < 8 := Specs.ofNat_lt8 hj8
    have hne : UInt64.ofNat j ≠ slotIdx := ofNat_ne hj8 (Nat.ne_of_lt hj)
    have hEqJ : Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) =
        Leg.read sIn (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
      (hM1Oth _ hju8 hne).trans ((feeOut.otherLegs _ hju8 hne).trans
        ((hLegFeeIn _ hju8).trans (hSetOth _ hju8 hne)))
    rw [hLegRdAll j hj8, hEqJ, hMidPostEq]
    exact hLocPrev j hj
  · refine ⟨?_, ?_⟩
    · exact ((hM1Act.trans feeOut.actEq).trans
        ((congrArg Leg.active (hLegFeeIn slotIdx hi)).trans hSetAct)).symm ▸ hA
    · exact ((hM1Mid.trans feeOut.midEq).trans
        ((congrArg Leg.marketId (hLegFeeIn slotIdx hi)).trans (hSetMid.trans hLocMid))).trans
        hMidPostEq.symm

end Percolator.Verify.TypedLiqPartialRem

#print axioms Percolator.Verify.TypedLiqPartialRem.handleLiquidate_partial_post_healthy
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqPartialRem."
