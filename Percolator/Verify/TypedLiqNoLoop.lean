/-
  Issue #137 Part 2: No liquidation loop in the same slot without an oracle step.
  Proves directly on compiled `handleLiquidate` that any settled healthy leg causes `handleLiquidate`
  to return `.err`, and composes with Part 1 (`handleLiquidate_partial_post_healthy`) to show that
  after any partial liquidation (`rawClose < rawB`), a second `handleLiquidate` on the same leg in
  the same slot with no oracle step between (even if `freeCap` drops to 0 or other legs change)
  must error.
-/
import Percolator.Verify.TypedLiqPartialRem
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqPrefix Percolator.Verify.TypedLiqPartialRem

namespace Percolator.Verify.TypedLiqNoLoop

private theorem liqPostFresh_trigger (dex mkt victim liqTok mint vault tokProg : AccountView)
    (lp : Ptr) (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64)
    (mode side : UInt8) (tail : SolanaM Unit) {s0 sPost : SvmState}
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap
      legLock legMm shortfall mode side tail s0 = .ok () sPost) :
    0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat := by
  unfold liqPostFresh at h
  svm_peel_body h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hreq
  rcases hreq with hSf | hLt
  · exact Or.inl (UInt64.lt_iff_toNat_lt.mp hSf)
  · refine Or.inr ?_
    have h1 := UInt64.lt_iff_toNat_lt.mp hLt
    omega

private theorem findLegLoop_unique_of_first {s : SvmState} {p mid slotIdx : UInt64}
    (hLoc : findLegLoop p mid 0 s = .ok slotIdx s) (hi : slotIdx.toNat < 8)
    {tIdx : Nat} (ht8 : tIdx < 8)
    (hAct : (Leg.read s (legPtrAt p (UInt64.ofNat tIdx))).active ≠ 0)
    (hMid : (Leg.read s (legPtrAt p (UInt64.ofNat tIdx))).marketId = mid)
    (hPrev : ∀ j : Nat, j < tIdx →
      (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0 ∨
      (Leg.read s (legPtrAt p (UInt64.ofNat j))).marketId ≠ mid) :
    slotIdx = UInt64.ofNat tIdx := by
  have hSpec := (findLegLoop_spec (h := hLoc)).2.elim id fun h => absurd (h.1 ▸ hi) (by decide)
  have hEq : slotIdx.toNat = tIdx := by
    rcases Nat.lt_trichotomy slotIdx.toNat tIdx with hLt | hEq | hGt
    · exfalso
      rcases hPrev slotIdx.toNat hLt with hA0 | hNe
      · exact hSpec.2.2.1.1 (by simpa only [UInt64.ofNat_toNat] using hA0)
      · exact hNe (by simpa only [UInt64.ofNat_toNat] using hSpec.2.2.1.2)
    · exact hEq
    · exfalso
      have htu : (UInt64.ofNat tIdx).toNat < slotIdx.toNat := by
        rw [ofNat_toNat' ht8]
        exact hGt
      exact hSpec.2.2.2 (UInt64.ofNat tIdx) (Nat.zero_le _) htu ⟨hAct, hMid⟩
  exact UInt64.toNat_inj.mp (by rw [hEq, ofNat_toNat' ht8])

private theorem pre_readback_dmp {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (accounts : DMPCtx c metas sg ix pid)
    (hnd : ∀ i, b.nonDup i = true) :
    Market.read (b.sPreCpi hCpi) (b.dataPtr 1) = mktOf (b.acct 1) ∧
    PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) = pflOf (b.acct 2) ∧
    (∀ j : Nat, j < 8 →
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legOf (b.acct 2) j) := by
  have hMem : (b.sPreCpi hCpi).mem = b.sPre.mem := serializeTxWithCpi_mem c metas sg ix pid hCpi
  have hSzP : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    have h1 : PflOff.size.toNat ≤ (b.acct 2).data.size := size_le accounts.hP accounts.szP
    have h2 : portfolioLayout.totalSize.toNat = PflOff.size.toNat := by decide
    omega
  obtain ⟨hH0, hL0, _⟩ := portfolioLayout.readBytes_pre b (i := 2) (hnd 2) hSzP
  refine ⟨(dmp_mkt_mem hMem _).trans
      (TxBuilderAuto.readStruct b (hnd 1) (svm_codec Market) (size_le accounts.hM accounts.szM)),
    (dmp_hdr_mem hMem _).trans hH0.symm, fun j hj => ?_⟩
  have hLegMem : Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) =
      Leg.read b.sPre (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    simp only [Leg.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, hMem]
  exact hLegMem.trans (hL0 j hj).symm

/-- Any compiled `handleLiquidate` targeting a settled (`entryK = sideK`) healthy
    (`newMarginNat ≤ freeCap + lockedMm + posPnl`) leg at its first matching slot `tIdx`
    must return an error. -/
theorem handleLiquidate_errors_of_settled_healthy {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas sg ix) {mktKey pflKey : Pubkey} {tIdx : Nat} (ht8 : tIdx < 8)
    (hKeys : ∀ (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      (metas[1]'h1).key = mktKey ∧ (metas[2]'h2).key = pflKey)
    (hActive : (legOf (c.acctOrEmpty pflKey) tIdx).active ≠ 0 ∧
      (legOf (c.acctOrEmpty pflKey) tIdx).marketId = (mktOf (c.acctOrEmpty mktKey)).marketId)
    (hFirst : ∀ j : Nat, j < tIdx →
      (legOf (c.acctOrEmpty pflKey) j).active = 0 ∨
      (legOf (c.acctOrEmpty pflKey) j).marketId ≠ (mktOf (c.acctOrEmpty mktKey)).marketId)
    (hSide : (legOf (c.acctOrEmpty pflKey) tIdx).side ≠ SIDE_FLAT)
    (hRaw : 0 < (legOf (c.acctOrEmpty pflKey) tIdx).rawBasis.toNat)
    (hSettled : (legOf (c.acctOrEmpty pflKey) tIdx).entryK =
      sideK (legOf (c.acctOrEmpty pflKey) tIdx).side (mktOf (c.acctOrEmpty mktKey)))
    (hHealthy : newMarginNat (legOf (c.acctOrEmpty pflKey) tIdx) (mktOf (c.acctOrEmpty mktKey))
        (mktOf (c.acctOrEmpty mktKey)).mmBps ≤
      (pflOf (c.acctOrEmpty pflKey)).capital.toNat +
        (legOf (c.acctOrEmpty pflKey) tIdx).lockedMm.toNat +
        (legOf (c.acctOrEmpty pflKey) tIdx).posPnl.toNat) :
    ∃ (code : UInt64) (st : SvmState),
      handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .err code st := by
  cases hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) with
  | err code st => exact ⟨code, st, rfl⟩
  | ok _ sPost =>
    exfalso
    have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
      (k := 2048) (by omega)
    obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pidPtr, mode, side, n, reqQty,
        rawB, slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh,
        hU, _, _, _, hDMP, hMD, hPD, _, _, hi, _, _, _, _, hIn,
        hMid, hLoc, _, _, hSettle, _, _, _, hPostFresh⟩ :=
      handleLiquidate_to_postFresh hSp0
        (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
          (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
    obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
      liquidation_accounts hB hCpi hU hDMP hMD hPD
    have hLen := b.hLen
    obtain ⟨hK1, hK2⟩ := hKeys (by omega) (by omega)
    obtain ⟨hM0, hH0, hL0⟩ := pre_readback_dmp b accounts hnd
    have hMIn : Market.read sIn (b.dataPtr 1) = mktOf (c.acctOrEmpty mktKey) := by
      have h1 := Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ hx => hx)
      exact h1.trans (hM0.trans (congrArg (fun k => mktOf (c.acctOrEmpty k)) hK1))
    obtain ⟨hHIn0, hLIn0⟩ := pfl_read_frame pf hIn.1 (fun _ _ hx => hx)
    have hHIn : PortfolioHeader.read sIn (b.dataPtr 2) = pflOf (c.acctOrEmpty pflKey) :=
      hHIn0.trans (hH0.trans (congrArg (fun k => pflOf (c.acctOrEmpty k)) hK2))
    have hLIn : ∀ j : Nat, j < 8 →
        Leg.read sIn (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) =
          legOf (c.acctOrEmpty pflKey) j := fun j hj => by
      have h1 := hLIn0 (UInt64.ofNat j) (Specs.ofNat_lt8 hj)
      exact h1.trans ((hL0 j hj).trans (congrArg (fun k => legOf (c.acctOrEmpty k) j) hK2))
    have hMidEq : mid = (mktOf (c.acctOrEmpty mktKey)).marketId := by
      rw [← hMIn]
      exact ((Market.get_marketId_ok_iff ..).mp hMid).1
    have hSlotEq : slotIdx = UInt64.ofNat tIdx :=
      findLegLoop_unique_of_first hLoc hi ht8
        ((hLIn tIdx ht8).symm ▸ hActive.1)
        ((congrArg Leg.marketId (hLIn tIdx ht8)).trans (hActive.2.trans hMidEq.symm))
        (fun j hj => by
          have hJ := hLIn j (Nat.lt_trans hj ht8)
          dsimp only [TxSlotBundle.dataPtr] at hJ
          rw [hJ, hMidEq]
          exact hFirst j hj)
    have hSpIn : StackRoom sIn 128 :=
      StackStep.room_after (need := 128) (k := 40) (hSp0.mono (by omega)) hIn.2
    have hSet := settleAndRefreshLeg_margin_and_settled pf hi (hSpIn.mono (by omega)) hSettle
    have hLTgt : Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx) = legOf (c.acctOrEmpty pflKey) tIdx := by
      rw [hSlotEq]
      exact hLIn tIdx ht8
    dsimp only [TxSlotBundle.dataPtr] at hMIn hHIn hLTgt
    have hSetEk : (Leg.read sIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).entryK =
        sideK (Leg.read sIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).side
          (Market.read sIn (AccountView.dataPtr (b.slotPtr 1))) := by
      rw [hLTgt, hMIn]
      exact hSettled
    obtain ⟨hSf0, hEqPres, hCmEq⟩ := hSet.2.2.2.2.1 (hLTgt ▸ hSide) (hLTgt ▸ hRaw) hSetEk
    rcases liqPostFresh_trigger _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPostFresh with hSfPos | hUnhealthy
    · rw [hSf0, UInt64.toNat_zero] at hSfPos
      omega
    · rw [hEqPres, hCmEq, hHIn, hLTgt, hMIn] at hUnhealthy
      omega

/-- **Issue #137 Part 2 (same-slot no liquidation loop, resilient to `freeCap` / other-leg changes):**
    Given a compiled partial liquidation post-state `PartialLiqPost b sPost slotIdx rawB rawClose side`
    and ANY subsequent chain state `c2` with no oracle/margin-field step on this market
    (`MarginFieldsEq`) where the target leg itself is still at `slotIdx` (and no earlier matching leg
    was inserted), ANY second compiled `handleLiquidate` on `(b.key 1, b.key 2)` MUST ERROR — even if
    other legs were liquidated or `freeCap` dropped to `0` in between. -/
theorem handleLiquidate_partial_second_errors_of_post {c c2 : Chain}
    {metas metas2 : List TxAccMeta} {sg sg2 : List Pubkey} {ix ix2 : ByteArray}
    {pid pid2 : Pubkey} {hCpi2 : VerifyCpiHandler}
    {b : TxSlotBundle c metas sg ix pid 7} {sPost : SvmState}
    {slotIdx rawB rawClose : UInt64} {side : UInt8}
    (hPost : PartialLiqPost b sPost slotIdx rawB rawClose side)
    (hB2 : AgaveTxBounds c2 metas2 sg2 ix2)
    (hKeys2 : ∀ (h1 : 1 < metas2.length) (h2 : 2 < metas2.length),
      (metas2[1]'h1).key = b.key 1 ∧ (metas2[2]'h2).key = b.key 2)
    (hNoOracle : MarginFieldsEq (mktOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 1)))
      (mktOf (c2.acctOrEmpty (b.key 1))))
    (hLegSame : legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat =
      legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) slotIdx.toNat)
    (hFirst2 : ∀ j : Nat, j < slotIdx.toNat →
      (legOf (c2.acctOrEmpty (b.key 2)) j).active = 0 ∨
      (legOf (c2.acctOrEmpty (b.key 2)) j).marketId ≠ (mktOf (c2.acctOrEmpty (b.key 1))).marketId) :
    ∃ (code : UInt64) (st : SvmState),
      handleLiquidate ACC_MEM_LO (serializeTxWithCpi c2 metas2 sg2 ix2 pid2 hCpi2) = .err code st := by
  have hRawPos : 0 < (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat).rawBasis.toNat := by
    have hLt := hPost.partialLt
    rw [hLegSame, hPost.legEq, hPost.legRaw, MathAuto.toNat_sub_eq (Nat.le_of_lt hLt)]
    omega
  have hSide2 : (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat).side ≠ SIDE_FLAT := by
    rw [hLegSame, hPost.legEq, hPost.legSide]
    exact hPost.openSide
  have hSettled2 : (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat).entryK =
      sideK (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat).side
        (mktOf (c2.acctOrEmpty (b.key 1))) := by
    rw [hLegSame, hPost.legEq, hPost.legEntryK, hPost.legSide]
    exact (hPost.mktEq ▸ hNoOracle).sideK_eq side |>.symm
  have hHealthy2 : newMarginNat (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat)
        (mktOf (c2.acctOrEmpty (b.key 1))) (mktOf (c2.acctOrEmpty (b.key 1))).mmBps ≤
      (pflOf (c2.acctOrEmpty (b.key 2))).capital.toNat +
        (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat).lockedMm.toNat +
        (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat).posPnl.toNat := by
    have hMfe := hPost.mktEq ▸ hNoOracle
    have hMmEq : newMarginNat (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat)
        (mktOf (c2.acctOrEmpty (b.key 1))) (mktOf (c2.acctOrEmpty (b.key 1))).mmBps =
        (Leg.read sPost (legPtrAt (b.dataPtr 2) slotIdx)).cachedMm.toNat := by
      rw [hLegSame, hPost.legEq, hMfe.newMarginNat_eq, hPost.mmSynced]
    rw [hMmEq, hLegSame, hPost.legEq]
    have hFire := hPost.firewallGe
    omega
  have hAct2 : (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat).active ≠ 0 ∧
      (legOf (c2.acctOrEmpty (b.key 2)) slotIdx.toNat).marketId =
        (mktOf (c2.acctOrEmpty (b.key 1))).marketId := by
    rw [hLegSame, hPost.legEq]
    exact ⟨hPost.legActive.1, hPost.legActive.2.trans (hPost.mktEq.symm ▸ hNoOracle.marketId.symm)⟩
  exact handleLiquidate_errors_of_settled_healthy hB2 hPost.hi hKeys2 hAct2
    hFirst2 hSide2 hRawPos hSettled2 hHealthy2

/-- **Issue #137 Part 2 (immediate retry corollary, zero extra hypotheses):**
    For every successful compiled partial liquidation `handleLiquidate` (`rawClose < rawB`) producing
    committed chain `c' = commitTx c metas sg sPost`, ANY immediate second compiled `handleLiquidate`
    on `c'` targeting the same market and victim portfolio MUST ERROR. -/
theorem handleLiquidate_partial_immediate_retry_errors {c : Chain} {metas metas2 : List TxAccMeta}
    {sg sg2 : List Pubkey} {ix ix2 : ByteArray} {pid pid2 : Pubkey}
    {hCpi hCpi2 : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost)
    (hB2 : AgaveTxBounds (commitTx c metas sg sPost) metas2 sg2 ix2) :
    ∃ (b : TxSlotBundle c metas sg ix pid 7) (slice : LeanSVM.ByteSlice) (mode side : UInt8)
      (reqQty rawB slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState),
      LiqCallBound hCpi b slice mode side reqQty rawB slotIdx curSlot mid shortfall sIn sSettle ∧
      ((liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
          (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB).toNat <
          rawB.toNat →
        (∀ (h1 : 1 < metas2.length) (h2 : 2 < metas2.length),
          (metas2[1]'h1).key = b.key 1 ∧ (metas2[2]'h2).key = b.key 2) →
        ∃ (code : UInt64) (st : SvmState),
          handleLiquidate ACC_MEM_LO
            (serializeTxWithCpi (commitTx c metas sg sPost) metas2 sg2 ix2 pid2 hCpi2) =
            .err code st) := by
  obtain ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
      hBound, _, hPart⟩ := handleLiquidate_partial_post_healthy hB hPol hNe22 hRun
  refine ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
    hBound, fun hLt hKeys2 => ?_⟩
  obtain ⟨_, _, hPost⟩ := hPart hLt
  exact handleLiquidate_partial_second_errors_of_post hPost hB2 hKeys2
    (MarginFieldsEq.refl _) rfl (fun j hj => hPost.mktEq ▸ hPost.firstLeg j hj)

end Percolator.Verify.TypedLiqNoLoop

#print axioms Percolator.Verify.TypedLiqNoLoop.handleLiquidate_errors_of_settled_healthy
#print axioms Percolator.Verify.TypedLiqNoLoop.handleLiquidate_partial_second_errors_of_post
#print axioms Percolator.Verify.TypedLiqNoLoop.handleLiquidate_partial_immediate_retry_errors
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqNoLoop."
