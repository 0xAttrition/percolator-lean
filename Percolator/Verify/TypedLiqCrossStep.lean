/-
  Issue #137 P2 (single-step cross-market preservation):
  Proves with zero assumed frame that any compiled `handleLiquidate` on another market (same or
  different portfolio, victim or mode-1 taker, mode 0 or mode 1, classic SPL or Token-2022)
  preserves `TargetLegState` and `IsMktAcct`/`IsPflAcct` across `commitTx`.
-/
import Percolator.Verify.TypedLiqCrossState
import Percolator.Verify.TypedLiqFeeStep
import Percolator.Verify.TypedLiqCrossHelpers
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqFeeCpi Percolator.Verify.TypedLiqPrefix
open Percolator.Verify.TypedLiqNoLoop Percolator.Verify.TypedLiqFeeStep
open Percolator.Verify.TypedLiqCommitFrame Percolator.Verify.TypedLiqCrossHelpers
open Percolator.Verify.TypedLiqCrossState

namespace Percolator.Verify.TypedLiqCrossStep

private theorem liq_commit_and_other_mkt_core {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost) :
    (∀ (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      (∃ aM', (commitTx c metas sg sPost).accts (metas[1]'h1).key = some aM' ∧ IsMktAcct pid aM') ∧
      (∃ aP', (commitTx c metas sg sPost).accts (metas[2]'h2).key = some aP' ∧ IsPflAcct pid aP')) ∧
    (∀ {mktKey pflKey : Pubkey} {tIdx : Nat} {M0 : Market} {L0 : Leg},
      (∀ (h1 : 1 < metas.length), (metas[1]'h1).key ≠ mktKey ∧
        (mktOf (c.acctOrEmpty (metas[1]'h1).key)).marketId ≠ M0.marketId) →
      TargetLegState pid mktKey pflKey tIdx M0 L0 c →
      TargetLegState pid mktKey pflKey tIdx M0 L0 (commitTx c metas sg sPost)) := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 2048) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, mode, _, n, _, _, slotIdx, curSlot, mid, _, _,
      sIn, sSettle, sFresh, hU, hN, _, _, hDMP, hMD, hPD, hVM, _, hi, _, _, _, _, hIn,
      hMid, hLoc, _, _, hSettle, hFr, hStAll, hMPFr, hPostFresh⟩ :=
    handleLiquidate_to_postFresh hSp0 (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 128 :=
    StackStep.room_after (need := 128) (k := 40) (hSp0.mono (by decide)) hIn.2
  have hSpFr : StackRoom sFresh 64 :=
    StackStep.room_after (k := 336) (hSp0.mono (by decide)) hStAll
  obtain ⟨hMPre, hPPre, hLPre⟩ := pre_readback_dmp_call b accounts hnd
  have hMIn : Market.read sIn (b.dataPtr 1) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ hx => hx)
  obtain ⟨hHIn, hLIn⟩ := pfl_read_frame pf hIn.1 (fun _ _ hx => hx)
  have hMidPre : mid = (mktOf (b.acct 1)).marketId := by
    have h1 := ((Market.get_marketId_ok_iff ..).mp hMid).1
    dsimp only [TxSlotBundle.dataPtr] at hMIn hMPre
    rw [hMIn, hMPre] at h1
    exact h1
  have hLocSpec := (findLegLoop_spec (h := hLoc)).2.elim id fun h0 => absurd (h0.1 ▸ hi) (by decide)
  have hA : (Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 := hLocSpec.2.2.1.1
  have hLocMid : (Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx)).marketId = mid := hLocSpec.2.2.1.2
  have hSlotMidPre : (Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) slotIdx)).marketId = mid := by
    have h1 := congrArg Leg.marketId (hLIn slotIdx hi)
    dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.sPreCpi] at h1 hLocMid ⊢
    exact h1.symm.trans hLocMid
  have hSetId := (settleAndRefreshLeg_id pf hi (hSpIn.mono (by decide)) hSettle).1
  obtain ⟨_, hSetMid, hSetOth⟩ := settleAndRefreshLeg_leg_id pf hi (hSpIn.mono (by decide)) hSettle
  obtain ⟨_, liqFee, _, sFeeIn, sFee, _, _, hLeAvail, hStFee, hMPFee, hFeeBlk, hTail⟩ :=
    liqPostFresh_any_fee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSpFr pf.vm hPostFresh
  have hMemFrFee : MemStackOr sSettle sFeeIn (fun _ => False) :=
    MemStackOr.trans_same hFr.1 hStFee.2.1
  have hMFeeIn : Market.read sFeeIn (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm hMemFrFee (fun _ _ hx => hx)
  obtain ⟨hHdrFeeIn, hLegFeeIn⟩ := pfl_read_frame pf hMemFrFee (fun _ _ hx => hx)
  obtain ⟨c2, _, _⟩ := o13_settle_cert pf hi (hSpIn.mono (by decide)) hA hSettle
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMemFrFee)
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  have roomFeeIn : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by decide)) (hStAll.trans hStFee.1)
  have feeOut := liqFeeBlock_dmp_preserve b accounts pf hnd hPol hNe22 hVM hi
    (congrArg PortfolioHeader.capital hHdrFeeIn)
    (congrArg Leg.lockedMm (hLegFeeIn slotIdx hi)) hLeAvail prefixFrame
    (hMPFr.trans hMPFee) roomFeeIn hFeeBlk
  have hMktMagFee : (Market.read sFee (b.dataPtr 1)).magic = MAGIC_MARKET := by
    have h1 := hSetId.2.1
    have hFeeM := feeOut.mktEq
    dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.sPreCpi] at hFeeM hMIn hMPre hMFeeIn ⊢
    rw [hFeeM, hMFeeIn, h1, hMIn, hMPre]
    change (mktOf (c.acctOrEmpty (accounts.b.key 1))).magic = MAGIC_MARKET
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup accounts.hM]
    exact accounts.magM
  have hPflMagFee : (PortfolioHeader.read sFee (b.dataPtr 2)).magic = MAGIC_PORTFOLIO := by
    have h1 := hSetId.2.2.2.1
    have hFeeH := feeOut.hdrMag
    dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.sPreCpi] at hFeeH hHIn hPPre hHdrFeeIn ⊢
    rw [hFeeH, congrArg PortfolioHeader.magic hHdrFeeIn, h1,
      congrArg PortfolioHeader.magic hHIn, hPPre]
    change (pflOf (c.acctOrEmpty (accounts.b.key 2))).magic = MAGIC_PORTFOLIO
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup accounts.hP]
    exact accounts.magP
  have hFeeOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read sFee (legPtrAt (b.dataPtr 2) j) = Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) j) :=
    fun j hj hne => (feeOut.otherLegs j hj hne).trans ((hLegFeeIn j hj).trans
      ((hSetOth j hj hne).trans (hLIn j hj)))
  have hFeeMid : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).marketId = mid :=
    feeOut.midEq.trans ((congrArg Leg.marketId (hLegFeeIn slotIdx hi)).trans (hSetMid.trans hLocMid))
  have victimDirt {ex : List Nat} {x : Ptr}
      (hx : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
      DirtyData b ([0, 1, 2] ++ ex) x :=
    let ⟨j, hj, mem, nj, lo, hi'⟩ := dirty_lift (pflFoot_inDirty b hnd accounts hx)
    ⟨j, hj, List.mem_append_left ex mem, nj, lo, hi'⟩
  have hLen := b.hLen
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ :=
      liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have hds53 : ∀ j ∈ ([5, 3] : List Nat), j = 3 ∨ j = 5 := fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    have agree6 := agree6_of_feeFoot hnd hds53 feeOut.feeFoot
    have feeHdr0 : AccMemUnchanged (b.sPreCpi hCpi) sFee (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean feeOut.feeFoot (by omega) (b.hNonDup 0 (hnd 0)) (by decide) (Or.inr rfl)
        (Nat.le_add_right 88 _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := TypedLiqEnv4.takeover_accounts b.hB hCpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr0).1 hN hn9 pf
      (size_le accounts.hD accounts.szD) (size_le accounts.hM accounts.szM)
      (size_le accounts.hP accounts.szP) hlq hG
    obtain ⟨hOthP, hSelfP, hTaker⟩ := mode1Rest_victim_and_taker_legs pf hi ts.frame feeOut.roomFee rest
    have hU2 := (TypedLiqId.mode1_rest pf hi ts.frame feeOut.roomFee rest).1
    obtain ⟨oQ, eQ, typedQ, hHdrQ, hLegsQ⟩ := ts.account
    have hz7 : (c.acctOrEmpty (metas[7]'(Nat.lt_of_lt_of_le (by decide) b8.hLen)).key).data.size =
        PflOff.size.toNat :=
      AgaveAuto.acctOrEmpty_eq_of_lookup eQ ▸ (portfolioLayout_totalSize ▸ typedQ.2.1)
    have tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
      hU2.2.2.2.weaken fun x hx => hx.elim victimDirt fun h => h.elim (victimDirt ∘ Or.inl) fun h =>
        h.elim (victimDirt ∘ Or.inr ∘ Or.inl) (span7_dirty b8 ts.canonical hz7)
    have hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
        (fun x => (DirtyData b ([0, 1, 2] ++ [7]) x ∨ b.inDirtySlots [5, 3] x) ∨
          x.toNat < ACC_MEM_LO.toNat) :=
      (feeOut.feeFoot.trans tailFoot).weaken fun _ h => h.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, m, nj, s1, s2⟩ =>
          ⟨j, hj, List.mem_append_left [7] m, nj, s1, s2⟩)) (Or.inl ∘ Or.inl)
    refine tail_preserves_target b accounts hnd hNeSpl feeOut tailFoot hAllMem hMidPre hLPre
      hSlotMidPre hFeeOth hFeeMid (hU2.1.2.1.trans hMktMagFee) (hU2.1.2.2.2.1.trans hPflMagFee)
      hOthP hSelfP ?_ ?_
    · intro mktKey aM hOldM hIsM i hi' hIn7
      rcases List.mem_singleton.mp hIn7 with rfl
      exact key_ne_of_size_ne eQ hOldM typedQ.2.1 hIsM.2.1 (by decide)
    · intro mktKey pflKey tIdx M0 L0 hMidNe hT _ ⟨i, hi', hIn7, hEq7⟩
      rcases List.mem_singleton.mp hIn7 with rfl
      have hKey7 : pflKey = b8.key 7 := hEq7.symm
      subst hKey7
      have hMag7 : (PortfolioHeader.read sPost (b8.dataPtr 7)).magic = MAGIC_PORTFOLIO := by
        have h1 := hU2.2.1.2.2.2.1
        dsimp only [TxSlotBundle.dataPtr] at hHdrQ ⊢
        rw [h1, ← hHdrQ]
        exact typedQ.2.2
      obtain ⟨hIsP7, hLeg7Rd⟩ :=
        commit_readback_slot7 b b8 ts.canonical ts.writable eQ typedQ hMag7 hAllMem
      have hEqQ : c.acctOrEmpty (b8.key 7) = oQ := AgaveAuto.acctOrEmpty_eq_of_lookup eQ
      have hL7T : Leg.read sFee (legPtrAt (b8.dataPtr 7) (UInt64.ofNat tIdx)) = L0 := by
        rw [← hLegsQ tIdx hT.ht8, ← hEqQ]
        exact hT.legEq
      obtain ⟨hLeg7Eq, hFirst7⟩ :=
        hTaker tIdx hT.ht8 (hL7T.symm ▸ hT.active.1) (hL7T.symm ▸ hT.active.2.symm ▸ Ne.symm hMidNe)
      refine ⟨hIsP7, ?_, fun j hj => ?_⟩
      · rw [hLeg7Rd tIdx hT.ht8]
        exact hLeg7Eq.trans hL7T
      · have hj8 : j < 8 := Nat.lt_trans hj hT.ht8
        rw [hLeg7Rd j hj8]
        have hPreJ : (Leg.read sFee (legPtrAt (b8.dataPtr 7) (UInt64.ofNat j))).active = 0 ∨
            (Leg.read sFee (legPtrAt (b8.dataPtr 7) (UInt64.ofNat j))).marketId ≠
              (Leg.read sFee (legPtrAt (b8.dataPtr 7) (UInt64.ofNat tIdx))).marketId := by
          rw [← hLegsQ j hj8, ← hEqQ, hL7T, hT.active.2]
          exact hT.firstLeg j hj
        have hResJ := hFirst7 j hj hPreJ
        dsimp only [TxSlotBundle.dataPtr] at hL7T ⊢
        rw [hL7T, hT.active.2] at hResJ
        exact hResJ
  · rw [liqTail_mode0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm1] at hTail
    obtain ⟨hOthP, hSelfP⟩ := mode0Phase_other_and_self pf hi _ _ curSlot (feeOut.roomFee.mono (by decide)) hTail
    obtain ⟨hId0, _, hFoot0, _, _⟩ :=
      TypedLiqId.mode0_id_frame_gsum pf hi _ _ curSlot (feeOut.roomFee.mono (by decide)) hTail
    have tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ [])) :=
      hFoot0.weaken fun _ => victimDirt
    have hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
        (fun x => (DirtyData b ([0, 1, 2] ++ []) x ∨ b.inDirtySlots [5, 3] x) ∨
          x.toNat < ACC_MEM_LO.toNat) :=
      (feeOut.feeFoot.trans tailFoot).weaken fun _ h => h.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, m, nj, s1, s2⟩ =>
          ⟨j, hj, List.mem_append_left [] m, nj, s1, s2⟩)) (Or.inl ∘ Or.inl)
    exact tail_preserves_target b accounts hnd hNeSpl feeOut tailFoot hAllMem hMidPre hLPre
      hSlotMidPre hFeeOth hFeeMid (hId0.2.1.trans hMktMagFee) (hId0.2.2.2.1.trans hPflMagFee)
      hOthP hSelfP (fun _ _ _ _ h => absurd h (List.not_mem_nil))
      (fun _ _ _ ⟨_, _, h, _⟩ => absurd h (List.not_mem_nil))

/-- Every successful compiled `handleLiquidate` preserves `IsMktAcct` (slot 1) and `IsPflAcct` (slot 2). -/
theorem handleLiquidate_commit_isMkt_isPfl {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length) :
    (∃ aM', (commitTx c metas sg sPost).accts (metas[1]'h1).key = some aM' ∧ IsMktAcct pid aM') ∧
    (∃ aP', (commitTx c metas sg sPost).accts (metas[2]'h2).key = some aP' ∧ IsPflAcct pid aP') :=
  (liq_commit_and_other_mkt_core hB hPol hNeSpl hNe22 hRun).1 h1 h2

/-- Any compiled `handleLiquidate` on another market (same or different portfolio, victim or taker,
    mode 0 or mode 1, classic SPL or Token-2022) preserves `TargetLegState` with zero frame axioms. -/
theorem other_market_liq_preserves_target {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNeSpl : pid ≠ splTokenProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () sPost)
    {mktKey pflKey : Pubkey} {tIdx : Nat} {M0 : Market} {L0 : Leg}
    (hOther : ∀ (h1 : 1 < metas.length), (metas[1]'h1).key ≠ mktKey ∧
      (mktOf (c.acctOrEmpty (metas[1]'h1).key)).marketId ≠ M0.marketId)
    (hT : TargetLegState pid mktKey pflKey tIdx M0 L0 c) :
    TargetLegState pid mktKey pflKey tIdx M0 L0 (commitTx c metas sg sPost) :=
  (liq_commit_and_other_mkt_core hB hPol hNeSpl hNe22 hRun).2 hOther hT

end Percolator.Verify.TypedLiqCrossStep

#print axioms Percolator.Verify.TypedLiqCrossStep.handleLiquidate_commit_isMkt_isPfl
#print axioms Percolator.Verify.TypedLiqCrossStep.other_market_liq_preserves_target
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqCrossStep."
