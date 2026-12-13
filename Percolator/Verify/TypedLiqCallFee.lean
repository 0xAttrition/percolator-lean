/-
  Issue #137 Part 3b: Single-call compiled `handleLiquidate` fee and victim capital accounting
  across BOTH liquidation modes (mode 0 ADL/wind-down and mode 1 takeover), partial and full closes,
  and both classic SPL Token and Token-2022 CPIs.
-/
import Percolator.Verify.TypedLiqFeeStep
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
open Percolator.Verify.TypedLiqPrefix Percolator.Verify.TypedLiqFeeStep

namespace Percolator.Verify.TypedLiqCallFee

/-- Deterministic Nat-valued fee and victim-capital summary for one compiled `handleLiquidate` call. -/
structure CallFeeAccounting {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas sg ix pid 7)
    (sSettle sPost : SvmState) (slotIdx rawClose : UInt64) (side : UInt8) : Prop where
  hi         : slotIdx.toNat < 8
  feeNotBps  :
    let M0 := mktOf (b.acct 1)
    let closeEff := effQtyCeilNat rawClose.toNat (sideOi side M0).toNat (sideRaw side M0).toNat
    let liqFee := liqFeeExact closeEff M0.markPrice.toNat M0.liqFeeBps.toNat
      ((PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat)
    liqFee * BPS_DEN.toNat ≤ notionalCeil closeEff M0.markPrice.toNat * M0.liqFeeBps.toNat
  feeEffSlk  :
    let M0 := mktOf (b.acct 1)
    let closeEff := effQtyCeilNat rawClose.toNat (sideOi side M0).toNat (sideRaw side M0).toNat
    let liqFee := liqFeeExact closeEff M0.markPrice.toNat M0.liqFeeBps.toNat
      ((PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat)
    liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤
      M0.liqFeeBps.toNat * (closeEff * M0.markPrice.toNat + (POS_SCALE.toNat - 1))
  feeRawSlk  :
    let M0 := mktOf (b.acct 1)
    let oi := (sideOi side M0).toNat
    let rawS := (sideRaw side M0).toNat
    let closeEff := effQtyCeilNat rawClose.toNat oi rawS
    let liqFee := liqFeeExact closeEff M0.markPrice.toNat M0.liqFeeBps.toNat
      ((PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat)
    0 < rawS →
      liqFee * BPS_DEN.toNat * POS_SCALE.toNat * rawS ≤
        M0.liqFeeBps.toNat * (rawClose.toNat * min oi rawS * M0.markPrice.toNat +
          (if oi < rawS then (rawS - 1) * M0.markPrice.toNat else 0) +
          (POS_SCALE.toNat - 1) * rawS)
  uncondCap  :
    let M0 := mktOf (b.acct 1)
    let closeEff := effQtyCeilNat rawClose.toNat (sideOi side M0).toNat (sideRaw side M0).toNat
    let liqFee := liqFeeExact closeEff M0.markPrice.toNat M0.liqFeeBps.toNat
      ((PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat)
    let c' := commitTx c metas sg sPost
    (pflOf (c'.acctOrEmpty (b.key 2))).capital.toNat +
      (pflOf (c'.acctOrEmpty (b.key 2))).totalLockedMm.toNat +
      sumPosPnlAcct (c'.acctOrEmpty (b.key 2)) + liqFee ≤
      (pflOf (b.acct 2)).capital.toNat + (pflOf (b.acct 2)).totalLockedMm.toNat +
      sumPosPnlAcct (b.acct 2) + settleGainNat (legOf (b.acct 2) slotIdx.toNat) M0
  sideInEq   : (legOf (b.acct 2) slotIdx.toNat).side = side

/-- **Issue #137 Part 3 (single-call compiled `handleLiquidate`, both mode 0 and mode 1):**
    For every successful compiled `handleLiquidate` (classic SPL and Token-2022, mode 0 and mode 1,
    partial and full), proves the exact `effQtyCeil` and notional-ceiling fee rounding bounds and
    unconditional committed victim capital/margin accounting (tracking realized settlement gain). -/
theorem handleLiquidate_call_fee_and_capital {c : Chain} {metas : List TxAccMeta}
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
      CallFeeAccounting b sSettle sPost slotIdx rawClose side := by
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
    ⟨hU, hModeL, hReqL, hClock, hMid, hLoc, hSideIn, hRawIn, hSettle⟩, ?_⟩
  let rc := liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB
  have hSpFr : StackRoom sFresh 64 := StackStep.room_after (k := 336) (hSp0.mono (by omega)) hStAll
  obtain ⟨hCapFitS, liqFee, closeEff, sFeeIn, sFee, hEffEq, hFeeEq, hLeAvail, hStFee, hMPFee,
      hFeeBlk, hTail⟩ :=
    liqPostFresh_any_fee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSpFr pf.vm hPostFresh
  have hSpIn : StackRoom sIn 128 :=
    StackStep.room_after (need := 128) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨hM0, hH0, hL0⟩ := pre_readback_dmp_call b accounts hnd
  have hMIn : Market.read sIn (b.dataPtr 1) = mktOf (b.acct 1) :=
    (Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ hx => hx)).trans hM0
  obtain ⟨hHIn0, hLIn0⟩ := pfl_read_frame pf hIn.1 (fun _ _ hx => hx)
  have hHIn : PortfolioHeader.read sIn (b.dataPtr 2) = pflOf (b.acct 2) := hHIn0.trans hH0
  have hLIn : ∀ j : Nat, j < 8 →
      Leg.read sIn (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legOf (b.acct 2) j := fun j hj =>
    (hLIn0 (UInt64.ofNat j) (Specs.ofNat_lt8 hj)).trans (hL0 j hj)
  have hSetProps := settleAndRefreshLeg_margin_and_settled pf hi (hSpIn.mono (by omega)) hSettle
  obtain ⟨_, _, hSetOth⟩ := settleAndRefreshLeg_leg_id pf hi (hSpIn.mono (by omega)) hSettle
  have hMemFrFee : MemStackOr sSettle sFeeIn (fun _ => False) :=
    MemStackOr.trans_same hFr.1 hStFee.2.1
  have hMFr : Market.read sFresh (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm hFr.1 (fun _ _ hx => hx)
  obtain ⟨hHdrFeeIn, hLegFeeIn⟩ := pfl_read_frame pf hMemFrFee (fun _ _ hx => hx)
  obtain ⟨c2, _, _⟩ := o13_settle_cert pf hi (hSpIn.mono (by omega)) hA hSettle
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMemFrFee)
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  have roomFeeIn : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hStFee.1)
  have feeOut := liqFeeBlock_dmp_preserve b accounts pf hnd hPol hNe22 hVM hi
    (congrArg PortfolioHeader.capital hHdrFeeIn)
    (congrArg Leg.lockedMm (hLegFeeIn slotIdx hi)) hLeAvail prefixFrame
    (hMPFr.trans hMPFee) roomFeeIn hFeeBlk
  have hTailBoth :
      (PortfolioHeader.read sPost (b.dataPtr 2)).capital.toNat +
        (PortfolioHeader.read sPost (b.dataPtr 2)).totalLockedMm.toNat =
        (PortfolioHeader.read sFee (b.dataPtr 2)).capital.toNat +
        (PortfolioHeader.read sFee (b.dataPtr 2)).totalLockedMm.toNat ∧
      (∀ j : UInt64, j.toNat < 8 →
        (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).posPnl =
        (Leg.read sFee (legPtrAt (b.dataPtr 2) j)).posPnl) ∧
      pflOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) =
        PortfolioHeader.read sPost (b.dataPtr 2) ∧
      (∀ j : Nat, j < 8 →
        legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) j =
        Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))) := by
    have victimDirt {ex : List Nat} {x : Ptr}
        (hx : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b ([0, 1, 2] ++ ex) x :=
      let ⟨j, hj, mem, nj, lo, hi'⟩ := dirty_lift (pflFoot_inDirty b hnd accounts hx)
      ⟨j, hj, List.mem_append_left ex mem, nj, lo, hi'⟩
    by_cases hm1 : mode = 1
    · subst hm1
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
      obtain ⟨hCap1, hPnl1⟩ := mode1Rest_cap_and_pnl pf hi ts.frame feeOut.roomFee rest
      have hU2 := (TypedLiqId.mode1_rest pf hi ts.frame feeOut.roomFee rest).1
      obtain ⟨oQ, eQ, typed, _, _⟩ := ts.account
      have hz7 : (c.acctOrEmpty (metas[7]'(Nat.lt_of_lt_of_le (by decide) b8.hLen)).key).data.size =
          PflOff.size.toNat :=
        AgaveAuto.acctOrEmpty_eq_of_lookup eQ ▸ (portfolioLayout_totalSize ▸ typed.2.1)
      have tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
        hU2.2.2.2.weaken fun x hx => hx.elim victimDirt fun h => h.elim (victimDirt ∘ Or.inl) fun h =>
          h.elim (victimDirt ∘ Or.inr ∘ Or.inl) (span7_dirty b8 ts.canonical hz7)
      have hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
          (fun x => (DirtyData b ([0, 1, 2] ++ [7]) x ∨ b.inDirtySlots [5, 3] x) ∨
            x.toNat < ACC_MEM_LO.toNat) :=
        (feeOut.feeFoot.trans tailFoot).weaken fun _ h => h.elim
          (Or.imp_left (Or.imp_left fun ⟨j, hj, m, nj, s1, s2⟩ =>
            ⟨j, hj, List.mem_append_left [7] m, nj, s1, s2⟩)) (Or.inl ∘ Or.inl)
      obtain ⟨_, hPflRd, hLegRd⟩ := commit_readback_mkt_pfl b accounts hnd hAllMem
      exact ⟨hCap1, hPnl1, hPflRd, hLegRd⟩
    · rw [liqTail_mode0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm1] at hTail
      obtain ⟨hCap0, hPnl0, hFoot0⟩ :=
        mode0Phase_cap_and_pnl pf hi side rc curSlot (feeOut.roomFee.mono (by omega)) hTail
      have tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ [])) :=
        hFoot0.weaken fun _ => victimDirt
      have hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
          (fun x => (DirtyData b ([0, 1, 2] ++ []) x ∨ b.inDirtySlots [5, 3] x) ∨
            x.toNat < ACC_MEM_LO.toNat) :=
        (feeOut.feeFoot.trans tailFoot).weaken fun _ h => h.elim
          (Or.imp_left (Or.imp_left fun ⟨j, hj, m, nj, s1, s2⟩ =>
            ⟨j, hj, List.mem_append_left [] m, nj, s1, s2⟩)) (Or.inl ∘ Or.inl)
      obtain ⟨_, hPflRd, hLegRd⟩ := commit_readback_mkt_pfl b accounts hnd hAllMem
      exact ⟨hCap0, hPnl0, hPflRd, hLegRd⟩
  obtain ⟨hCapPost, hPnlPost, hPflRd, hLegRd⟩ := hTailBoth
  have hMfeFr : MarginFieldsEq (mktOf (b.acct 1)) (Market.read sFresh (b.dataPtr 1)) := by
    rw [hMFr, ← hMIn]
    exact hSetProps.1
  have hOiFr : sideOi side (Market.read sFresh (b.dataPtr 1)) = sideOi side (mktOf (b.acct 1)) := by
    simp only [sideOi, hMfeFr.oiLong, hMfeFr.oiShort]
  have hRawFr : sideRaw side (Market.read sFresh (b.dataPtr 1)) = sideRaw side (mktOf (b.acct 1)) := by
    simp only [sideRaw, hMfeFr.rawBasisLong, hMfeFr.rawBasisShort]
  have hEffNat : closeEff.toNat = effQtyCeilNat rc.toNat
      (sideOi side (mktOf (b.acct 1))).toNat (sideRaw side (mktOf (b.acct 1))).toNat := by
    dsimp only [TxSlotBundle.dataPtr] at hOiFr hRawFr ⊢
    rw [hEffEq, hOiFr, hRawFr]
    rfl
  have hFeeNat : liqFee.toNat = liqFeeExact (effQtyCeilNat rc.toNat
      (sideOi side (mktOf (b.acct 1))).toNat (sideRaw side (mktOf (b.acct 1))).toNat)
      (mktOf (b.acct 1)).markPrice.toNat (mktOf (b.acct 1)).liqFeeBps.toNat
      ((PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm.toNat) := by
    dsimp only [TxSlotBundle.dataPtr] at hMfeFr ⊢
    rw [hFeeEq, hEffNat, hMfeFr.markPrice, hMfeFr.liqFeeBps]
  have hCapSettle : (pflOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2))).capital.toNat +
      (pflOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2))).totalLockedMm.toNat +
      liqFee.toNat =
      (PortfolioHeader.read sSettle (b.dataPtr 2)).capital.toNat +
      (PortfolioHeader.read sSettle (b.dataPtr 2)).totalLockedMm.toNat := by
    have hF := feeOut.capTot
    dsimp only [TxSlotBundle.dataPtr] at hCapPost hPflRd hHdrFeeIn hF ⊢
    rw [hPflRd, hCapPost, hF, hHdrFeeIn]
  have hOthPnl : ∀ j : Nat, j < 8 → j ≠ slotIdx.toNat →
      (legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) j).posPnl =
        (legOf (b.acct 2) j).posPnl := fun j hj hne => by
    have hju8 : (UInt64.ofNat j).toNat < 8 := Specs.ofNat_lt8 hj
    have hneU : UInt64.ofNat j ≠ slotIdx := ofNat_ne hj hne
    exact ((congrArg Leg.posPnl (hLegRd j hj)).trans (hPnlPost (UInt64.ofNat j) hju8)).trans
      (((congrArg Leg.posPnl (feeOut.otherLegs (UInt64.ofNat j) hju8 hneU)).trans
        (congrArg Leg.posPnl (hLegFeeIn (UInt64.ofNat j) hju8))).trans
        ((congrArg Leg.posPnl (hSetOth (UInt64.ofNat j) hju8 hneU)).trans
          (congrArg Leg.posPnl (hLIn j hj))))
  have hTgtPnl : (legOf ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) slotIdx.toNat).posPnl =
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).posPnl := by
    have h1 := hLegRd slotIdx.toNat hi
    rw [UInt64.ofNat_toNat] at h1
    exact ((congrArg Leg.posPnl h1).trans (hPnlPost slotIdx hi)).trans
      (feeOut.pnlEq.trans (congrArg Leg.posPnl (hLegFeeIn slotIdx hi)))
  have hSumEq := sumPosPnl_update_eq hi hOthPnl
  have hSideInEq : (Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx)).side = side :=
    ((Leg.get_side_ok_iff ..).mp hSideIn).1.symm
  have hLInTgt : Leg.read sIn (legPtrAt (b.dataPtr 2) slotIdx) = legOf (b.acct 2) slotIdx.toNat := by
    have h1 := hLIn slotIdx.toNat hi
    rwa [UInt64.ofNat_toNat] at h1
  have hGainLe := settleAndRefreshLeg_equity_plus_gain pf hi (hSpIn.mono (by omega)) hSettle
  dsimp only [TxSlotBundle.dataPtr] at hMIn hHIn hLInTgt hSideInEq hCapSettle hTgtPnl
  dsimp only [rc, TxSlotBundle.dataPtr] at hFeeNat
  rw [hHIn, hLInTgt, hMIn] at hGainLe
  rw [hTgtPnl] at hSumEq
  refine ⟨hi, liqFeeExact_le_notional_bps .., liqFeeExact_le_eff_slack ..,
    fun hRawS => liqFeeExact_le_raw_slack hRawS, ?_, (congrArg Leg.side hLInTgt).symm.trans hSideInEq⟩
  dsimp only [TxSlotBundle.dataPtr]
  rw [← hFeeNat]
  omega

/-- `LiqCallBound` uniquely determines all execution witnesses on a given transaction state. -/
theorem liqCallBound_det {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {b1 b2 : TxSlotBundle c metas sg ix pid 7} {sl1 sl2 : LeanSVM.ByteSlice}
    {m1 m2 sd1 sd2 : UInt8} {rq1 rq2 rb1 rb2 si1 si2 cs1 cs2 md1 md2 sf1 sf2 : UInt64}
    {in1 in2 st1 st2 : SvmState}
    (h1 : LiqCallBound hCpi b1 sl1 m1 sd1 rq1 rb1 si1 cs1 md1 sf1 in1 st1)
    (h2 : LiqCallBound hCpi b2 sl2 m2 sd2 rq2 rb2 si2 cs2 md2 sf2 in2 st2) :
    sl1 = sl2 ∧ m1 = m2 ∧ sd1 = sd2 ∧ rq1 = rq2 ∧ rb1 = rb2 ∧ si1 = si2 ∧
      cs1 = cs2 ∧ md1 = md2 ∧ sf1 = sf2 ∧ in1 = in2 ∧ st1 = st2 := by
  obtain ⟨hU1, hM1, hQ1, hC1, hMid1, hLoc1, hS1, hR1, hSet1⟩ := h1
  obtain ⟨hU2, hM2, hQ2, hC2, hMid2, hLoc2, hS2, hR2, hSet2⟩ := h2
  have hSl : sl1 = sl2 := by
    have hEq := hU1.symm.trans hU2
    injection hEq with hProd _
    cases hProd
    rfl
  subst hSl
  cases hM1.symm.trans hM2
  cases hQ1.symm.trans hQ2
  cases hC1.symm.trans hC2
  cases hMid1.symm.trans hMid2
  cases hLoc1.symm.trans hLoc2
  cases hS1.symm.trans hS2
  cases hR1.symm.trans hR2
  cases hSet1.symm.trans hSet2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedLiqCallFee

#print axioms Percolator.Verify.TypedLiqCallFee.handleLiquidate_call_fee_and_capital
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqCallFee."
