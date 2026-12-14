import Percolator.Verify.TypedOpenStepLiqTail
import Percolator.Verify.TypedLiqMode1Headline

namespace Percolator.Verify.TypedOpenStepLiqPrefix
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqMeta
open Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedLiqMode1Headline

private theorem liqPostFresh_exact_mpq (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock legMm
      shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    (mode = 1 ∨ 0 < shortfall.toNat) ∧
    ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK s0 sFeeIn 56 ∧ TypedLiqMeta.MPq s0 sFeeIn ∧
      liqFee.toNat = liqFeeExact (sideEffQtyNat (Market.read s0 (AccountView.dataPtr mkt)) side rawClose)
        (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  revert hSp
  svm_peel_body h
  intro hSp
  have hAv := MathAuto.toNat_add_eq hadd
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hreq hreq_1
  have hTrig : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat :=
    hreq.imp UInt64.lt_iff_toNat_lt.mp fun hlt => by
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
  obtain ⟨closeEff, s1, hSEff, h⟩ := (bind_ok_iff ..).mp h
  have hEffVal : closeEff.toNat = sideEffQtyNat (Market.read s0 (AccountView.dataPtr mkt)) side rawClose := by
    unfold sideEffQty at hSEff
    replace hSEff := SvmPeel.bind_loadU64_ok hSEff
    replace hSEff := SvmPeel.bind_loadU64_ok hSEff
    have hE := (effQtyCeil_spec (hSp.mono (by omega)) hSEff).1
    unfold sideEffQtyNat
    by_cases hl : side = SIDE_LONG
    · simp only [hl, beq_self_eq_true, ↓reduceIte] at hE ⊢
      exact hE
    · simp only [hl, beq_iff_eq, ↓reduceIte] at hE ⊢
      exact hE
  have steps1 : StepOK s0 s1 8 ∧ TypedLiqMeta.MPq s0 s1 :=
    ⟨sideEffQty_stepOK _ _ _ _ (hSp.mono (by omega)) hSEff, MPq.of_pres (mp_sEff _ _ _) (pp_sEff _ _ _) hSEff⟩
  obtain ⟨notional, s2, hNot, h⟩ := (bind_ok_iff ..).mp h
  have hNotSp := mulDiv64Ceil_step (steps1.1.1.room_after (need := 8) (hSp.mono (by omega))) hNot
  have steps2 : StepOK s0 s2 (8 + 8) ∧ TypedLiqMeta.MPq s0 s2 :=
    ⟨steps1.1.trans hNotSp.2.2, steps1.2.trans (MPq.of_pres (SvmMetaPres.mdc _ _ _) (PrivPres.mdc _ _ _) hNot)⟩
  replace h := bind_loadU64_ok h
  have hBpsEq : s2.readU64 (AccountView.dataPtr mkt + Market.liqFeeBpsOff) =
      (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps :=
    congrArg Market.liqFeeBps (Market.read_eq_of_memStackOr hvm steps2.1.2.1 (fun _ _ b => b))
  obtain ⟨maxFee, s3, hMax, h⟩ := (bind_ok_iff ..).mp h
  have hMaxSp := mulDiv64_step (steps2.1.1.room_after (need := 8) (hSp.mono (by omega))) hMax
  have steps3 : StepOK s0 s3 (8 + 8 + 8) ∧ TypedLiqMeta.MPq s0 s3 :=
    ⟨steps2.1.trans hMaxSp.2.2, steps2.2.trans (MPq.of_pres (SvmMetaPres.md _ _ _) (PrivPres.md _ _ _) hMax)⟩
  have hFeeDef : (if maxFee < freeCap + legLock then maxFee else freeCap + legLock).toNat =
      liqFeeExact (sideEffQtyNat (Market.read s0 (AccountView.dataPtr mkt)) side rawClose)
        (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) := by
    have hM := minU_toNat maxFee (freeCap + legLock)
    unfold minU at hM
    rw [hM, hMaxSp.2.1, hNotSp.2.1, hEffVal, hBpsEq, hAv]
    rfl
  by_cases more : remRaw > 0
  · simp only [more, ↓reduceIte] at h
    svm_peel_body h
    obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
    have steps4 : StepOK s0 s4 (8 + 8 + 8 + 8) ∧ TypedLiqMeta.MPq s0 s4 :=
      ⟨steps3.1.trans (effQtyCeil_spec (steps3.1.1.room_after (need := 8) (hSp.mono (by omega))) h4).2,
        steps3.2.trans (MPq.of_pres (mp_eqc _ _ _) (pp_eqc _ _ _) h4)⟩
    obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
    have steps5 : StepOK s0 s5 (8 + 8 + 8 + 8 + 8) ∧ TypedLiqMeta.MPq s0 s5 :=
      ⟨steps4.1.trans (legCloseCap_spec (steps4.1.1.room_after (need := 8) (hSp.mono (by omega))) h5).2,
        steps4.2.trans (MPq.of_pres (mp_lcc _ _ _) (pp_lcc _ _ _) h5)⟩
    obtain ⟨_, s6, h6, h⟩ := (bind_ok_iff ..).mp h
    have steps6 : StepOK s0 s6 (8 + 8 + 8 + 8 + 8 + 16) ∧ TypedLiqMeta.MPq s0 s6 :=
      ⟨steps5.1.trans (computeMarginWithAdlFloor_spec (steps5.1.1.room_after (need := 16) (hSp.mono (by omega))) h6).2,
        steps5.2.trans (MPq.of_pres (mp_cmaf _ _ _ _ _ _) (pp_cmaf _ _ _ _ _ _) h6)⟩
    svm_peel_body h
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, fee, tailRun⟩ := (bind_ok_iff ..).mp h
    exact ⟨hTrig, hreq_1.imp_right UInt64.lt_iff_toNat_lt.mp, _, _, sFee, steps6.1.mono (by decide), steps6.2,
      hFeeDef, hFeeDef ▸ Nat.min_le_right _ _, fee, tailRun⟩
  · simp only [more, ↓reduceIte] at h
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, fee, tailRun⟩ := (bind_ok_iff ..).mp h
    exact ⟨hTrig, hreq_1.imp_right UInt64.lt_iff_toNat_lt.mp, _, _, sFee, steps3.1.mono (by decide), steps3.2,
      hFeeDef, hFeeDef ▸ Nat.min_le_right _ _, fee, tailRun⟩

theorem liq_prefix_exact_mpq {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx liqFee : UInt64)
      (sIn sSettle sFresh sFeeIn sFee : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
      Input.numAccounts input s = .ok n s ∧
      loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧
      loadOptU64 slice.ptr slice.len 2 s = .ok reqQty s ∧
      checkDMP dex mkt victim pid s = .ok () s ∧
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
      checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s ∧
      mode ≤ 1 ∧ slotIdx.toNat < 8 ∧
      side = (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) slotIdx)).side ∧
      rawB = (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) slotIdx)).rawBasis ∧
      Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
      Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
      Stk s sIn 40 ∧ findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle ∧
      Stk sSettle sFresh (48 + 192) ∧ StackStep s sFresh 336 ∧ StepOK sFresh sFeeIn 56 ∧ MPq s sFeeIn ∧
      (0 < shortfall.toNat ∨ legEquityState sSettle (AccountView.dataPtr victim) slotIdx <
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm.toNat) ∧
      liqFee.toNat = liqFeeExact
        (sideEffQtyNat (Market.read sFresh (AccountView.dataPtr mkt)) side
          (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
            (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB))
        (Market.read sFresh (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read sFresh (AccountView.dataPtr mkt)).liqFeeBps.toNat
        ((PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
          (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat) ∧
      liqFee.toNat ≤ (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) slotIdx)
        (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      liqTail dex mkt victim tokProg pid n shortfall mode side
        (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
          (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
        curSlot mid freshCtx slotIdx sFee = .ok () sPost := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ := bind_pureM_ok (liqUnpack_pure _) h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, hModeLd, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hReqLd, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  iterate 2 obtain ⟨⟨⟩, linked, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP ‹_› ‹_›
  obtain ⟨⟨⟩, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨_, h⟩ := bind_require_ok (bind_loadU8_ok h)
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨cm, cs, _⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hSpIn := cs.room_after (need := 2008) hSp
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMidL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSideL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rawB, hRawL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h⟩ := bind_require_ok h
  obtain ⟨-, h⟩ := bind_require_ok (bind_loadU64_ok h)
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS := hStS.room_after (need := 1952) hSpIn
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  let cap := (PortfolioHeader.read sSettle victim.dataPtr).capital
  let leg := Leg.read sSettle (legPtrAt victim.dataPtr slotIdx)
  let close := liqRawClose shortfall cap leg.lockedMm reqQty rawB
  let tail ctx := liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt victim.dataPtr slotIdx) leg.posPnl
    close (rawB - close) cap leg.lockedMm leg.cachedMm shortfall mode side
    (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid ctx slotIdx)
  suffices joined : ∃ ctx u, Stk sSettle u 240 ∧ MPq sSettle u ∧ tail ctx u = .ok () sPost by
    obtain ⟨ctx, u, total, metadata, rest⟩ := joined
    have steps : StackStep s u 336 := (cs.trans (hStS.trans (k2 := 240) total.2)).mono (by decide)
    obtain ⟨hTrig, _, fee, feeIn, feeOut, mathStep, meta', hFeeEq, hBound, hFeeRun, hTailRun⟩ :=
      liqPostFresh_exact_mpq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (steps.room_after (hSp.mono (by decide))) pf.vm rest
    have hSideEq : side = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side := by
      unfold Leg.get_side at hSideL
      exact ((loadU8_ok_iff ..).mp hSideL).1
    have hRawEq : rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis := by
      unfold Leg.get_rawBasis at hRawL
      exact ((loadU64_ok_iff ..).mp hRawL).1
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, ctx, fee, sIn, sSettle, u, feeIn, feeOut, hParse, hn, hModeLd, hReqLd, hDMP,
      ‹_›, ‹_›, hVM, of_decide_eq_true hMode, hi, hSideEq, hRawEq, hClock, hMidL, ⟨cm, cs⟩, hLoc, hSettle,
      total, steps, mathStep,
      (((MPq.of_pres mp_clock pp_clock hClock).trans
        (MPq.of_pres (mp_settle _ _ _ _ _ _) (pp_settle _ _ _ _ _ _) hSettle)).trans metadata).trans meta',
      hTrig, hFeeEq, hBound, hFeeRun, hTailRun⟩
  svm_symexec +split h
  all_goals
    change (checkAllLegsFreshLoop victim.dataPtr freshCtx curSlot 0 false >>= fun _ => tail freshCtx) sSettle₈ =
      .ok () sPost at h
    clear_value tail
    obtain ⟨⟨⟩, u, loop, rest⟩ := (bind_ok_iff ..).mp h
    have before : MPq sSettle sSettle₈ := by
      rw [hsSettle₈, hsSettle₇, hsSettle₆, hsSettle₅, hsSettle₄, hsSettle₃, hsSettle₂, hsSettle₁]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨_, u, Stk.trans (k1 := 48) (k2 := 192) ⟨by svm_frame_close, hstack⟩
        (checkAllLegsFreshLoop_stack _ _ _ 0 false (hstack.room_after (hSpS.mono (by decide))) loop),
      before.trans (MPq.of_pres (mp_cafl _ _ _ _ _ 0 rfl) (pp_cafl _ _ _ _ _ 0 rfl) loop), rest⟩

#print axioms liq_prefix_exact_mpq
end Percolator.Verify.TypedOpenStepLiqPrefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepLiqPrefix."
