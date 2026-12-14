import Percolator.Verify.TypedLiqMode1Exact
import Percolator.Verify.TypedLiqMeta

namespace Percolator.Verify.TypedLiqMode1Headline
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqMeta
open Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedLiqMode1Exact

/-- Clean CPI-transfer frame condition for the fee transfer CPI. -/
def FeeCpiFrame (d m v k : Ptr) (u sFee : SvmState) : Prop :=
  MemStackOr u sFee (fun x => ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x ∧
    ¬ inSpan v PflOff.size x ∧ ¬ inSpan k PflOff.size x) ∧
  StackRoom sFee 600

/-- Ceiling effective-qty formula matching `effQtyCeil` on a market side. -/
def sideEffQtyNat (mkt : Market) (side : UInt8) (rawClose : UInt64) : Nat :=
  let oi := if side = SIDE_LONG then mkt.oiLong else mkt.oiShort
  let rb := if side = SIDE_LONG then mkt.rawBasisLong else mkt.rawBasisShort
  if rb = 0 then 0 else if oi ≥ rb then rawClose.toNat
  else (rawClose.toNat * oi.toNat + rb.toNat - 1) / rb.toNat

/-- Full value-level result of a successful mode-1 `handleLiquidate` (partial or full,
arbitrary `reqQty` and arbitrary `liqFeeBps`). -/
structure Mode1LiqSummary (m v k : Ptr) (side : UInt8) (reqQty rawB slotIdx liqFee rawClose : UInt64)
    (s sSettle sPost : SvmState) (keeperSlot : UInt64) (sKSet : SvmState) : Prop where
  slotLt : slotIdx.toNat < 8
  keeperSlotLt : keeperSlot.toNat < 8
  rawCloseDef : rawClose = liqRawClose 0 (PortfolioHeader.read sSettle v).capital
    (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm reqQty rawB
  underMargined : legEquityState sSettle v slotIdx < (Leg.read sSettle (legPtrAt v slotIdx)).cachedMm.toNat
  feeExact : liqFee.toNat = liqFeeExact (sideEffQtyNat (Market.read s m) side rawClose)
    (Market.read s m).markPrice.toNat (Market.read s m).liqFeeBps.toNat
    ((PortfolioHeader.read sSettle v).capital.toNat +
      (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm.toNat)
  victimEntrySettlePort : MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt v slotIdx)) 0
    (portfolioEquityState s v) (portfolioEquityState sSettle v)
  victimEntrySettleLeg : MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt v slotIdx)) 0
    (legEquityState s v slotIdx) (legEquityState sSettle v slotIdx)
  victimPostPortExact : portfolioEquityState sPost v + liqFee.toNat = portfolioEquityState sSettle v
  victimPostLegExact : legEquityState sPost v slotIdx + liqFee.toNat = legEquityState sSettle v slotIdx
  mktOiRawAdlUnchanged : MktTradeFieldsEq (Market.read sPost m) (Market.read s m)
  keeperSide : (Leg.read sPost (legPtrAt k keeperSlot)).side = side
  keeperRawGain : (Leg.read sPost (legPtrAt k keeperSlot)).rawBasis.toNat =
    (if (Leg.read s (legPtrAt k keeperSlot)).active = 0 then 0
     else (Leg.read s (legPtrAt k keeperSlot)).rawBasis.toNat) + rawClose.toNat
  keeperEntryK :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 ∨
     (Leg.read s (legPtrAt k keeperSlot)).side = SIDE_FLAT ∨
     (Leg.read s (legPtrAt k keeperSlot)).rawBasis ≠ 0) →
    (Leg.read sPost (legPtrAt k keeperSlot)).entryK =
      if side = SIDE_LONG then (Market.read s m).kLong else (Market.read s m).kShort
  keeperPostSettlePortEq : portfolioEquityState sPost k = portfolioEquityState sKSet k
  keeperPostSettleLegEq : legEquityState sPost k keeperSlot = legEquityState sKSet k keeperSlot
  keeperEntrySettlePort :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 →
      portfolioEquityState sPost k + (Leg.read s (legPtrAt k keeperSlot)).posPnl.toNat =
        portfolioEquityState s k) ∧
    ((Leg.read s (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt k keeperSlot)) 0
        (portfolioEquityState s k) (portfolioEquityState sPost k))
  keeperEntrySettleLeg :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 →
      legEquityState sPost k keeperSlot = (PortfolioHeader.read s k).capital.toNat) ∧
    ((Leg.read s (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt k keeperSlot)) 0
        (legEquityState s k keeperSlot) (legEquityState sPost k keeperSlot))

private theorem wall_disj_keeper {d m v k : Ptr} (fr : Mode1Frame d m v k) {i : UInt64} (hi : i.toNat < 8) :
    ∀ x, inSpan k PflOff.size x → ¬ Wall d m v (legPtrAt v i) x := by
  intro x hx hw
  rcases hw with hd | hm | hv | hl
  · exact not_inSpan_of_spansDisjoint fr.pfK.dp hx (inFieldSpans_inSpan fr.pfV.vd (by decide) hd)
  · exact not_inSpan_of_spansDisjoint fr.pfK.mp hx (inFieldSpans_inSpan fr.pfV.vm (by decide) hm)
  · exact not_inSpan_of_spansDisjoint fr.disjVK hx (inFieldSpans_inSpan fr.pfV.vp (by decide) hv)
  · have hL := inFieldSpans_inSpan (fr.pfV.leg hi).vl (by decide) hl
    have hV := Specs.legLayout.elemSpan_sub_totalSpan fr.pfV.vp hi ((legLayout_ptr v i).symm ▸ hL)
    exact not_inSpan_of_spansDisjoint fr.disjVK hx hV

private theorem markSettle_congr {m1 m2 : Market} {L : Leg} {sf : UInt64} {a b : Nat}
    (hm : MktTradeFieldsEq m1 m2) :
    MarkSettleEquityRule m1 L sf a b ↔ MarkSettleEquityRule m2 L sf a b := by
  unfold MarkSettleEquityRule
  rw [hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]

private theorem accMemUnchanged_of_pflFoot {d m v acc : Ptr} {s t : SvmState}
    (pf : PFrame d m v) (hLo : STACK_MEM_HI.toNat ≤ acc.toNat)
    (hDisj : ∀ x, inSpanNat acc 88 x →
      ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x ∧ ¬ inSpan v PflOff.size x)
    (hMem : MemStackOr s t (PflFoot d m v)) : AccMemUnchanged s t acc 88 := by
  intro x hx
  apply (hMem x ?_).symm
  rintro (hStk | hFoot)
  · have h2 := hx.1
    omega
  · rcases hFoot with hd | hm | hv'
    · exact (hDisj x hx).1 (inFieldSpans_inSpan pf.vd (by decide) hd)
    · exact (hDisj x hx).2.1 (inFieldSpans_inSpan pf.vm (by decide) hm)
    · exact (hDisj x hx).2.2 hv'

private theorem nextCursor_of_accMemUnchanged {acc r : Ptr} {s1 s2 : SvmState}
    (hv : SpanValid acc 88) (hUnch : AccMemUnchanged s1 s2 acc 88)
    (h : AccountView.nextCursor acc s2 = .ok r s2) : AccountView.nextCursor acc s1 = .ok r s1 := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h0 : s2.readU8 acc = s1.readU8 acc := (hUnch acc ⟨Nat.le_refl _, by omega⟩).symm
  have h80 : s2.readU64 (acc + ABI.accDataLenOffset) = s1.readU64 (acc + ABI.accDataLenOffset) := by
    have hNw := hv.field_noWrap (by decide : ABI.accDataLenOffset.toNat + 8 ≤ (88 : UInt64).toNat)
    have hOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hEq80 := hNw.1
    exact readU64_eq_of_mem_agree hNw.2.1 fun x hx =>
      (hUnch x ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩).symm
  obtain ⟨_, hRes⟩ := (nextCursor_ok_iff acc r s2 s2).mp h
  refine (nextCursor_ok_iff acc r s1 s1).mpr ⟨rfl, ?_⟩
  rw [h0, h80] at hRes
  exact hRes

private theorem checkOwnedMagic_magic {acc pid sz : Ptr} {magic : UInt32} {err : UInt64} {s : SvmState}
    (h : checkOwnedMagic acc pid sz magic err s = .ok () s) :
    s.readU32 (AccountView.dataPtr acc) = magic :=
  (PeelFrameAuto.bind_checkOwnedMagic_ok (f := fun _ => pure ())
    ((bind_ok_iff _ _ () s s).mpr ⟨(), s, h, rfl⟩)).1.2.2

private theorem quiet_step {α : Type} {s t u : SvmState} {v : α} {m : SolanaM α}
    (h : MPq s t ∧ t.stackSp = s.stackSp)
    (hm : SvmMetaPres m) (hp : PrivPres m) (hk : m t = .ok v u) (hsp : u.stackSp = t.stackSp) :
    MPq s u ∧ u.stackSp = s.stackSp :=
  ⟨h.1.trans (MPq.of_pres hm hp hk), hsp.trans h.2⟩

private theorem liqFeeBlock_equity_mpq {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cap lock fee : UInt64} {t1 t2 t3 t4 t5 : Ptr} {s t : SvmState}
    (hCap : (PortfolioHeader.read s p).capital = cap)
    (hLock : (Leg.read s (legPtrAt p i)).lockedMm = lock)
    (hLe : fee.toNat ≤ cap.toNat + lock.toNat)
    (h : liqFeeBlock d p (legPtrAt p i) cap lock fee t1 t2 t3 t4 t5 s = .ok () t) :
    (fee = 0 ∧ t = s) ∨
    (0 < fee.toNat ∧ ∃ u : SvmState,
      portfolioEquityState u p + fee.toNat = portfolioEquityState s p ∧
      legEquityState u p i + fee.toNat = legEquityState s p i ∧
      Market.read u m = Market.read s m ∧
      MemStackOr s u (Wall d m p (legPtrAt p i)) ∧
      MPq s u ∧ u.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
        TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold liqFeeBlock at h
  by_cases hp : fee > 0
  · right
    refine ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩
    have hff := minU_toNat fee cap
    unfold minU at hff
    have hSplit : (feeFreeOf fee cap).toNat + (fee - feeFreeOf fee cap).toNat = fee.toNat := by
      have hle : (feeFreeOf fee cap).toNat ≤ fee.toNat := by
        change (minU fee cap).toNat ≤ fee.toNat
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      rw [u64_sub_toNat hle]
      omega
    have hCore : ∃ u : SvmState,
        (PortfolioHeader.read u p).capital.toNat + (feeFreeOf fee cap).toNat = cap.toNat ∧
        (PortfolioHeader.read u p).totalLockedMm.toNat + (fee - feeFreeOf fee cap).toNat =
          (PortfolioHeader.read s p).totalLockedMm.toNat ∧
        (Leg.read u (legPtrAt p i)).lockedMm.toNat + (fee - feeFreeOf fee cap).toNat = lock.toNat ∧
        (Leg.read u (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl ∧
        Market.read u m = Market.read s m ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
        MemStackOr s u (Wall d m p (legPtrAt p i)) ∧ MPq s u ∧ u.stackSp = s.stackSp ∧
        LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
          TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t := by
      have md : MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      by_cases hf : (if fee < cap then fee else cap) > 0
      all_goals by_cases hl : fee - (if fee < cap then fee else cap) > 0
      all_goals simp only [hp, hf, hl, ↓reduceIte] at h
      iterate 2
        setH PortfolioHeader.read_after_set_capital
        have md := quiet_step md (SvmMetaPres.st64 _ _ _) (PrivPres.st64 _ _ _) hk (storeU64_sp hk)
        rotate_left
      iterate 2
        setL Leg.read_after_set_lockedMm
        have md := quiet_step md (SvmMetaPres.st64 _ _ _) (PrivPres.st64 _ _ _) hk (storeU64_sp hk)
        sbH PortfolioHeader.read_after_sub_totalLockedMm
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        rotate_left 2
      all_goals
        sbD Dex.read_after_sub_totalCapital
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        sbD Dex.read_after_sub_vaultBalance
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        getD Dex.get_decimals_ok_iff
        getD Dex.get_vaultBump_ok_iff
        refine ⟨_, ?_, ?_, ?_, by rw [c.rl], c.rm, fun j hj ne => Ctx.other_leg pf hi hj ne.symm c,
          c.w, md.1, md.2, h⟩
        · rw [c.rh]
          unfold feeFreeOf
          u64_arith
        · rw [c.rh]
          unfold feeFreeOf
          u64_arith
        · rw [c.rl]
          unfold feeFreeOf
          u64_arith
    obtain ⟨u, hUC, hUT, hUL, hUP, hUM, hUO, hUW, hUMp, hUSp, hCpi⟩ := hCore
    have hPnlAll : ∀ j : UInt64, j.toNat < 8 →
        (Leg.read u (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl :=
      fun j hj => if hji : j = i then hji ▸ hUP else congrArg Leg.posPnl (hUO j hj hji)
    refine ⟨u, ?_, ?_, hUM, hUW, hUMp, hUSp, hCpi⟩
    · unfold portfolioEquityState
      rw [sumPosPnl_eq_of_legs hPnlAll, hCap]
      omega
    · unfold legEquityState
      rw [hCap, hLock, hUP]
      omega
  · simp only [hp, ↓reduceIte] at h
    exact Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp h).2⟩

private theorem liqPostFresh_mode1_mpq (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock legMm
      shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK s0 sFeeIn 56 ∧ MPq s0 sFeeIn ∧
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
  have steps1 : StepOK s0 s1 8 ∧ MPq s0 s1 :=
    ⟨sideEffQty_stepOK _ _ _ _ (hSp.mono (by omega)) hSEff, MPq.of_pres (mp_sEff _ _ _) (pp_sEff _ _ _) hSEff⟩
  obtain ⟨notional, s2, hNot, h⟩ := (bind_ok_iff ..).mp h
  have hNotSp := mulDiv64Ceil_step (steps1.1.1.room_after (need := 8) (hSp.mono (by omega))) hNot
  have steps2 : StepOK s0 s2 (8 + 8) ∧ MPq s0 s2 :=
    ⟨steps1.1.trans hNotSp.2.2, steps1.2.trans (MPq.of_pres (SvmMetaPres.mdc _ _ _) (PrivPres.mdc _ _ _) hNot)⟩
  replace h := bind_loadU64_ok h
  have hBpsEq : s2.readU64 (AccountView.dataPtr mkt + Market.liqFeeBpsOff) =
      (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps :=
    congrArg Market.liqFeeBps (Market.read_eq_of_memStackOr hvm steps2.1.2.1 (fun _ _ b => b))
  obtain ⟨maxFee, s3, hMax, h⟩ := (bind_ok_iff ..).mp h
  have hMaxSp := mulDiv64_step (steps2.1.1.room_after (need := 8) (hSp.mono (by omega))) hMax
  have steps3 : StepOK s0 s3 (8 + 8 + 8) ∧ MPq s0 s3 :=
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
    have steps4 : StepOK s0 s4 (8 + 8 + 8 + 8) ∧ MPq s0 s4 :=
      ⟨steps3.1.trans (effQtyCeil_spec (steps3.1.1.room_after (need := 8) (hSp.mono (by omega))) h4).2,
        steps3.2.trans (MPq.of_pres (mp_eqc _ _ _) (pp_eqc _ _ _) h4)⟩
    obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
    have steps5 : StepOK s0 s5 (8 + 8 + 8 + 8 + 8) ∧ MPq s0 s5 :=
      ⟨steps4.1.trans (legCloseCap_spec (steps4.1.1.room_after (need := 8) (hSp.mono (by omega))) h5).2,
        steps4.2.trans (MPq.of_pres (mp_lcc _ _ _) (pp_lcc _ _ _) h5)⟩
    obtain ⟨_, s6, h6, h⟩ := (bind_ok_iff ..).mp h
    have steps6 : StepOK s0 s6 (8 + 8 + 8 + 8 + 8 + 16) ∧ MPq s0 s6 :=
      ⟨steps5.1.trans (computeMarginWithAdlFloor_spec (steps5.1.1.room_after (need := 16) (hSp.mono (by omega))) h6).2,
        steps5.2.trans (MPq.of_pres (mp_cmaf _ _ _ _ _ _) (pp_cmaf _ _ _ _ _ _) h6)⟩
    svm_peel_body h
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, fee, tailRun⟩ := (bind_ok_iff ..).mp h
    exact ⟨hTrig, _, _, sFee, steps6.1.mono (by decide), steps6.2,
      hFeeDef, hFeeDef ▸ Nat.min_le_right _ _, fee, tailRun⟩
  · simp only [more, ↓reduceIte] at h
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, fee, tailRun⟩ := (bind_ok_iff ..).mp h
    exact ⟨hTrig, _, _, sFee, steps3.1.mono (by decide), steps3.2,
      hFeeDef, hFeeDef ▸ Nat.min_le_right _ _, fee, tailRun⟩

private theorem mode1_prefix_exact {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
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
      slotIdx.toNat < 8 ∧
      Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
      Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
      findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
      side = (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) slotIdx)).side ∧
      rawB = (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) slotIdx)).rawBasis ∧
      Stk s sIn 40 ∧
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
  obtain ⟨_, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hReqLd, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  obtain ⟨⟨⟩, hMD, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  obtain ⟨⟨⟩, hPD, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP hMD hPD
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
    obtain ⟨hTrig, fee, feeIn, feeOut, mathStep, meta', hFeeEq, hBound, hFeeRun, hTailRun⟩ :=
      liqPostFresh_mode1_mpq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (steps.room_after (hSp.mono (by decide))) pf.vm rest
    have hSideEq : side = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side := by
      unfold Leg.get_side at hSideL
      exact ((loadU8_ok_iff ..).mp hSideL).1
    have hRawEq : rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis := by
      unfold Leg.get_rawBasis at hRawL
      exact ((loadU64_ok_iff ..).mp hRawL).1
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, ctx, fee, sIn, sSettle, u, feeIn, feeOut, hParse, hn, hModeLd, hReqLd, hDMP,
      hMD, hPD, hVM, hi, hClock, hMidL, hLoc, hSideEq, hRawEq, ⟨cm, cs⟩, hSettle, total, steps, mathStep,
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

/-- **Issue #132 Deliverable 3 (compiled `handleLiquidate` mode-1 exactness):**
For every successful mode-1 `handleLiquidate` (partial `reqQty > 0` or full `reqQty = 0`,
arbitrary `liqFeeBps`): victim equity changes by `-liqFee`, keeper leg gains `rawClose` at
`entryK = kSide` with zero post-settle equity change, market OI/rawBasis/ADL are unchanged,
and every existential witness is tied directly to the compiled execution. -/
theorem handleLiquidate_mode1_exact {input : Ptr} {s sPost : SvmState}
    (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) ∧
      SpanValid tokProg 88 ∧
      (∀ x, inSpanNat tokProg 88 x →
        ¬ inSpan (AccountView.dataPtr dex) Dex.size x ∧
        ¬ inSpan (AccountView.dataPtr mkt) Market.size x ∧
        ¬ inSpan (AccountView.dataPtr victim) PflOff.size x) ∧
      (∀ n keeper, Input.numAccounts input s = .ok n s → 9 ≤ n →
        AccountView.nextCursor tokProg s = .ok keeper s →
        STACK_MEM_HI.toNat ≤ keeper.toNat ∧
        ∀ x, inSpanNat keeper 88 x →
          ¬ inSpan (AccountView.dataPtr dex) Dex.size x ∧
          ¬ inSpan (AccountView.dataPtr mkt) Market.size x ∧
          ¬ inSpan (AccountView.dataPtr victim) PflOff.size x))
    (hMode1 : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode : UInt8),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      loadOptU8 slice.ptr slice.len 1 s = .ok mode s → mode = 1)
    (hKeepFrame : ∀ (dex mkt victim liqTok mint vault tokProg keeper owner : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (n : UInt64) (sFee : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      Input.numAccounts input s = .ok n s → 9 ≤ n →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      AccountView.nextCursor tokProg s = .ok keeper s →
      AccountView.nextCursor tokProg sFee = .ok keeper sFee →
      AccountView.nextCursor keeper sFee = .ok owner sFee →
      AccountView.dataPtr mkt ≠ AccountView.dataPtr keeper →
      AccMemUnchanged s sFee keeper 88 →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) →
      TakerGuards dex victim keeper owner pid sFee →
      Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr keeper))
    (hCpiFrame : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (n fee : UInt64) (dec bump : UInt8) (u sFee : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      Input.numAccounts input s = .ok n s → 9 ≤ n →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s →
      MemStackOr s u (PflFoot (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)) →
      MPq s u →
      StackRoom u 1600 →
      LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump u = .ok () sFee →
      AccMemUnchanged u sFee tokProg 88 ∧
      ∀ keeper, AccountView.nextCursor tokProg s = .ok keeper s →
        AccMemUnchanged u sFee keeper 88 ∧
        (s.mem keeper = ABI.nonDupMarker →
          FeeCpiFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
            (AccountView.dataPtr victim) (AccountView.dataPtr keeper) u sFee))
    (hRun : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg keeper owner : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (side : UInt8)
      (reqQty rawB slotIdx curSlot mid liqFee rawClose keeperSlot : UInt64)
      (sIn sSettle sFee sKAlloc sKSet : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
      loadOptU8 slice.ptr slice.len 1 s = .ok 1 s ∧
      loadOptU64 slice.ptr slice.len 2 s = .ok reqQty s ∧
      Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
      Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
      findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
      side = (Leg.read s (legPtrAt (AccountView.dataPtr victim) slotIdx)).side ∧
      rawB = (Leg.read s (legPtrAt (AccountView.dataPtr victim) slotIdx)).rawBasis ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) slotIdx curSlot false sIn = .ok 0 sSettle ∧
      AccountView.nextCursor tokProg s = .ok keeper s ∧
      AccountView.nextCursor keeper sFee = .ok owner sFee ∧
      findOrAllocLegSlot (AccountView.dataPtr keeper) (AccountView.keyPtr mkt) mid sFee = .ok keeperSlot sKAlloc ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr keeper) keeperSlot curSlot false sKAlloc = .ok 0 sKSet ∧
      Mode1LiqSummary (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        (AccountView.dataPtr keeper) side reqQty rawB slotIdx liqFee rawClose
        s sSettle sPost keeperSlot sKSet := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, sf, freshCtx, liqFee, sIn, sSettle, sFresh, sFeeIn, sFee,
    hUnpack, hNum, hModeLd, hReqLd, hDMP, hMD, hPD, hVM, hiV, hClock, hMidL, hLoc,
    hSideIn, hRawIn, hInStk, hSettleRun, hFreshStk, hAllStep, hFeeStep, hMpqFeeIn,
    hTrig, hFeeEq, hFeeBound, hFeeRun, hTailRun⟩ :=
    mode1_prefix_exact hSp (fun dex mkt victim liqTok mint vault tokProg slice pid hu hc hm hp =>
      (hPF dex mkt victim liqTok mint vault tokProg slice pid hu hc hm hp).1) hRun
  have hModeEq : mode = 1 := hMode1 dex mkt victim liqTok mint vault tokProg slice pid mode hUnpack hModeLd
  subst hModeEq
  obtain ⟨pfV, hTokV, hTokDisj, hKeepDisj⟩ :=
    hPF dex mkt victim liqTok mint vault tokProg slice pid hUnpack hDMP hMD hPD
  let d := AccountView.dataPtr dex
  let m := AccountView.dataPtr mkt
  let v := AccountView.dataPtr victim
  have hRmIn : StackRoom sIn 56 := hInStk.2.room_after (hSp.mono (by omega))
  obtain ⟨hVSetPort, hVSetLeg, hVSetAb, _, hVSetMkt, _, _, _⟩ :=
    settleAndRefreshLeg_equity pfV hiV hRmIn hSettleRun
  have hSfZero : sf = 0 := by
    by_cases hz : sf = 0
    · exact hz
    · exact Bool.noConfusion (hVSetAb hz)
  subst hSfZero
  have hUnder : legEquityState sSettle v slotIdx < (Leg.read sSettle (legPtrAt v slotIdx)).cachedMm.toNat := by
    rcases hTrig with hPos | hLt
    · exact absurd hPos (by decide)
    · exact hLt
  obtain ⟨hNine, keeper, owner, hCurTokFee, hCurKeepFee, hGuards, oiSide, hMode1Run⟩ :=
    liqTail_mode1_split dex mkt victim tokProg pid n 0 side _ curSlot mid freshCtx slotIdx hTailRun
  let k := AccountView.dataPtr keeper
  have hMktIn : Market.read sIn m = Market.read s m :=
    Market.read_eq_of_memStackOr pfV.vm hInStk.1 (fun _ _ bad => bad)
  have hVIn := equity_eq_of_memStackOr pfV.vp hiV hInStk.1 (fun _ _ bad => bad)
  have hSetToFeeIn : MemStackOr sSettle sFeeIn (fun _ => False) := hFreshStk.1.trans_same hFeeStep.2.1
  have hVFeeIn := equity_eq_of_memStackOr pfV.vp hiV hSetToFeeIn (fun _ _ bad => bad)
  have hMktFresh : Market.read sFresh m = Market.read sSettle m :=
    Market.read_eq_of_memStackOr pfV.vm hFreshStk.1 (fun _ _ bad => bad)
  have hMktFeeIn : Market.read sFeeIn m = Market.read sSettle m :=
    Market.read_eq_of_memStackOr pfV.vm hSetToFeeIn (fun _ _ bad => bad)
  have hRmFeeIn : StackRoom sFeeIn 1656 := (hAllStep.trans hFeeStep.1).room_after (hSp.mono (by omega))
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m v slotIdx false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctxVSet, _⟩, _⟩ :=
    settleAndRefreshLeg_spec pfV hiV curSlot false sIn sSettle 0 rfl rfl rfl rfl hRmIn hSF hRW hSettleRun
  have hMemToFeeIn : MemStackOr s sFeeIn (PflFoot d m v) :=
    ((hInStk.1.weaken fun _ b => b.elim).trans_same
      (ctxVSet.w.weaken fun _ => wall_pflFoot pfV hiV)).trans_same
      (hSetToFeeIn.weaken fun _ b => b.elim)
  have hMktMagicS : (Market.read s m).magic = MAGIC_MARKET := by
    have hD := hDMP
    unfold checkDMP TypedTradeWire1.DMPChecks at hD
    obtain ⟨_, _, hD⟩ := SvmPeel.bind_pureM_ok hD
    obtain ⟨_, _, hD⟩ := SvmPeel.bind_pureM_ok hD
    obtain ⟨_, _, hD⟩ := SvmPeel.bind_pureM_ok hD
    obtain ⟨_, _, hD⟩ := SvmPeel.bind_pureM_ok hD
    obtain ⟨⟨_, _, hMag⟩, _⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hD
    simpa only [Market.read, Market.magicOff, UInt64.add_zero, m, AccountView.dataPtr] using hMag
  have hActV : (Leg.read sIn (legPtrAt v slotIdx)).active ≠ 0 :=
    (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ hiV) (by decide)
  have hVSetPres := TypedTradeWire3.settleAndRefreshLeg_pres pfV hiV curSlot hActV hRmIn hSettleRun
  have hMktMagicSettle : (Market.read sSettle m).magic = MAGIC_MARKET :=
    hVSetPres.2.1.1.trans ((congrArg Market.magic hMktIn).trans hMktMagicS)
  have hKeepMagicFee : sFee.readU32 k = MAGIC_PORTFOLIO := checkOwnedMagic_magic hGuards.2.2.2.2.2.1
  have hFeeStage :
      AccountView.nextCursor tokProg s = .ok keeper s ∧
      AccMemUnchanged s sFee keeper 88 ∧
      Market.read sFee m = Market.read sSettle m ∧
      Mode1Frame d m v k ∧
      portfolioEquityState sFee v + liqFee.toNat = portfolioEquityState sSettle v ∧
      legEquityState sFee v slotIdx + liqFee.toNat = legEquityState sSettle v slotIdx ∧
      PortfolioHeader.read sFee k = PortfolioHeader.read s k ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read sFee (legPtrAt k j) = Leg.read s (legPtrAt k j)) ∧
      portfolioEquityState sFee k = portfolioEquityState s k ∧
      StackRoom sFee 600 := by
    rcases liqFeeBlock_equity_mpq pfV hiV (congrArg PortfolioHeader.capital hVFeeIn.1)
        (congrArg Leg.lockedMm (hVFeeIn.2.1 slotIdx hiV)) hFeeBound hFeeRun with
      ⟨rfl, rfl⟩ | ⟨_, u, hUPort, hULeg, hUMkt, hUW, hUMpq, hUSp, hUCpi⟩
    · have hTokUnch : AccMemUnchanged s sFee tokProg 88 :=
        accMemUnchanged_of_pflFoot pfV hTokV.1 hTokDisj hMemToFeeIn
      have hCurTokS : AccountView.nextCursor tokProg s = .ok keeper s :=
        nextCursor_of_accMemUnchanged hTokV hTokUnch hCurTokFee
      obtain ⟨hKeepV, hKeepDisj'⟩ := hKeepDisj n keeper hNum hNine hCurTokS
      have hKeepUnch : AccMemUnchanged s sFee keeper 88 :=
        accMemUnchanged_of_pflFoot pfV hKeepV hKeepDisj' hMemToFeeIn
      have hMktNeK : m ≠ k := fun hEq => by
        have h1 : (Market.read sFee m).magic = MAGIC_MARKET :=
          (congrArg Market.magic hMktFeeIn).trans hMktMagicSettle
        have h2 : sFee.readU32 m = MAGIC_MARKET := by
          simpa only [Market.read, Market.magicOff, UInt64.add_zero] using h1
        exact (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO) (h2.symm.trans (hEq ▸ hKeepMagicFee))
      have fr := hKeepFrame dex mkt victim liqTok mint vault tokProg keeper owner slice pid n sFee
        hUnpack hNum hNine hDMP hMD hPD hCurTokS hCurTokFee hCurKeepFee hMktNeK hKeepUnch pfV hGuards
      have hKIn := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hInStk.1 (fun _ _ bad => bad)
      have hKVSet := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) ctxVSet.w (wall_disj_keeper fr hiV)
      have hKFeeIn := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hSetToFeeIn (fun _ _ bad => bad)
      exact ⟨hCurTokS, hKeepUnch, hMktFeeIn, fr,
        by rw [hVFeeIn.2.2.1, UInt64.toNat_zero, Nat.add_zero],
        by rw [hVFeeIn.2.2.2, UInt64.toNat_zero, Nat.add_zero],
        hKFeeIn.1.trans (hKVSet.1.trans hKIn.1),
        fun j hj => (hKFeeIn.2.1 j hj).trans ((hKVSet.2.1 j hj).trans (hKIn.2.1 j hj)),
        hKFeeIn.2.2.1.trans (hKVSet.2.2.1.trans hKIn.2.2.1), hRmFeeIn.mono (by omega)⟩
    · have hMemToU : MemStackOr s u (PflFoot d m v) :=
        hMemToFeeIn.trans_same (hUW.weaken fun _ => wall_pflFoot pfV hiV)
      have hRmU : StackRoom u 1600 := StackRoom.of_sp_eq (hRmFeeIn.mono (by omega)) hUSp
      obtain ⟨hTokCpi, hKeepCpiFn⟩ := hCpiFrame dex mkt victim liqTok mint vault tokProg slice pid n
        liqFee (Dex.read sFeeIn d).decimals (Dex.read sFeeIn d).vaultBump u sFee
        hUnpack hNum hNine hDMP hMD hPD hVM hMemToU (hMpqFeeIn.trans hUMpq) hRmU hUCpi
      have hTokUnch : AccMemUnchanged s sFee tokProg 88 := fun x hx =>
        (accMemUnchanged_of_pflFoot pfV hTokV.1 hTokDisj hMemToU x hx).trans (hTokCpi x hx)
      have hCurTokS : AccountView.nextCursor tokProg s = .ok keeper s :=
        nextCursor_of_accMemUnchanged hTokV hTokUnch hCurTokFee
      obtain ⟨hKeepV, hKeepDisj'⟩ := hKeepDisj n keeper hNum hNine hCurTokS
      obtain ⟨hKeepCpi, hCpiMemFn⟩ := hKeepCpiFn keeper hCurTokS
      have hKeepUnch : AccMemUnchanged s sFee keeper 88 := fun x hx =>
        (accMemUnchanged_of_pflFoot pfV hKeepV hKeepDisj' hMemToU x hx).trans (hKeepCpi x hx)
      have hKeepMk : s.mem keeper = ABI.nonDupMarker :=
        (hKeepUnch keeper ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩).trans
          ((requireNonDup_ok_iff ..).mp hGuards.1).1
      obtain ⟨hCpiMem, hRmFee⟩ := hCpiMemFn hKeepMk
      have hMCpi : Market.read sFee m = Market.read u m :=
        Market.read_eq_of_memStackOr pfV.vm hCpiMem (fun _ hx hw => hw.2.1 hx)
      have hMktFee : Market.read sFee m = Market.read sSettle m := hMCpi.trans (hUMkt.trans hMktFeeIn)
      have hMktNeK : m ≠ k := fun hEq => by
        have h1 : (Market.read sFee m).magic = MAGIC_MARKET :=
          (congrArg Market.magic hMktFee).trans hMktMagicSettle
        have h2 : sFee.readU32 m = MAGIC_MARKET := by
          simpa only [Market.read, Market.magicOff, UInt64.add_zero] using h1
        exact (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO) (h2.symm.trans (hEq ▸ hKeepMagicFee))
      have fr := hKeepFrame dex mkt victim liqTok mint vault tokProg keeper owner slice pid n sFee
        hUnpack hNum hNine hDMP hMD hPD hCurTokS hCurTokFee hCurKeepFee hMktNeK hKeepUnch pfV hGuards
      have hKIn := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hInStk.1 (fun _ _ bad => bad)
      have hKVSet := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) ctxVSet.w (wall_disj_keeper fr hiV)
      have hKFeeIn := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hSetToFeeIn (fun _ _ bad => bad)
      have hKU := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hUW (wall_disj_keeper fr hiV)
      have hVCpi := equity_eq_of_memStackOr pfV.vp hiV hCpiMem (fun _ hx hw => hw.2.2.1 hx)
      have hKCpi := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hCpiMem (fun _ hx hw => hw.2.2.2 hx)
      exact ⟨hCurTokS, hKeepUnch, hMktFee, fr,
        by rw [hVCpi.2.2.1, hUPort, hVFeeIn.2.2.1],
        by rw [hVCpi.2.2.2, hULeg, hVFeeIn.2.2.2],
        hKCpi.1.trans (hKU.1.trans (hKFeeIn.1.trans (hKVSet.1.trans hKIn.1))),
        fun j hj => (hKCpi.2.1 j hj).trans ((hKU.2.1 j hj).trans
          ((hKFeeIn.2.1 j hj).trans ((hKVSet.2.1 j hj).trans (hKIn.2.1 j hj)))),
        hKCpi.2.2.1.trans (hKU.2.2.1.trans (hKFeeIn.2.2.1.trans (hKVSet.2.2.1.trans hKIn.2.2.1))),
        hRmFee⟩
  obtain ⟨hCurTokS, _, hFeeMkt, fr, hFeeVPort, hFeeVLeg, hFeeKHdr, hFeeKLegs, hFeeKPort, hRmFee⟩ := hFeeStage
  obtain ⟨keeperSlot, sKAlloc, sKSet, hKAlloc, hKSet, hRes, hRestVLeg⟩ := mode1Rest_exact fr hiV hRmFee hMode1Run
  have hMktS : MktTradeFieldsEq (Market.read sFee m) (Market.read s m) := by
    rw [hFeeMkt]
    exact hVSetMkt.trans (hMktIn ▸ MktTradeFieldsEq.refl _)
  have hMktBps : (Market.read sFresh m).liqFeeBps = (Market.read s m).liqFeeBps := by
    rw [hMktFresh]
    exact (congrArg (fun x => x.2.liqFeeBps) hVSetPres.2.1.2.2.2.2.2.2.1).trans (congrArg Market.liqFeeBps hMktIn)
  have hMktMark : (Market.read sFresh m).markPrice = (Market.read s m).markPrice := by
    rw [hMktFresh]
    exact hVSetMkt.2.2.2.2.2.2.2.2.trans (congrArg Market.markPrice hMktIn)
  have hMktFrS : MktTradeFieldsEq (Market.read sFresh m) (Market.read s m) :=
    hMktFresh ▸ (hVSetMkt.trans (hMktIn ▸ MktTradeFieldsEq.refl _))
  have hSideEffCon : sideEffQtyNat (Market.read sFresh m) side
      (liqRawClose 0 (PortfolioHeader.read sSettle v).capital
        (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm reqQty rawB) =
      sideEffQtyNat (Market.read s m) side
      (liqRawClose 0 (PortfolioHeader.read sSettle v).capital
        (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm reqQty rawB) := by
    unfold sideEffQtyNat
    rw [hMktFrS.1, hMktFrS.2.1, hMktFrS.2.2.1, hMktFrS.2.2.2.1]
  have hSideS : side = (Leg.read s (legPtrAt v slotIdx)).side :=
    hSideIn.trans (congrArg Leg.side (hVIn.2.1 slotIdx hiV))
  have hRawS : rawB = (Leg.read s (legPtrAt v slotIdx)).rawBasis :=
    hRawIn.trans (congrArg Leg.rawBasis (hVIn.2.1 slotIdx hiV))
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, keeper, owner, slice, pid, side, reqQty, rawB,
    slotIdx, curSlot, mid, liqFee,
    liqRawClose 0 (PortfolioHeader.read sSettle v).capital
      (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm reqQty rawB,
    keeperSlot, sIn, sSettle, sFee, sKAlloc, sKSet,
    hUnpack, hModeLd, hReqLd, hClock, hMidL, hLoc, hSideS, hRawS, hSettleRun,
    hCurTokS, hCurKeepFee, hKAlloc, hKSet, ?_⟩
  have hKLegEq := hFeeKLegs keeperSlot hRes.keeperSlotLt
  have hKLegEqS : legEquityState sFee k keeperSlot = legEquityState s k keeperSlot := by
    simp only [legEquityState, hFeeKHdr, hKLegEq]
  refine ⟨hiV, hRes.keeperSlotLt, rfl, hUnder, ?_, ?_, ?_, ?_, ?_, hRes.mktUnchanged.trans hMktS,
    hRes.keeperSide, ?_, ?_, hRes.keeperPostSettlePortEq, hRes.keeperPostSettleLegEq, ?_, ?_⟩
  · rw [hFeeEq, hSideEffCon, hMktMark, hMktBps]
  · rwa [hMktIn, hVIn.2.1 slotIdx hiV, hVIn.2.2.1] at hVSetPort
  · rwa [hMktIn, hVIn.2.1 slotIdx hiV, hVIn.2.2.2] at hVSetLeg
  · rw [hRes.victimPortEq, hFeeVPort]
  · rw [hRestVLeg, hFeeVLeg]
  · dsimp only [v, k] at hKLegEq ⊢
    simpa only [hKLegEq] using hRes.keeperRawGain
  · intro hValid
    dsimp only [k] at hKLegEq
    have hEk := hRes.keeperEntryK (by simpa only [hKLegEq] using hValid)
    rw [hEk, hMktS.2.2.2.2.2.2.1, hMktS.2.2.2.2.2.2.2.1]
  · constructor
    · intro hA0
      have h1 := hRes.keeperEntrySettlePort.1 (hKLegEq.symm ▸ hA0)
      rwa [hKLegEq, hFeeKPort] at h1
    · intro hAnz
      have h1 := hRes.keeperEntrySettlePort.2 (hKLegEq.symm ▸ hAnz)
      rw [hKLegEq, hFeeKPort] at h1
      exact (markSettle_congr hMktS).mp h1
  · constructor
    · intro hA0
      have h1 := hRes.keeperEntrySettleLeg.1 (hKLegEq.symm ▸ hA0)
      rwa [hFeeKHdr] at h1
    · intro hAnz
      have h1 := hRes.keeperEntrySettleLeg.2 (hKLegEq.symm ▸ hAnz)
      rw [hKLegEq, hKLegEqS] at h1
      exact (markSettle_congr hMktS).mp h1

#print axioms handleLiquidate_mode1_exact
end Percolator.Verify.TypedLiqMode1Headline

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Headline."
