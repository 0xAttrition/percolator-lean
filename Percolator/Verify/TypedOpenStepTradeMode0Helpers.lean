import Percolator.Verify.TypedOpenStepTradeCoreEq

namespace Percolator.Verify.TypedOpenStepTradeMode0Helpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeCore
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepTradeCoreEq

private theorem rule_of {W : Ptr → Prop} {k : Nat} {s s' : SvmState}
    (f : AccountFrameAuto.StepFrame W k s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f

private theorem postAdl_frame {q oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : postAdlRawAddU64 q oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem marginReq_frame {eff mark bps r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : computeMarginReq eff mark bps s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem sideCap_frame {oi rM rL q r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

private theorem deriveAdl_frame' {oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : deriveAdlU64 oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [deriveAdlU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem legCloseCap_frame {rawB oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCap rawB oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [legCloseCap]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem pure_of_symFrame {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (fr : SymExec.SymFrame (fun _ => False) s t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ LegsEq s t fL ∧ LegsEq s t fS := by
  have hM : MemStackOr s t (fun _ => False) := fr.to_memStackOr hHi
  obtain ⟨hL, hS, hMk, hLL, hLS⟩ := pure_step_quad qf hM
  exact ⟨hL, hS, hMk, hM.weaken fun _ b => b.elim, hLL, hLS⟩

theorem requireIm_quad_clean {d m fL fS p fc cur : Ptr} (qf : QuadFrame d m fL fS) (pf : PFrame d m p)
    {s t : SvmState} (hSp : StackRoom s 320) (h : requirePortfolioIm p fc cur s = .ok () t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 320 ∧
    LegsEq s t fL ∧ LegsEq s t fS := by
  obtain ⟨hL, hS, hM, hW, hStk⟩ := requireIm_equity qf pf hSp h
  have hFr := (TypedTradeWire3.checkAllLegsFreshLoop_stepB pf fc cur 0 true
    (hSp.mono (by decide)) (TypedTradeAndLiqSpecs.requirePortfolioIm_header h).1).1
  have hP := pure_of_symFrame qf hSp.2 ⟨hFr.2.1, hFr.1.2, hFr.2.2⟩
  exact ⟨hL, hS, hM, hW.weaken fun _ b => b.elim, hStk, hP.2.2.2.2.1, hP.2.2.2.2.2⟩

theorem opt_requireIm_quad {d m fL fS p fc cur : Ptr} (qf : QuadFrame d m fL fS) (pf : PFrame d m p)
    {cond : Prop} [Decidable cond] {k : Unit → SolanaM Unit} {s t : SvmState} (hSp : StackRoom s 320)
    (h : (if cond then requirePortfolioIm p fc cur >>= k else k ()) s = .ok () t) :
    ∃ s1, k () s1 = .ok () t ∧
      portfolioEquityState s1 fL = portfolioEquityState s fL ∧
      portfolioEquityState s1 fS = portfolioEquityState s fS ∧
      Market.read s1 m = Market.read s m ∧
      MemStackOr s s1 (QuadWall d m fL fS) ∧ StackStep s s1 320 ∧
      LegsEq s s1 fL ∧ LegsEq s s1 fS := by
  by_cases hc : cond
  · rw [ite_eq_left hc] at h
    obtain ⟨_, s1, hIm, hK⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hL, hS, hM, hW, hStk, hLL, hLS⟩ := requireIm_quad_clean qf pf hSp hIm
    exact ⟨s1, hK, hL, hS, hM, hW, hStk, hLL, hLS⟩
  · rw [ite_eq_right hc] at h
    exact ⟨s, h, rfl, rfl, rfl, MemStackOr.refl _ _, StackStep.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem mode0_tail_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS oiL' oiS' rL' rS' adlL' adlS' rawAddL rawAddS curSlot freshCtx : UInt64}
    {s t : SvmState} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (hActL : (Leg.read s (legPtrAt fL slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt fS slotS)).active ≠ 0)
    (hRm : StackRoom s 736)
    (h : (do
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m fL slotL SIDE_LONG rawAddL curSlot
      creditLegRaw m fS slotS SIDE_SHORT rawAddS curSlot
      requirePortfolioIm fL freshCtx curSlot
      requirePortfolioIm fS freshCtx curSlot) s = .ok () t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 736 ∧
    (InactiveLegsZeroPnl s fL → InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS → InactiveLegsZeroPnl t fS) := by
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s8, h6, h⟩ := (bind_ok_iff ..).mp h
  have hMkt6 : (do Market.set_oiLong m oiL'
                   Market.set_oiShort m oiS'
                   Market.set_rawBasisLong m rL'
                   Market.set_rawBasisShort m rS'
                   Market.set_adlLong m adlL'
                   Market.set_adlShort m adlS') s = .ok () s8 :=
    (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2, (bind_ok_iff ..).mpr ⟨(), s3, h3,
      (bind_ok_iff ..).mpr ⟨(), s4, h4, (bind_ok_iff ..).mpr ⟨(), s5, h5, h6⟩⟩⟩⟩⟩
  obtain ⟨hEqL8, hEqS8, hM8, hW8, hSp8, hLL8, hLS8⟩ := mkt6_equity qf hMkt6
  have hRm8 : StackRoom s8 736 := StackRoom.of_sp_eq hRm hSp8
  obtain ⟨_, s9, hCrL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s10, hCrS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s11, hImL, hImS⟩ := (bind_ok_iff ..).mp h
  have hActL8 : (Leg.read s8 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL8 slotL hiL]
    exact hActL
  obtain ⟨hEqL9, hEqS9, hM9, hW9, hStk9, hCL9, hLS9⟩ :=
    creditLegRaw_quad_equity qf hiL hActL8 (hRm8.mono (by omega)) hCrL
  have hRm9 : StackRoom s9 696 := hStk9.room_after hRm8
  have hActS9 : (Leg.read s9 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS9 slotS hiS, hLS8 slotS hiS]
    exact hActS
  obtain ⟨hEqS10, hEqL10, hM10, hW10s, hStk10, hCS10, hLL10⟩ :=
    creditLegRaw_quad_equity qf.swap hiS hActS9 (hRm9.mono (by omega)) hCrS
  have hRm10 : StackRoom s10 656 := hStk10.room_after hRm9
  obtain ⟨hEqL11, hEqS11, hM11, hW11, hStk11, hLL11, hLS11⟩ :=
    requireIm_quad_clean qf qf.pfL (hRm10.mono (by omega)) hImL
  have hRm11 : StackRoom s11 336 := hStk11.room_after hRm10
  obtain ⟨hEqL12, hEqS12, hM12, hW12, hStk12, hLL12, hLS12⟩ :=
    requireIm_quad_clean qf qf.pfS (hRm11.mono (by omega)) hImS
  exact ⟨by rw [hEqL12, hEqL11, hEqL10, hEqL9, hEqL8], by rw [hEqS12, hEqS11, hEqS10, hEqS9, hEqS8],
    hM12 ▸ hM11 ▸ hM10.trans (hM9.trans hM8),
    (((hW8.trans_same hW9).trans_same (quadWall_swap hW10s)).trans_same hW11).trans_same hW12,
    ((StackStep.of_sp_eq 0 hSp8).trans (hStk9.trans (hStk10.trans (hStk11.trans hStk12)))).mono (by omega),
    fun hCL => ((hCL9 (hCL.of_legs_eq hLL8)).of_legs_eq hLL10).of_legs_eq (hLL11.trans hLL12),
    fun hCS => (hCS10 ((hCS.of_legs_eq hLS8).of_legs_eq hLS9)).of_legs_eq (hLS11.trans hLS12)⟩

theorem mode0_mid_fee {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS qty px curSlot freshCtx : UInt64} {s5 t : SvmState}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (hActL : (Leg.read s5 (legPtrAt fL slotL)).active ≠ 0)
    (hActS : (Leg.read s5 (legPtrAt fS slotS)).active ≠ 0)
    (hRm5 : StackRoom s5 856)
    (h : (do
      let oiL ← Market.get_oiLong m
      let oiS ← Market.get_oiShort m
      let rL  ← Market.get_rawBasisLong m
      let rS  ← Market.get_rawBasisShort m
      let maxOi ← Market.get_maxOi m
      let oiL' ← checkedAdd64 oiL qty
      let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← Market.get_markPrice m
      let maxOi' := if oiL' > oiS' then oiL' else oiS'
      let openNot ← mulDiv64Ceil maxOi' markP POS_SCALE
      SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← postAdlRawAddU64 qty oiL rL
      let rawAddS ← postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL
      let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let adlL' ← deriveAdlU64 oiL' rL'
      let adlS' ← deriveAdlU64 oiS' rS'
      let newRawL ← checkedAdd64 (← Leg.get_rawBasis (legPtrAt fL slotL)) rawAddL
      let newRawS ← checkedAdd64 (← Leg.get_rawBasis (legPtrAt fS slotS)) rawAddS
      SolanaM.require ((← legCloseCap newRawL oiL' rL') > 0 &&
                       (← legCloseCap newRawS oiS' rS') > 0) PErr.invalidParams
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cL ← PortfolioHeader.get_capital fL
        let cS ← PortfolioHeader.get_capital fS
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital fL (cL - fee)
        PortfolioHeader.set_capital fS (cS - fee)
        creditTradeFee d m (← checkedAdd64 fee fee)
        updatePremiumEwma m qty px markP maxOi'
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m fL slotL SIDE_LONG rawAddL curSlot
      creditLegRaw m fS slotS SIDE_SHORT rawAddS curSlot
      requirePortfolioIm fL freshCtx curSlot
      requirePortfolioIm fS freshCtx curSlot) s5 = .ok () t) :
    let f := tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps
    portfolioEquityState t fL + f = portfolioEquityState s5 fL ∧
    portfolioEquityState t fS + f = portfolioEquityState s5 fS ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s5 m) ∧
    MemStackOr s5 t (QuadWall d m fL fS) ∧ StackStep s5 t 856 ∧
    (InactiveLegsZeroPnl s5 fL → InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s5 fS → InactiveLegsZeroPnl t fS) := by
  svm_symexec h 13 using [postAdl_frame]
  svm_symexec h 14 using [postAdl_frame, deriveAdl_frame', legCloseCap_frame]
  obtain ⟨hEqL5a, hEqS5a, hM5a, hW5a, hLL5a, hLS5a⟩ := pure_of_symFrame qf hRm5.2 hframe
  have hRm5a : StackRoom s5₇ 800 := hstack.room_after (need := 800) (hRm5.mono (by omega))
  have hSp5a := hRm5a.1
  obtain ⟨fee, s6, hFeeC, h⟩ := (bind_ok_iff ..).mp h
  have hFeeVal : fee.toNat = tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps := by
    have hF := fee_eq_tradeFeeNat (by omega) hFeeC
    change fee.toNat = tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5₇ m).tradeFeeBps at hF
    rw [hM5a] at hF
    exact hF
  obtain ⟨hFr6, hStk6⟩ := marginReq_frame (by omega) hRm5a.2 hFeeC
  obtain ⟨hEqL6, hEqS6, hM6, hW6, hLL6, hLS6⟩ := pure_of_symFrame qf hRm5a.2 hFr6
  have hRm6 : StackRoom s6 784 := hStk6.room_after hRm5a
  have hFeeStep : ∃ s7, (do
        Market.set_oiLong m (s5.readU64 (m + Market.oiLongOff) + qty)
        Market.set_oiShort m (s5.readU64 (m + Market.oiShortOff) + qty)
        Market.set_rawBasisLong m (s5.readU64 (m + Market.rawBasisLongOff) + rawAddL)
        Market.set_rawBasisShort m (s5.readU64 (m + Market.rawBasisShortOff) + rawAddS)
        Market.set_adlLong m adlL'
        Market.set_adlShort m adlS'
        creditLegRaw m fL slotL SIDE_LONG rawAddL curSlot
        creditLegRaw m fS slotS SIDE_SHORT rawAddS curSlot
        requirePortfolioIm fL freshCtx curSlot
        requirePortfolioIm fS freshCtx curSlot) s7 = .ok () t ∧
      portfolioEquityState s7 fL + fee.toNat = portfolioEquityState s6 fL ∧
      portfolioEquityState s7 fS + fee.toNat = portfolioEquityState s6 fS ∧
      MktPriceBpsKEq (Market.read s7 m) (Market.read s6 m) ∧
      MemStackOr s6 s7 (QuadWall d m fL fS) ∧ StackStep s6 s7 48 ∧
      LegsEq s6 s7 fL ∧ LegsEq s6 s7 fS := by
    by_cases hPos : fee > 0
    · rw [ite_eq_left hPos] at h
      exact mode0_fee_pos_block qf (hRm6.mono (by omega)) h
    · rw [ite_eq_right hPos] at h
      have hZ : fee.toNat = 0 := by
        have : ¬ (0 < fee.toNat) := fun hlt => hPos (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega
      exact ⟨s6, h, by rw [hZ, Nat.add_zero], by rw [hZ, Nat.add_zero], MktPriceBpsKEq.refl _,
        MemStackOr.refl _ _, StackStep.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s7, h, hEqL7, hEqS7, hM7, hW7, hStk7, hLL7, hLS7⟩ := hFeeStep
  have hRm7 : StackRoom s7 736 := hStk7.room_after hRm6
  have hLL57 : LegsEq s5 s7 fL := (hLL5a.trans hLL6).trans hLL7
  have hLS57 : LegsEq s5 s7 fS := (hLS5a.trans hLS6).trans hLS7
  have hActL7 : (Leg.read s7 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL57 slotL hiL]
    exact hActL
  have hActS7 : (Leg.read s7 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS57 slotS hiS]
    exact hActS
  obtain ⟨hEqL8, hEqS8, hM8, hW8, hStk8, hCL8, hCS8⟩ :=
    mode0_tail_equity qf hiL hiS hActL7 hActS7 hRm7 h
  have hEqLF : portfolioEquityState t fL +
      tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps = portfolioEquityState s5 fL := by
    rw [← hFeeVal, hEqL8, ← hEqL5a, ← hEqL6]
    exact hEqL7
  have hEqSF : portfolioEquityState t fS +
      tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps = portfolioEquityState s5 fS := by
    rw [← hFeeVal, hEqS8, ← hEqS5a, ← hEqS6]
    exact hEqS7
  exact ⟨hEqLF, hEqSF, hM8.trans (hM7.trans (hM6 ▸ hM5a ▸ MktPriceBpsKEq.refl _)),
    ((hW5a.trans_same hW6).trans_same hW7).trans_same hW8,
    (hstack.trans (hStk6.trans (hStk7.trans hStk8))).mono (by omega),
    fun hCL5 => hCL8 (hCL5.of_legs_eq hLL57), fun hCS5 => hCS8 (hCS5.of_legs_eq hLS57)⟩

#print axioms mode0_mid_fee
#print axioms opt_requireIm_quad
end Percolator.Verify.TypedOpenStepTradeMode0Helpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeMode0Helpers."