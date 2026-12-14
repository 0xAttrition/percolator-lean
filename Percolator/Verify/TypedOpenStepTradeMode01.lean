import Percolator.Verify.TypedOpenStepTradeMode0Helpers

namespace Percolator.Verify.TypedOpenStepTradeMode01
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeCore
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepTradeCoreEq
open Percolator.Verify.TypedOpenStepTradeMode0Helpers

theorem tradeCore_mode0_equity {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : (TradeArgs.read s args).mode = 0)
    (h : tradeCore d m fL fS args s = .ok () t) :
    (InactiveLegsZeroPnl s fL →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice true
        (TradeArgs.read s args).qty.toNat (portfolioEquityState s fL) (portfolioEquityState t fL) ∧
      InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice true
        (TradeArgs.read s args).qty.toNat (portfolioEquityState s fS) (portfolioEquityState t fS) ∧
      InactiveLegsZeroPnl t fS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 1056 := by
  unfold tradeCore at h
  svm_symexec h 8
  obtain ⟨curSlot, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hStk0, hMem0, hSl0⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  obtain ⟨hEqL0, hEqS0, hM0, hW0, hLL0, hLS0⟩ := pure_of_symFrame qf hSp.2 ⟨hMem0, hStk0.2, hSl0⟩
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h8
  subst u8
  have hModeB : (s.readU8 (args + TradeArgs.modeOff) == 0) = true := beq_iff_eq.mpr hMode
  rw [ite_eq_left hModeB] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure m s.slot⟩) h
  obtain ⟨slotL, s1, hAlL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨slotS, s2, hAlS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiL, hActL1, hP1L, hEqS1, hM1, hW1, hSp1, hCS1fn⟩ := alloc_quad_equity qf hRm0.2 hAlL
  obtain ⟨hiS, hActS2, hP2S, hEqL2, hM2, hW2s, hSp2, hCL2fn⟩ := alloc_quad_equity qf.swap (hSp1 ▸ hRm0.2) hAlS
  have hActL2 : (Leg.read s2 (legPtrAt fL slotL)).active ≠ 0 := by
    have hMemS : MemStackOr s1 s2 (inSpan fS PflOff.size) :=
      (findOrAllocLegSlot_pres qf.pfS _ _ hAlS).2.2.2.2.2.1.to_memStackOr (hSp1 ▸ hRm0.2)
    rw [(equity_eq_of_memStackOr qf.pfL.vp hiL hMemS
      (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) hx)).2.1 slotL hiL]
    exact hActL1
  obtain ⟨_, uG1, hG1, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp hG1).2] at h
  obtain ⟨_, uG2, hG2, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp hG2).2] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rrL, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rrS, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  have hRm2 : StackRoom s2 1016 := StackRoom.of_sp_eq hRm0 (hSp2.trans hSp1)
  obtain ⟨hRL3, hEqS3, hLS3, hM3, hW3, hStk3⟩ :=
    settle_quad_equity qf hiL (hRm2.mono (by omega)) hActL2 hSetL
  have hActL3 := (settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL2 (hRm2.mono (by omega)) hSetL).2.2.2.1 ▸ hActL2
  have hC3 := settle_quad_clean qf hiL hActL2 (hRm2.mono (by omega)) hSetL
  have hRm3 : StackRoom s3 960 := hStk3.room_after hRm2
  have hActS3 : (Leg.read s3 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS3 slotS hiS]
    exact hActS2
  obtain ⟨hRS4, hEqL4, hLL4, hM4, hW4s, hStk4⟩ :=
    settle_quad_equity qf.swap hiS (hRm3.mono (by omega)) hActS3 hSetS
  have hActS4 := (settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS).2.2.2.1 ▸ hActS3
  have hActL4 : (Leg.read s4 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL4 slotL hiL]
    exact hActL3
  have hC4 := settle_quad_clean qf.swap hiS hActS3 (hRm3.mono (by omega)) hSetS
  have hRm4 : StackRoom s4 904 := hStk4.room_after hRm3
  obtain ⟨_, s5, hSpr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSprL, hSprS, hM5, hW5, hStk5⟩ := applyExecSpread_equity qf (hRm4.mono (by omega)) hSpr
  obtain ⟨hLL5, hLS5⟩ := applyExecSpread_clean qf (hRm4.mono (by omega)) hSpr
  have hRm5 : StackRoom s5 856 := hStk5.room_after hRm4
  have hActL5 : (Leg.read s5 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL5 slotL hiL]
    exact hActL4
  have hActS5 : (Leg.read s5 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS5 slotS hiS]
    exact hActS4
  obtain ⟨hEqLF, hEqSF, hM8, hW8, hStk8, hCL8, hCS8⟩ := mode0_mid_fee qf hiL hiS hActL5 hActS5 hRm5 h
  have hM02 : Market.read s2 m = Market.read s m := (hM2.trans hM1).trans hM0
  have hM40 : MktPriceBpsKEq (Market.read s4 m) (Market.read s m) := hM4.trans (hM02 ▸ hM3)
  have hMT0 : MktPriceBpsKEq (Market.read t m) (Market.read s m) := hM8.trans (hM5 ▸ hM40)
  have hWall : MemStackOr s t (QuadWall d m fL fS) :=
    ((((((hW0.trans_same hW1).trans_same (quadWall_swap hW2s)).trans_same hW3).trans_same
      (quadWall_swap hW4s)).trans_same (hW5.weaken fun _ hw => Or.inr (Or.inr hw))).trans_same hW8)
  have hStk : StackStep s t 1056 :=
    (hStk0.trans ((StackStep.of_sp_eq 0 (hSp2.trans hSp1)).trans
      (hStk3.trans (hStk4.trans (hStk5.trans hStk8))))).mono (by omega)
  refine ⟨fun hCL => ?_, fun hCS => ?_, hMT0, hWall, hStk⟩
  · obtain ⟨hEqL1, hCL1⟩ := hP1L (hCL.of_legs_eq hLL0)
    have hSubL : TradeSubStepEquityRule (Market.read s m) (Leg.read s2 (legPtrAt fL slotL))
        (TradeArgs.read s args).qty (TradeArgs.read s args).execPrice true
        (portfolioEquityState s fL) (portfolioEquityState t fL) :=
      TradeSubStepEquityRule.congr_mkt hM40
        ⟨portfolioEquityState s4 fL, portfolioEquityState s5 fL,
          tradeFeeNat (TradeArgs.read s args).qty (Market.read s4 m).markPrice (Market.read s4 m).tradeFeeBps,
          Or.inr (by
            rw [hEqL4]
            rw [hEqL2, hEqL1, hEqL0] at hRL3
            have hM42 : MktPriceBpsKEq (Market.read s4 m) (Market.read s2 m) := hM4.trans hM3
            unfold MarkSettleEquityRule at hRL3 ⊢
            rw [hM42.2.2.2.2.1, hM42.2.2.2.2.2]
            exact hRL3), hSprL, Or.inr rfl, hM5 ▸ hEqLF⟩
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubL, hCL8 ((hC4.2 (hC3.1 (hCL2fn hCL1))).of_legs_eq hLL5)⟩
  · obtain ⟨hEqS2, hCS2⟩ := hP2S (hCS1fn (hCS.of_legs_eq hLS0))
    have hSubS : TradeSubStepEquityRule (Market.read s m) (Leg.read s3 (legPtrAt fS slotS))
        (TradeArgs.read s args).qty (TradeArgs.read s args).execPrice true
        (portfolioEquityState s fS) (portfolioEquityState t fS) :=
      TradeSubStepEquityRule.congr_mkt hM40
        ⟨portfolioEquityState s4 fS, portfolioEquityState s5 fS,
          tradeFeeNat (TradeArgs.read s args).qty (Market.read s4 m).markPrice (Market.read s4 m).tradeFeeBps,
          Or.inr (by
            rw [hEqS3, hEqS2, hEqS1, hEqS0] at hRS4
            unfold MarkSettleEquityRule at hRS4 ⊢
            rw [hM4.2.2.2.2.1, hM4.2.2.2.2.2]
            exact hRS4), hSprS, Or.inr rfl, hM5 ▸ hEqSF⟩
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubS, hCS8 ((hC4.1 (hC3.2 hCS2)).of_legs_eq hLS5)⟩

private theorem mode1_tail_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS px markP freshCtx curSlot : UInt64} {s t : SvmState}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (hRm : StackRoom s 320)
    (h : (do
      if px != 0 && px != markP then
        if px > markP then requirePortfolioIm fS freshCtx curSlot
        else requirePortfolioIm fL freshCtx curSlot
      freeLegIfEmpty fL slotL
      freeLegIfEmpty fS slotS) s = .ok () t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 320 ∧
    (InactiveLegsZeroPnl s fL → InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS → InactiveLegsZeroPnl t fS) := by
  have hIm : ∃ s1, (do freeLegIfEmpty fL slotL
                       freeLegIfEmpty fS slotS) s1 = .ok () t ∧
      portfolioEquityState s1 fL = portfolioEquityState s fL ∧
      portfolioEquityState s1 fS = portfolioEquityState s fS ∧
      Market.read s1 m = Market.read s m ∧
      MemStackOr s s1 (QuadWall d m fL fS) ∧ StackStep s s1 320 ∧
      LegsEq s s1 fL ∧ LegsEq s s1 fS := by
    by_cases h1 : (px != 0 && px != markP) = true
    · rw [ite_eq_left h1] at h
      by_cases h2 : px > markP
      · rw [ite_eq_left h2] at h
        obtain ⟨_, s1, hImS, hK⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hL, hS, hM, hW, hStk, hLL, hLS⟩ := requireIm_quad_clean qf qf.pfS hRm hImS
        exact ⟨s1, hK, hL, hS, hM, hW, hStk, hLL, hLS⟩
      · rw [ite_eq_right h2] at h
        obtain ⟨_, s1, hImL, hK⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hL, hS, hM, hW, hStk, hLL, hLS⟩ := requireIm_quad_clean qf qf.pfL hRm hImL
        exact ⟨s1, hK, hL, hS, hM, hW, hStk, hLL, hLS⟩
    · rw [ite_eq_right h1] at h
      exact ⟨s, h, rfl, rfl, rfl, MemStackOr.refl _ _, StackStep.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s1, hFr, hL1, hS1, hM1, hW1, hStk1, hLL1, hLS1⟩ := hIm
  have hHi1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStk1.2 hRm.2
  obtain ⟨_, s2, hFL, hFS⟩ := (bind_ok_iff ..).mp hFr
  obtain ⟨hL2, hS2, hM2, hW2, hSp2, hCL2, hCS2⟩ := freeLegIfEmpty_quad_equity qf hiL hHi1 hFL
  obtain ⟨hS3, hL3, hM3, hW3s, hSp3, hCS3, hCL3⟩ := freeLegIfEmpty_quad_equity qf.swap hiS (hSp2 ▸ hHi1) hFS
  exact ⟨by rw [hL3, hL2, hL1], by rw [hS3, hS2, hS1], (hM3.trans hM2).trans hM1,
    (hW1.trans_same hW2).trans_same (quadWall_swap hW3s),
    ⟨(hSp3.trans hSp2) ▸ hStk1.1, (hSp3.trans hSp2) ▸ hStk1.2⟩,
    fun hCL => hCL3 (hCL2 (hCL.of_legs_eq hLL1)), fun hCS => hCS3 (hCS2 (hCS.of_legs_eq hLS1))⟩

theorem tradeCore_mode1_equity {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : (TradeArgs.read s args).mode = 1)
    (h : tradeCore d m fL fS args s = .ok () t) :
    (InactiveLegsZeroPnl s fL →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) (TradeArgs.read s args).qty.toNat
        (portfolioEquityState s fL) (portfolioEquityState t fL) ∧
      InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) (TradeArgs.read s args).qty.toNat
        (portfolioEquityState s fS) (portfolioEquityState t fS) ∧
      InactiveLegsZeroPnl t fS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 1056 := by
  unfold tradeCore at h
  svm_symexec h 8
  obtain ⟨curSlot, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hStk0, hMem0, hSl0⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  obtain ⟨hEqL0, hEqS0, hM0, hW0, hLL0, hLS0⟩ := pure_of_symFrame qf hSp.2 ⟨hMem0, hStk0.2, hSl0⟩
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp h8).2] at h
  have hM1b : s.readU8 (args + TradeArgs.modeOff) = 1 := hMode
  simp only [hM1b, show ((1 : UInt8) == 0) = false from by decide,
    show ((1 : UInt8) == 1) = true from by decide, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨slotL, s1, hFL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hS1Eq, hResL⟩ := findLegLoop_spec fL _ 0 slotL s0 s1 hFL
  subst s1
  obtain ⟨slotS, s2, hFS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hS2Eq, hResS⟩ := findLegLoop_spec fS _ 0 slotS s0 s2 hFS
  subst s2
  obtain ⟨hLtB, h⟩ := SvmPeel.bind_require_ok h
  have hLts : slotL < MAX_LEGS ∧ slotS < MAX_LEGS := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hLtB
    exact hLtB
  have hiL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLts.1
  have hiS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLts.2
  have hActL0 : (Leg.read s0 (legPtrAt fL slotL)).active ≠ 0 := hResL.active hLts.1
  have hActS0 : (Leg.read s0 (legPtrAt fS slotS)).active ≠ 0 := hResS.active hLts.2
  svm_symexec h 5
  obtain ⟨rrL, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rrS, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRL3, hEqS3, hLS3, hM3, hW3, hStk3⟩ :=
    settle_quad_equity qf hiL (hRm0.mono (by omega)) hActL0 hSetL
  have hActL3 := (settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL0 (hRm0.mono (by omega)) hSetL).2.2.2.1 ▸ hActL0
  have hC3 := settle_quad_clean qf hiL hActL0 (hRm0.mono (by omega)) hSetL
  have hRm3 : StackRoom s3 960 := hStk3.room_after hRm0
  have hActS3 : (Leg.read s3 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS3 slotS hiS]
    exact hActS0
  obtain ⟨hRS4, hEqL4, hLL4, hM4, hW4s, hStk4⟩ :=
    settle_quad_equity qf.swap hiS (hRm3.mono (by omega)) hActS3 hSetS
  have hActS4 := (settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS).2.2.2.1 ▸ hActS3
  have hActL4 : (Leg.read s4 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL4 slotL hiL]
    exact hActL3
  have hC4 := settle_quad_clean qf.swap hiS hActS3 (hRm3.mono (by omega)) hSetS
  have hRm4 : StackRoom s4 904 := hStk4.room_after hRm3
  svm_symexec h 8 using [sideCap_frame]
  obtain ⟨hEqL5, hEqS5, hM5, hW5, hLL5, hLS5⟩ := pure_of_symFrame qf hRm4.2 hframe
  have hRm5 : StackRoom s4₂ 872 := hstack.room_after (need := 872) (hRm4.mono (by omega))
  obtain ⟨_, s6, hBil, h⟩ := (bind_ok_iff ..).mp h
  have hActL5 : (Leg.read s4₂ (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL5 slotL hiL]
    exact hActL4
  have hActS5 : (Leg.read s4₂ (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS5 slotS hiS]
    exact hActS4
  obtain ⟨hEqL6, hEqS6, hM6, hW6, hStk6, hLegL6, hLegS6⟩ :=
    bilateralReduceCore_equity qf hiL hiS hActL5 hActS5 (hRm5.mono (by omega)) hBil
  have hRm6 : StackRoom s6 760 := hStk6.room_after hRm5
  obtain ⟨_, s7, hSpr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSprS, hSprL, hM7, hW7s, hStk7⟩ := applyExecSpread_equity qf.swap (hRm6.mono (by omega)) hSpr
  obtain ⟨hLS7, hLL7⟩ := applyExecSpread_clean qf.swap (hRm6.mono (by omega)) hSpr
  have hRm7 : StackRoom s7 712 := hStk7.room_after hRm6
  obtain ⟨_, uM, hGM, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp hGM).2] at h
  have hCL6fn : InactiveLegsZeroPnl s fL → InactiveLegsZeroPnl s6 fL := fun hCL j hj ha => by
    by_cases hji : j = slotL
    · exact absurd (hji ▸ ha) hLegL6.1
    · rw [hLegL6.2 j hj hji] at ha ⊢
      exact ((hC4.2 (hC3.1 (hCL.of_legs_eq hLL0))).of_legs_eq hLL5) j hj ha
  have hCS6fn : InactiveLegsZeroPnl s fS → InactiveLegsZeroPnl s6 fS := fun hCS j hj ha => by
    by_cases hji : j = slotS
    · exact absurd (hji ▸ ha) hLegS6.1
    · rw [hLegS6.2 j hj hji] at ha ⊢
      exact ((hC4.1 (hC3.2 (hCS.of_legs_eq hLS0))).of_legs_eq hLS5) j hj ha
  obtain ⟨hEqL8, hEqS8, hM8, hW8, hStk8, hCL8, hCS8⟩ :=
    mode1_tail_equity qf hiL hiS (hRm7.mono (by omega)) h
  have hM60 : MktPriceBpsKEq (Market.read s6 m) (Market.read s m) := hM6.trans (hM5 ▸ hM4.trans (hM0 ▸ hM3))
  have hSubL : TradeSubStepEquityRule (Market.read s m) (Leg.read s0 (legPtrAt fL slotL))
      (TradeArgs.read s args).qty (TradeArgs.read s args).execPrice
      ((TradeArgs.read s args).allowWideClose == 0) (portfolioEquityState s fL) (portfolioEquityState t fL) :=
    TradeSubStepEquityRule.congr_mkt hM60
      ⟨portfolioEquityState s6 fL, portfolioEquityState s7 fL, 0, Or.inr (by
        rw [hEqL6, hEqL5, hEqL4, ← hEqL0]
        have hM60' : MktPriceBpsKEq (Market.read s6 m) (Market.read s0 m) := hM6.trans (hM5 ▸ hM4.trans hM3)
        unfold MarkSettleEquityRule at hRL3 ⊢
        rw [hM60'.2.2.2.2.1, hM60'.2.2.2.2.2]
        exact hRL3), hSprL, Or.inl rfl, by rw [hEqL8, Nat.add_zero]⟩
  have hSubS : TradeSubStepEquityRule (Market.read s m) (Leg.read s3 (legPtrAt fS slotS))
      (TradeArgs.read s args).qty (TradeArgs.read s args).execPrice
      ((TradeArgs.read s args).allowWideClose == 0) (portfolioEquityState s fS) (portfolioEquityState t fS) :=
    TradeSubStepEquityRule.congr_mkt hM60
      ⟨portfolioEquityState s6 fS, portfolioEquityState s7 fS, 0, Or.inr (by
        rw [hEqS6, hEqS5]
        rw [hEqS3, hEqS0] at hRS4
        have hM63 : MktPriceBpsKEq (Market.read s6 m) (Market.read s3 m) := hM6.trans (hM5 ▸ hM4)
        unfold MarkSettleEquityRule at hRS4 ⊢
        rw [hM63.2.2.2.2.1, hM63.2.2.2.2.2]
        exact hRS4), hSprS, Or.inl rfl, by rw [hEqS8, Nat.add_zero]⟩
  exact ⟨fun hCL => ⟨TradeFillEquityRule.single (Or.inr rfl) hSubL, hCL8 ((hCL6fn hCL).of_legs_eq hLL7)⟩,
    fun hCS => ⟨TradeFillEquityRule.single (Or.inr rfl) hSubS, hCS8 ((hCS6fn hCS).of_legs_eq hLS7)⟩,
    hM8 ▸ hM7 ▸ hM60,
    ((((((hW0.trans_same hW3).trans_same (quadWall_swap hW4s)).trans_same hW5).trans_same hW6).trans_same
      (quadWall_swap (hW7s.weaken fun _ hw => Or.inr (Or.inr hw)))).trans_same hW8),
    (hStk0.trans (hStk3.trans (hStk4.trans (hstack.trans (hStk6.trans (hStk7.trans hStk8)))))).mono (by omega)⟩

#print axioms tradeCore_mode0_equity
#print axioms tradeCore_mode1_equity
end Percolator.Verify.TypedOpenStepTradeMode01

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeMode01."