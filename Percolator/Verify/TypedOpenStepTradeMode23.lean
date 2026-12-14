import Percolator.Verify.TypedOpenStepTradeMode23Helpers

namespace Percolator.Verify.TypedOpenStepTradeMode23
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeCore
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepTradeCoreEq
open Percolator.Verify.TypedOpenStepTradeMode0Helpers Percolator.Verify.TypedOpenStepTradeMode01
open Percolator.Verify.TypedOpenStepTradeMode23Helpers

theorem tradeCore_mode23_equity {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : (TradeArgs.read s args).mode = 2 ∨ (TradeArgs.read s args).mode = 3)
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
  rw [((pure_ok_iff ..).mp h8).2] at h
  have hM23 : ((s.readU8 (args + TradeArgs.modeOff) == 0) = false) ∧
      ((s.readU8 (args + TradeArgs.modeOff) == 1) = false) ∧
      (((s.readU8 (args + TradeArgs.modeOff) == 2) || (s.readU8 (args + TradeArgs.modeOff) == 3)) = true) := by
    rcases hMode with hm | hm
    all_goals
      have hm' : s.readU8 (args + TradeArgs.modeOff) = _ := hm
      rw [hm']
      decide
  simp only [hM23.1, hM23.2.1, hM23.2.2, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  replace h := oracle_ite_ok h
  svm_symexec h 3
  obtain ⟨slotSell, s1, hFL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hResL⟩ := findLegLoop_spec fL _ 0 slotSell s0 s1 hFL
  subst s1
  obtain ⟨hLtB, h⟩ := SvmPeel.bind_require_ok h
  have hLtL : slotSell < MAX_LEGS := of_decide_eq_true hLtB
  have hiL : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLtL
  have hActL0 : (Leg.read s0 (legPtrAt fL slotSell)).active ≠ 0 := hResL.active hLtL
  svm_symexec h 3
  obtain ⟨slotBuy, s2, hAlS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiS, hActS2, hP2S, hEqL2, hM2, hW2s, hSp2, hCL2fn⟩ := alloc_quad_equity qf.swap hRm0.2 hAlS
  have hActL2 : (Leg.read s2 (legPtrAt fL slotSell)).active ≠ 0 := by
    have hMemS : MemStackOr s0 s2 (inSpan fS PflOff.size) :=
      (findOrAllocLegSlot_pres qf.pfS _ _ hAlS).2.2.2.2.2.1.to_memStackOr hRm0.2
    rw [(equity_eq_of_memStackOr qf.pfL.vp hiL hMemS
      (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) hx)).2.1 slotSell hiL]
    exact hActL0
  have hRm2 : StackRoom s2 1016 := StackRoom.of_sp_eq hRm0 hSp2
  svm_symexec h 2
  obtain ⟨rrL, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rrS, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRL3, hEqS3, hLS3, hM3, hW3, hStk3⟩ :=
    settle_quad_equity qf hiL (hRm2.mono (by omega)) hActL2 hSetL
  have hActL3 := (settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL2 (hRm2.mono (by omega)) hSetL).2.2.2.1 ▸ hActL2
  have hC3 := settle_quad_clean qf hiL hActL2 (hRm2.mono (by omega)) hSetL
  have hRm3 : StackRoom s3 960 := hStk3.room_after hRm2
  have hActS3 : (Leg.read s3 (legPtrAt fS slotBuy)).active ≠ 0 := by
    rw [hLS3 slotBuy hiS]
    exact hActS2
  obtain ⟨hRS4, hEqL4, hLL4, hM4, hW4s, hStk4⟩ :=
    settle_quad_equity qf.swap hiS (hRm3.mono (by omega)) hActS3 hSetS
  have hActS4 := (settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS).2.2.2.1 ▸ hActS3
  have hActL4 : (Leg.read s4 (legPtrAt fL slotSell)).active ≠ 0 := by
    rw [hLL4 slotSell hiL]
    exact hActL3
  have hC4 := settle_quad_clean qf.swap hiS hActS3 (hRm3.mono (by omega)) hSetS
  have hRm4 : StackRoom s4 904 := hStk4.room_after hRm3
  obtain ⟨s7, hSprL, hSprS, hEqL8, hEqSF, hM8, hW8, hStk8, hCL8, hCS8⟩ :=
    mode23_post_settle qf hiL hiS hActL4 hActS4 hRm4 h
  have hM40 : MktPriceBpsKEq (Market.read s4 m) (Market.read s m) := hM4.trans ((hM2.trans hM0) ▸ hM3)
  have hWall : MemStackOr s t (QuadWall d m fL fS) :=
    (((hW0.trans_same (quadWall_swap hW2s)).trans_same hW3).trans_same (quadWall_swap hW4s)).trans_same hW8
  have hStk : StackStep s t 1056 :=
    (hStk0.trans ((StackStep.of_sp_eq 0 hSp2).trans (hStk3.trans (hStk4.trans hStk8)))).mono (by omega)
  refine ⟨fun hCL => ?_, fun hCS => ?_, hM8.trans hM40, hWall, hStk⟩
  · have hSubL : TradeSubStepEquityRule (Market.read s m) (Leg.read s2 (legPtrAt fL slotSell))
        (TradeArgs.read s args).qty (TradeArgs.read s args).execPrice true
        (portfolioEquityState s fL) (portfolioEquityState t fL) :=
      TradeSubStepEquityRule.congr_mkt hM40
        ⟨portfolioEquityState s4 fL, portfolioEquityState s7 fL, 0, Or.inr (by
          rw [hEqL4]
          rw [hEqL2, hEqL0] at hRL3
          have hM42 : MktPriceBpsKEq (Market.read s4 m) (Market.read s2 m) := hM4.trans hM3
          unfold MarkSettleEquityRule at hRL3 ⊢
          rw [hM42.2.2.2.2.1, hM42.2.2.2.2.2]
          exact hRL3), hSprL, Or.inl rfl, by rw [hEqL8, Nat.add_zero]⟩
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubL, hCL8 (hC4.2 (hC3.1 (hCL2fn (hCL.of_legs_eq hLL0))))⟩
  · obtain ⟨hEqS2, hCS2⟩ := hP2S (hCS.of_legs_eq hLS0)
    have hSubS : TradeSubStepEquityRule (Market.read s m) (Leg.read s3 (legPtrAt fS slotBuy))
        (TradeArgs.read s args).qty (TradeArgs.read s args).execPrice true
        (portfolioEquityState s fS) (portfolioEquityState t fS) :=
      TradeSubStepEquityRule.congr_mkt hM40
        ⟨portfolioEquityState s4 fS, portfolioEquityState s7 fS,
          tradeFeeNat (TradeArgs.read s args).qty (Market.read s4 m).markPrice (Market.read s4 m).tradeFeeBps,
          Or.inr (by
            rw [hEqS3, hEqS2, hEqS0] at hRS4
            unfold MarkSettleEquityRule at hRS4 ⊢
            rw [hM4.2.2.2.2.1, hM4.2.2.2.2.2]
            exact hRS4), hSprS, Or.inr rfl, hEqSF⟩
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubS, hCS8 (hC4.1 (hC3.2 hCS2))⟩

theorem tradeCore_equity_both {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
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
  by_cases h0 : (TradeArgs.read s args).mode = 0
  · obtain ⟨hL, hS, hR⟩ := tradeCore_mode0_equity qf hSp h0 h
    exact ⟨fun hc => ⟨TradeFillEquityRule.of_clamp_true (hL hc).1, (hL hc).2⟩,
      fun hc => ⟨TradeFillEquityRule.of_clamp_true (hS hc).1, (hS hc).2⟩, hR⟩
  by_cases h1 : (TradeArgs.read s args).mode = 1
  · exact tradeCore_mode1_equity qf hSp h1 h
  by_cases h23 : (TradeArgs.read s args).mode = 2 ∨ (TradeArgs.read s args).mode = 3
  · obtain ⟨hL, hS, hR⟩ := tradeCore_mode23_equity qf hSp h23 h
    exact ⟨fun hc => ⟨TradeFillEquityRule.of_clamp_true (hL hc).1, (hL hc).2⟩,
      fun hc => ⟨TradeFillEquityRule.of_clamp_true (hS hc).1, (hS hc).2⟩, hR⟩
  exfalso
  unfold tradeCore at h
  svm_symexec h 8
  obtain ⟨_, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  rw [((pure_ok_iff ..).mp h8).2] at h
  have hB0 : (s.readU8 (args + TradeArgs.modeOff) == 0) = false := beq_false_of_ne h0
  have hB1 : (s.readU8 (args + TradeArgs.modeOff) == 1) = false := beq_false_of_ne h1
  have hB2 : (s.readU8 (args + TradeArgs.modeOff) == 2) = false := beq_false_of_ne (fun e => h23 (Or.inl e))
  have hB3 : (s.readU8 (args + TradeArgs.modeOff) == 3) = false := beq_false_of_ne (fun e => h23 (Or.inr e))
  simp only [hB0, hB1, hB2, hB3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
  cases h

#print axioms tradeCore_mode23_equity
#print axioms tradeCore_equity_both
end Percolator.Verify.TypedOpenStepTradeMode23

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeMode23."