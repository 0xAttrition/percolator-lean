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
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice true 1
        (TradeArgs.read s args).qty.toNat (PortfolioSnap.ofState s fL) (PortfolioSnap.ofState t fL) ∧
      InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice true 1
        (TradeArgs.read s args).qty.toNat (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState t fS) ∧
      InactiveLegsZeroPnl t fS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 1056 := by
  unfold tradeCore at h
  svm_symexec h 8
  have hQtyPos : 0 < (TradeArgs.read s args).qty.toNat := UInt64.lt_iff_toNat_lt.mp hreq
  obtain ⟨curSlot, s0, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hStk0, hMem0, hSl0⟩ := getClockSlot_stepB (hSp.mono (by omega)) hClk
  obtain ⟨hEqL0, hEqS0, hLgL0, hLgS0, hM0, hW0, hLL0, hLS0, _, hHdr0S⟩ :=
    pure_of_symFrame qf hSp.2 ⟨hMem0, hStk0.2, hSl0⟩
  have hRm0 : StackRoom s0 1016 := hStk0.room_after hSp
  obtain ⟨_, u8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h8
  subst u8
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
  have hMidEq : s0.readU64 (m + Market.marketIdOff) = (Market.read s m).marketId := congrArg Market.marketId hM0
  have hMidL0 : (Leg.read s0 (legPtrAt fL slotSell)).marketId = (Market.read s m).marketId := by
    have hM := hResL.elim (fun x => x.2.2.1.2) fun b => absurd (b.1 ▸ hLtL) (by decide)
    exact hM.trans hMidEq
  svm_symexec h 3
  obtain ⟨slotBuy, s2, hAlS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hiS, hActS2, hP2S, hEqL2, hLgL2, hM2, hW2s, hSp2, hCL2fn, hMidS2, hOthS2, hBrS2⟩ :=
    alloc_quad_equity qf.swap hRm0.2 hAlS
  have hLL02 : LegsEq s0 s2 fL := by
    have hMemS : MemStackOr s0 s2 (inSpan fS PflOff.size) :=
      (findOrAllocLegSlot_pres qf.pfS _ _ hAlS).2.2.2.2.2.1.to_memStackOr hRm0.2
    exact (equity_eq_of_memStackOr qf.pfL.vp hiL hMemS
      (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) hx)).2.1
  have hActL2 : (Leg.read s2 (legPtrAt fL slotSell)).active ≠ 0 := by
    rw [hLL02 slotSell hiL]
    exact hActL0
  have hRm2 : StackRoom s2 1016 := StackRoom.of_sp_eq hRm0 hSp2
  svm_symexec h 2
  obtain ⟨rrL, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rrS, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRL3, hRLg3, hEqS3, hLgS3, hLS3, hM3, hW3, hStk3, hOthL3, hMidL3, hSideL3, _, hEkL3⟩ :=
    settle_quad_equity qf hiL (hRm2.mono (by omega)) hActL2 hSetL
  have hActL3 := (settleAndRefreshLeg_pres qf.pfL hiL s.slot hActL2 (hRm2.mono (by omega)) hSetL).2.2.2.1 ▸ hActL2
  have hC3 := settle_quad_clean qf hiL hActL2 (hRm2.mono (by omega)) hSetL
  have hRm3 : StackRoom s3 960 := hStk3.room_after hRm2
  have hActS3 : (Leg.read s3 (legPtrAt fS slotBuy)).active ≠ 0 := by
    rw [hLS3 slotBuy hiS]
    exact hActS2
  obtain ⟨hRS4, hRLgS4, hEqL4, hLgL4, hLL4, hM4, hW4s, hStk4, hOthS4, hMidS4, hSideS4, _, hEkS4⟩ :=
    settle_quad_equity qf.swap hiS (hRm3.mono (by omega)) hActS3 hSetS
  have hActS4 := (settleAndRefreshLeg_pres qf.pfS hiS s.slot hActS3 (hRm3.mono (by omega)) hSetS).2.2.2.1 ▸ hActS3
  have hActL4 : (Leg.read s4 (legPtrAt fL slotSell)).active ≠ 0 := by
    rw [hLL4 slotSell hiL]
    exact hActL3
  have hC4 := settle_quad_clean qf.swap hiS hActS3 (hRm3.mono (by omega)) hSetS
  have hRm4 : StackRoom s4 904 := hStk4.room_after hRm3
  obtain ⟨s7, hSprL, hSprS, hSprLL, hSprSL, hEqL8, hEqSF, hLgL8, hLgSF, hM8, hW8, hStk8,
      hCL8, hCS8, hPostL, hOthL8, hCrS8⟩ :=
    mode23_post_settle qf hiL hiS hActL4 hActS4 hRm4 h
  have hM02 : Market.read s2 m = Market.read s m := hM2.trans hM0
  have hM30 : MktPriceBpsKEq (Market.read s3 m) (Market.read s m) := hM02 ▸ hM3
  have hM40 : MktPriceBpsKEq (Market.read s4 m) (Market.read s m) := hM4.trans hM30
  have hWall : MemStackOr s t (QuadWall d m fL fS) :=
    (((hW0.trans_same (quadWall_swap hW2s)).trans_same hW3).trans_same (quadWall_swap hW4s)).trans_same hW8
  have hStk : StackStep s t 1056 :=
    (hStk0.trans ((StackStep.of_sp_eq 0 hSp2).trans (hStk3.trans (hStk4.trans hStk8)))).mono (by omega)
  refine ⟨fun hCL => ?_, fun hCS => ?_, hM8.trans hM40, hWall, hStk⟩
  · have hSubL : TradeSubStepEquityRule (Market.read s m) (TradeArgs.read s args).qty
        (TradeArgs.read s args).execPrice true (PortfolioSnap.ofState s fL) (PortfolioSnap.ofState t fL) := by
      refine ⟨hQtyPos, ⟨slotSell.toNat, hiL⟩, portfolioEquityState s4 fL, portfolioEquityState s7 fL,
        legEquityState s4 fL slotSell, legEquityState s7 fL slotSell, 0,
        ?_, ?_, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
      · have hL0Eq : (PortfolioSnap.ofState s fL).legs ⟨slotSell.toNat, hiL⟩ = Leg.read s0 (legPtrAt fL slotSell) := by
          change Leg.read s (legPtrAt fL (UInt64.ofNat slotSell.toNat)) = _
          rw [fin8_u64_eq hiL, hLL0 slotSell hiL]
        rw [hL0Eq, PortfolioSnap.ofState_portfolioEquity, PortfolioSnap.ofState_legEquity, fin8_u64_eq hiL]
        right
        refine ⟨hActL0, hMidL0, ?_, ?_⟩
        · rw [hEqL4]
          rw [hM02, hLL02 slotSell hiL, hEqL2, hEqL0] at hRL3
          exact hRL3
        · rw [hLgL4 slotSell hiL]
          rw [hM02, hLL02 slotSell hiL, hLgL2 slotSell hiL, hLgL0 slotSell hiL] at hRLg3
          exact hRLg3
      · unfold SpreadDelta at hSprL ⊢
        rw [← hM40.1, ← hM40.2.1, ← hM40.2.2.1]
        exact hSprL
      · unfold SpreadDelta at hSprLL ⊢
        rw [← hM40.1, ← hM40.2.1, ← hM40.2.2.1]
        exact hSprLL
      · rw [PortfolioSnap.ofState_portfolioEquity, hEqL8, Nat.add_zero]
      · rw [PortfolioSnap.ofState_legEquity, fin8_u64_eq hiL, hLgL8, Nat.add_zero]
      · change LegSettledAt (Market.read s m) (Leg.read t (legPtrAt fL (UInt64.ofNat slotSell.toNat)))
        rw [fin8_u64_eq hiL]
        rcases hPostL with hA0 | ⟨_, hEkT, hSdT⟩
        · exact Or.inl hA0
        · rcases hSdT with hSdEq | hFl
          · by_cases hNf : (Leg.read s2 (legPtrAt fL slotSell)).side = SIDE_FLAT
            · right
              left
              rw [hSdEq, hLL4 slotSell hiL, hSideL3, hNf]
            · have hRnz : (Leg.read s2 (legPtrAt fL slotSell)).rawBasis ≠ 0 :=
                fun hr => hNf ((hCL2fn (hCL.of_legs_eq hLL0)).2 slotSell hiL hActL2 hr)
              right
              right
              right
              rw [hEkT, hLL4 slotSell hiL, hSdEq, hLL4 slotSell hiL, hSideL3, hEkL3 hNf hRnz, hM02]
          · exact Or.inr (Or.inl hFl)
      · change (Leg.read t (legPtrAt fL (UInt64.ofNat slotSell.toNat))).active ≠ 0 →
          (Leg.read t (legPtrAt fL (UInt64.ofNat slotSell.toNat))).marketId = (Market.read s m).marketId
        rw [fin8_u64_eq hiL]
        intro hAnz
        rcases hPostL with hA0 | ⟨hMidT, _, _⟩
        · exact absurd hA0 hAnz
        · rw [hMidT, hLL4 slotSell hiL, hMidL3, hLL02 slotSell hiL, hMidL0]
      · intro j hjne
        change Leg.read t (legPtrAt fL (UInt64.ofNat j.val)) = Leg.read s (legPtrAt fL (UInt64.ofNat j.val))
        have hj64 := Specs.ofNat_lt8 j.isLt
        have hne64 := fin8_u64_ne hiL hjne
        rw [hOthL8 _ hj64 hne64, hLL4 _ hj64, hOthL3 _ hj64 hne64, hLL02 _ hj64, hLL0 _ hj64]
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubL, hCL8 (hC4.2 (hC3.1 (hCL2fn (hCL.of_legs_eq hLL0))))⟩
  · obtain ⟨hEqS2, hCS2⟩ := hP2S (hCS.of_legs_eq hLS0)
    have hSubS : TradeSubStepEquityRule (Market.read s m) (TradeArgs.read s args).qty
        (TradeArgs.read s args).execPrice true (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState t fS) := by
      refine ⟨hQtyPos, ⟨slotBuy.toNat, hiS⟩, portfolioEquityState s4 fS, portfolioEquityState s7 fS,
        legEquityState s4 fS slotBuy, legEquityState s7 fS slotBuy,
        tradeFeeNat (TradeArgs.read s args).qty (Market.read s m).markPrice (Market.read s m).tradeFeeBps,
        ?_, ?_, ?_, Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩
      · have hS0Eq : (PortfolioSnap.ofState s fS).legs ⟨slotBuy.toNat, hiS⟩ = Leg.read s0 (legPtrAt fS slotBuy) := by
          change Leg.read s (legPtrAt fS (UInt64.ofNat slotBuy.toNat)) = _
          rw [fin8_u64_eq hiS, hLS0 slotBuy hiS]
        rw [hS0Eq, PortfolioSnap.ofState_portfolioEquity, PortfolioSnap.ofState_legEquity, fin8_u64_eq hiS]
        rcases hBrS2 with ⟨hA0, hLgCap, hFl2, _⟩ | ⟨hAnz, hS2Eq, hMid0⟩
        · left
          refine ⟨hA0, ?_, ?_⟩
          · unfold MarkSettleEquityRule at hRS4
            rw [hLS3 slotBuy hiS, hFl2] at hRS4
            simp only [true_or, ↓reduceIte] at hRS4
            rw [hRS4, hEqS3, hEqS2, hEqS0]
          · unfold MarkSettleEquityRule at hRLgS4
            rw [hLS3 slotBuy hiS, hFl2] at hRLgS4
            simp only [true_or, ↓reduceIte] at hRLgS4
            rw [hRLgS4, hLgS3 slotBuy hiS, hLgCap]
            exact congrArg (fun x => x.hdr.capital.toNat) hHdr0S
        · right
          refine ⟨hAnz, hMid0.trans hMidEq, ?_, ?_⟩
          · rw [hLS3 slotBuy hiS, hEqS3, hEqS2, hS2Eq, hEqS0] at hRS4
            unfold MarkSettleEquityRule at hRS4 ⊢
            rw [← hM30.2.2.2.2.1, ← hM30.2.2.2.2.2.1]
            exact hRS4
          · rw [hLS3 slotBuy hiS, hLgS3 slotBuy hiS, hS2Eq, hLgS0 slotBuy hiS] at hRLgS4
            unfold MarkSettleEquityRule at hRLgS4 ⊢
            rw [← hM30.2.2.2.2.1, ← hM30.2.2.2.2.2.1]
            exact hRLgS4
      · unfold SpreadDelta at hSprS ⊢
        rw [← hM40.1, ← hM40.2.1, ← hM40.2.2.1]
        exact hSprS
      · unfold SpreadDelta at hSprSL ⊢
        rw [← hM40.1, ← hM40.2.1, ← hM40.2.2.1]
        exact hSprSL
      · rw [PortfolioSnap.ofState_portfolioEquity, ← hM40.1, ← hM40.2.2.2.1]
        exact hEqSF
      · rw [PortfolioSnap.ofState_legEquity, fin8_u64_eq hiS, ← hM40.1, ← hM40.2.2.2.1]
        exact hLgSF
      · change LegSettledAt (Market.read s m) (Leg.read t (legPtrAt fS (UInt64.ofNat slotBuy.toNat)))
        rw [fin8_u64_eq hiS]
        have hEkS4' : (Leg.read s3 (legPtrAt fS slotBuy)).side ≠ SIDE_FLAT →
            (Leg.read s3 (legPtrAt fS slotBuy)).rawBasis ≠ 0 →
            (Leg.read s4 (legPtrAt fS slotBuy)).entryK =
              if (Leg.read s3 (legPtrAt fS slotBuy)).side = SIDE_LONG then (Market.read s m).kLong
              else (Market.read s m).kShort := fun hnf hr => by
          rw [hEkS4 hnf hr, hM30.2.2.2.2.1, hM30.2.2.2.2.2.1]
        exact settled_of_credit hiS hM40 (hC3.2 hCS2) hActS3 hSideS4 hEkS4' hCrS8
      · change (Leg.read t (legPtrAt fS (UInt64.ofNat slotBuy.toNat))).active ≠ 0 →
          (Leg.read t (legPtrAt fS (UInt64.ofNat slotBuy.toNat))).marketId = (Market.read s m).marketId
        rw [fin8_u64_eq hiS]
        intro _
        rw [hCrS8.2.1, hMidS4, hLS3 slotBuy hiS, hMidS2, hMidEq]
      · intro j hjne
        change Leg.read t (legPtrAt fS (UInt64.ofNat j.val)) = Leg.read s (legPtrAt fS (UInt64.ofNat j.val))
        have hj64 := Specs.ofNat_lt8 j.isLt
        have hne64 := fin8_u64_ne hiS hjne
        rw [hCrS8.2.2.2.2 _ hj64 hne64, hOthS4 _ hj64 hne64, hLS3 _ hj64, hOthS2 _ hj64 hne64, hLS0 _ hj64]
    exact ⟨TradeFillEquityRule.single (Or.inl rfl) hSubS, hCS8 (hC4.1 (hC3.2 hCS2))⟩

theorem tradeCore_equity_both {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (h : tradeCore d m fL fS args s = .ok () t) :
    (InactiveLegsZeroPnl s fL →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) 1 (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s fL) (PortfolioSnap.ofState t fL) ∧
      InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) 1 (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState t fS) ∧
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
