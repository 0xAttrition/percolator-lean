import Percolator.Verify.TypedOpenStepTradeNetHelpers

namespace Percolator.Verify.TypedOpenStepTradeAll
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeCore
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepTradeCoreEq
open Percolator.Verify.TypedOpenStepTradeMode0Helpers Percolator.Verify.TypedOpenStepTradeMode01
open Percolator.Verify.TypedOpenStepTradeMode23Helpers Percolator.Verify.TypedOpenStepTradeMode23
open Percolator.Verify.TypedOpenStepTradeNetHelpers

private theorem min_le_left_toNat (a b : UInt64) : (if a < b then a else b).toNat ≤ a.toNat := by
  by_cases hlt : a < b
  · rw [ite_eq_left hlt]
    exact Nat.le_refl _
  · rw [ite_eq_right hlt]
    have : ¬ (a.toNat < b.toNat) := fun hc => hlt (UInt64.lt_iff_toNat_lt.mpr hc)
    omega

theorem tradeNettedCore_equity_both {d m fB fS args : Ptr} (qf : QuadFrame d m fB fS)
    {s t : SvmState} (hSp : StackRoom s 5600)
    (h : tradeNettedCore d m fB fS args s = .ok () t) :
    (InactiveLegsZeroPnl s fB →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) 3 (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s fB) (PortfolioSnap.ofState t fB) ∧ InactiveLegsZeroPnl t fB) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) 3 (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState t fS) ∧ InactiveLegsZeroPnl t fS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fB fS) ∧ StackStep s t 3368 := by
  have hHi := hSp.2
  have hLo := hSp.1
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCloseCapU64_frame]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSubLo : s₆.stackSp.toNat ≤ subArgs.toNat := by
    simp only [hs₆, hs₅, hs₄, hs₃, SymExec.withStackSp, SvmState.writeU64]
    exact Nat.le_refl _
  have hSubHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have hPreM : MemStackOr s s₆ (fun _ => False) :=
    (show SymExec.MemBelowSpOr s s₆ (fun _ => False) by svm_frame_close).to_memStackOr hHi
  obtain ⟨_, _, _, _, hMk0, hLB0, hLS0, hSnapB0, hSnapS0⟩ := pure_step_quad qf hPreM
  have hW0 : MemStackOr s s₆ (QuadWall d m fB fS) := hPreM.weaken fun _ b => b.elim
  have hRm6 : StackRoom s₆ 5544 := hstack.room_after (need := 5544) (hSp.mono (by omega))
  have hPx6 : (TradeArgs.read s₆ subArgs).execPrice = (TradeArgs.read s args).execPrice := by
    change s₆.readU64 (subArgs + TradeArgs.execPriceOff) = s.readU64 (args + TradeArgs.execPriceOff)
    svm_frame_close
  let qty := (TradeArgs.read s args).qty
  let px := (TradeArgs.read s args).execPrice
  let cl := ((TradeArgs.read s args).allowWideClose == 0)
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  have hCBothLe : cBoth.toNat ≤ qty.toNat := min_le_left_toNat qty minCS
  obtain ⟨s3, hB3, hS3, hM3, hW3, hStk3, hSubLo3, hPx3, h⟩ : ∃ s3,
      (InactiveLegsZeroPnl s fB →
        TradeFillEquityRule (Market.read s m) px cl 1 cBoth.toNat
          (PortfolioSnap.ofState s fB) (PortfolioSnap.ofState s3 fB) ∧
        InactiveLegsZeroPnl s3 fB) ∧
      (InactiveLegsZeroPnl s fS →
        TradeFillEquityRule (Market.read s m) px cl 1 cBoth.toNat
          (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState s3 fS) ∧
        InactiveLegsZeroPnl s3 fS) ∧
      MktPriceBpsKEq (Market.read s3 m) (Market.read s m) ∧
      MemStackOr s s3 (QuadWall d m fB fS) ∧ StackStep s s3 1112 ∧
      s3.stackSp.toNat ≤ subArgs.toNat ∧
      (TradeArgs.read s3 subArgs).execPrice = px ∧ (_ : SolanaM Unit) s3 = .ok () t := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hNo, h⟩
    · obtain ⟨s3, hK, hFB, hFS, hMc, hWc, hStkc, hPx3⟩ := netted_sub_m1 qf
        (hRm6.mono (by omega)) hSubLo hSubHi hPx6 h
      rw [hMk0, hSnapB0] at hFB
      rw [hMk0, hSnapS0] at hFS
      exact ⟨s3, fun hc => hFB (hc.of_legs_eq hLB0), fun hc => hFS (hc.of_legs_eq hLS0),
        hMk0 ▸ hMc, hW0.trans_same hWc, (hstack.trans hStkc).mono (by omega),
        Nat.le_trans hStkc.2 hSubLo, hPx3, hK⟩
    · have hZ : cBoth.toNat = 0 := by
        have : ¬ (0 < cBoth.toNat) := fun hc => hNo (UInt64.lt_iff_toNat_lt.mpr hc)
        omega
      exact ⟨s₆, fun hc => ⟨hZ ▸ hSnapB0 ▸ (.nil 1 _), hc.of_legs_eq hLB0⟩,
        fun hc => ⟨hZ ▸ hSnapS0 ▸ (.nil 1 _), hc.of_legs_eq hLS0⟩, hMk0 ▸ MktPriceBpsKEq.refl _, hW0,
        hstack.mono (by omega), hSubLo, hPx6, h⟩
  have hRm3 : StackRoom s3 4488 := hStk3.room_after (need := 4488) (hSp.mono (by omega))
  let rem1 := qty - cBoth
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode subArgs 0
      TradeArgs.set_qty subArgs rem2
      tradeCore d m fB fS subArgs
    else pure ()
  obtain ⟨s4, rem2, hRemEq, hB4, hS4, hM4, hW4, hStk4, hSubLo4, hPx4, hTail⟩ : ∃ s4 rem2,
      (qty.toNat - rem2.toNat) + rem2.toNat = qty.toNat ∧
      (InactiveLegsZeroPnl s fB →
        TradeFillEquityRule (Market.read s m) px cl 2 (qty.toNat - rem2.toNat)
          (PortfolioSnap.ofState s fB) (PortfolioSnap.ofState s4 fB) ∧ InactiveLegsZeroPnl s4 fB) ∧
      (InactiveLegsZeroPnl s fS →
        TradeFillEquityRule (Market.read s m) px cl 2 (qty.toNat - rem2.toNat)
          (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState s4 fS) ∧ InactiveLegsZeroPnl s4 fS) ∧
      MktPriceBpsKEq (Market.read s4 m) (Market.read s m) ∧
      MemStackOr s s4 (QuadWall d m fB fS) ∧ StackStep s s4 2184 ∧
      s4.stackSp.toNat ≤ subArgs.toNat ∧
      (TradeArgs.read s4 subArgs).execPrice = px ∧ tailProg rem2 s4 = .ok () t := by
    have hRem1Nat : rem1.toNat = qty.toNat - cBoth.toNat := MathAuto.toNat_sub_eq hCBothLe
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hNo1, h⟩
    · svm_symexec h 2 using [legCloseCapU64_frame]
      obtain ⟨_, _, _, _, hMk3b, hW3b, hLB3b, hLS3b, hSnapB3b, hSnapS3b⟩ := pure_of_symFrame qf hRm3.2 hframe
      have hRm3b : StackRoom s3₂ 4472 := hstack.room_after (need := 4472) (hRm3.mono (by omega))
      have hPx3b : (TradeArgs.read s3₂ subArgs).execPrice = px :=
        (readU64_eq_of_memBelowSpOr qf hSubLo3 hSubHi (hframe.mem.weaken fun _ b => b.elim)).trans hPx3
      have hSubLo3b : s3₂.stackSp.toNat ≤ subArgs.toNat := Nat.le_trans hstack.2 hSubLo3
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨s4, hK, hFS', hFB', hMc, hWcs, hStkc, hPx4⟩ :=
          netted_sub_eq qf.swap (Or.inr (Or.inl rfl)) (hRm3b.mono (by omega)) hSubLo3b hSubHi hPx3b h
        let cHo := if rem1 < remS then rem1 else remS
        have hcLe : cHo.toNat ≤ rem1.toNat := min_le_left_toNat rem1 remS
        have hSum : cBoth.toNat + cHo.toNat = qty.toNat - (rem1 - cHo).toNat := by
          rw [MathAuto.toNat_sub_eq hcLe]
          omega
        have hAddQ : (qty.toNat - (rem1 - cHo).toNat) + (rem1 - cHo).toNat = qty.toNat := by
          rw [MathAuto.toNat_sub_eq hcLe]
          omega
        exact ⟨s4, rem1 - cHo, hAddQ,
          fun hc => by
            obtain ⟨r1, c1⟩ := hB3 hc
            obtain ⟨r2, c2⟩ := hFB' (c1.of_legs_eq hLB3b)
            exact ⟨hSum ▸ TradeFillEquityRule.append r1 ((hSnapB3b ▸ r2).congr_mkt (hMk3b ▸ hM3)), c2⟩,
          fun hc => by
            obtain ⟨r1, c1⟩ := hS3 hc
            obtain ⟨r2, c2⟩ := hFS' (c1.of_legs_eq hLS3b)
            exact ⟨hSum ▸ TradeFillEquityRule.append r1 ((hSnapS3b ▸ r2).congr_mkt (hMk3b ▸ hM3)), c2⟩,
          hMc.trans (hMk3b ▸ hM3), (hW3.trans_same hW3b).trans_same (quadWall_swap hWcs),
          (hStk3.trans (hstack.trans hStkc)).mono (by omega), Nat.le_trans hStkc.2 hSubLo3b, hPx4, hK⟩
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨s4, hK, hFB', hFS', hMc, hWc, hStkc, hPx4⟩ :=
          netted_sub_eq qf (Or.inr (Or.inr rfl)) (hRm3b.mono (by omega)) hSubLo3b hSubHi hPx3b h
        let cHo := if rem1 < remB then rem1 else remB
        have hcLe : cHo.toNat ≤ rem1.toNat := min_le_left_toNat rem1 remB
        have hSum : cBoth.toNat + cHo.toNat = qty.toNat - (rem1 - cHo).toNat := by
          rw [MathAuto.toNat_sub_eq hcLe]
          omega
        have hAddQ : (qty.toNat - (rem1 - cHo).toNat) + (rem1 - cHo).toNat = qty.toNat := by
          rw [MathAuto.toNat_sub_eq hcLe]
          omega
        exact ⟨s4, rem1 - cHo, hAddQ,
          fun hc => by
            obtain ⟨r1, c1⟩ := hB3 hc
            obtain ⟨r2, c2⟩ := hFB' (c1.of_legs_eq hLB3b)
            exact ⟨hSum ▸ TradeFillEquityRule.append r1 ((hSnapB3b ▸ r2).congr_mkt (hMk3b ▸ hM3)), c2⟩,
          fun hc => by
            obtain ⟨r1, c1⟩ := hS3 hc
            obtain ⟨r2, c2⟩ := hFS' (c1.of_legs_eq hLS3b)
            exact ⟨hSum ▸ TradeFillEquityRule.append r1 ((hSnapS3b ▸ r2).congr_mkt (hMk3b ▸ hM3)), c2⟩,
          hMc.trans (hMk3b ▸ hM3), (hW3.trans_same hW3b).trans_same hWc,
          (hStk3.trans (hstack.trans hStkc)).mono (by omega), Nat.le_trans hStkc.2 hSubLo3b, hPx4, hK⟩
      · have hEqQ : cBoth.toNat = qty.toNat - rem1.toNat := by omega
        exact ⟨s3₂, rem1, by omega,
          fun hc => ⟨hEqQ ▸ hSnapB3b ▸ (hB3 hc).1.mono_steps (by omega), (hB3 hc).2.of_legs_eq hLB3b⟩,
          fun hc => ⟨hEqQ ▸ hSnapS3b ▸ (hS3 hc).1.mono_steps (by omega), (hS3 hc).2.of_legs_eq hLS3b⟩,
          hMk3b ▸ hM3, hW3.trans_same hW3b, (hStk3.trans hstack).mono (by omega), hSubLo3b, hPx3b, h⟩
    · have hZ : rem1.toNat = 0 := by
        have : ¬ (0 < rem1.toNat) := fun hc => hNo1 (UInt64.lt_iff_toNat_lt.mpr hc)
        omega
      have hEqQ : cBoth.toNat = qty.toNat - rem1.toNat := by omega
      exact ⟨s3, rem1, by omega,
        fun hc => ⟨hEqQ ▸ (hB3 hc).1.mono_steps (by omega), (hB3 hc).2⟩,
        fun hc => ⟨hEqQ ▸ (hS3 hc).1.mono_steps (by omega), (hS3 hc).2⟩,
        hM3, hW3, hStk3.mono (by omega), hSubLo3, hPx3, h⟩
  have hRm4 : StackRoom s4 3416 := hStk4.room_after (need := 3416) (hSp.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun hTail with ⟨_, hT⟩ | ⟨hNo2, hT⟩
  · obtain ⟨s5, hP, hFB', hFS', hMc, hWc, hStkc, _⟩ :=
      netted_sub_eq (k := pure) qf (Or.inl rfl) (hRm4.mono (by omega)) hSubLo4 hSubHi hPx4
        (by simpa only [bind_pure] using hT)
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
    exact ⟨fun hc => by
        obtain ⟨r1, c1⟩ := hB4 hc
        obtain ⟨r2, c2⟩ := hFB' c1
        exact ⟨hRemEq ▸ TradeFillEquityRule.append r1 (r2.congr_mkt hM4), c2⟩,
      fun hc => by
        obtain ⟨r1, c1⟩ := hS4 hc
        obtain ⟨r2, c2⟩ := hFS' c1
        exact ⟨hRemEq ▸ TradeFillEquityRule.append r1 (r2.congr_mkt hM4), c2⟩,
      hMc.trans hM4, hW4.trans_same hWc, (hStk4.trans hStkc).mono (by omega)⟩
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hT
    have hZ : rem2.toNat = 0 := by
      have : ¬ (0 < rem2.toNat) := fun hc => hNo2 (UInt64.lt_iff_toNat_lt.mpr hc)
      omega
    have hEqQ : qty.toNat - rem2.toNat = qty.toNat := by omega
    exact ⟨fun hc => ⟨hEqQ ▸ (hB4 hc).1.mono_steps (by omega), (hB4 hc).2⟩,
      fun hc => ⟨hEqQ ▸ (hS4 hc).1.mono_steps (by omega), (hS4 hc).2⟩,
      hM4, hW4, hStk4.mono (by omega)⟩

theorem tradeDispatch_equity_both {d m pL pS args : Ptr} {mode : UInt8} (takerLong : Bool)
    (qf : QuadFrame d m pL pS) {s t : SvmState} (hSp : StackRoom s 5600)
    (h : (if mode == 4 then tradeNettedCore d m (cond takerLong pL pS) (cond takerLong pS pL) args
      else tradeCore d m (cond takerLong pL pS) (cond takerLong pS pL) args) s = .ok () t) :
    (InactiveLegsZeroPnl s pL →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) (if mode == 4 then 3 else 1)
        (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s pL) (PortfolioSnap.ofState t pL) ∧ InactiveLegsZeroPnl t pL) ∧
    (InactiveLegsZeroPnl s pS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) (if mode == 4 then 3 else 1)
        (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s pS) (PortfolioSnap.ofState t pS) ∧ InactiveLegsZeroPnl t pS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m pL pS) ∧ StackStep s t 3368 := by
  cases takerLong
  · rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hm4, hN⟩ | ⟨hm4, hC⟩
    · rw [ite_eq_left hm4]
      obtain ⟨hS, hL, hM, hWs, hStk⟩ := tradeNettedCore_equity_both qf.swap hSp hN
      exact ⟨hL, hS, hM, quadWall_swap hWs, hStk⟩
    · rw [ite_eq_right hm4]
      obtain ⟨hS, hL, hM, hWs, hStk⟩ := tradeCore_equity_both qf.swap (hSp.mono (by decide)) hC
      exact ⟨hL, hS, hM, quadWall_swap hWs, hStk.mono (by decide)⟩
  · rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hm4, hN⟩ | ⟨hm4, hC⟩
    · rw [ite_eq_left hm4]
      exact tradeNettedCore_equity_both qf hSp hN
    · rw [ite_eq_right hm4]
      obtain ⟨hL, hS, hM, hW, hStk⟩ := tradeCore_equity_both qf (hSp.mono (by decide)) hC
      exact ⟨hL, hS, hM, hW, hStk.mono (by decide)⟩

#print axioms tradeNettedCore_equity_both
#print axioms tradeDispatch_equity_both
end Percolator.Verify.TypedOpenStepTradeAll

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeAll."
