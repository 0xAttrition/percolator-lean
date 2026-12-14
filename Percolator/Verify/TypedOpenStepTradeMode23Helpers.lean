import Percolator.Verify.TypedOpenStepTradeMode01

namespace Percolator.Verify.TypedOpenStepTradeMode23Helpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeCore
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepTradeCoreEq
open Percolator.Verify.TypedOpenStepTradeMode0Helpers Percolator.Verify.TypedOpenStepTradeMode01

theorem TradeFillEquityRule.of_clamp_true {m : Market} {px : UInt64} {cl : Bool} {q a b : Nat}
    (h : TradeFillEquityRule m px true q a b) : TradeFillEquityRule m px cl q a b := by
  induction h with
  | nil e => exact .nil e
  | cons hq1 hCl hSt _ ih =>
    have hT : _ = true := hCl.elim id id
    exact .cons hq1 (Or.inl hT) hSt ih

theorem oracle_ite_ok {β : Type} {c : Prop} [Decidable c] {m cur : UInt64} {k : Unit → SolanaM β}
    {s t : SvmState} {r : β} (h : (if c then checkOracleFresh m cur >>= k else k ()) s = .ok r t) :
    k () s = .ok r t := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    obtain ⟨_, _, hk⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure m cur⟩) h
    exact hk
  · rw [ite_eq_right hc] at h
    exact h

theorem mode23_tail_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotSell slotBuy qty px oiSide rawXfer curSlot freshCtx : UInt64} {mode targetSide : UInt8}
    {s t : SvmState} (hiL : slotSell.toNat < 8) (hiS : slotBuy.toNat < 8)
    (hActS : (Leg.read s (legPtrAt fS slotBuy)).active ≠ 0)
    (hRm : StackRoom s 752)
    (h : (do
      let markP ← Market.get_markPrice m
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cBuy ← PortfolioHeader.get_capital fS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital fS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty px markP oiSide
      creditLegRaw m fS slotBuy targetSide rawXfer curSlot
      requirePortfolioIm fS freshCtx curSlot
      if px != 0 && px != markP then
        let sellerPaid := (mode == 2 && px < markP) || (mode == 3 && px > markP)
        if sellerPaid then
          requirePortfolioIm fL freshCtx curSlot
      freeLegIfEmpty fL slotSell) s = .ok () t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS + tradeFeeNat qty (Market.read s m).markPrice (Market.read s m).tradeFeeBps =
      portfolioEquityState s fS ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 752 ∧
    (InactiveLegsZeroPnl s fL → InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS → InactiveLegsZeroPnl t fS) := by
  svm_symexec h 2
  obtain ⟨fee, s1, hFeeC, h⟩ := (bind_ok_iff ..).mp h
  have hSpS := hRm.1
  have hFeeVal : fee.toNat = tradeFeeNat qty (Market.read s m).markPrice (Market.read s m).tradeFeeBps :=
    fee_eq_tradeFeeNat (by omega) hFeeC
  obtain ⟨hFr1, hStk1⟩ := marginReq_frame (by omega) hRm.2 hFeeC
  obtain ⟨hEqL1, hEqS1, hM1, hW1, hLL1, hLS1⟩ := pure_of_symFrame qf hRm.2 hFr1
  have hRm1 : StackRoom s1 736 := hStk1.room_after hRm
  have hFeeStep : ∃ s2, (do
        creditLegRaw m fS slotBuy targetSide rawXfer curSlot
        requirePortfolioIm fS freshCtx curSlot
        if px != 0 && px != s.readU64 (m + Market.markPriceOff) then
          let sellerPaid := (mode == 2 && px < s.readU64 (m + Market.markPriceOff)) ||
            (mode == 3 && px > s.readU64 (m + Market.markPriceOff))
          if sellerPaid then
            requirePortfolioIm fL freshCtx curSlot
        freeLegIfEmpty fL slotSell) s2 = .ok () t ∧
      portfolioEquityState s2 fL = portfolioEquityState s1 fL ∧
      portfolioEquityState s2 fS + fee.toNat = portfolioEquityState s1 fS ∧
      MktPriceBpsKEq (Market.read s2 m) (Market.read s1 m) ∧
      MemStackOr s1 s2 (QuadWall d m fL fS) ∧ StackStep s1 s2 48 ∧
      LegsEq s1 s2 fL ∧ LegsEq s1 s2 fS := by
    by_cases hPos : fee > 0
    · rw [ite_eq_left hPos] at h
      exact mode23_fee_pos_block qf (hRm1.mono (by omega)) h
    · rw [ite_eq_right hPos] at h
      have hZ : fee.toNat = 0 := by
        have : ¬ (0 < fee.toNat) := fun hlt => hPos (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega
      exact ⟨s1, h, rfl, by rw [hZ, Nat.add_zero], MktPriceBpsKEq.refl _,
        MemStackOr.refl _ _, StackStep.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s2, h, hEqL2, hEqS2, hM2, hW2, hStk2, hLL2, hLS2⟩ := hFeeStep
  have hRm2 : StackRoom s2 688 := hStk2.room_after hRm1
  obtain ⟨_, s3, hCrS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, hImS, h⟩ := (bind_ok_iff ..).mp h
  have hActS2 : (Leg.read s2 (legPtrAt fS slotBuy)).active ≠ 0 := by
    rw [hLS2 slotBuy hiS, hLS1 slotBuy hiS]
    exact hActS
  obtain ⟨hEqS3, hEqL3, hM3, hW3s, hStk3, hCS3, hLL3⟩ :=
    creditLegRaw_quad_equity qf.swap hiS hActS2 (hRm2.mono (by omega)) hCrS
  have hRm3 : StackRoom s3 648 := hStk3.room_after hRm2
  obtain ⟨hEqL4, hEqS4, hM4, hW4, hStk4, hLL4, hLS4⟩ :=
    requireIm_quad_clean qf qf.pfS (hRm3.mono (by omega)) hImS
  have hRm4 : StackRoom s4 328 := hStk4.room_after hRm3
  have hOpt : ∃ s5, freeLegIfEmpty fL slotSell s5 = .ok () t ∧
      portfolioEquityState s5 fL = portfolioEquityState s4 fL ∧
      portfolioEquityState s5 fS = portfolioEquityState s4 fS ∧
      Market.read s5 m = Market.read s4 m ∧
      MemStackOr s4 s5 (QuadWall d m fL fS) ∧ StackStep s4 s5 320 ∧
      LegsEq s4 s5 fL ∧ LegsEq s4 s5 fS := by
    by_cases h1 : (px != 0 && px != s.readU64 (m + Market.markPriceOff)) = true
    · rw [ite_eq_left h1] at h
      by_cases h2 : ((mode == 2 && decide (px < s.readU64 (m + Market.markPriceOff))) ||
          (mode == 3 && decide (px > s.readU64 (m + Market.markPriceOff)))) = true
      · rw [ite_eq_left h2] at h
        obtain ⟨_, s5, hImL, hFr⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hL, hS, hM, hW, hStk, hLL, hLS⟩ := requireIm_quad_clean qf qf.pfL (hRm4.mono (by omega)) hImL
        exact ⟨s5, hFr, hL, hS, hM, hW, hStk, hLL, hLS⟩
      · rw [ite_eq_right h2] at h
        exact ⟨s4, h, rfl, rfl, rfl, MemStackOr.refl _ _, StackStep.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [ite_eq_right h1] at h
      exact ⟨s4, h, rfl, rfl, rfl, MemStackOr.refl _ _, StackStep.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s5, hFr, hEqL5, hEqS5, hM5, hW5, hStk5, hLL5, hLS5⟩ := hOpt
  have hHi5 : s5.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStk5.2 hRm4.2
  obtain ⟨hEqL6, hEqS6, hM6, hW6, hSp6, hCL6, hCS6⟩ := freeLegIfEmpty_quad_equity qf hiL hHi5 hFr
  have hEqSF : portfolioEquityState t fS +
      tradeFeeNat qty (Market.read s m).markPrice (Market.read s m).tradeFeeBps = portfolioEquityState s fS := by
    rw [← hFeeVal, hEqS6, hEqS5, hEqS4, hEqS3, ← hEqS1]
    exact hEqS2
  exact ⟨by rw [hEqL6, hEqL5, hEqL4, hEqL3, hEqL2, hEqL1], hEqSF,
    hM6 ▸ hM5 ▸ hM4 ▸ hM3.trans (hM2.trans (hM1 ▸ MktPriceBpsKEq.refl _)),
    ((((hW1.trans_same hW2).trans_same (quadWall_swap hW3s)).trans_same hW4).trans_same hW5).trans_same hW6,
    (hStk1.trans (hStk2.trans (hStk3.trans (hStk4.trans (hStk5.trans (StackStep.of_sp_eq 0 hSp6)))))).mono (by omega),
    fun hCL => hCL6 (((((hCL.of_legs_eq hLL1).of_legs_eq hLL2).of_legs_eq hLL3).of_legs_eq hLL4).of_legs_eq hLL5),
    fun hCS => hCS6 (((hCS3 ((hCS.of_legs_eq hLS1).of_legs_eq hLS2)).of_legs_eq hLS4).of_legs_eq hLS5)⟩

theorem mode23_post_settle {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotSell slotBuy qty px oiSide rMktSide curSlot freshCtx : UInt64} {mode targetSide : UInt8}
    {s4 t : SvmState} (hiL : slotSell.toNat < 8) (hiS : slotBuy.toNat < 8)
    (hActL : (Leg.read s4 (legPtrAt fL slotSell)).active ≠ 0)
    (hActS : (Leg.read s4 (legPtrAt fS slotBuy)).active ≠ 0)
    (hRm4 : StackRoom s4 904)
    (h : (do
      let rSell ← Leg.get_rawBasis (legPtrAt fL slotSell)
      let rawXfer ← sideCapAndRedU64 oiSide rMktSide rSell qty
      let rSell' := rSell - rawXfer
      if rSell' > 0 then
        SolanaM.require ((← legCloseCap rSell' oiSide rMktSide) > 0) PErr.invalidParams
      debitLegRaw m fL slotSell rawXfer curSlot
      if mode == 2 then
        applyExecSpread m fS fL qty px
      else
        applyExecSpread m fL fS qty px
      let markP ← Market.get_markPrice m
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cBuy ← PortfolioHeader.get_capital fS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital fS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty px markP oiSide
      creditLegRaw m fS slotBuy targetSide rawXfer curSlot
      requirePortfolioIm fS freshCtx curSlot
      if px != 0 && px != markP then
        let sellerPaid := (mode == 2 && px < markP) || (mode == 3 && px > markP)
        if sellerPaid then
          requirePortfolioIm fL freshCtx curSlot
      freeLegIfEmpty fL slotSell) s4 = .ok () t) :
    ∃ s7,
      SpreadDelta (Market.read s4 m) qty px true (portfolioEquityState s4 fL) (portfolioEquityState s7 fL) ∧
      SpreadDelta (Market.read s4 m) qty px true (portfolioEquityState s4 fS) (portfolioEquityState s7 fS) ∧
      portfolioEquityState t fL = portfolioEquityState s7 fL ∧
      portfolioEquityState t fS + tradeFeeNat qty (Market.read s4 m).markPrice (Market.read s4 m).tradeFeeBps =
        portfolioEquityState s7 fS ∧
      MktPriceBpsKEq (Market.read t m) (Market.read s4 m) ∧
      MemStackOr s4 t (QuadWall d m fL fS) ∧ StackStep s4 t 904 ∧
      (InactiveLegsZeroPnl s4 fL → InactiveLegsZeroPnl t fL) ∧
      (InactiveLegsZeroPnl s4 fS → InactiveLegsZeroPnl t fS) := by
  svm_symexec h 2 using [sideCap_frame]
  obtain ⟨hEqL5a, hEqS5a, hM5a, hW5a, hLL5a, hLS5a⟩ := pure_of_symFrame qf hRm4.2 hframe
  have hRm5a : StackRoom s4₁ 888 := hstack.room_after (need := 888) (hRm4.mono (by omega))
  have hCapStep : ∃ s5,
      (debitLegRaw m fL slotSell rawXfer curSlot >>= fun _ => do
        if mode == 2 then applyExecSpread m fS fL qty px else applyExecSpread m fL fS qty px
        let markP ← Market.get_markPrice m
        let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
        if fee > 0 then
          let cBuy ← PortfolioHeader.get_capital fS
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          PortfolioHeader.set_capital fS (cBuy - fee)
          creditTradeFee d m fee
          updatePremiumEwma m qty px markP oiSide
        creditLegRaw m fS slotBuy targetSide rawXfer curSlot
        requirePortfolioIm fS freshCtx curSlot
        if px != 0 && px != markP then
          let sellerPaid := (mode == 2 && px < markP) || (mode == 3 && px > markP)
          if sellerPaid then requirePortfolioIm fL freshCtx curSlot
        freeLegIfEmpty fL slotSell) s5 = .ok () t ∧
      portfolioEquityState s5 fL = portfolioEquityState s4₁ fL ∧
      portfolioEquityState s5 fS = portfolioEquityState s4₁ fS ∧
      Market.read s5 m = Market.read s4₁ m ∧
      MemStackOr s4₁ s5 (QuadWall d m fL fS) ∧ StackStep s4₁ s5 8 ∧
      LegsEq s4₁ s5 fL ∧ LegsEq s4₁ s5 fS := by
    by_cases hPos : s4.readU64 (legPtrAt fL slotSell + Leg.rawBasisOff) - rawXfer > 0
    · rw [ite_eq_left hPos] at h
      obtain ⟨cap, s5, hCap, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      have hSp5a := hRm5a.1
      obtain ⟨hFr, hStk⟩ := legCloseCap_frame (by omega) hRm5a.2 hCap
      obtain ⟨hL, hS, hM, hW, hLL, hLS⟩ := pure_of_symFrame qf hRm5a.2 hFr
      exact ⟨s5, h, hL, hS, hM, hW, hStk, hLL, hLS⟩
    · rw [ite_eq_right hPos] at h
      exact ⟨s4₁, h, rfl, rfl, rfl, MemStackOr.refl _ _, StackStep.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s5, h, hEqL5, hEqS5, hM5, hW5, hStk5, hLL5, hLS5⟩ := hCapStep
  have hRm5 : StackRoom s5 880 := hStk5.room_after hRm5a
  obtain ⟨_, s6, hDeb, h⟩ := (bind_ok_iff ..).mp h
  have hActL5 : (Leg.read s5 (legPtrAt fL slotSell)).active ≠ 0 := by
    rw [hLL5 slotSell hiL, hLL5a slotSell hiL]
    exact hActL
  obtain ⟨hEqL6, hEqS6, hM6, hW6, hStk6, hCL6fn, hCS6fn⟩ :=
    debitLegRaw_quad_equity qf hiL hActL5 (hRm5.mono (by omega)) hDeb
  have hActS6 : (Leg.read s6 (legPtrAt fS slotBuy)).active ≠ 0 := by
    have hMemD : MemStackOr s5 s6 (MktPflWall m fL) :=
      (debitLegRaw_pres qf.pfL hiL rawXfer curSlot hActL5 (hRm5.mono (by omega)) hDeb).2.2.2.2.2.1.to_memStackOr hRm5.2
    rw [(equity_eq_of_memStackOr qf.pfS.vp hiS hMemD fun _ hx hw =>
      hw.elim (not_inSpan_of_spansDisjoint qf.pfS.mp hx) (not_inSpan_of_spansDisjoint qf.disjLS hx)).2.1 slotBuy hiS,
      hLS5 slotBuy hiS, hLS5a slotBuy hiS]
    exact hActS
  have hRm6 : StackRoom s6 840 := hStk6.room_after hRm5
  have hSprStep : ∃ s7, (do
        let markP ← Market.get_markPrice m
        let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
        if fee > 0 then
          let cBuy ← PortfolioHeader.get_capital fS
          SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          PortfolioHeader.set_capital fS (cBuy - fee)
          creditTradeFee d m fee
          updatePremiumEwma m qty px markP oiSide
        creditLegRaw m fS slotBuy targetSide rawXfer curSlot
        requirePortfolioIm fS freshCtx curSlot
        if px != 0 && px != markP then
          let sellerPaid := (mode == 2 && px < markP) || (mode == 3 && px > markP)
          if sellerPaid then requirePortfolioIm fL freshCtx curSlot
        freeLegIfEmpty fL slotSell) s7 = .ok () t ∧
      SpreadDelta (Market.read s6 m) qty px true (portfolioEquityState s6 fL) (portfolioEquityState s7 fL) ∧
      SpreadDelta (Market.read s6 m) qty px true (portfolioEquityState s6 fS) (portfolioEquityState s7 fS) ∧
      Market.read s7 m = Market.read s6 m ∧
      MemStackOr s6 s7 (QuadWall d m fL fS) ∧ StackStep s6 s7 48 ∧
      LegsEq s6 s7 fL ∧ LegsEq s6 s7 fS := by
    by_cases hm2 : (mode == 2) = true
    · rw [ite_eq_left hm2] at h
      obtain ⟨_, s7, hSpr, hK⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hSS, hSL, hM, hWs, hStk⟩ := applyExecSpread_equity qf.swap (hRm6.mono (by omega)) hSpr
      obtain ⟨hLS, hLL⟩ := applyExecSpread_clean qf.swap (hRm6.mono (by omega)) hSpr
      exact ⟨s7, hK, hSL, hSS, hM, quadWall_swap (hWs.weaken fun _ hw => Or.inr (Or.inr hw)), hStk, hLL, hLS⟩
    · rw [ite_eq_right hm2] at h
      obtain ⟨_, s7, hSpr, hK⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hSL, hSS, hM, hW, hStk⟩ := applyExecSpread_equity qf (hRm6.mono (by omega)) hSpr
      obtain ⟨hLL, hLS⟩ := applyExecSpread_clean qf (hRm6.mono (by omega)) hSpr
      exact ⟨s7, hK, hSL, hSS, hM, hW.weaken fun _ hw => Or.inr (Or.inr hw), hStk, hLL, hLS⟩
  obtain ⟨s7, h, hSprL, hSprS, hM7, hW7, hStk7, hLL7, hLS7⟩ := hSprStep
  have hRm7 : StackRoom s7 792 := hStk7.room_after hRm6
  have hActS7 : (Leg.read s7 (legPtrAt fS slotBuy)).active ≠ 0 := by
    rw [hLS7 slotBuy hiS]
    exact hActS6
  obtain ⟨hEqL8, hEqSF, hM8, hW8, hStk8, hCL8, hCS8⟩ := mode23_tail_equity qf hiL hiS hActS7 (hRm7.mono (by omega)) h
  have hM64 : MktPriceBpsKEq (Market.read s6 m) (Market.read s4 m) := hM6.trans (hM5 ▸ hM5a ▸ MktPriceBpsKEq.refl _)
  have hM74 : MktPriceBpsKEq (Market.read s7 m) (Market.read s4 m) := hM7 ▸ hM64
  refine ⟨s7, ?_, ?_, hEqL8, ?_, hM8.trans hM74,
    ((((hW5a.trans_same hW5).trans_same hW6).trans_same hW7).trans_same hW8),
    (hstack.trans (hStk5.trans (hStk6.trans (hStk7.trans hStk8)))).mono (by omega),
    fun hCL4 => hCL8 ((hCL6fn ((hCL4.of_legs_eq hLL5a).of_legs_eq hLL5)).of_legs_eq hLL7),
    fun hCS4 => hCS8 ((hCS6fn ((hCS4.of_legs_eq hLS5a).of_legs_eq hLS5)).of_legs_eq hLS7)⟩
  · unfold SpreadDelta at hSprL ⊢
    rw [hEqL6, hEqL5, hEqL5a] at hSprL
    rw [← hM64.1, ← hM64.2.1, ← hM64.2.2.1]
    exact hSprL
  · unfold SpreadDelta at hSprS ⊢
    rw [hEqS6, hEqS5, hEqS5a] at hSprS
    rw [← hM64.1, ← hM64.2.1, ← hM64.2.2.1]
    exact hSprS
  · unfold tradeFeeNat at hEqSF ⊢
    rw [← hM74.1, ← hM74.2.2.2.1]
    exact hEqSF

#print axioms mode23_tail_equity
#print axioms mode23_post_settle
end Percolator.Verify.TypedOpenStepTradeMode23Helpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeMode23Helpers."