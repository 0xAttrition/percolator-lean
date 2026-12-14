import Percolator.Verify.TypedOpenStepTradeM01

namespace Percolator.Verify.TypedOpenStepTradeCoreEq
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeFields
open Percolator.Verify.TypedOpenStepTradeCore Percolator.Verify.TypedOpenStepTradeM01

/-- All 8 leg slots of portfolio `p` are unchanged between `s` and `t`. -/
abbrev LegsEq (s t : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)

theorem LegsEq.trans {s u t : SvmState} {p : Ptr} (h1 : LegsEq s u p) (h2 : LegsEq u t p) : LegsEq s t p :=
  fun j hj => (h2 j hj).trans (h1 j hj)

theorem fee_eq_tradeFeeNat {qty markP bps fee : UInt64} {s t : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat) (h : computeMarginReq qty markP bps s = .ok fee t) :
    fee.toNat = tradeFeeNat qty markP bps := by
  unfold tradeFeeNat
  rcases computeMarginReq_exact qty markP bps fee s t hSp h with ⟨rfl, rfl⟩ | ⟨hne, hval⟩
  · simp
  · rw [ite_eq_right hne]
    exact hval

theorem quad_of_setCapL {d m fL fS : Ptr} (qf : QuadFrame d m fL fS) {c : UInt64}
    {s t : SvmState} (h : PortfolioHeader.set_capital fL c s = .ok () t) :
    portfolioEquityState t fL = c.toNat + (PortfolioHeader.read s fL).totalLockedMm.toNat + sumPosPnl s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 →
      legEquityState t fL j = c.toNat + (Leg.read s (legPtrAt fL j)).lockedMm.toNat +
        (Leg.read s (legPtrAt fL j)).posPnl.toNat) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fS j = legEquityState s fS j) ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ t.stackSp = s.stackSp ∧
    LegsEq s t fL ∧ LegsEq s t fS := by
  obtain ⟨hEqL, hLgL, hW, hSp, _⟩ := set_capital_equity qf.pfL.vp h
  have hS (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hW
    (fun _ hx => not_inSpan_of_spansDisjoint qf.disjLS hx)
  have hM := Market.read_eq_of_memStackOr qf.pfL.vm hW
    (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.mp) hx)
  exact ⟨hEqL, (hS 0 (by decide)).2.2.1, hLgL, fun j hj => (hS j hj).2.2.2, hM,
    hW.weaken fun _ hx => Or.inr (Or.inr (Or.inl hx)), hSp,
    set_capital_legs_eq qf.pfL.vp h, (hS 0 (by decide)).2.1⟩

theorem mkt6_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {a1 a2 a3 a4 a5 a6 : UInt64} {s t : SvmState}
    (h : (do Market.set_oiLong m a1
             Market.set_oiShort m a2
             Market.set_rawBasisLong m a3
             Market.set_rawBasisShort m a4
             Market.set_adlLong m a5
             Market.set_adlShort m a6) s = .ok () t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fL j = legEquityState s fL j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fS j = legEquityState s fS j) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ t.stackSp = s.stackSp ∧
    LegsEq s t fL ∧ LegsEq s t fS := by
  obtain ⟨_, u1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, u5, h5, h6⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hR1, hW1⟩ := Market.read_after_set_oiLong m a1 s u1 qf.pfL.vm h1
  obtain ⟨hR2, hW2⟩ := Market.read_after_set_oiShort m a2 u1 u2 qf.pfL.vm h2
  obtain ⟨hR3, hW3⟩ := Market.read_after_set_rawBasisLong m a3 u2 u3 qf.pfL.vm h3
  obtain ⟨hR4, hW4⟩ := Market.read_after_set_rawBasisShort m a4 u3 u4 qf.pfL.vm h4
  obtain ⟨hR5, hW5⟩ := Market.read_after_set_adlLong m a5 u4 u5 qf.pfL.vm h5
  obtain ⟨hR6, hW6⟩ := Market.read_after_set_adlShort m a6 u5 t qf.pfL.vm h6
  have hMktW : MemStackOr s t (inSpan m Market.size) :=
    (((((MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW1).trans_same
      (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW2)).trans_same
      (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW3)).trans_same
      (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW4)).trans_same
      ((MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW5).trans_same
        (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW6)))
  have hL (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfL.vp hj hMktW
    (fun _ hx => not_inSpan_of_spansDisjoint qf.pfL.mp hx)
  have hS (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hMktW
    (fun _ hx => not_inSpan_of_spansDisjoint qf.pfS.mp hx)
  have hSp : t.stackSp = s.stackSp := by
    simp only [Market.set_oiLong, Market.set_oiShort, Market.set_rawBasisLong,
      Market.set_rawBasisShort, Market.set_adlLong, Market.set_adlShort] at h1 h2 h3 h4 h5 h6
    grind only [→ storeU64_sp]
  have hMkt : MktPriceBpsKEq (Market.read t m) (Market.read s m) := by
    rw [hR6, hR5, hR4, hR3, hR2, hR1]
    exact MktPriceBpsKEq.refl _
  exact ⟨(hL 0 (by decide)).2.2.1, (hS 0 (by decide)).2.2.1,
    fun j hj => (hL j hj).2.2.2, fun j hj => (hS j hj).2.2.2,
    hMkt, hMktW.weaken fun _ hx => Or.inr (Or.inl hx), hSp, (hL 0 (by decide)).2.1, (hS 0 (by decide)).2.1⟩

theorem pure_step_quad {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hM : MemStackOr s t (fun _ => False)) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fL j = legEquityState s fL j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fS j = legEquityState s fS j) ∧
    Market.read t m = Market.read s m ∧
    LegsEq s t fL ∧ LegsEq s t fS ∧
    PortfolioSnap.ofState t fL = PortfolioSnap.ofState s fL ∧
    PortfolioSnap.ofState t fS = PortfolioSnap.ofState s fS := by
  have hL (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfL.vp hj hM (fun _ _ b => b)
  have hS (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hM (fun _ _ b => b)
  exact ⟨(hL 0 (by decide)).2.2.1, (hS 0 (by decide)).2.2.1,
    fun j hj => (hL j hj).2.2.2, fun j hj => (hS j hj).2.2.2,
    Market.read_eq_of_memStackOr qf.pfL.vm hM (fun _ _ b => b),
    (hL 0 (by decide)).2.1, (hS 0 (by decide)).2.1,
    PortfolioSnap.ofState_eq_of_parts (hL 0 (by decide)).1 (hL 0 (by decide)).2.1,
    PortfolioSnap.ofState_eq_of_parts (hS 0 (by decide)).1 (hS 0 (by decide)).2.1⟩

theorem quadWall_swap {d m fL fS : Ptr} {s t : SvmState}
    (h : MemStackOr s t (QuadWall d m fS fL)) : MemStackOr s t (QuadWall d m fL fS) :=
  h.weaken fun _ hw => by
    rcases hw with hd | hm | hs | hl
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inr hs))
    · exact Or.inr (Or.inr (Or.inl hl))

private theorem feeRoute_and_ewma_dm_wall {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {totFee qty px markP maxOi : UInt64} {s t : SvmState}
    (hTail : (do creditTradeFee d m totFee
                 updatePremiumEwma m qty px markP maxOi) s = .ok () t) :
    MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  obtain ⟨_, sA, hCr, hEw⟩ := (bind_ok_iff ..).mp hTail
  unfold creditTradeFee at hCr
  obtain ⟨_, s1', hA, hCr⟩ := (bind_ok_iff ..).mp hCr
  obtain ⟨_, s2', hB, hCr⟩ := (bind_ok_iff ..).mp hCr
  obtain ⟨_, s3', hC, hFin⟩ := (bind_ok_iff ..).mp hCr
  obtain ⟨_, _⟩ := (pure_ok_iff ..).mp hFin
  subst sA
  obtain ⟨_, _, _, _, hWA⟩ := Dex.read_after_sub_totalCapital d totFee _ _ s s1' qf.pfL.vd hA
  obtain ⟨_, _, _, _, hWB⟩ := Market.read_after_add_rewardAccrued m totFee _ s1' s2' qf.pfL.vm hB
  obtain ⟨_, _, _, _, hWC⟩ := Dex.read_after_add_totalRewards d totFee _ s2' s3' qf.pfL.vd hC
  obtain ⟨_, hEwSw, _⟩ := updatePremiumEwma_frame_and_bound qf.pfL.vm hEw
  exact (((MemStackOr.weaken (fun _ hx => Or.inl (inFieldSpans_inSpan qf.pfL.vd (by decide) hx)) hWA).trans_same
    (MemStackOr.weaken (fun _ hx => Or.inr (inFieldSpans_inSpan qf.pfL.vm (by decide) hx)) hWB)).trans_same
    (MemStackOr.weaken (fun _ hx => Or.inl (inFieldSpans_inSpan qf.pfL.vd (by decide) hx)) hWC)).trans_same
    (MemStackOr.weaken (fun _ hx => Or.inr (inFieldSpans_inSpan qf.pfL.vm (by decide) hx)) hEwSw)

theorem mode0_fee_pos_block {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {fee qty px markP maxOi : UInt64} {k : Unit → SolanaM Unit} {s t : SvmState} (hSp : StackRoom s 48)
    (h : (do
            let cL ← PortfolioHeader.get_capital fL
            let cS ← PortfolioHeader.get_capital fS
            SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
            PortfolioHeader.set_capital fL (cL - fee)
            PortfolioHeader.set_capital fS (cS - fee)
            creditTradeFee d m (← checkedAdd64 fee fee)
            let r ← updatePremiumEwma m qty px markP maxOi
            k r) s = .ok () t) :
    ∃ s1, k () s1 = .ok () t ∧
      portfolioEquityState s1 fL + fee.toNat = portfolioEquityState s fL ∧
      portfolioEquityState s1 fS + fee.toNat = portfolioEquityState s fS ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState s1 fL j + fee.toNat = legEquityState s fL j) ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState s1 fS j + fee.toNat = legEquityState s fS j) ∧
      MktPriceBpsKEq (Market.read s1 m) (Market.read s m) ∧
      MemStackOr s s1 (QuadWall d m fL fS) ∧ StackStep s s1 48 ∧
      LegsEq s s1 fL ∧ LegsEq s s1 fS := by
  obtain ⟨_, s1, hGL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hGL
  subst s1
  obtain ⟨_, s2, hGS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hGS
  subst s2
  obtain ⟨hGeB, h⟩ := SvmPeel.bind_require_ok h
  have hGe : (PortfolioHeader.read s fL).capital ≥ fee ∧ (PortfolioHeader.read s fS).capital ≥ fee := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hGeB
    exact hGeB
  obtain ⟨_, s3, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨totF, s5, hAdd, h⟩ := (bind_ok_iff ..).mp h
  unfold checkedAdd64 at hAdd
  obtain ⟨_, hP⟩ := SvmPeel.bind_require_ok hAdd
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hP
  subst s5
  obtain ⟨_, s6, hCr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s7, hEw, hK⟩ := (bind_ok_iff ..).mp h
  have hTail : (do creditTradeFee d m (fee + fee)
                   updatePremiumEwma m qty px markP maxOi) s4 = .ok () s7 :=
    (bind_ok_iff ..).mpr ⟨(), s6, hCr, hEw⟩
  obtain ⟨hL3, hS3, hLL3e, hLS3e, hM3, hW3, hSp3, hCL3, hCS3⟩ := quad_of_setCapL qf hSetL
  obtain ⟨hS4, hL4, hLS4e, hLL4e, hM4, hW4s, hSp4, hCS4, hCL4⟩ := quad_of_setCapL qf.swap hSetS
  have hRm4 : StackRoom s4 48 := StackRoom.of_sp_eq hSp (hSp4.trans hSp3)
  obtain ⟨hL5, hS5, hLL5e, hLS5e, hM5, hW5, hStk5⟩ := feeRoute_and_ewma_equity qf hRm4 hTail
  have hSubL := MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hGe.1)
  have hSubS := MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hGe.2)
  have hEqL : portfolioEquityState s7 fL + fee.toNat = portfolioEquityState s fL := by
    rw [hL5, hL4, hL3]
    change ((PortfolioHeader.read s fL).capital - fee).toNat + _ + _ + fee.toNat = _
    rw [hSubL]
    unfold portfolioEquityState
    have := UInt64.le_iff_toNat_le.mp hGe.1
    omega
  have hLgL : ∀ j : UInt64, j.toNat < 8 → legEquityState s7 fL j + fee.toNat = legEquityState s fL j := by
    intro j hj
    rw [hLL5e j hj, hLL4e j hj, hLL3e j hj]
    change ((PortfolioHeader.read s fL).capital - fee).toNat + _ + _ + fee.toNat = _
    rw [hSubL]
    unfold legEquityState
    have := UInt64.le_iff_toNat_le.mp hGe.1
    omega
  have hSw := (set_capital_equity qf.pfL.vp hSetL).2.2.1
  have hEqS3 := equity_eq_of_memStackOr qf.pfS.vp (i := 0) (by decide) hSw
    (fun _ hx => not_inSpan_of_spansDisjoint qf.disjLS hx)
  have hEqS : portfolioEquityState s7 fS + fee.toNat = portfolioEquityState s fS := by
    have hTotS3 : (PortfolioHeader.read s3 fS).totalLockedMm = (PortfolioHeader.read s fS).totalLockedMm :=
      congrArg PortfolioHeader.totalLockedMm hEqS3.1
    have hPnlS3 : sumPosPnl s3 fS = sumPosPnl s fS := by
      have hS3' : portfolioEquityState s3 fS = portfolioEquityState s fS := hEqS3.2.2.1
      have hCapS3 : (PortfolioHeader.read s3 fS).capital = (PortfolioHeader.read s fS).capital :=
        congrArg PortfolioHeader.capital hEqS3.1
      unfold portfolioEquityState at hS3'
      rw [hCapS3, hTotS3] at hS3'
      omega
    rw [hS5, hS4, hTotS3, hPnlS3]
    change ((PortfolioHeader.read s fS).capital - fee).toNat + _ + _ + fee.toNat = _
    rw [hSubS]
    unfold portfolioEquityState
    have := UInt64.le_iff_toNat_le.mp hGe.2
    omega
  have hLgS : ∀ j : UInt64, j.toNat < 8 → legEquityState s7 fS j + fee.toNat = legEquityState s fS j := by
    intro j hj
    rw [hLS5e j hj, hLS4e j hj, hCS3 j hj]
    change ((PortfolioHeader.read s fS).capital - fee).toNat + _ + _ + fee.toNat = _
    rw [hSubS]
    unfold legEquityState
    have := UInt64.le_iff_toNat_le.mp hGe.2
    omega
  have hDM5 := feeRoute_and_ewma_dm_wall qf hTail
  have hCL5 := (equity_eq_of_memStackOr qf.pfL.vp (i := 0) (by decide) hDM5 fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfL.dp hx) (not_inSpan_of_spansDisjoint qf.pfL.mp hx)).2.1
  have hCS5 := (equity_eq_of_memStackOr qf.pfS.vp (i := 0) (by decide) hDM5 fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfS.dp hx) (not_inSpan_of_spansDisjoint qf.pfS.mp hx)).2.1
  exact ⟨s7, hK, hEqL, hEqS, hLgL, hLgS, hM5.trans (hM4 ▸ hM3 ▸ MktPriceBpsKEq.refl _),
    (hW3.trans_same (quadWall_swap hW4s)).trans_same hW5,
    ⟨(hSp4.trans hSp3) ▸ hStk5.1, (hSp4.trans hSp3) ▸ hStk5.2⟩,
    (hCL3.trans hCL4).trans hCL5, (hCS3.trans hCS4).trans hCS5⟩

theorem mode23_fee_pos_block {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {fee qty px markP oiSide : UInt64} {k : Unit → SolanaM Unit} {s t : SvmState} (hSp : StackRoom s 48)
    (h : (do
            let cBuy ← PortfolioHeader.get_capital fS
            SolanaM.require (cBuy >= fee) PErr.insufficientFunds
            PortfolioHeader.set_capital fS (cBuy - fee)
            creditTradeFee d m fee
            let r ← updatePremiumEwma m qty px markP oiSide
            k r) s = .ok () t) :
    ∃ s1, k () s1 = .ok () t ∧
      portfolioEquityState s1 fL = portfolioEquityState s fL ∧
      portfolioEquityState s1 fS + fee.toNat = portfolioEquityState s fS ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState s1 fL j = legEquityState s fL j) ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState s1 fS j + fee.toNat = legEquityState s fS j) ∧
      MktPriceBpsKEq (Market.read s1 m) (Market.read s m) ∧
      MemStackOr s s1 (QuadWall d m fL fS) ∧ StackStep s s1 48 ∧
      LegsEq s s1 fL ∧ LegsEq s s1 fS := by
  obtain ⟨_, s1, hGS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hGS
  subst s1
  obtain ⟨hGeB, h⟩ := SvmPeel.bind_require_ok h
  have hGe : (PortfolioHeader.read s fS).capital ≥ fee := by
    simp only [decide_eq_true_eq] at hGeB
    exact hGeB
  obtain ⟨_, s2, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hCr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, hEw, hK⟩ := (bind_ok_iff ..).mp h
  have hTail : (do creditTradeFee d m fee
                   updatePremiumEwma m qty px markP oiSide) s2 = .ok () s4 :=
    (bind_ok_iff ..).mpr ⟨(), s3, hCr, hEw⟩
  obtain ⟨hS2, hL2, hLS2e, hLL2e, hM2, hW2s, hSp2, hCS2, hCL2⟩ := quad_of_setCapL qf.swap hSetS
  have hRm2 : StackRoom s2 48 := StackRoom.of_sp_eq hSp hSp2
  obtain ⟨hL3, hS3, hLL3e, hLS3e, hM3, hW3, hStk3⟩ := feeRoute_and_ewma_equity qf hRm2 hTail
  have hSubS := MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hGe)
  have hEqS : portfolioEquityState s4 fS + fee.toNat = portfolioEquityState s fS := by
    rw [hS3, hS2]
    change ((PortfolioHeader.read s fS).capital - fee).toNat + _ + _ + fee.toNat = _
    rw [hSubS]
    unfold portfolioEquityState
    have := UInt64.le_iff_toNat_le.mp hGe
    omega
  have hLgS : ∀ j : UInt64, j.toNat < 8 → legEquityState s4 fS j + fee.toNat = legEquityState s fS j := by
    intro j hj
    rw [hLS3e j hj, hLS2e j hj]
    change ((PortfolioHeader.read s fS).capital - fee).toNat + _ + _ + fee.toNat = _
    rw [hSubS]
    unfold legEquityState
    have := UInt64.le_iff_toNat_le.mp hGe
    omega
  have hDM3 := feeRoute_and_ewma_dm_wall qf hTail
  have hCL3 := (equity_eq_of_memStackOr qf.pfL.vp (i := 0) (by decide) hDM3 fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfL.dp hx) (not_inSpan_of_spansDisjoint qf.pfL.mp hx)).2.1
  have hCS3 := (equity_eq_of_memStackOr qf.pfS.vp (i := 0) (by decide) hDM3 fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfS.dp hx) (not_inSpan_of_spansDisjoint qf.pfS.mp hx)).2.1
  exact ⟨s4, hK, hL3.trans hL2, hEqS, fun j hj => (hLL3e j hj).trans (hLL2e j hj), hLgS,
    hM3.trans (hM2 ▸ MktPriceBpsKEq.refl _),
    (quadWall_swap hW2s).trans_same hW3, ⟨hSp2 ▸ hStk3.1, hSp2 ▸ hStk3.2⟩,
    hCL2.trans hCL3, hCS2.trans hCS3⟩

#print axioms mode0_fee_pos_block
#print axioms mode23_fee_pos_block
end Percolator.Verify.TypedOpenStepTradeCoreEq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeCoreEq."
