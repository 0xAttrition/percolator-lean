import Percolator.Verify.TypedOpenStepTradeCore

namespace Percolator.Verify.TypedOpenStepTradeM01
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeFields
open Percolator.Verify.TypedOpenStepTradeCore

/-- Well-formedness invariant on leg slots: inactive legs hold zero pending `posPnl`, and active
zero-rawBasis legs are `SIDE_FLAT`. True at `initPortfolio` and preserved by every Core op. -/
def InactiveLegsZeroPnl (s : SvmState) (p : Ptr) : Prop :=
  (∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 →
    (Leg.read s (legPtrAt p j)).posPnl = 0) ∧
  (∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
    (Leg.read s (legPtrAt p j)).rawBasis = 0 → (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)

theorem InactiveLegsZeroPnl.of_legs_eq {s t : SvmState} {p : Ptr}
    (h : InactiveLegsZeroPnl s p)
    (hEq : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    InactiveLegsZeroPnl t p :=
  ⟨fun j hj ha => by
      rw [hEq j hj] at ha ⊢
      exact h.1 j hj ha,
   fun j hj ha hr => by
      rw [hEq j hj] at ha hr ⊢
      exact h.2 j hj ha hr⟩

/-- Post-credit field preservation for a portfolio leg slot. -/
def CreditLegPost (m : Market) (s t : SvmState) (p slot : Ptr) (side : UInt8) : Prop :=
  (Leg.read t (legPtrAt p slot)).active ≠ 0 ∧
  (Leg.read t (legPtrAt p slot)).marketId = (Leg.read s (legPtrAt p slot)).marketId ∧
  ((Leg.read s (legPtrAt p slot)).side = SIDE_FLAT →
    (Leg.read t (legPtrAt p slot)).side = side ∧
    (Leg.read t (legPtrAt p slot)).entryK =
      if side = SIDE_LONG then m.kLong else m.kShort) ∧
  ((Leg.read s (legPtrAt p slot)).side ≠ SIDE_FLAT →
    (Leg.read t (legPtrAt p slot)).side = (Leg.read s (legPtrAt p slot)).side ∧
    (Leg.read t (legPtrAt p slot)).entryK = (Leg.read s (legPtrAt p slot)).entryK) ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))

theorem creditLegRaw_quad_equity {d m p1 p2 : Ptr} (qf : QuadFrame d m p1 p2)
    {i cur raw : UInt64} {side : UInt8} {s t : SvmState} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p1 i)).active ≠ 0) (hSp : StackRoom s 40)
    (h : creditLegRaw m p1 i side raw cur s = .ok () t) :
    portfolioEquityState t p1 = portfolioEquityState s p1 ∧
    portfolioEquityState t p2 = portfolioEquityState s p2 ∧
    legEquityState t p1 i = legEquityState s p1 i ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p2 j = legEquityState s p2 j) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m p1 p2) ∧ StackStep s t 40 ∧
    (0 < (Leg.read s (legPtrAt p1 i)).rawBasis.toNat + raw.toNat →
      InactiveLegsZeroPnl s p1 → InactiveLegsZeroPnl t p1) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) ∧
    CreditLegPost (Market.read s m) s t p1 i side := by
  obtain ⟨hEq1, hLg1, hRawAdd, hFl, hOp, hMkt, hOth1⟩ := creditLegRaw_equity_and_fields qf.pfL hi hSp h
  obtain ⟨hMidM, hMidL⟩ := creditLegRaw_mktId_legId qf.pfL hi hSp h
  obtain ⟨_, hPr, _, hAct', _, hMem, hStk, _⟩ := creditLegRaw_pres qf.pfL hi side raw cur hAct hSp h
  have hW : MemStackOr s t (MktPflWall m p1) := hMem.to_memStackOr hSp.2
  have hOth2 (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hW fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfS.mp hx) (not_inSpan_of_spansDisjoint qf.disjLS hx)
  have hF := hPr.2.2.2.2.2.2.1
  refine ⟨hEq1, (hOth2 0 (by decide)).2.2.1, hLg1, fun j hj => (hOth2 j hj).2.2.2,
    ⟨hMkt.2.2.2.2.2.2.2.2, congrArg (fun x => x.2.imBps) hF, congrArg (fun x => x.2.mmBps) hF,
      congrArg (fun x => x.2.tradeFeeBps) hF, hMkt.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.2.1, hMidM⟩,
    hW.weaken fun _ hw => hw.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl), hStk,
    fun hPos hC => ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩, (hOth2 0 (by decide)).2.1,
    ⟨hAct' ▸ hAct, hMidL, hFl, hOp, hOth1⟩⟩
  · by_cases hji : j = i
    · subst hji
      exact absurd (hAct'.symm.trans ha) hAct
    · rw [hOth1 j hj hji] at ha ⊢
      exact hC.1 j hj ha
  · by_cases hji : j = i
    · subst hji
      have hR0 : (Leg.read t (legPtrAt p1 j)).rawBasis.toNat = 0 := congrArg UInt64.toNat hr
      omega
    · rw [hOth1 j hj hji] at ha hr ⊢
      exact hC.2 j hj ha hr

theorem debitLegRaw_quad_equity {d m p1 p2 : Ptr} (qf : QuadFrame d m p1 p2)
    {i cur raw : UInt64} {s t : SvmState} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p1 i)).active ≠ 0) (hSp : StackRoom s 40)
    (h : debitLegRaw m p1 i raw cur s = .ok () t) :
    portfolioEquityState t p1 = portfolioEquityState s p1 ∧
    portfolioEquityState t p2 = portfolioEquityState s p2 ∧
    legEquityState t p1 i = legEquityState s p1 i ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p2 j = legEquityState s p2 j) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m p1 p2) ∧ StackStep s t 40 ∧
    (InactiveLegsZeroPnl s p1 → InactiveLegsZeroPnl t p1) ∧
    (InactiveLegsZeroPnl s p2 → InactiveLegsZeroPnl t p2) ∧
    DebitLegPost s t p1 i := by
  obtain ⟨hEq1, hLg1, _, hMkt, hOth1⟩ := debitLegRaw_equity qf.pfL hi hSp h
  obtain ⟨hMidM, hMidL, hEkL, hFlL, hSdL⟩ := debitLegRaw_fields qf.pfL hi hSp h
  obtain ⟨_, hPr, _, hAct', _, hMem, hStk, _⟩ := debitLegRaw_pres qf.pfL hi raw cur hAct hSp h
  have hW : MemStackOr s t (MktPflWall m p1) := hMem.to_memStackOr hSp.2
  have hOth2 (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hW fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfS.mp hx) (not_inSpan_of_spansDisjoint qf.disjLS hx)
  have hF := hPr.2.2.2.2.2.2.1
  refine ⟨hEq1, (hOth2 0 (by decide)).2.2.1, hLg1, fun j hj => (hOth2 j hj).2.2.2,
    ⟨hMkt.2.2.2.2.2.2.2.2, congrArg (fun x => x.2.imBps) hF, congrArg (fun x => x.2.mmBps) hF,
      congrArg (fun x => x.2.tradeFeeBps) hF, hMkt.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.2.1, hMidM⟩,
    hW.weaken fun _ hw => hw.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl), hStk,
    fun hC => ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩, fun hC => hC.of_legs_eq (hOth2 0 (by decide)).2.1,
    ⟨hAct' ▸ hAct, hMidL, hEkL, hFlL, hSdL, hOth1⟩⟩
  · by_cases hji : j = i
    · subst hji
      exact absurd (hAct'.symm.trans ha) hAct
    · rw [hOth1 j hj hji] at ha ⊢
      exact hC.1 j hj ha
  · by_cases hji : j = i
    · subst hji
      exact hFlL hr
    · rw [hOth1 j hj hji] at ha hr ⊢
      exact hC.2 j hj ha hr

theorem freeLegIfEmpty_quad_equity {d m p1 p2 : Ptr} (qf : QuadFrame d m p1 p2)
    {i : UInt64} {s t : SvmState} (hi : i.toNat < 8) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : freeLegIfEmpty p1 i s = .ok () t) :
    portfolioEquityState t p1 = portfolioEquityState s p1 ∧
    portfolioEquityState t p2 = portfolioEquityState s p2 ∧
    legEquityState t p1 i = legEquityState s p1 i ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p2 j = legEquityState s p2 j) ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m p1 p2) ∧ t.stackSp = s.stackSp ∧
    (InactiveLegsZeroPnl s p1 → InactiveLegsZeroPnl t p1) ∧
    (InactiveLegsZeroPnl s p2 → InactiveLegsZeroPnl t p2) ∧
    ((Leg.read t (legPtrAt p1 i)).active = 0 ∨ Leg.read t (legPtrAt p1 i) = Leg.read s (legPtrAt p1 i)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) := by
  obtain ⟨hEq1, hLg1, _, _, hOth1⟩ := freeLegIfEmpty_equity qf.pfL hi h
  obtain ⟨_, _, _, _, _, hMem, hSpEq, _⟩ := freeLegIfEmpty_pres qf.pfL hi h
  have hW : MemStackOr s t (inSpan p1 PflOff.size) := hMem.to_memStackOr hHi
  have hOth2 (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hW
    (fun _ hx => not_inSpan_of_spansDisjoint qf.disjLS hx)
  have hMkt := Market.read_eq_of_memStackOr qf.pfL.vm hW
    (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.mp) hx)
  have hRel := release_effect (qf.pfL.leg hi).vl h
  have hSlotOr : (Leg.read t (legPtrAt p1 i)).active = 0 ∨
      Leg.read t (legPtrAt p1 i) = Leg.read s (legPtrAt p1 i) := by
    by_cases hEmp : releasable (Leg.read s (legPtrAt p1 i))
    · left
      rw [hRel.clear hEmp]
      rfl
    · exact Or.inr (by rw [hRel.keep hEmp])
  have hClean1 : InactiveLegsZeroPnl s p1 → InactiveLegsZeroPnl t p1 := fun hC =>
    ⟨fun j hj ha => by
      by_cases hji : j = i
      · subst hji
        by_cases hEmp : releasable (Leg.read s (legPtrAt p1 j))
        · rw [hRel.clear hEmp]
          rfl
        · rw [hRel.keep hEmp] at ha ⊢
          exact hC.1 j hj ha
      · rw [hOth1 j hj hji] at ha ⊢
        exact hC.1 j hj ha,
     fun j hj ha hr => by
      by_cases hji : j = i
      · subst hji
        by_cases hEmp : releasable (Leg.read s (legPtrAt p1 j))
        · rw [hRel.clear hEmp] at ha
          exact absurd rfl ha
        · rw [hRel.keep hEmp] at ha hr ⊢
          exact hC.2 j hj ha hr
      · rw [hOth1 j hj hji] at ha hr ⊢
        exact hC.2 j hj ha hr⟩
  exact ⟨hEq1, (hOth2 0 (by decide)).2.2.1, hLg1, fun j hj => (hOth2 j hj).2.2.2,
    hMkt, hW.weaken fun _ hx => Or.inr (Or.inr (Or.inl hx)), hSpEq,
    hClean1, fun hC => hC.of_legs_eq (hOth2 0 (by decide)).2.1,
    hSlotOr, hOth1, (hOth2 0 (by decide)).2.1⟩

theorem alloc_quad_equity {d m p1 p2 : Ptr} (qf : QuadFrame d m p1 p2)
    {mk mid idx : UInt64} {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : findOrAllocLegSlot p1 mk mid s = .ok idx t) :
    idx.toNat < 8 ∧ (Leg.read t (legPtrAt p1 idx)).active ≠ 0 ∧
    (InactiveLegsZeroPnl s p1 → portfolioEquityState t p1 = portfolioEquityState s p1 ∧ InactiveLegsZeroPnl t p1) ∧
    portfolioEquityState t p2 = portfolioEquityState s p2 ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p2 j = legEquityState s p2 j) ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m p1 p2) ∧ t.stackSp = s.stackSp ∧
    (InactiveLegsZeroPnl s p2 → InactiveLegsZeroPnl t p2) ∧
    (Leg.read t (legPtrAt p1 idx)).marketId = mid ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j)) ∧
    (((Leg.read s (legPtrAt p1 idx)).active = 0 ∧
        legEquityState t p1 idx = (PortfolioHeader.read s p1).capital.toNat ∧
        (Leg.read t (legPtrAt p1 idx)).side = SIDE_FLAT ∧
        (Leg.read t (legPtrAt p1 idx)).rawBasis = 0) ∨
      ((Leg.read s (legPtrAt p1 idx)).active ≠ 0 ∧ t = s ∧
        (Leg.read s (legPtrAt p1 idx)).marketId = mid)) := by
  obtain ⟨hi, hAct, hHdr, _, _, _, _, _, hOth1, hCases⟩ := findOrAllocLegSlot_equity qf.pfL h
  obtain ⟨hMidT, hMidS⟩ := findOrAllocLegSlot_marketId qf.pfL h
  obtain ⟨_, _, _, _, _, hMem, hSpEq, _⟩ := findOrAllocLegSlot_pres qf.pfL mk mid h
  have hW : MemStackOr s t (inSpan p1 PflOff.size) := hMem.to_memStackOr hHi
  have hOth2 (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hW
    (fun _ hx => not_inSpan_of_spansDisjoint qf.disjLS hx)
  have hMkt := Market.read_eq_of_memStackOr qf.pfL.vm hW
    (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.mp) hx)
  have hP1 : InactiveLegsZeroPnl s p1 →
      portfolioEquityState t p1 = portfolioEquityState s p1 ∧ InactiveLegsZeroPnl t p1 := fun hC1 => by
    refine ⟨?_, ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩⟩
    · rcases hCases with ⟨rfl, _⟩ | ⟨hA0, _, _, hPnlT, _⟩
      · rfl
      · have hPnlS := hC1.1 idx hi hA0
        have hSum := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hi hOth1
        rw [hPnlT, hPnlS] at hSum
        unfold portfolioEquityState
        rw [hHdr]
        omega
    · by_cases hji : j = idx
      · subst hji
        exact absurd ha hAct
      · rw [hOth1 j hj hji] at ha ⊢
        exact hC1.1 j hj ha
    · by_cases hji : j = idx
      · subst hji
        rcases hCases with ⟨rfl, _⟩ | ⟨_, hFl, _, _, _⟩
        · exact hC1.2 j hj ha hr
        · exact hFl
      · rw [hOth1 j hj hji] at ha hr ⊢
        exact hC1.2 j hj ha hr
  have hBranch : ((Leg.read s (legPtrAt p1 idx)).active = 0 ∧
        legEquityState t p1 idx = (PortfolioHeader.read s p1).capital.toNat ∧
        (Leg.read t (legPtrAt p1 idx)).side = SIDE_FLAT ∧
        (Leg.read t (legPtrAt p1 idx)).rawBasis = 0) ∨
      ((Leg.read s (legPtrAt p1 idx)).active ≠ 0 ∧ t = s ∧
        (Leg.read s (legPtrAt p1 idx)).marketId = mid) := by
    rcases hCases with ⟨rfl, _⟩ | ⟨hA0, hFl, hR0, hP0, hL0⟩
    · exact Or.inr ⟨hAct, rfl, (hMidS hAct).2⟩
    · left
      refine ⟨hA0, ?_, hFl, hR0⟩
      unfold legEquityState
      rw [hHdr, hL0, hP0]
      simp
  exact ⟨hi, hAct, hP1, (hOth2 0 (by decide)).2.2.1, fun j hj => (hOth2 j hj).2.2.2,
    hMkt, hW.weaken fun _ hx => Or.inr (Or.inr (Or.inl hx)), hSpEq,
    fun hC2 => hC2.of_legs_eq (hOth2 0 (by decide)).2.1, hMidT, hOth1, hBranch⟩

/-- Helper: `settleAndRefreshLeg` preserves `InactiveLegsZeroPnl` on both portfolios. -/
theorem settle_quad_clean {d m p1 p2 : Ptr} (qf : QuadFrame d m p1 p2)
    {i cur sf : UInt64} {s t : SvmState} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p1 i)).active ≠ 0) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p1 i cur false s = .ok sf t) :
    (InactiveLegsZeroPnl s p1 → InactiveLegsZeroPnl t p1) ∧
    (InactiveLegsZeroPnl s p2 → InactiveLegsZeroPnl t p2) := by
  have hEq := settleAndRefreshLeg_equity qf.pfL hi hSp h
  have hAct' := (settleAndRefreshLeg_pres qf.pfL hi cur hAct hSp h).2.2.2.1
  have hOth2 := (settle_quad_equity qf hi hSp hAct h).2.2.2.2.1
  refine ⟨fun hC => ⟨fun j hj ha => ?_, fun j hj ha hr => ?_⟩, fun hC => hC.of_legs_eq hOth2⟩
  · by_cases hji : j = i
    · subst hji
      exact absurd (hAct'.symm.trans ha) hAct
    · rw [hEq.2.2.2.2.2.2.2 j hj hji] at ha ⊢
      exact hC.1 j hj ha
  · by_cases hji : j = i
    · subst hji
      rw [hEq.2.2.2.2.2.1]
      rw [hEq.2.2.2.2.2.2.1] at hr
      exact hC.2 j hj hAct hr
    · rw [hEq.2.2.2.2.2.2.2 j hj hji] at ha hr ⊢
      exact hC.2 j hj ha hr

theorem set_capital_legs_eq {p : Ptr} (vp : SpanValid p PflOff.size) {c : UInt64}
    {s t : SvmState} (h : PortfolioHeader.set_capital p c s = .ok () t) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  obtain ⟨_, hSw⟩ := storeU64_at_spec vp (by decide : PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat) h
  have hMemW : MemStackOr s t (inFieldSpans p [⟨PortfolioHeader.capitalOff, 8⟩]) := hSw
  intro j hj
  have hVLeg : SpanValid (legPtrAt p j) Leg.size := by
    rw [← legLayout_ptr]
    exact Specs.legLayout.elemSpan_valid vp hj
  apply Leg.read_eq_of_memStackOr hVLeg hMemW
  intro x hx hIn
  have hElem := Specs.legLayout.elemPtr_toNat vp hj
  rw [legLayout_ptr] at hElem
  have hCap := (vp.field_noWrap (by decide : PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat)).1
  rcases hIn with ⟨f, hf, hFx⟩
  have hFeq : f = ⟨PortfolioHeader.capitalOff, 8⟩ := List.mem_singleton.mp hf
  subst hFeq
  have hX1 := hx.1
  have hX2 := hFx.2
  rw [hElem] at hX1
  rw [hCap] at hX2
  have hHdr144 : Specs.legLayout.hdrSize = 144 := rfl
  have h88 : PortfolioHeader.capitalOff.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  dsimp only at hX2
  omega

theorem add_capital_legs_eq {p : Ptr} (vp : SpanValid p PflOff.size) {amt ret : UInt64}
    {s t : SvmState} (h : (PortfolioHeader.add_capital p amt) s = .ok ret t) :
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  unfold PortfolioHeader.add_capital addU64AtErr at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  unfold addU64At checkedAdd64 at h
  obtain ⟨_, s1, hG, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hG
  subst s1
  obtain ⟨_, s2, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hSum⟩ := SvmPeel.bind_require_ok hChk
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hSum
  subst s2
  obtain ⟨_, s3, hSet, hFin⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hFin
  exact set_capital_legs_eq vp hSet

theorem applyExecSpread_clean {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {qty execPrice : UInt64} {cl : Bool} {s s' : SvmState} (hSp : StackRoom s 48)
    (h : applyExecSpread m fL fS qty execPrice cl s = .ok () s') :
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt fL j) = Leg.read s (legPtrAt fL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt fS j) = Leg.read s (legPtrAt fS j)) := by
  have hXfer {pA pB : Ptr} (vA : SpanValid pA PflOff.size) (vB : SpanValid pB PflOff.size)
      (hd : spansDisjoint pA PflOff.size pB PflOff.size) {spr : UInt64} {u v : SvmState}
      (hx : (do let c ← PortfolioHeader.get_capital pA
                SolanaM.require (c >= spr) PErr.insufficientFunds
                PortfolioHeader.set_capital pA (c - spr)
                let _ ← PortfolioHeader.add_capital pB spr) u = .ok () v) :
      (∀ j : UInt64, j.toNat < 8 → Leg.read v (legPtrAt pA j) = Leg.read u (legPtrAt pA j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read v (legPtrAt pB j) = Leg.read u (legPtrAt pB j)) := by
    obtain ⟨_, s1, hG, hx⟩ := (bind_ok_iff ..).mp hx
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hG
    subst s1
    obtain ⟨_, hx⟩ := SvmPeel.bind_require_ok hx
    obtain ⟨_, s2, hSet, hx⟩ := (bind_ok_iff ..).mp hx
    obtain ⟨_, s3, hAdd, hFin⟩ := (bind_ok_iff ..).mp hx
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hFin
    have hA1 := set_capital_legs_eq vA hSet
    have hB1 := (equity_eq_of_memStackOr vB (i := 0) (by decide) (set_capital_equity vA hSet).2.2.1
      (fun _ hx => not_inSpan_of_spansDisjoint hd hx)).2.1
    have hB2 := add_capital_legs_eq vB hAdd
    have hA2 := (equity_eq_of_memStackOr vA (i := 0) (by decide) (add_capital_equity vB hAdd).2.2.1
      (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm hd) hx)).2.1
    exact ⟨fun j hj => (hA2 j hj).trans (hA1 j hj), fun j hj => (hB2 j hj).trans (hB1 j hj)⟩
  have hHi := hSp.2
  have hLo := hSp.1
  unfold applyExecSpread at h
  by_cases h0 : execPrice = 0
  · rw [ite_eq_left (beq_iff_eq.mpr h0)] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [ite_eq_right (fun hc => h0 (beq_iff_eq.mp hc))] at h
    obtain ⟨_, s1, hMk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hMk
    subst s1
    by_cases hEq : execPrice = s.readU64 (m + Market.markPriceOff)
    · rw [ite_eq_left (beq_iff_eq.mpr hEq)] at h
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [ite_eq_right (fun hc => hEq (beq_iff_eq.mp hc))] at h
      have hPre : ∃ spr sSp, MemStackOr s sSp (fun _ => False) ∧
          (if spr > 0 then
            if execPrice > s.readU64 (m + Market.markPriceOff) then do
              let cL ← PortfolioHeader.get_capital fL
              SolanaM.require (cL >= spr) PErr.insufficientFunds
              PortfolioHeader.set_capital fL (cL - spr)
              let _ ← PortfolioHeader.add_capital fS spr
            else do
              let cS ← PortfolioHeader.get_capital fS
              SolanaM.require (cS >= spr) PErr.insufficientFunds
              PortfolioHeader.set_capital fS (cS - spr)
              let _ ← PortfolioHeader.add_capital fL spr
          else pure ()) sSp = .ok () s' := by
        cases cl
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          svm_symexec h 8
          exact ⟨_, s₁, hframe.to_memStackOr hHi, h⟩
        · simp only [↓reduceIte] at h
          svm_symexec h 8
          exact ⟨_, s₂, hframe.to_memStackOr hHi, h⟩
      obtain ⟨spr, sSp, hM0, hTail⟩ := hPre
      have hL0 := (equity_eq_of_memStackOr qf.pfL.vp (i := 0) (by decide) hM0 (fun _ _ b => b)).2.1
      have hS0 := (equity_eq_of_memStackOr qf.pfS.vp (i := 0) (by decide) hM0 (fun _ _ b => b)).2.1
      by_cases hp : spr > 0
      · rw [ite_eq_left hp] at hTail
        by_cases hgt : execPrice > s.readU64 (m + Market.markPriceOff)
        · rw [ite_eq_left hgt] at hTail
          obtain ⟨hL1, hS1⟩ := hXfer qf.pfL.vp qf.pfS.vp qf.disjLS hTail
          exact ⟨fun j hj => (hL1 j hj).trans (hL0 j hj), fun j hj => (hS1 j hj).trans (hS0 j hj)⟩
        · rw [ite_eq_right hgt] at hTail
          obtain ⟨hS1, hL1⟩ := hXfer qf.pfS.vp qf.pfL.vp (spansDisjoint_symm qf.disjLS) hTail
          exact ⟨fun j hj => (hL1 j hj).trans (hL0 j hj), fun j hj => (hS1 j hj).trans (hS0 j hj)⟩
      · rw [ite_eq_right hp] at hTail
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hTail
        exact ⟨hL0, hS0⟩

#print axioms alloc_quad_equity
#print axioms freeLegIfEmpty_quad_equity
#print axioms applyExecSpread_clean
end Percolator.Verify.TypedOpenStepTradeM01

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeM01."
