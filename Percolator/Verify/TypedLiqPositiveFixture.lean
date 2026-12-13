/- Positive free capital and two underfunded legs on distinct markets for Issue #129. -/
import Percolator.Verify.TypedLiqSelected
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqPositiveFixture

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqMultiLegComplete
open Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqSelected

abbrev p0 : Ptr := CoverageWitness.p0

/-- Move one unit of target lock into free capital, preserving total equity and coherence. -/
def positiveCapTwo : SvmState :=
  ((CoverageWitness.twoUnderfunded.writeU64 (p0 + PflOff.capital) 1).writeU64
    (p0 + PflOff.totalLockedMm) 99).writeU64 (legPtrAt p0 0 + LegOff.lockedMm) 49

abbrev M0 : Market := Market.read positiveCapTwo CoverageWitness.m0

theorem positiveCapTwo_coherent : PortfolioMarginCoherent positiveCapTwo p0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PflMmExactRead
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj
    rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem positiveCapTwo_capital_pos : 0 < (PortfolioHeader.read positiveCapTwo p0).capital.toNat := by
  decide +kernel

theorem positiveCapTwo_balances :
    (PortfolioHeader.read positiveCapTwo p0).capital = 1 ∧
    (PortfolioHeader.read positiveCapTwo p0).totalLockedMm = 99 ∧
    (Leg.read positiveCapTwo (legPtrAt p0 0)).lockedMm = 49 ∧
    (Leg.read positiveCapTwo (legPtrAt p0 1)).lockedMm = 50 ∧
    portfolioEquityNat positiveCapTwo p0 = 100 ∧ portfolioMmNat positiveCapTwo p0 = 200 ∧
    legShortfallNat (PortfolioHeader.read positiveCapTwo p0)
      (Leg.read positiveCapTwo (legPtrAt p0 0)) M0 = 950 := by
  decide +kernel

theorem positiveCapTwo_two_underfunded :
    legIsOpen (Leg.read positiveCapTwo (legPtrAt p0 0)) = true ∧
    legIsOpen (Leg.read positiveCapTwo (legPtrAt p0 1)) = true ∧
    (Leg.read positiveCapTwo (legPtrAt p0 0)).marketId = 1 ∧
    (Leg.read positiveCapTwo (legPtrAt p0 1)).marketId = 2 ∧
    (Leg.read positiveCapTwo (legPtrAt p0 0)).marketId ≠
      (Leg.read positiveCapTwo (legPtrAt p0 1)).marketId ∧
    Underfunded positiveCapTwo p0 0 ∧ Underfunded positiveCapTwo p0 1 := by
  unfold Underfunded
  decide +kernel

theorem positiveCapTwo_not_synced : ¬ PortfolioSynced positiveCapTwo p0 := by
  intro synced
  rcases synced with zero | locked
  · have positive := positiveCapTwo_capital_pos
    rw [zero] at positive
    contradiction
  · have bound := locked 0 (by decide) (by decide +kernel)
    have contrary : ¬ (Leg.read positiveCapTwo (legPtrAt p0 0)).cachedMm ≤
        (Leg.read positiveCapTwo (legPtrAt p0 0)).lockedMm := by decide +kernel
    exact contrary bound

end Percolator.Verify.TypedLiqPositiveFixture

#print axioms Percolator.Verify.TypedLiqPositiveFixture.positiveCapTwo_coherent
#print axioms Percolator.Verify.TypedLiqPositiveFixture.positiveCapTwo_capital_pos
#print axioms Percolator.Verify.TypedLiqPositiveFixture.positiveCapTwo_two_underfunded
#print axioms Percolator.Verify.TypedLiqPositiveFixture.positiveCapTwo_not_synced
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqPositiveFixture."
