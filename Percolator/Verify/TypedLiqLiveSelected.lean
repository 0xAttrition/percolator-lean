/-
  Live post-settlement selected-target liquidation theorem for Issue #143.
  Keys target eligibility directly to the live breach at the current mark (`0 < legShortfallNat`
  or settled equity `< newMarginNat`), without requiring stored `Underfunded` or stored
  `equity < cachedMm`.
-/
import Percolator.Verify.TypedLiqSelected
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqLiveSelected

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedLiqMultiLegMode1 Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegComplete Percolator.Verify.TypedLiqSolventPnl
open Percolator.Verify.TypedLiqSelected

/-- Exact live post-settlement liquidation trigger at the current mark `M`:
either a positive settlement shortfall (`0 < legShortfallNat H L M`), or the settled
equity falls strictly below the refreshed maintenance margin `newMarginNat L M M.mmBps`. -/
def LiveBreach (H : PortfolioHeader) (L : Leg) (M : Market) : Prop :=
  0 < legShortfallNat H L M ∨
    H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M <
      newMarginNat L M M.mmBps + legLossNat L M

/-- Selected live target leg `i` at mark `M`: coherent portfolio, valid open leg, positive
cached maintenance margin (for strict `totalMm` decrease), and a live breach at `M`.
Does NOT require stored `Underfunded` or stored `equity < cachedMm`. -/
structure LiveTarget (u : SvmState) (p : Ptr) (i : UInt64) (M : Market) : Prop where
  coherent : PortfolioMarginCoherent u p
  idx : i.toNat < 8
  openLeg : legIsOpen (Leg.read u (legPtrAt p i)) = true
  cachedPositive : 0 < (Leg.read u (legPtrAt p i)).cachedMm.toNat
  breach : LiveBreach (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M

/-- Selected-target execution resources keyed only to the live shortfall split (no `targetMtm`). -/
structure LiveSelectedResources (input : Ptr) (s sIn : SvmState) (p : Ptr) (i : UInt64)
    (M : Market) (H : PortfolioHeader) (L : Leg) where
  mode0 : 0 < legShortfallNat H L M →
    Nonempty {h : TypedLiqMultiLegComplete.MultiLegMode0Conditions input s //
      activeLegCount h.sIn p = activeLegCount sIn p ∧ AccountView.dataPtr h.victim = p ∧
      h.i = i ∧ h.M = M ∧ h.H = H ∧ h.L = L}
  mode1 : legShortfallNat H L M = 0 →
    Nonempty {h : Mode1MtmConditionsNoPnl input s //
      h.wire.sIn = sIn ∧ h.wire.p = p ∧ h.wire.i = i ∧
      h.wire.M = M ∧ h.wire.H = H ∧ h.wire.L = L}

/-- Any leg satisfying the sufficient issue condition (`0 < legShortfallNat ∨ eq + gain < newMm`)
satisfies `LiveBreach`. -/
theorem live_breach_of_issue_cond {H : PortfolioHeader} {L : Leg} {M : Market}
    (h : 0 < legShortfallNat H L M ∨
      H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M <
        newMarginNat L M M.mmBps) :
    LiveBreach H L M := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem live_zero_target {H : PortfolioHeader} {L : Leg} {M : Market}
    (breach : LiveBreach H L M) (zero : legShortfallNat H L M = 0) :
    H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat + legGainNat L M <
      newMarginNat L M M.mmBps + legLossNat L M := by
  rcases breach with pos | lt
  · omega
  · exact lt

theorem live_mode0_progress {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (positive : 0 < legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M)
    (r : LiveSelectedResources x s u p i M (PortfolioHeader.read u p)
      (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M := by
  obtain ⟨⟨h, hs, hp, idx, hm, hh, hl⟩⟩ := r.mode0 positive
  obtain ⟨t, -, run, post⟩ := TypedLiqMultiLegComplete.multiLeg_mode0_constructive h
  obtain ⟨-, -, count, -, -, -, mm, -, raw, -⟩ := post
  refine ⟨0, t, Or.inl ⟨rfl, positive⟩, run, ?_⟩
  have drop : activeLegCount t (AccountView.dataPtr h.victim) <
      activeLegCount h.sIn (AccountView.dataPtr h.victim) := by omega
  rw [hp, hs] at drop
  simpa only [hp, idx, hh, hl] using And.intro raw (And.intro mm drop)

theorem live_mode1_progress {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (tgt : LiveTarget u p i M)
    (zero : legShortfallNat (PortfolioHeader.read u p) (Leg.read u (legPtrAt p i)) M = 0)
    (r : LiveSelectedResources x s u p i M (PortfolioHeader.read u p)
      (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M := by
  obtain ⟨⟨h, hs, hp, hi, hm, hh, hl⟩⟩ := r.mode1 zero
  have cachedPos : 0 < (Leg.read u (legPtrAt p i)).cachedMm.toNat := by
    have := tgt.cachedPositive
    simpa only [hl] using this
  have bundle : TargetBreach h.wire.sIn h.wire.p h.wire.i h.wire.M h.wire.H h.wire.L := by
    rw [hs, hp, hi, hm, hh, hl]
    exact ⟨tgt.coherent, rfl, rfl, cachedPos, live_zero_target tgt.breach zero⟩
  have hz : legShortfallNat h.wire.H h.wire.L h.wire.M = 0 := by
    simpa only [hh, hl, hm] using zero
  obtain ⟨t, run, raw, mm, count⟩ :=
    TypedLiqMultiLegComplete.multiLeg_mode1_mtm_constructive (h.withPnl hz) bundle hz
  change (Leg.read t (legPtrAt h.wire.p h.wire.i)).rawBasis.toNat < h.wire.L.rawBasis.toNat at raw
  change (PortfolioHeader.read t h.wire.p).totalMm.toNat < h.wire.H.totalMm.toNat at mm
  change activeLegCount t h.wire.p < activeLegCount h.wire.sIn h.wire.p at count
  refine ⟨1, t, Or.inr ⟨rfl, zero⟩, run, ?_⟩
  simpa only [hs, hp, hi, hh, hl] using And.intro raw (And.intro mm count)

/-- Selected-target liquidation completeness keyed to the live post-settlement breach at `M`.
Requires neither `PortfolioSynced` nor stored `Underfunded` (`equity < cachedMm`). -/
theorem liquidate_selected_live {x p : Ptr} {s u : SvmState} {i : UInt64} {M : Market}
    (tgt : LiveTarget u p i M)
    (r : LiveSelectedResources x s u p i M (PortfolioHeader.read u p)
      (Leg.read u (legPtrAt p i))) :
    Progress x s u p i M := by
  by_cases positive : 0 < legShortfallNat (PortfolioHeader.read u p)
      (Leg.read u (legPtrAt p i)) M
  · exact live_mode0_progress positive r
  · exact live_mode1_progress tgt (by omega) r

/-- Existential wrapper: whenever any coherent portfolio has an open leg with a live breach
at mark `M` and selected-target resources, real `Core.dispatch` achieves strict progress. -/
theorem liquidate_exists_live {p : Ptr} {u : SvmState}
    (hSel : ∃ (i : UInt64) (x : Ptr) (s : SvmState) (M : Market),
      LiveTarget u p i M ∧
      Nonempty (LiveSelectedResources x s u p i M (PortfolioHeader.read u p)
        (Leg.read u (legPtrAt p i)))) :
    ∃ (i : UInt64) (x : Ptr) (s : SvmState) (M : Market),
      i.toNat < 8 ∧ Progress x s u p i M := by
  obtain ⟨i, x, s, M, tgt, ⟨r⟩⟩ := hSel
  exact ⟨i, x, s, M, tgt.idx, liquidate_selected_live tgt r⟩

end Percolator.Verify.TypedLiqLiveSelected

#print axioms Percolator.Verify.TypedLiqLiveSelected.live_breach_of_issue_cond
#print axioms Percolator.Verify.TypedLiqLiveSelected.liquidate_selected_live
#print axioms Percolator.Verify.TypedLiqLiveSelected.liquidate_exists_live
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqLiveSelected."
