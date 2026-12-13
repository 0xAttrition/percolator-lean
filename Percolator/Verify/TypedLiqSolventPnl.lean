/-
  Solvent-settlement zero pending PnL derivation for Issue #129.
  Proves directly from `SolventSettlementResources` and `settleAndRefreshLeg`
  that any zero-shortfall settlement leaves `posPnl = 0` on the settled leg.
-/
import Percolator.Verify.TypedLiqMultiLegComplete
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSolventPnl

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegComplete

/-- Any zero-shortfall `settleAndRefreshLeg` under `SolventSettlementResources` leaves
`posPnl = 0` on the target leg, discharging the `TakeoverResources.pnl` requirement. -/
theorem solvent_pnl_zero {x : Ptr} {s t : SvmState} (w : Mode1MtmWire x s)
    (r : SolventSettlementResources w.D w.M w.H w.L)
    (zero : legShortfallNat w.H w.L w.M = 0)
    (run : settleAndRefreshLeg w.d w.m w.p w.i w.slot false w.sIn = .ok 0 t) :
    (Leg.read t (legPtrAt w.p w.i)).posPnl = 0 := by
  have room : StackRoom w.sIn 56 := w.room.mono (by omega)
  by_cases lossLe : Percolator.Verify.TypedLiqMultiLegExists.legLossNat w.L w.M ≤ w.L.posPnl.toNat
  · obtain ⟨t', nM, nI, run', _, _, ct, _, _⟩ :=
      settle_general_exists w.frame w.idx w.slot w.reads room
        r.side r.risk r.active r.syncFits lossLe r.posLeTot r.totWinPool
        r.totLossPool r.pnlWinFit r.pnlMidRes r.gainCapFit r.gainDexCapFit
    have hEq := run.symm.trans run'
    injection hEq with _ ht
    subst ht
    rw [ct.rl]
    rfl
  · have losing : Percolator.Verify.TypedGeneralLiveness.kSideOf w.L w.M < w.L.entryK := by
      by_cases hk : Percolator.Verify.TypedGeneralLiveness.kSideOf w.L w.M < w.L.entryK
      · exact hk
      · have z : Percolator.Verify.TypedLiqMultiLegExists.legLossNat w.L w.M = 0 := by
          rw [Percolator.Verify.TypedLiqMultiLegExists.legLossNat, ite_eq_right hk]
        exact False.elim (lossLe (z ▸ Nat.zero_le _))
    have solvent : Percolator.Verify.TypedLiqMultiLegExists.legLossNat w.L w.M ≤
        w.L.posPnl.toNat + w.H.capital.toNat + w.L.lockedMm.toNat := by
      unfold legShortfallNat at zero
      omega
    obtain ⟨t', D', M', H', L', run', ct, _, _, hPnl, _, _, _⟩ :=
      Percolator.Verify.TypedLiqMultiLegComplete.settle_solvent_loss_exists
        w.frame w.idx w.slot w.reads room
        r.side r.risk r.active losing solvent r.posLeTot r.lockLe r.debitLe
        r.insFit r.totalInsFit r.poolFit r.resFit r.fits r.totPool r.pnlTot
        r.pnlPool r.pnlRes r.capFit r.dexCapFit
    have hEq := run.symm.trans run'
    injection hEq with _ ht
    subst ht
    rw [ct.rl]
    exact hPnl

end Percolator.Verify.TypedLiqSolventPnl

#print axioms Percolator.Verify.TypedLiqSolventPnl.solvent_pnl_zero
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSolventPnl."
