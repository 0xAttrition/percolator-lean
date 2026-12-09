/-
  Percolator.Verify.HygieneCheck
  **Build-Enforced Statement-Hygiene & Axiom Audit (`LeanSVM.Verify.Hygiene.auditNamespace`)**:

  Imported by the root `Percolator.lean` target so EVERY `lake build` automatically scans
  ALL theorems in `Percolator.Verify.*` and FAILS the build if ANY theorem introduces:
    - an unused or unconstrained existential binder (`∃ x, ...`), OR
    - any axiom outside `[propext, Classical.choice, Quot.sound]`.
-/
import Percolator.Verify.Composition
import Percolator.Verify.CoreKernelClose
import Percolator.Verify.SvmProofKit
import Percolator.Verify.Op23SetupKit
import Percolator.Verify.ProofA_ExactRules
import Percolator.Verify.ProofB_MarketIsolation
import Percolator.Verify.ProofC_WindDownLiveness
import Percolator.Verify.ProofC_Op12Liquidate
import Percolator.Verify.Op23LegCoherent
import Percolator.Verify.CrossMarginWindDown
import Percolator.Verify.WindDownReachabilityFinal
import Percolator.Verify.ConstructiveOutageExit
import Percolator.Verify.ProofD_CalleeLinkedModules
import Percolator.Verify.ProofDChainTrace
import Percolator.Verify.PnlSolventDispatch
import Percolator.Verify.KeeperCadenceBridge
import Percolator.Verify.ResolveToWithdrawBridge
import Percolator.Verify.T11InsLateFloor
import Percolator.Verify.T12TriggerPrice
import Percolator.Verify.Op12AntiSelective
import Percolator.Verify.CoreAuditIndex
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.HygieneCheck

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."
  LeanSVM.Verify.Hygiene.auditRecordLinkageMulti ``Percolator.Verify.Spec.SettleRecord
    [``Percolator.Verify.Spec.SettleRecord.valid, ``Percolator.Verify.Spec.SettleRecord.linkedToChain]
  LeanSVM.Verify.Hygiene.auditRecordLinkageMulti ``Percolator.Verify.Spec.CompiledLiqTriggerAndFee
    [``Percolator.Verify.Spec.CompiledLiqTriggerAndFee.valid, ``Percolator.Verify.Spec.CompiledLiqTriggerAndFee.linkedToChain]
  LeanSVM.Verify.Hygiene.auditRecordLinkage ``Percolator.Verify.Spec.MktValueEvent
    ``Percolator.Verify.Spec.MktValueEvent.valid [`mktKey, `effRemoved]
  LeanSVM.Verify.Hygiene.auditRecordLinkage ``Percolator.Verify.Spec.MatcherTradeLeg
    ``Percolator.Verify.Spec.MatcherTradeLeg.valid

#print axioms Percolator.Verify.Op12AntiSelective.checkAllLegsFreshLoop_ok_all_active_legs_fresh
#print axioms Percolator.Verify.Op12AntiSelective.op12_anti_selective_liquidation_all_legs_fresh
#print axioms Percolator.Verify.Op12AntiSelective.op12_rejects_stale_active_sibling_leg

end Percolator.Verify.HygieneCheck
