/-
  Percolator.Verify.HygieneCheck
  **Build-Enforced Statement-Hygiene & Axiom Audit (`LeanSVM.Verify.Hygiene.auditNamespace`)**:

  Imported by the root `Percolator.lean` target so EVERY `lake build` automatically scans
  ALL theorems in `Percolator.Verify.*` and FAILS the build if ANY theorem introduces:
    - an unused or unconstrained existential binder (`∃ x, ...`), OR
    - any axiom outside `[propext, Classical.choice, Quot.sound]`.
-/
import Percolator.Verify.Composition
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.HygieneCheck

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.")

end Percolator.Verify.HygieneCheck
