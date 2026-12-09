/-
  Percolator.Verify.TypedComposition

  Top-level UNCONDITIONAL composition over the compiled Typed-DSL Solana program
  `Percolator.Core.dispatch` (`Percolator.Core.entrypoint`):

    - `tradeOpsPres (w : TypedWorld) : TradeOpsPres w` (all 6/6 TradeAndLiqOps handlers)
    - `waveHandlers (w : TypedWorld) : WaveHandlers w` (all 21/21 live handlers — ZERO hypotheses!)
    - `programAgaveTrace_preserves_globalInv` (unconditional `ProgramAgaveTrace` invariant + frozen authorities and market rules)
    - `typedChainTrace_preserves_globalInv` (unconditional `TypedChainTrace` invariant + frozen authorities and market rules)
    - `vault_never_insolvent` (unconditional 5-bucket conservation `C + I + R + F + B = V ≤ S` & monotone surplus)
    - `no_unauthorized_outflow` (unconditional: SPL vault drops only on Ops 7, 9, 12, 21, 25)
    - `bounty_not_claimable` (unconditional closed telescoping ledger: `unauthorisedOut = 0` and
        `authorisedOut + V_N ≤ inflow + V_0`, zero undischarged handler premises!)
    - `op23_h2b_im_enforced` (compiled `Op 23` per-opening-leg intermediate IM across mode 0 & mode 4)

  Pure Lean 4 kernel ONLY (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedProofBAndD
import Percolator.Verify.TypedOutageExit

namespace Percolator.Verify.TypedComposition

open LeanSVM LeanSVM.Verify
open Percolator.Verify.TypedChainComposition

/-- All 6/6 `Percolator.Core.TradeAndLiqOps` handler obligations, discharged unconditionally. -/
theorem tradeOpsPres (w : TypedWorld) : TradeOpsPres w :=
  { refreshLeg := TypedTradeWire1.handleRefreshLeg_pres w
    trade := TypedTradeWire3.handleTrade_pres w
    liquidate := TypedTradeWire2.handleLiquidate_pres w
    clearDeadLeg := TypedTradeWire1.handleClearDeadLeg_pres w
    claimResolved := TypedTradeWire1.handleClaimResolved_pres w
    tradeWithMatcher := TypedTradeWire3.handleTradeWithMatcher_pres w }

/-- **All 21/21 compiled `Percolator.Core` handler obligations**, discharged unconditionally
    for every `TypedWorld w` (zero extra hypotheses, native/non-native & delegated/non-delegated SPL). -/
theorem waveHandlers (w : TypedWorld) : WaveHandlers w :=
  { simple := TypedSimpleWire.simpleOpsPres w
    vault := TypedVaultWire.vaultOpsPres w
    trade := tradeOpsPres w }

/-- **Unconditional master `ProgramAgaveTrace` preservation** directly over the compiled
    `Percolator.Core.dispatch`: global 5-bucket conservation, SPL vault backing, market/portfolio
    invariants (`MktGlobalInv`, `PflMmExact`), and immutability of the authority keys and market rules hold across every trace. -/
theorem programAgaveTrace_preserves_globalInv (w : TypedWorld) {c0 cN : AccountDb}
    (tr : ProgramAgaveTrace w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN :=
  TypedChainComposition.programAgaveTrace_preserves_globalInv (waveHandlers w) tr h0

/-- **Unconditional `TypedChainTrace` preservation** with full per-step log facts. -/
theorem typedChainTrace_preserves_globalInv (w : TypedWorld) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.Frozen c0 cN :=
  TypedChainComposition.typedChainTrace_preserves_globalInv (waveHandlers w) tr h0

/-- **Unconditional vault solvency** over every `TypedChainTrace` on compiled `Percolator.Core.dispatch`:
    `C + I + R + F + B = V ≤ SPL vault balance` and the surplus `S - V` never decreases. -/
theorem vault_never_insolvent (w : TypedWorld) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 :=
  TypedChainComposition.typedChainTrace_vault_never_insolvent (waveHandlers w) tr h0

/-- **Unconditional no-unauthorized-outflow** over every `TypedChainTrace` on compiled
    `Percolator.Core.dispatch`: the SPL vault balance drops only on live opcodes `7, 9, 12, 21, 25`. -/
theorem no_unauthorized_outflow (w : TypedWorld) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
      ∃ o : LiveOp, r.kind = .live o ∧
        (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) :=
  TypedChainComposition.typedChainTrace_no_unauthorized_outflow (waveHandlers w) tr h0

/-- **Unconditional `bounty_not_claimable`** over every `TypedChainTrace` on compiled
    `Percolator.Core.dispatch`:
    * `w.Inv cN`, `C + I + R + F + B = V ≤ SPL vault`;
    * exact SPL telescoping `S_N + authorisedOut + unauthorisedOut = S_0 + inflow`;
    * `unauthorisedOut = 0`;
    * `authorisedOut + V_N ≤ inflow + V_0` (and from empty genesis `V_0 = 0`,
      `authorisedOut + liabilities_N ≤ inflow`). -/
theorem bounty_not_claimable (w : TypedWorld) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum =
      w.splBal c0 + (log.map w.recIn).sum ∧
    (log.map w.recUnauth).sum = 0 ∧
    (log.map w.recAuth).sum + w.vaultBal cN ≤ (log.map w.recIn).sum + w.vaultBal c0 ∧
    (w.vaultBal c0 = 0 → (log.map w.recAuth).sum + w.liabilities cN ≤ (log.map w.recIn).sum) :=
  TypedChainComposition.typedChainTrace_bounty_not_claimable (waveHandlers w) tr h0

/-- **Unconditional `ProgramAgaveTrace` vault solvency & frozen authorities and market rules** directly from a raw
    Agave execution trace (converting via `TypedChainTrace.of_programAgaveTrace`). -/
theorem programAgaveTrace_vault_never_insolvent (w : TypedWorld) {c0 cN : AccountDb}
    (tr : ProgramAgaveTrace w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN ∧
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 := by
  obtain ⟨_, htr⟩ := TypedChainTrace.of_programAgaveTrace tr
  have h1 := typedChainTrace_preserves_globalInv w htr h0
  have h2 := vault_never_insolvent w htr h0
  exact ⟨h1.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

#print axioms waveHandlers
#print axioms programAgaveTrace_preserves_globalInv
#print axioms vault_never_insolvent
#print axioms no_unauthorized_outflow
#print axioms bounty_not_claimable
#print axioms programAgaveTrace_vault_never_insolvent

end Percolator.Verify.TypedComposition
