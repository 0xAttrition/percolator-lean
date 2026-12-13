import Percolator.Verify.TypedRewardBurnStage
import Percolator.Verify.TypedRewardDbEntry
import Percolator.Verify.TypedRewardDbOp1Pres
import Percolator.Verify.TypedRewardDbOp2Pres
import Percolator.Verify.TypedRewardDbOp3Pres
import Percolator.Verify.TypedRewardDbOp4Pres

/-!
Capstone closure for Percolator Issue #130:
1. `completeRewardDbStep_preserves_inv`: every `CompleteRewardDbStep` preserves
   `CompleteRewardDbInv` with zero assumed premises.
2. `completeRewardDbTrace_preserves_inv`: arbitrary-length `CompleteRewardDbTrace` preserves
   `CompleteRewardDbInv`.
3. `completeRewardDbTrace_claimQuote_liveness`: trace-composed `ClaimQuote` liveness with zero
   `preserves` premise.
4. `completeRewardDbTrace_settleEpoch_liveness_spl_burn`: trace-composed `SettleEpoch` SPL-burn
   liveness with zero `preserves` or `staging` premise.
-/
namespace Percolator.Verify.TypedRewardBurnReachable

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardAccountDbLiveness
  (completeRewardDbTrace_preserves_inv_iff
   completeRewardDbTrace_claimQuote_liveness_of_step_preservation)
open Percolator.Verify.TypedRewardBurnPre
open Percolator.Verify.TypedRewardBurnStage
open Percolator.Verify.TypedRewardDbEntry
open Percolator.Verify.TypedRewardDbOp1Pres
open Percolator.Verify.TypedRewardDbOp2Pres
open Percolator.Verify.TypedRewardDbOp3Pres
open Percolator.Verify.TypedRewardDbOp4Pres

/-- Every step of the complete reward account-database transition relation preserves
`CompleteRewardDbInv`. -/
theorem completeRewardDbStep_preserves_inv {authPda : Pubkey}
    {L L' : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c)
    (step : CompleteRewardDbStep authPda L c L' d) :
    CompleteRewardDbInv authPda L' d := by
  cases step with
  | init unsigned opcode bound run =>
    exact False.elim (op0 ⟨inv, unsigned, opcode, bound, run⟩)
  | startEpoch epKey unsigned idle fresh epochMeta opcode bound run =>
    exact op1 ⟨inv, unsigned, opcode, bound, run⟩ epochMeta idle fresh
  | submitBid epKey rcKey unsigned active epochMeta receiptMeta opcode bound run =>
    exact op2 ⟨inv, unsigned, opcode, bound, run⟩ active epochMeta receiptMeta
  | settleEpoch epKey unsigned active epochMeta opcode bound run =>
    exact op3 ⟨inv, unsigned, opcode, bound, run⟩ active epochMeta
  | claimQuote epKey rcKey before after pre rest unsigned split epochMeta receiptMeta
      opcode bound run =>
    exact op4 ⟨inv, unsigned, opcode, bound, run⟩ split epochMeta receiptMeta
  | revert _ _ _ _ _ =>
    exact inv
  | slot next _ =>
    exact inv.slot next
  | donation increase =>
    exact completeRewardDb_donation_preserves_inv inv increase

/-- Every finite complete reward account-database trace preserves `CompleteRewardDbInv`. -/
theorem completeRewardDbTrace_preserves_inv {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : CompleteRewardDbTrace authPda L₀ c₀ L c) :
    CompleteRewardDbInv authPda L c :=
  (completeRewardDbTrace_preserves_inv_iff authPda).mpr
    (fun inv step => completeRewardDbStep_preserves_inv inv step) initial trace

/-- Trace-composed `ClaimQuote` liveness with zero assumed `preserves` premise. -/
theorem completeRewardDbTrace_claimQuote_liveness {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : CompleteRewardDbTrace authPda L₀ c₀ L c)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      tx.Succeeds L c (commitTx c tx.metas tx.signers post) ∧
      tx.execute L c = commitTx c tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L c) post :=
  completeRewardDbTrace_claimQuote_liveness_of_step_preservation
    (fun inv step => completeRewardDbStep_preserves_inv inv step)
    initial trace reads cfgMeta inputs

/-- Trace-composed `SettleEpoch` SPL-burn liveness with zero `preserves` or `staging` premise. -/
theorem completeRewardDbTrace_settleEpoch_liveness_spl_burn {a e : Pubkey}
    {K L : RewardDbLayout} {d c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView}
    (pre : BurnPre a e L c t v au m p y)
    (init : CompleteRewardDbInv a K d)
    (tr : CompleteRewardDbTrace a K d L c)
    (req : VerifiedSettleRequest (t.serialize L c) (v L.cfgKey) (v e) (v L.targetEscrowKey) m p)
    (j : DispatchAt ACC_MEM_LO (t.serialize L c) (v L.cfgKey) 3)
    (g : SettleGuards (t.serialize L c) j.n (v L.cfgKey) (v e) au (v L.targetEscrowKey) m p j.pid)
    (cs : (v L.cfgKey).nextCursor (t.serialize L c) = .ok (v e) (t.serialize L c) ∧
      (v e).nextCursor (t.serialize L c) = .ok au (t.serialize L c) ∧
      au.nextCursor (t.serialize L c) = .ok (v L.targetEscrowKey) (t.serialize L c) ∧
      (v L.targetEscrowKey).nextCursor (t.serialize L c) = .ok m (t.serialize L c) ∧
      m.nextCursor (t.serialize L c) = .ok p (t.serialize L c))
    (mode : (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.burnMode) = 0) :
    ∃ w, RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () w ∧
      SettlePost (v L.cfgKey) (v e) (v L.targetEscrowKey) m y (t.serialize L c) w := by
  have h := completeRewardDbTrace_preserves_inv init tr
  have core := complete_settleCore h pre.active pre.reads req
  obtain ⟨c1, c2, c3, c4, c5⟩ := cs
  exact settleEpoch_dispatch_spl_burn j.parse c1 c2 c3 c4 c5 g pre.geo core j.len j.op mode rfl
    (fun z room eq mt => stageBurn h pre ⟨room, eq, mt⟩)

end Percolator.Verify.TypedRewardBurnReachable

#print axioms Percolator.Verify.TypedRewardBurnReachable.completeRewardDbStep_preserves_inv
#print axioms Percolator.Verify.TypedRewardBurnReachable.completeRewardDbTrace_preserves_inv
#print axioms Percolator.Verify.TypedRewardBurnReachable.completeRewardDbTrace_claimQuote_liveness
#print axioms Percolator.Verify.TypedRewardBurnReachable.completeRewardDbTrace_settleEpoch_liveness_spl_burn
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardBurnReachable."
