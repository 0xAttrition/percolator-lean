import Percolator.Verify.TypedRewardBurnReachable
import Percolator.Verify.TypedRewardSinkStage

/-!
Capstone closure for Percolator Issue #147:
`completeRewardDbTrace_settleEpoch_liveness_wsol_sink` proves trace-composed `SettleEpoch`
liveness in native wSOL sink mode (`burnMode ≠ 0`) over `CompleteRewardDbTrace` with zero
assumed `preserves`, `staging`, `NativeSyscallStage`, `SinkCpiInput`, or escrow-backing premises:
the escrow token debit (`amount ≤ escrowBal`), native lamport debit (`amount ≤ escrowLamports`),
and sink balance/lamport headroom bounds are all derived directly from `CompleteRewardDbInv`.
-/
namespace Percolator.Verify.TypedRewardSinkReachable

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardBurnPre
open Percolator.Verify.TypedRewardDbEntry
open Percolator.Verify.TypedRewardBurnReachable
open Percolator.Verify.TypedRewardSinkPre
open Percolator.Verify.TypedRewardSinkStage

/-- Trace-composed `SettleEpoch` native wSOL sink liveness (`burnMode ≠ 0`) over
`CompleteRewardDbTrace`, with zero assumed `preserves`, `staging`, or escrow-backing premises. -/
theorem completeRewardDbTrace_settleEpoch_liveness_wsol_sink {a e : Pubkey}
    {K L : RewardDbLayout} {d c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView}
    (pre : SinkPre a e L c t v au m p y)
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
    (n7 : (j.n ≥ 7) = true)
    (positive : 0 < ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)).toNat)
    (mode : (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.burnMode) ≠ 0)
    (native : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 109) ≠ 0) :
    ∃ w, RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () w ∧
      SettlePostNative (v L.cfgKey) (v e) (v L.targetEscrowKey) m y (t.serialize L c) w := by
  have h := completeRewardDbTrace_preserves_inv init tr
  have core := complete_settleCore h pre.active pre.reads req
  obtain ⟨c1, c2, c3, c4, c5⟩ := cs
  exact settleEpoch_dispatch_wsol_sink j.parse c1 c2 c3 c4 c5 g pre.geo core j.len j.op
    positive mode native rfl (fun z room eq mt => stageSink h pre ⟨room, eq, mt⟩ n7 native)

end Percolator.Verify.TypedRewardSinkReachable

#print axioms Percolator.Verify.TypedRewardSinkReachable.completeRewardDbTrace_settleEpoch_liveness_wsol_sink
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkReachable."
