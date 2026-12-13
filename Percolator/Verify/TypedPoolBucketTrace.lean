import Percolator.Verify.TypedPoolBucketVault
import Percolator.Verify.TypedPoolBucketSimple
import Percolator.Verify.TypedPoolBucketT1
import Percolator.Verify.TypedPoolBucketT2
import Percolator.Verify.TypedPoolBucketT3
import Percolator.Verify.TypedPoolBucketT4

/-!
# Per-Bucket (`insurance` / `buffer`) Sum Conservation Along Agave Traces (Issue #136)

All 21 live Core ops unconditionally preserve `PoolBucketSum kind` for both insurance (`kind = 0`,
`∑ m.insurance = d.totalInsurance`) and buffer (`kind ≠ 0`, `∑ m.buffer = d.totalBuffer`):
* `live_op_preserves_poolBucketSum` dispatches every `LiveOp` to its handler theorem,
* lifted through `TypedChainStep`, `Core.dispatch`, `ProgramAgaveStep`, and `VaultScopedTrace`,
* `programAgaveTrace_poolBucketSum_from_genesis` establishes `PoolBucketSum kind` from a clean
  `InitDex` genesis along any vault-scoped Agave trace.
-/

namespace Percolator.Verify.TypedPoolBucketTrace

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedGenesisNonFlatBacking TypedPoolBucketBase

/-- All 21 live opcodes preserve `PoolBucketSum kind`. -/
theorem live_op_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey := by
  cases o
  all_goals first
    | (refine TypedPoolBucketVault.vault_preserves_poolBucketSum ?_ inv sums bounds policy h22 run
       decide)
    | (refine TypedPoolBucketSimple.simple_preserves_poolBucketSum ?_ inv sums bounds policy h22 run
       decide)
    | (refine TypedPoolBucketT1.trade1_preserves_poolBucketSum ?_ inv sums bounds policy run
       decide)
    | exact TypedPoolBucketT2.liquidate_preserves_poolBucketSum bounds inv sums policy h22 signer scope run
    | exact TypedPoolBucketT3.trade_preserves_poolBucketSum w inv bounds run sums
    | exact TypedPoolBucketT4.tradeWithMatcher_preserves_poolBucketSum w inv bounds policy sums run

theorem typedChainStep_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey) : PoolBucketSum kind w.progId c' w.dexKey := by
  cases step with
  | tick hAccts => exact PoolBucketSum.of_accts_eq sums hAccts
  | external ext hNe hExt => exact PoolBucketSum.of_external sums inv hNe hExt
  | failed => exact sums
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign hRun hScope =>
    exact live_op_preserves_poolBucketSum inv sums hB hPol h22 hSign hScope hRun

theorem core_dispatch_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey) :
    PoolBucketSum kind w.progId
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) w.dexKey :=
  (typed_of_exec w bounds policy h22 signer scope).elim fun _ step =>
    typedChainStep_preserves_poolBucketSum step inv sums

theorem agaveStep_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h)
    (inv : w.Inv c) (sums : PoolBucketSum kind w.progId c w.dexKey) :
    PoolBucketSum kind w.progId c' w.dexKey :=
  scope.typed.elim fun _ step => typedChainStep_preserves_poolBucketSum step inv sums

theorem programAgaveTrace_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (sums : PoolBucketSum kind w.progId c0 w.dexKey) :
    PoolBucketSum kind w.progId cN w.dexKey := by
  induction scope with
  | refl => exact sums
  | step pre sc ih =>
    exact agaveStep_preserves_poolBucketSum sc
      (TypedComposition.programAgaveTrace_preserves_globalInv w pre h0).1 ih

/-- Unconditional genesis-to-trace per-bucket sum (`kind = 0`: insurance, `kind ≠ 0`: buffer). -/
theorem programAgaveTrace_poolBucketSum_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey} (kind : UInt8)
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    PoolBucketSum kind w.progId cN w.dexKey :=
  have start := TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis step
  programAgaveTrace_preserves_poolBucketSum scope start.1
    (PoolBucketSum.of_initDex_genesis w kind genesis step)

#print axioms live_op_preserves_poolBucketSum
#print axioms programAgaveTrace_poolBucketSum_from_genesis

end Percolator.Verify.TypedPoolBucketTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketTrace."
