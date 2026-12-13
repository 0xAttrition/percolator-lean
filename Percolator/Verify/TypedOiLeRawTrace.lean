import Percolator.Verify.TypedOiLeRawVault
import Percolator.Verify.TypedOiLeRawSimple
import Percolator.Verify.TypedOiLeRawT1
import Percolator.Verify.TypedOiLeRawT2
import Percolator.Verify.TypedOiLeRawT3
import Percolator.Verify.TypedOiLeRawT4

/-!
# `oi ≤ rawBasis` and `RawOi` Trace Invariant from Genesis (Issue #135)

All 21 live Core ops preserve `AllMarketsOiLeRaw`:
`M.oiLong.toNat ≤ M.rawBasisLong.toNat ∧ M.oiShort.toNat ≤ M.rawBasisShort.toNat`
for every live market belonging to `w.dexKey`. In particular, this directly derives
`RawOi M` (`(M.rawBasisLong = 0 → M.oiLong = 0) ∧ (M.rawBasisShort = 0 → M.oiShort = 0)`)
from clean `InitDex` genesis along any vault-scoped Agave trace.
-/

namespace Percolator.Verify.TypedOiLeRawTrace

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedOiLeRawBase

/-- All 21 live opcodes preserve `AllMarketsOiLeRaw`. -/
theorem live_op_preserves_oiLeRaw {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) := by
  cases o
  all_goals first
    | (refine TypedOiLeRawVault.vault_preserves_oiLeRaw ?_ h bounds policy h22 run
       decide)
    | (refine TypedOiLeRawSimple.simple_preserves_oiLeRaw ?_ h bounds policy h22 run
       decide)
    | (refine TypedOiLeRawT1.trade1_preserves_oiLeRaw ?_ h bounds run
       decide)
    | exact TypedOiLeRawT2.liquidate_preserves_oiLeRaw bounds inv h policy h22 signer scope run
    | exact TypedOiLeRawT3.trade_preserves_oiLeRaw w bounds run h
    | exact TypedOiLeRawT4.tradeWithMatcher_preserves_oiLeRaw w bounds policy h run

theorem typedChainStep_preserves_oiLeRaw {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c) : AllMarketsOiLeRaw w.progId w.dexKey c' := by
  cases step with
  | tick hAccts => exact AllMarketsOiLeRaw.of_accts_eq h hAccts
  | external ext hNe hExt => exact AllMarketsOiLeRaw.of_external h hNe hExt
  | failed => exact h
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign hRun hScope =>
    exact live_op_preserves_oiLeRaw inv h hB hPol h22 hSign hScope hRun

theorem core_dispatch_preserves_oiLeRaw {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c) :
    AllMarketsOiLeRaw w.progId w.dexKey
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) :=
  (typed_of_exec w bounds policy h22 signer scope).elim fun _ step =>
    typedChainStep_preserves_oiLeRaw step inv h

theorem agaveStep_preserves_oiLeRaw {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h)
    (inv : w.Inv c) (hOi : AllMarketsOiLeRaw w.progId w.dexKey c) :
    AllMarketsOiLeRaw w.progId w.dexKey c' :=
  scope.typed.elim fun _ step => typedChainStep_preserves_oiLeRaw step inv hOi

theorem programAgaveTrace_preserves_oiLeRaw {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (hOi : AllMarketsOiLeRaw w.progId w.dexKey c0) :
    AllMarketsOiLeRaw w.progId w.dexKey cN := by
  induction scope with
  | refl => exact hOi
  | step pre sc ih =>
    exact agaveStep_preserves_oiLeRaw sc
      (TypedComposition.programAgaveTrace_preserves_globalInv w pre h0).1 ih

/-- Every live market on a genesis-reachable Agave trace satisfies `oi ≤ rawBasis` on both sides. -/
theorem programAgaveTrace_oiLeRaw_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    AllMarketsOiLeRaw w.progId w.dexKey cN :=
  have start := TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis step
  programAgaveTrace_preserves_oiLeRaw scope start.1
    (AllMarketsOiLeRaw.of_initDex_genesis w genesis step)

/-- Corollary: `RawOi` (`rawBasis = 0 → oi = 0`) holds for every live market reachable from genesis. -/
theorem programAgaveTrace_rawOi_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    {k : Pubkey} {a : ChainAcct} (hm : MarketAt w.progId w.dexKey cN k a) :
    TypedWindDownLosingComplete.RawOi (mktOf a) :=
  (programAgaveTrace_oiLeRaw_from_genesis w genesis step scope k a hm).toRawOi

#print axioms live_op_preserves_oiLeRaw
#print axioms programAgaveTrace_oiLeRaw_from_genesis
#print axioms programAgaveTrace_rawOi_from_genesis

end Percolator.Verify.TypedOiLeRawTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawTrace."
