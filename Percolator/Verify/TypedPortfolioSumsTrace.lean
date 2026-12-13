import Percolator.Verify.TypedPortfolioSumsSV
import Percolator.Verify.TypedPortfolioSumsT1
import Percolator.Verify.TypedPortfolioSumsT2
import Percolator.Verify.TypedPortfolioSumsT3
import Percolator.Verify.TypedGenesisReachable
import LeanSVM.Verify.Hygiene

/-!
# `PortfolioSums` along Agave traces (percolator-lean#78, W17-W19)

All 21 `LiveOp`s of `Core.dispatch` preserve `PortfolioSums w.progId · w.dexKey`, and the sum lifts through
`TypedChainStep`, `ProgramAgaveStep` and `VaultScopedTrace`, and holds from a clean `InitDex` genesis.

The trade ops (Op 11, Op 23) are proved in `TypedPortfolioSumsT3` for the transaction's own slot-0 DEX
(`first.key`). When `first.key = w.dexKey` this is exactly the goal. A transaction on a *different*
DEX leaves `w.dexKey` untouched by `TradeCreditEvidence.dexFrame`, and both traded portfolios are
bound to the foreign DEX and so carry zero credit for `w.dexKey`: the result is unconditional.
-/

namespace Percolator.Verify.TypedPortfolioSumsTrace

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums TypedChainSums.Transport
open TypedTradeWire3

/-- A traded portfolio bound to another DEX has that DEX's credit before and after the commit. -/
theorem trade_side_dex {c metas signers ix pid n} {sPost : SvmState}
    {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} {X : Pubkey}
    (o : Owned b i PflOff.size MAGIC_PORTFOLIO) (header : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (pres : PflPres b.sPre sPost (b.dataPtr i.val))
    (link : (PortfolioHeader.read b.sPre (b.dataPtr i.val)).dex = X) :
    (pflOf (b.acct i)).dex = X ∧
      ∃ a, (commitTx c metas signers sPost).accts (b.key i) = some a ∧ (pflOf a).dex = X := by
  obtain ⟨a, lookup, _, _, read⟩ := o.commit_read (svm_codec PortfolioHeader) (by decide) header
  change pflOf a = PortfolioHeader.read sPost (b.dataPtr i.val) at read
  have pre := TxBuilderAuto.readStruct b o.nd (svm_codec PortfolioHeader)
    (Nat.le_trans (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide) o.fits)
  change PortfolioHeader.read b.sPre (b.dataPtr i.val) = pflOf (b.acct i) at pre
  exact ⟨(congrArg PortfolioHeader.dex pre).symm.trans link, a, lookup,
    (congrArg PortfolioHeader.dex read).trans (pres.2.1.trans link)⟩

theorem credit_zero_of_dex_ne {p d k : Pubkey} {db : AccountDb} {a : ChainAcct}
    (lookup : db.accts k = some a) (ne : (pflOf a).dex ≠ d) : portfolioCreditAt p d db k = 0 := by
  rw [Transport.credit_lookup lookup]
  simp [ne]

/-- A trade on a DEX other than `w.dexKey` leaves `w.dexKey`'s portfolio sum intact. -/
theorem foreign_trade_preserves_portfolioSums {w : TypedWorld} {c metas signers ix n}
    {sPost : SvmState} {b : TxSlotBundle c metas signers ix w.progId n} {d l r : Fin n}
    (e : TradeCreditEvidence b sPost d l r) (inv : w.Inv c) (ne : b.key d ≠ w.dexKey)
    (sums : PortfolioSums w.progId c w.dexKey) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨dl, la, hla, dla⟩ := trade_side_dex e.left e.leftHeader e.leftPres e.leftDex
  obtain ⟨dr, ra, hra, dra⟩ := trade_side_dex e.right e.rightHeader e.rightPres e.rightDex
  obtain ⟨dA, _, hdA, hIs, _⟩ := inv
  have post := e.dexFrame w.dexKey dA ne.symm hdA hIs
  refine TypedPortfolioSumsT3.of_pair_delta (taker := b.key l) (lp := b.key r) sums
    (fun k nl nr => ?_) ?_
  · exact TypedPortfolioSumsT3.trade_keyPres e _ k nl nr
  · unfold TypedPortfolioSumsT3.CreditDelta TypedPortfolioSumsT3.pairCredit
    rw [credit_zero_of_dex_ne e.left.old (dl ▸ ne), credit_zero_of_dex_ne e.right.old (dr ▸ ne),
      credit_zero_of_dex_ne hla (dla ▸ ne), credit_zero_of_dex_ne hra (dra ▸ ne)]
    simp [Chain.acctOrEmpty, hdA, post]

/-- Op 11 and Op 23: the slot-0 DEX is `w.dexKey` (T3), or a foreign DEX (`dexFrame`). -/
theorem trade_preserves_portfolioSums {w : TypedWorld} {op : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (trade : op = .trade ∨ op = .tradeWithMatcher)
    (inv : w.Inv c) (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (sums : PortfolioSums w.progId c w.dexKey) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have pos : 0 < metas.length := by
    rcases trade with rfl | rfl
    · obtain ⟨len, _⟩ := TypedTradeWire3.handleTrade_credit_spec w bounds run
      omega
    · obtain ⟨len, _⟩ := TypedTradeWire3.handleTradeWithMatcher_credit_spec bounds policy run
      omega
  cases metas with
  | nil => exact absurd pos (by simp)
  | cons first rest =>
    by_cases key : first.key = w.dexKey
    · have done := TypedPortfolioSumsT3.trade3_preserves_portfolioSums w trade bounds policy run
        (key ▸ sums)
      rwa [key] at done
    · rcases trade with rfl | rfl
      · obtain ⟨_, _, _, _, _, _, _, evidence⟩ := TypedTradeWire3.handleTrade_credit_spec w bounds run
        exact foreign_trade_preserves_portfolioSums evidence inv key sums
      · obtain ⟨_, evidence⟩ := TypedTradeWire3.handleTradeWithMatcher_credit_spec bounds policy run
        exact foreign_trade_preserves_portfolioSums evidence inv key sums

/-- **W17.** Every one of the 21 live opcodes of `Core.dispatch` preserves `PortfolioSums`. -/
theorem live_op_preserves_portfolioSums {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (sums : PortfolioSums w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  cases o
  all_goals first
    | (refine TypedPortfolioSumsSV.vault_preserves_portfolioSums ?_ inv sums bounds policy h22 run
       decide)
    | (refine TypedPortfolioSumsSV.simple_preserves_portfolioSums ?_ inv sums bounds policy h22 run
       decide)
    | (refine TypedPortfolioSumsT1.trade1_preserves_portfolioSums ?_ inv sums bounds policy run
       decide)
    | exact TypedPortfolioSumsT2.liquidate_preserves_portfolioSums bounds inv sums policy h22 signer scope run
    | (refine trade_preserves_portfolioSums ?_ inv bounds policy run sums
       decide)

/-- Every typed chain step (idle tick, external transaction, failed transaction, live op) preserves the sum. -/
theorem typedChainStep_preserves_portfolioSums {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (sums : PortfolioSums w.progId c w.dexKey) : PortfolioSums w.progId c' w.dexKey := by
  cases step with
  | tick hAccts => exact sums.of_accts_eq hAccts
  | external ext hNe hExt => exact PortfolioSums.of_external sums inv hNe hExt
  | failed => exact sums
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign hRun hScope =>
    exact live_op_preserves_portfolioSums inv sums hB hPol h22 hSign hScope hRun

/-- **W17.** Any successful `Core.dispatch` transaction with vault seed coverage preserves the sum. -/
theorem core_dispatch_preserves_portfolioSums {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (sums : PortfolioSums w.progId c w.dexKey) :
    PortfolioSums w.progId
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) w.dexKey :=
  (typed_of_exec w bounds policy h22 signer scope).elim fun _ step =>
    typedChainStep_preserves_portfolioSums step inv sums

/-- **W18.** One scoped Agave step (`tick`, `externalTx`, `targetTx`, `inboundCpi`, `matcherTx`). -/
theorem agaveStep_preserves_portfolioSums {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h)
    (inv : w.Inv c) (sums : PortfolioSums w.progId c w.dexKey) :
    PortfolioSums w.progId c' w.dexKey :=
  scope.typed.elim fun _ step => typedChainStep_preserves_portfolioSums step inv sums

/-- **W18.** The sum holds at every state of every vault-scoped Agave trace. -/
theorem programAgaveTrace_preserves_portfolioSums {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (sums : PortfolioSums w.progId c0 w.dexKey) : PortfolioSums w.progId cN w.dexKey := by
  induction scope with
  | refl => exact sums
  | step pre sc ih =>
    exact agaveStep_preserves_portfolioSums sc
      (TypedComposition.programAgaveTrace_preserves_globalInv w pre h0).1 ih

/-- **W19.** From a clean `InitDex` genesis, the sum holds at every state reached by a scoped trace. -/
theorem programAgaveTrace_portfolioSums_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    w.Inv cN ∧ PortfolioSums w.progId cN w.dexKey :=
  have start := TypedGenesisReachable.genesis_initDex_establishes_fullInv w genesis step
  ⟨(TypedComposition.programAgaveTrace_preserves_globalInv w scope start.1).1,
    programAgaveTrace_preserves_portfolioSums scope start.1
      (PortfolioSums.of_typedChainBucketSumsConserved start.2)⟩

end Percolator.Verify.TypedPortfolioSumsTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPortfolioSumsTrace."
