import Percolator.Verify.TypedOpenOwnerScopedHistory
import Percolator.Verify.TypedOpenStepOracle
import Percolator.Verify.TypedOpenStepMatcherTx
import Percolator.Verify.TypedOpenStepRefreshClaim
import Percolator.Verify.TypedOpenStepClearClaim
import Percolator.Verify.TypedOpenStepClaimTx
import Percolator.Verify.TypedOpenStepLiqTx

/-! Headline closure for Percolator GitHub Issue #132: step-indexed `CoreStepDelta`,
`OwnerScopedStepDelta`, `OwnerScopedValueTrace`, value-level equity bounds on `portfolioEquity` and
`legEquity`, and exact mode-1 `handleLiquidate`. -/
namespace Percolator.Verify.TypedOpenStepIndexedDelta
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreNoninterference
open Percolator.Verify.TypedCoreOwnerScopedNi Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenOwnerScopedHistory
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedLiqMode1Headline
open Percolator.Verify.TypedOpenStepSimpleOracle Percolator.Verify.TypedOpenStepOracle
open Percolator.Verify.TypedOpenStepMatcherLoop Percolator.Verify.TypedOpenStepReadback
open Percolator.Verify.TypedOpenStepMatcherTx Percolator.Verify.TypedOpenStepRefreshClaim
open Percolator.Verify.TypedOpenStepClearClaim Percolator.Verify.TypedOpenStepClaimTx
open Percolator.Verify.TypedOpenStepLiqTx

section
attribute [local irreducible] MarkSettleEquityRule

/-- Step-indexed value-level delta for a Core transaction on the real `(w, c, c', metas, signers,
ix, cpi)`, reading every market directly from `c` (and `c'` for oracle updates). -/
inductive CoreStepDelta (w : TypedWorld) (c c' : AccountDb) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
    (pKey : Pubkey) (before after : ChainAcct) : Prop where
  | dataUnchanged (hOwn : after.owner = before.owner) (hData : after.data = before.data) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | unsignedDeposit (amount : UInt64) (hCredit : PositiveCollateralDelta before after amount) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | oracleUpdate (hOwn : after.owner = before.owner) (hData : after.data = before.data)
      (b : TxSlotBundle c metas signers ix w.progId 2) (mPre mPost : ChainAcct)
      (hMPre : c.accts (b.key 0) = some mPre) (hMPost : c'.accts (b.key 0) = some mPost)
      (hOracle : OracleRules b.sPre ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩
        (mktOf mPre) (mktOf mPost)) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | refreshSettlement (hM3 : 3 ≤ metas.length) (i : Nat) (hi : i < 8)
      (hTgt : pKey = (metas.get ⟨2, by omega⟩).key)
      (hRule : let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
        (portfolioEquity after = portfolioEquity before ∧ ∀ j < 8, legEquity after j = legEquity before j) ∨
        (MarkSettleEquityRule mkt (legOf before i) 0 (portfolioEquity before) (portfolioEquity after) ∧
         MarkSettleEquityRule mkt (legOf before i) 0 (legEquity before i) (legEquity after i))) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | windDownClear (hM3 : 3 ≤ metas.length) (i : Nat) (hi : i < 8) (sf : UInt64)
      (hTgt : pKey = (metas.get ⟨2, by omega⟩).key)
      (hSfLe : sf.toNat ≤ markLossNat (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)) (legOf before i))
      (hGate : let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
        mkt.status = STATUS_WINDDOWN ∨ (if (legOf before i).side = SIDE_LONG then mkt.oiLong else mkt.oiShort) = 0)
      (hEqP : MarkSettleEquityRule (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key))
        (legOf before i) sf (portfolioEquity before) (portfolioEquity after))
      (hEqL : MarkSettleEquityRule (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key))
        (legOf before i) sf (legEquity before i) (legEquity after i)) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | resolvedClaim (hM3 : 3 ≤ metas.length) (i : Nat) (hi : i < 8)
      (hTgt : pKey = (metas.get ⟨2, by omega⟩).key)
      (hRes : (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)).status = STATUS_RESOLVED)
      (hEqP : portfolioEquity after + (legOf before i).posPnl.toNat =
        portfolioEquity before + TypedTradeAndLiqSpecs.resolvedPayout
          (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)) (legOf before i))
      (hEqL : legEquity after i + (legOf before i).posPnl.toNat =
        legEquity before i + TypedTradeAndLiqSpecs.resolvedPayout
          (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)) (legOf before i)) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | liquidation (hM7 : 7 ≤ metas.length) (i : Nat) (hi : i < 8) (mode : UInt8)
      (rawClose sf liqFee : UInt64) (eqSettle legEqSettle feeBase : Nat)
      (hTgt : pKey = (metas.get ⟨2, by omega⟩).key) (hMode : mode = 0 ∨ mode = 1)
      (hSfLe : sf.toNat ≤ markLossNat (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)) (legOf before i))
      (hRawLe : rawClose.toNat ≤ (legOf before i).rawBasis.toNat) (hBaseLe : feeBase ≤ legEqSettle)
      (hEqP : MarkSettleEquityRule (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key))
        (legOf before i) sf (portfolioEquity before) eqSettle)
      (hEqL : MarkSettleEquityRule (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key))
        (legOf before i) sf (legEquity before i) legEqSettle)
      (hTrig : 0 < sf.toNat ∨ legEqSettle <
        newMarginNat (legOf before i) (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key))
          (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)).mmBps)
      (hFee : liqFee.toNat = liqFeeExact
        (sideEffQtyNat (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)) (legOf before i).side rawClose)
        (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)).markPrice.toNat
        (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)).liqFeeBps.toNat feeBase)
      (hPostP : portfolioEquity after + liqFee.toNat = eqSettle)
      (hPostL : legEquity after i + liqFee.toNat = legEqSettle)
      (hMode1 : mode = 1 → sf = 0 ∧ legEqSettle <
        newMarginNat (legOf before i) (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key))
          (mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)).mmBps) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after
  | matcherFill (hM7 : 7 ≤ metas.length)
      (hk1 : 1 ≤ (byteArrayRead ix 1).toNat) (hk8 : (byteArrayRead ix 1).toNat ≤ 8)
      (hkM : 6 + (byteArrayRead ix 1).toNat ≤ metas.length)
      (hTgt : pKey = (metas.get ⟨3, by omega⟩).key) (hDeleg : (pflOf before).matcherCtx ≠ Pubkey.zero)
      (hBasket : PortfolioInactiveZeroPnl before →
        MatcherBasketEquityRule c metas ix (byteArrayRead ix 1).toNat 0
          (portfolioEquity before) (portfolioEquity after)) :
      CoreStepDelta w c c' metas signers ix cpi pKey before after

/-- Exact step-indexed value delta parameterized directly by a concrete `OwnerScopedStep`. -/
def OwnerScopedStepDelta {w : TypedWorld} {ownerKey pKey : Pubkey} {c c' : AccountDb}
    {sg : List Pubkey} (step : OwnerScopedStep w ownerKey pKey c c' sg)
    (before after : ChainAcct) : Prop :=
  match step with
  | .tick _ _ => after = before
  | .externalTx _ _ _ => LamportCreditOnly before after
  | .targetTx metas sg ix _ _ _ _ => CoreStepDelta w c c' metas sg ix defaultCpiHandler pKey before after
  | .inboundCpi metas sg ix _ _ _ _ => CoreStepDelta w c c' metas sg ix defaultCpiHandler pKey before after
  | .matcherTx metas sg ix cpi _ _ _ _ _ _ _ => CoreStepDelta w c c' metas sg ix cpi pKey before after

/-- Step-indexed trace attaching a concrete `OwnerScopedStepDelta` to every step of a finite
`OwnerScopedHistory`, with every intermediate account read directly from the real chain DB. -/
inductive OwnerScopedValueTrace (w : TypedWorld) (ownerKey pKey : Pubkey) :
    ∀ {c0 cN : AccountDb}, OwnerScopedHistory w ownerKey pKey c0 cN → ChainAcct → ChainAcct → Prop where
  | refl (c : AccountDb) (a : ChainAcct) : OwnerScopedValueTrace w ownerKey pKey (.refl c) a a
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey}
      {hist : OwnerScopedHistory w ownerKey pKey c0 c1}
      {st : OwnerScopedStep w ownerKey pKey c1 c2 sg} {a0 a1 a2 : ChainAcct}
      (hPrev : OwnerScopedValueTrace w ownerKey pKey hist a0 a1)
      (hLk1 : c1.accts pKey = some a1) (hLk2 : c2.accts pKey = some a2)
      (hDelta : OwnerScopedStepDelta st a1 a2) :
      OwnerScopedValueTrace w ownerKey pKey (.step hist st) a0 a2

theorem equity_eq_of_data_eq {before after : ChainAcct} (hData : after.data = before.data) :
    portfolioEquity after = portfolioEquity before ∧
    ∀ j < 8, legEquity after j = legEquity before j := by
  rcases before with ⟨bK, bO, bL, bD, bE⟩
  rcases after with ⟨aK, aO, aL, aD, aE⟩
  dsimp only at hData
  subst hData
  exact ⟨rfl, fun _ _ => rfl⟩

theorem clean_of_data_eq {before after : ChainAcct} (hData : after.data = before.data) :
    PortfolioInactiveZeroPnl before → PortfolioInactiveZeroPnl after := by
  rcases before with ⟨bK, bO, bL, bD, bE⟩
  rcases after with ⟨aK, aO, aL, aD, aE⟩
  dsimp only at hData
  subst hData
  exact id

private theorem simpleVault_clean {before after : ChainAcct} (d : SimpleVaultDelta before after) :
    PortfolioInactiveZeroPnl before → PortfolioInactiveZeroPnl after := by
  cases d with
  | dataUnchanged _ hData => exact clean_of_data_eq hData
  | unsignedDeposit _ hCr =>
    intro hc j ha
    rw [hCr.2.2.2.2.2 j] at ha ⊢
    exact hc j ha

theorem core_dispatch_step_indexed_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (absent : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (token : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (exec : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      CoreStepDelta w c (commitTx c metas signers post) metas signers ix cpi pKey pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
      (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after) := by
  obtain ⟨_, _, _, hOpen'⟩ := open_core_dispatch_delta hOpen lookup absent bounds policy token exec
  obtain ⟨op, _, _, _, _, _, _, _, _, run⟩ := dispatch_ok_exists_op exec
  by_cases hOr : op = .updateOracle
  · subst hOr
    obtain ⟨b, mPre, mPost, hMPre, hMPost, hRule⟩ := updateOracle_real_market_rule (w := w) bounds run
    obtain ⟨after, hLk, hOwn, hData⟩ := updateOracle_open_data_unchanged hOpen lookup bounds run
    exact ⟨after, hLk, .oracleUpdate hOwn hData b mPre mPost hMPre hMPost hRule, hOpen', clean_of_data_eq hData⟩
  · by_cases simple : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
        .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
        .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer]
    · obtain ⟨after, hLk, hD⟩ := open_simple_and_vault_step_delta simple hOpen lookup absent bounds policy token run
      refine ⟨after, hLk, ?_, hOpen', simpleVault_clean hD⟩
      cases hD with
      | dataUnchanged hOwn hData => exact .dataUnchanged hOwn hData
      | unsignedDeposit amt hCr => exact .unsignedDeposit amt hCr
    · cases op
      case trade =>
        exact ⟨pre, handleTrade_unsigned_stutter hOpen lookup absent bounds run,
          .dataUnchanged rfl rfl, hOpen', id⟩
      case liquidate =>
        obtain ⟨after, hLk, hCase⟩ := handleLiquidate_step_equity hOpen lookup absent bounds policy run
        rcases hCase with ⟨hOwn, hData⟩ | ⟨hM7, i, hi, mode, rawC, sf, fee, eqS, legS, fB,
            hTgt, hMode, hSfLe, hRawLe, hBaseLe, hEqP, hEqL, hTrig, hFee, hPostP, hPostL, hM1, hCl⟩
        · exact ⟨after, hLk, .dataUnchanged hOwn hData, hOpen', clean_of_data_eq hData⟩
        · exact ⟨after, hLk, .liquidation hM7 i hi mode rawC sf fee eqS legS fB
            hTgt hMode hSfLe hRawLe hBaseLe hEqP hEqL hTrig hFee hPostP hPostL hM1, hOpen', hCl⟩
      case refreshLeg =>
        obtain ⟨after, hLk, hCase⟩ := handleRefreshLeg_step_equity hOpen lookup bounds run
        rcases hCase with rfl | ⟨hM3, i, hi, hTgt, hRule, hCl⟩
        · exact ⟨after, hLk, .dataUnchanged rfl rfl, hOpen', id⟩
        · exact ⟨after, hLk, .refreshSettlement hM3 i hi hTgt hRule, hOpen', hCl⟩
      case clearDeadLeg =>
        obtain ⟨after, hLk, hCase⟩ := handleClearDeadLeg_step_equity hOpen lookup bounds run
        rcases hCase with rfl | ⟨hM3, i, hi, sf, hTgt, hSfLe, hGate, hEqP, hEqL, hCl⟩
        · exact ⟨after, hLk, .dataUnchanged rfl rfl, hOpen', id⟩
        · exact ⟨after, hLk, .windDownClear hM3 i hi sf hTgt hSfLe hGate hEqP hEqL, hOpen', hCl⟩
      case claimResolved =>
        obtain ⟨after, hLk, hCase⟩ := handleClaimResolved_step_equity hOpen lookup bounds run
        rcases hCase with rfl | ⟨hM3, i, hi, hTgt, hRes, hEqP, hEqL, hCl⟩
        · exact ⟨after, hLk, .dataUnchanged rfl rfl, hOpen', id⟩
        · exact ⟨after, hLk, .resolvedClaim hM3 i hi hTgt hRes hEqP hEqL, hOpen', hCl⟩
      case tradeWithMatcher =>
        obtain ⟨after, hLk, hCase⟩ := handleTradeWithMatcher_step_equity hOpen lookup absent bounds policy run
        rcases hCase with rfl | ⟨hM7, hk1, hk8, hkM, hTgt, hDeleg, hBasket⟩
        · exact ⟨after, hLk, .dataUnchanged rfl rfl, hOpen', id⟩
        · exact ⟨after, hLk, .matcherFill hM7 hk1 hk8 hkM hTgt hDeleg (fun hc => (hBasket hc).1),
            hOpen', fun hc => (hBasket hc).2⟩
      all_goals exact (simple (by simp)).elim

private theorem execution_step_indexed_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId cpi)
    (token : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (scope : CoreTxDisjointFromPortfolio pKey metas signers ownerKey) :
    ∃ after : ChainAcct,
      (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi).accts pKey = some after ∧
      CoreStepDelta w c (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi)
        metas signers ix cpi pKey pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey
        (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi) pKey ∧
      (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after) := by
  rcases scope with absent | readonly
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) with
    | err _ _ => exact ⟨pre, lookup, .dataUnchanged rfl rfl, hOpen, id⟩
    | ok u post =>
      cases u
      exact core_dispatch_step_indexed_delta hOpen lookup absent bounds policy token run
  · obtain ⟨after, committed, same⟩ := openPortfolio_readonly_delta readonly lookup
      (pid := w.progId) (ix := ix) (cpi := cpi)
    cases same
    exact ⟨pre, committed, .dataUnchanged rfl rfl, hOpen.of_lookup_eq (committed.trans lookup.symm), id⟩

theorem owner_scoped_step_indexed_delta
    {w : TypedWorld} {ownerKey pKey : Pubkey} {c c' : AccountDb} {sg : List Pubkey} {pre : ChainAcct}
    (step : OwnerScopedStep w ownerKey pKey c c' sg)
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) :
    ∃ after : ChainAcct, c'.accts pKey = some after ∧
      OwnerScopedStepDelta step pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey c' pKey ∧
      (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after) := by
  cases step with
  | tick _ accounts =>
    exact ⟨pre, accounts ▸ lookup, rfl, hOpen.of_lookup_eq (congrFun accounts _), id⟩
  | externalTx _ ne ext =>
    have ⟨a, old, live, _⟩ := hOpen
    cases Option.some.inj (old.symm.trans lookup)
    obtain ⟨after, committed, credit, _⟩ := openPortfolio_externalTx_delta ne ext lookup live.1
    exact ⟨after, committed, credit, OpenPortfolioAt.of_external hOpen ne ext, clean_of_data_eq credit.1⟩
  | targetTx metas sg ix bounds _ eq scope =>
    subst eq
    exact execution_step_indexed_delta hOpen lookup bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) scope
  | inboundCpi metas sg ix bounds _ eq scope =>
    subst eq
    exact execution_step_indexed_delta hOpen lookup bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) scope
  | matcherTx metas sg ix cpi policy token _ bounds _ eq scope =>
    subst eq
    exact execution_step_indexed_delta hOpen lookup bounds policy token scope

theorem owner_scoped_history_step_indexed_deltas
    {w : TypedWorld} {ownerKey pKey : Pubkey} {c0 cN : AccountDb} {pre : ChainAcct}
    (history : OwnerScopedHistory w ownerKey pKey c0 cN)
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c0 pKey)
    (lookup : c0.accts pKey = some pre) :
    ∃ after : ChainAcct, cN.accts pKey = some after ∧
      OwnerScopedValueTrace w ownerKey pKey history pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey cN pKey ∧
      (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after) := by
  induction history with
  | refl => exact ⟨pre, lookup, .refl _ _, hOpen, id⟩
  | step hist st ih =>
    obtain ⟨mid, hLk1, hTrace, hOpen1, hCl1⟩ := ih
    obtain ⟨after, hLk2, hDelta, hOpen2, hCl2⟩ := owner_scoped_step_indexed_delta st hOpen1 hLk1
    exact ⟨after, hLk2, .step hTrace hLk1 hLk2 hDelta, hOpen2, fun hc => hCl2 (hCl1 hc)⟩
end
#print axioms core_dispatch_step_indexed_delta
#print axioms owner_scoped_step_indexed_delta
#print axioms owner_scoped_history_step_indexed_deltas
#print axioms TypedLiqMode1Headline.handleLiquidate_mode1_exact
end Percolator.Verify.TypedOpenStepIndexedDelta
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepIndexedDelta."
