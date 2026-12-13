import Percolator.Verify.TypedOpenOwnerScopedNi

namespace Percolator.Verify.TypedOpenOwnerScopedHistory
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open TypedCoreOwnerScopedNi TypedOpenOwnerScopedNi

variable {w : TypedWorld} {c c' : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
variable {ix : ByteArray} {ownerKey pKey pid : Pubkey} {pre : ChainAcct} {post : SvmState}
variable {cpi : VerifyCpiHandler}
theorem open_core_dispatch_delta (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (absent : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (token : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (exec : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧ OpenPortfolioRuleDelta pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey := by
  obtain ⟨op, _, _, slice, _, _, parse, len, code, run⟩ := dispatch_ok_exists_op exec
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId cpi bounds
  have sliceEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
      UInt64.ofNat ix.size⟩ := congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (parse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have positive : 0 < ix.size := Nat.lt_of_lt_of_le len (Nat.mod_le ..)
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix w.progId bounds 0 positive
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
  have opcode := read.symm.trans code
  have classified : ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDelta pre after := by
    by_cases simple : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
        .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
        .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer]
    · obtain ⟨before, after, old, committed, delta⟩ :=
        open_simple_and_vault_delta simple portfolio absent bounds policy token run
      cases Option.some.inj (old.symm.trans lookup)
      exact ⟨after, committed, delta⟩
    · by_cases settlement : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved]
      · exact open_refresh_clear_claim_delta portfolio lookup settlement bounds opcode exec
      · have trade : op ∈ [.trade, .liquidate, .tradeWithMatcher] := by
          cases op
          all_goals simp_all
        exact open_trade_liq_matcher_delta portfolio lookup absent trade bounds policy token opcode exec
  obtain ⟨after, committed, delta⟩ := classified
  exact ⟨after, committed, delta,
    (openPortfolioRuleDelta_preserves_owner delta).2.2 portfolio lookup committed⟩
private theorem execution_delta (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId cpi)
    (token : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (scope : CoreTxDisjointFromPortfolio pKey metas signers ownerKey) :
    ∃ after, (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi).accts pKey =
      some after ∧ OpenPortfolioRuleDelta pre after ∧ OpenPortfolioAt w.progId w.dexKey ownerKey
        (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi) pKey := by
  rcases scope with absent | readonly
  · unfold executeChainTxnWithCpi
    dsimp only
    cases run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) with
    | err _ _ => exact ⟨pre, lookup, .stutter rfl, portfolio⟩
    | ok value post => exact open_core_dispatch_delta portfolio lookup absent bounds policy token run
  · obtain ⟨after, committed, same⟩ := openPortfolio_readonly_delta readonly lookup (pid := w.progId)
        (ix := ix) (cpi := cpi)
    exact ⟨after, committed, .stutter same,
      (openPortfolioRuleDelta_preserves_owner
        (.stutter same : OpenPortfolioRuleDelta pre after)).2.2 portfolio lookup committed⟩
theorem open_owner_scoped_step_delta (step : OwnerScopedStep w ownerKey pKey c c' signers)
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) : ∃ after, c'.accts pKey = some after ∧ OpenPortfolioRuleDelta pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey c' pKey := by
  cases step with
  | tick _ accounts => exact ⟨pre, accounts ▸ lookup, .stutter rfl, portfolio.of_lookup_eq (congrFun accounts _)⟩
  | externalTx _ ne ext =>
    have original := portfolio
    obtain ⟨a, old, live, _⟩ := original
    cases Option.some.inj (old.symm.trans lookup)
    obtain ⟨after, committed, credit, _⟩ := openPortfolio_externalTx_delta ne ext lookup live.1
    exact ⟨after, committed, .lamportCreditOnly credit, OpenPortfolioAt.of_external portfolio ne ext⟩
  | targetTx _ _ _ bounds _ eq scope =>
    subst eq
    exact execution_delta portfolio lookup bounds (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) scope
  | inboundCpi _ _ _ bounds _ eq scope =>
    subst eq
    exact execution_delta portfolio lookup bounds (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) scope
  | matcherTx _ _ _ _ policy token _ bounds _ eq scope =>
    subst eq
    exact execution_delta portfolio lookup bounds policy token scope
inductive OpenPortfolioRuleTrace : ChainAcct → ChainAcct → Prop where
  | refl (account : ChainAcct) : OpenPortfolioRuleTrace account account
  | step {a b c : ChainAcct} (history : OpenPortfolioRuleTrace a b)
      (delta : OpenPortfolioRuleDelta b c) : OpenPortfolioRuleTrace a c
/-- Applies to user cross portfolios and Vault LP portfolios alike: `ownerKey` may be the Vault
 authority PDA. The step scope already enforces unsigned or read-only Core access to that key. -/
theorem open_owner_scoped_history_delta (history : OwnerScopedHistory w ownerKey pKey c c')
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) : ∃ after, c'.accts pKey = some after ∧ OpenPortfolioRuleTrace pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey c' pKey ∧
      after.owner = pre.owner ∧ (pflOf after).owner = ownerKey := by
  induction history with
  | refl =>
    have original := portfolio
    obtain ⟨a, old, _, _, authority⟩ := original
    cases Option.some.inj (old.symm.trans lookup)
    exact ⟨pre, lookup, .refl pre, portfolio, rfl, authority⟩
  | step _ step ih =>
    obtain ⟨mid, old, trace, live, owner, authority⟩ := ih
    obtain ⟨after, committed, delta, live'⟩ := open_owner_scoped_step_delta step live old
    exact ⟨after, committed, .step trace delta, live',
      (openPortfolioRuleDelta_preserves_owner delta).1.trans owner,
      (openPortfolioRuleDelta_preserves_owner delta).2.1.trans authority⟩
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open TypedTradeWire1 TypedKernelInvPfl TypedLiqMode1
private theorem inactive_dmp_no_run {op : LiveOp}
    (b : TxSlotBundle c metas signers ix pid 3) (inactive : allLegsInactive (b.acct 2))
    (scope : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) : False := by
  rcases (show op = .refreshLeg ∨ op = .clearDeadLeg ∨ op = .claimResolved from by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using scope) with rfl | rfl | rfl
  all_goals
    dsimp only [LiveOp.handler] at run
    first
    | unfold handleRefreshLeg at run
    | unfold handleClearDeadLeg at run
    | unfold handleClaimResolved at run
    obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp run
    dsimp only at h
    obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u, e1, e2, e3, e4, e5, e6, e7, e8⟩ := dmp_prefix cpi b.hB parse check md pd
    subst dex mkt pfl prog parsed s1 s2 s3
    have pf := u.pf
    have finish {s t : SvmState} {mid idx : UInt64}
        (frame : MemStackOr (b.sPreCpi cpi) s (fun _ => False))
        (found : findLegLoop (u.b.dataPtr 2) mid 0 s = .ok idx t) (hi : idx.toNat < 8) : False := by
      have active := o10_first (findLegLoop_spec (h := found)).2 hi
      have read := chain_leg_eq_read pf.vp u.agP hi
      rw [UInt64.ofNat_toNat] at read
      have original : u.oP = b.acct 2 := (AgaveAuto.acctOrEmpty_eq_of_lookup u.hP).symm
      have same := Leg.read_eq_of_memStackOr (pf.leg hi).vl frame (fun _ _ bad => bad)
      apply active
      rw [same]
      exact (congrArg Leg.active read).symm.trans (original ▸ inactive ⟨idx.toNat, hi⟩)
    obtain ⟨status, _, afterStatus⟩ := SvmPeel.bind_pureM_ok h
    have select := (SvmPeel.bind_require_ok afterStatus).2
    first
    | obtain ⟨slot, clockPost, clock, clockTail⟩ := (bind_ok_iff ..).mp select
      have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid cpi
        (k := 41) (by decide)
      have frame := (o13_clock room clock).1
      obtain ⟨mid, _, findBody⟩ := SvmPeel.bind_pureM_ok clockTail
      obtain ⟨idx, foundPost, found, findTail⟩ := (bind_ok_iff ..).mp findBody
      rw [(findLegLoop_spec (h := found)).1] at findTail
      have bound : idx < MAX_LEGS := of_decide_eq_true (SvmPeel.bind_require_ok findTail).1
      exact finish frame found (UInt64.lt_iff_toNat_lt.mp bound)
    | obtain ⟨mid, _, findBody⟩ := SvmPeel.bind_pureM_ok select
      obtain ⟨idx, foundPost, found, findTail⟩ := (bind_ok_iff ..).mp findBody
      rw [(findLegLoop_spec (h := found)).1] at findTail
      have bound : idx < MAX_LEGS := of_decide_eq_true (SvmPeel.bind_require_ok findTail).1
      exact finish (MemStackOr.refl _ _) found (UInt64.lt_iff_toNat_lt.mp bound)
private theorem inactive_liquidation_no_run
    (b : TxSlotBundle c metas signers ix pid 7) (inactive : allLegsInactive (b.acct 2))
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) : False := by
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid cpi
    (k := 2048) (by decide)
  obtain ⟨dex, mkt, victim, tok, mint, vault, spl, slice, prog, mode, side, n, qty, raw, idx,
    slot, mid, sf, fresh, sIn, sSettle, sFresh, parsedFacts⟩ := liq_prefix_state room
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts b.hB cpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, _, checks, md, pd, _, _, _, hi, _, _, _, input, found, _⟩ := parsedFacts
  obtain ⟨bundle, u, pf, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts b.hB cpi unpack checks md pd
  have active := o10_first (findLegLoop_spec (h := found)).2 hi
  have read := chain_leg_eq_read pf.vp u.agP hi
  rw [UInt64.ofNat_toNat] at read
  have original : u.oP = b.acct 2 := (AgaveAuto.acctOrEmpty_eq_of_lookup u.hP).symm
  have same := Leg.read_eq_of_memStackOr (pf.leg hi).vl input.1 (fun _ _ bad => bad)
  apply active
  rw [same]
  exact (congrArg Leg.active read).symm.trans (original ▸ inactive ⟨idx.toNat, hi⟩)
/-- Inactive nondelegated portfolios permit only lamport credits or positive collateral deposits. -/
private theorem inactive_delta_recovery {pre after : ChainAcct}
    (delta : OpenPortfolioRuleDelta pre after) (inactive : allLegsInactive pre)
    (nondelegated : (pflOf pre).matcherCtx = Pubkey.zero) : LamportCreditOnly pre after ∨
      ∃ amount, PositiveCollateralDelta pre after amount := by
  cases delta with
  | stutter same => exact Or.inl (same ▸ ⟨rfl, rfl, UInt64.le_refl _⟩)
  | lamportCreditOnly credit => exact Or.inl credit
  | unsignedDeposit amount credit => exact Or.inr ⟨amount, credit⟩
  | refreshSettlement b victim run _ _ _ =>
    exact (inactive_dmp_no_run b (victim ▸ inactive) (op := .refreshLeg) (by simp) run).elim
  | liquidation b victim run _ _ _ => exact (inactive_liquidation_no_run b (victim ▸ inactive) run).elim
  | windDownClear b victim run _ _ _ =>
    exact (inactive_dmp_no_run b (victim ▸ inactive) (op := .clearDeadLeg) (by simp) run).elim
  | resolvedClaim b victim run _ _ _ =>
    exact (inactive_dmp_no_run b (victim ▸ inactive) (op := .claimResolved) (by simp) run).elim
  | matcherFill _ _ _ _ delegated _ _ => exact (delegated nondelegated).elim
/-- An inactive nondelegated portfolio receives only lamport credits or a positive collateral deposit. -/
theorem open_owner_scoped_step_flat_recovery (step : OwnerScopedStep w ownerKey pKey c c' signers)
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (inactive : allLegsInactive pre)
    (nondelegated : (pflOf pre).matcherCtx = Pubkey.zero) :
    ∃ after, c'.accts pKey = some after ∧ OpenPortfolioRuleDelta pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey c' pKey ∧ (LamportCreditOnly pre after ∨
        ∃ amount, PositiveCollateralDelta pre after amount) := by
  obtain ⟨after, committed, delta, live⟩ := open_owner_scoped_step_delta step portfolio lookup
  exact ⟨after, committed, delta, live, inactive_delta_recovery delta inactive nondelegated⟩
theorem open_owner_scoped_step_nondelegated_no_matcherFill (step : OwnerScopedStep w ownerKey pKey c c' signers)
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (nondelegated : (pflOf pre).matcherCtx = Pubkey.zero) :
    ∃ after, c'.accts pKey = some after ∧ OpenPortfolioRuleDeltaWith false pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey c' pKey := by
  obtain ⟨after, committed, delta, live⟩ := open_owner_scoped_step_delta step portfolio lookup
  exact ⟨after, committed, delta.withoutMatcher nondelegated, live⟩
/-- A successful LP-slot matcher transaction exposes its own concrete settlement rules. -/
theorem open_owner_scoped_step_matcher_rules
    (_portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (_absent : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (b : TxSlotBundle c metas signers ix w.progId 6) (target : pKey = b.key 3)
    (run : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    (pflOf pre).matcherCtx ≠ Pubkey.zero ∧
      ConcreteMatcherFillRules (mkCanonBundle (progId := w.progId) bounds b.hLen) post := by
  obtain ⟨actual, _, _, _, _, _, lp, _⟩ :=
    TypedTradeAndLiqSpecs.handleTradeWithMatcher_auth_spec bounds cpi run
  obtain ⟨account, old, _, _, enabled⟩ := lp
  have key : actual.key 3 = pKey := target.symm
  rw [key, lookup] at old
  cases Option.some.inj old
  obtain ⟨_, _, concrete⟩ := openMatcherStoredOwner bounds policy run
  exact ⟨enabled, concrete⟩
#print axioms open_core_dispatch_delta
#print axioms open_owner_scoped_step_delta
#print axioms open_owner_scoped_history_delta
#print axioms open_owner_scoped_step_nondelegated_no_matcherFill
#print axioms open_owner_scoped_step_matcher_rules
#print axioms open_owner_scoped_step_flat_recovery
end Percolator.Verify.TypedOpenOwnerScopedHistory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenOwnerScopedHistory."
