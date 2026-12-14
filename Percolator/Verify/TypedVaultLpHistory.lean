import Percolator.Verify.TypedVaultLpStepProof2

/-!
Headline multi-program non-interference and **derived** committed NAV-per-share non-dilution
theorems for Vault LP portfolios, committed vault share supply, and other LPs' receipts
(Issue #131, Astra 6.3 Findings #1–#5).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpHistory

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenOwnerScopedHistory
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpStepProof Percolator.Verify.TypedVaultLpStepProof2

private theorem exec_acct_readonly (prog : Ptr → SvmState → SvmStep Unit) (pid : Pubkey)
    {k : Pubkey} {c : AccountDb} {metas : List TxAccMeta} (signers : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) {a : ChainAcct} (hLk : c.accts k = some a)
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k) :
    (executeChainTxnWithCpi c pid prog metas signers ix cpi).accts k = some a := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) with
  | err _ _ => exact hLk
  | ok _ post => exact (receipt_readOnly_frame c metas signers post hRO).trans hLk

/-- Single-step linked multi-program rule-bounded non-interference with **derived**
`NavPerShareNonDecreasing` on every `.capitalFlow` step and share-supply preservation on
`.marketOrTakeover` steps. -/
theorem vault_lp_step_rule_bounded_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {k : VaultStepKind} {c c' : AccountDb} {prePfl preRec : ChainAcct}
    (step : VaultLpStep cfg otherRecKey lpOwner k c c')
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg k c c' prePfl postPfl ∧
      ((k = .marketOrTakeover → VaultRealizedEquity prePfl ≤ VaultRealizedEquity postPfl) →
        NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
          (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey))) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have wrap {k0 : VaultStepKind} {c1 : AccountDb} {postPfl : ChainAcct}
      (hP : c1.accts cfg.lpPflKey = some postPfl)
      (hO : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c1 cfg.lpPflKey)
      (d : VaultLpPortfolioDelta cfg k0 c c1 prePfl postPfl) :
      ∃ p, c1.accts cfg.lpPflKey = some p ∧
        OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c1 cfg.lpPflKey ∧
        VaultLpPortfolioDelta cfg k0 c c1 prePfl p ∧
        ((k0 = .marketOrTakeover → VaultRealizedEquity prePfl ≤ VaultRealizedEquity p) →
          NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity p)
            (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c1 cfg.vaultKey)) :=
    ⟨postPfl, hP, hO, d, d.navPerShare_derived⟩
  cases step with
  | tick _ acctsEq =>
    have hP' : c'.accts cfg.lpPflKey = some prePfl := acctsEq ▸ hPflLk
    have hR' : c'.accts otherRecKey = some preRec := acctsEq ▸ hRecLk
    obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva (acctsEq ▸ hva) rfl rfl
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl) (.stutter rfl rfl hTot),
      hLive', ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | externalTx extProg neCore neVault _ _ _ run =>
    obtain ⟨a, old, live, _⟩ := id hOpen
    cases Option.some.inj (old.symm.trans hPflLk)
    obtain ⟨lamP', _, hP'⟩ := run.ownerRule cfg.lpPflKey prePfl hPflLk (live.1.symm ▸ neCore.symm)
    obtain ⟨⟨va, hva, vOwn, _, _⟩, _⟩ := id hLive
    obtain ⟨lamV', _, hV'⟩ := run.ownerRule cfg.vaultKey va hva (vOwn.symm ▸ neVault.symm)
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    obtain ⟨lam', hLamLe, hR'⟩ := run.ownerRule otherRecKey preRec hRecLk (rOwn.symm ▸ neVault.symm)
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl) (.stutter rfl rfl hTot),
      hLive', ⟨{ preRec with lamports := lam' }, hR', rfl, rfl,
        hRec.of_lamportCreditOnly hRecLk hR' ⟨rfl, rfl, hLamLe⟩⟩⟩
  | coreDispatchNonOwner metas signers ix cpi bounds policy h22 scope hVaultRO hRecRO =>
    have hPflRes : ∃ postPfl,
        (executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi).accts cfg.lpPflKey =
          some postPfl ∧ OpenPortfolioRuleDelta prePfl postPfl ∧
        OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda
          (executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi) cfg.lpPflKey := by
      rcases scope with absent | readonly
      · unfold executeChainTxnWithCpi
        dsimp only
        cases run : Core.dispatch ACC_MEM_LO
            (serializeTxWithCpi c metas signers ix cfg.w.progId cpi) with
        | err _ _ => exact ⟨prePfl, hPflLk, .stutter rfl, hOpen⟩
        | ok _ post => exact open_core_dispatch_delta hOpen hPflLk absent bounds policy h22 run
      · obtain ⟨after, committed, same⟩ := openPortfolio_readonly_delta readonly hPflLk
            (pid := cfg.w.progId) (ix := ix) (cpi := cpi)
        exact ⟨after, committed, .stutter same,
          (openPortfolioRuleDelta_preserves_owner
            (.stutter same : OpenPortfolioRuleDelta prePfl after)).2.2 hOpen hPflLk committed⟩
    obtain ⟨postPfl, hP', hDelta, hOpen'⟩ := hPflRes
    obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
    have hV' := exec_acct_readonly Core.dispatch cfg.w.progId signers ix cpi hva hVaultRO
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    have hR' := exec_acct_readonly Core.dispatch cfg.w.progId signers ix cpi hRecLk hRecRO
    exact ⟨wrap hP' hOpen' (.ownerScopedCore hDelta hTot), hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | coreOracleAmmFill _ _ _ _ _ _ absent bounds policy b target hLen5Max coreRun hAmmCtx hVaultRO hRecRO =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_coreOracleAmmFill_ni absent bounds policy b target hLen5Max coreRun hAmmCtx hVaultRO hRecRO
        hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultCancelQueue metas signers ix post bounds hNoSign hPflRO run =>
    have hP' := (receipt_readOnly_frame c metas signers post hPflRO).trans hPflLk
    obtain ⟨hLive', hTot⟩ := pv_cancel_preserves_vault_live bounds hLive run
    obtain ⟨hRecEq, hRec', hSh, hPend⟩ := pv_cancel_withdraw_preserves_other_receipt bounds hRec hNoSign run
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl) (.stutter rfl rfl hTot),
      hLive', ⟨preRec, hRecEq.trans hRecLk, rfl, rfl, hRec', hSh, hPend⟩⟩
  | vaultDispatchRO metas signers ix hCpi bounds _ hVaultRO hPflRO hRecRO =>
    have hP' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hPflLk hPflRO
    obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
    have hV' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hva hVaultRO
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    have hR' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hRecLk hRecRO
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl) (.stutter rfl rfl hTot),
      hLive', ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | vaultDepositCpi _ _ _ _ bPv hNd hPvK0 _ hPvK5 hw0 hIxLen hRecNe hMktCap pvRun
      _ _ _ _ coreBounds hCoreLink coreRun =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_vaultDepositCpi_ni bPv hNd hPvK0 hPvK5 hw0 hIxLen hRecNe hMktCap pvRun
        coreBounds hCoreLink coreRun hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultWithdrawCpi _ _ _ _ _ _ _ _ _ bPv hPvK0 _ hPvK5 _ hRecNe1 hRecNe2 hPre hCpiRun hCoreCpi =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_vaultWithdrawCpi_ni bPv hPvK0 hPvK5 hRecNe1 hRecNe2 hPre hCpiRun hCoreCpi
        hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultTakeoverCpi _ _ _ _ bPv hNd hPvK0 _ _ _ hw0 pvRun _ _ _ _ _ hInv coreBounds policy h22
      hSig hScope _ hNotVictim coreRun =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_vaultTakeoverCpi_ni bPv hNd hPvK0 hw0 pvRun hInv coreBounds policy h22 hSig hScope
        hNotVictim coreRun hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultSetMatcherCpi _ _ _ _ bPv _ _ _ pvRun _ _ _ _ coreBounds hCoreLink coreRun =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_vaultSetMatcherCpi_ni bPv pvRun coreBounds hCoreLink.2.2.2.2 coreRun
        hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultInitPflCpi metas signers ix post bounds coreRun =>
    obtain ⟨hP', hOpen', hFor⟩ := core_initPortfolio_signed_stutter hOpen hPflLk bounds coreRun
    obtain ⟨⟨va, hva, _, _, vMag⟩, _⟩ := id hLive
    have hVMagNz : byteArrayReadU32 va.data 0 ≠ 0 := by
      rw [vMag]
      decide
    have hV' := hFor cfg.vaultKey va hva hVMagNz
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    obtain ⟨r, hr, _, hNz⟩ := hRec.initReceipt
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor otherRecKey preRec hRecLk hNz
    exact ⟨wrap hP' hOpen' (.stutter rfl rfl hTot), hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | insRewCoreCpi op hOp metas signers ix post bounds hTok coreRun =>
    obtain ⟨hP', hOpen', hFor⟩ := core_ins_rew_cpi_stutter hOp hOpen hPflLk bounds hTok coreRun
    obtain ⟨hLive', hTot⟩ := vault_eq_of_foreign hLive (fun fk fa hFk hOwn =>
      ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl hFk hOwn, rfl, rfl⟩)
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRecLk rOwn
    exact ⟨wrap hP' hOpen' (.stutter rfl rfl hTot), hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩

/-- **Headline Multi-Program Non-Interference & Derived NAV Theorem (Issue #131):**
Across ANY multi-program trace (`onlyCap = true`: capital-flow/admin histories with unconditional
derived `NavPerShareNonDecreasing`, and `onlyCap = false` for arbitrary histories including takeovers and
`OracleAmmMatcher` fills), `cfg.lpPflKey` stays a live `OpenPortfolioAt`, `cfg.vaultKey` stays a
live `VaultLiveAt`, and every other LP's `ProtectedVaultReceipt` is preserved. -/
theorem vault_lp_history_rule_bounded_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {onlyCap : Bool} {c0 cN : AccountDb} {prePfl preRec : ChainAcct}
    (hist : VaultLpHistory cfg otherRecKey lpOwner onlyCap c0 cN)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c0 cfg.lpPflKey)
    (hPflLk : c0.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c0)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c0)
    (hRecLk : c0.accts otherRecKey = some preRec) :
    (∃ postPfl, cN.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda cN cfg.lpPflKey ∧
      VaultLpPortfolioTrace cfg onlyCap c0 prePfl cN postPfl ∧
      (onlyCap = true →
        NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
          (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey))) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey cN ∧
    (∃ postRec, cN.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner cN ∧
      vaultSharesOf cN otherRecKey = vaultSharesOf c0 otherRecKey ∧
      vaultPendingOf cN otherRecKey = vaultPendingOf c0 otherRecKey) := by
  induction hist with
  | refl onlyCap c =>
    exact ⟨⟨prePfl, hPflLk, hOpen, .refl onlyCap c prePfl, fun _ => navPerShare_nonDecreasing_refl _ _⟩,
      hLive, ⟨preRec, hRecLk, rfl, rfl, hRec, rfl, rfl⟩⟩
  | snocCapital _ step ih =>
    obtain ⟨⟨midPfl, hMidPfl, hOpenMid, hTrMid, _⟩, hLiveMid,
      ⟨midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩⟩ :=
      ih hOpen hPflLk hLive hRec hRecLk
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta, _⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    have hTr := VaultLpPortfolioTrace.snocCapital hTrMid hLiveMid.2 hDelta
    exact ⟨⟨postPfl, hPostPfl, hOpenPost, hTr, fun hTrue => by
        subst hTrue
        exact hTr.capitalFlow_navPerShare_nonDecreasing⟩,
      hLivePost, ⟨postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
        hShPost.trans hShMid, hPendPost.trans hPendMid⟩⟩
  | snocMarket _ step ih =>
    obtain ⟨⟨midPfl, hMidPfl, hOpenMid, hTrMid, _⟩, hLiveMid,
      ⟨midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩⟩ :=
      ih hOpen hPflLk hLive hRec hRecLk
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta, _⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    exact ⟨⟨postPfl, hPostPfl, hOpenPost, .snocMarket hTrMid hLiveMid.2 hDelta,
        fun hF => Bool.noConfusion hF⟩,
      hLivePost, ⟨postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
        hShPost.trans hShMid, hPendPost.trans hPendMid⟩⟩

/-- **Headline Derived NAV-per-Share Non-Dilution Theorem across ALL step kinds** (deposits,
paying withdrawals, cancels, setMatcher, takeovers, and trade steps): derives committed
`NavPerShareNonDecreasing` end-to-end with ZERO assumption on capital-flow/admin steps. -/
theorem vault_lp_nonNegPnl_history_nav_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c0 cN : AccountDb} {prePfl preRec : ChainAcct}
    (hist : VaultLpNonNegPnlHistory cfg otherRecKey lpOwner c0 cN)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c0 cfg.lpPflKey)
    (hPflLk : c0.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c0)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c0)
    (hRecLk : c0.accts otherRecKey = some preRec) :
    ∃ postPfl, cN.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda cN cfg.lpPflKey ∧
      VaultLpNonNegPnlTrace cfg c0 prePfl cN postPfl ∧
      NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
        (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey) ∧
      VaultLiveAt cfg.vaultProgId cfg.vaultKey cN ∧
      ∃ postRec, cN.accts otherRecKey = some postRec ∧
        postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
        ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner cN ∧
        vaultSharesOf cN otherRecKey = vaultSharesOf c0 otherRecKey ∧
        vaultPendingOf cN otherRecKey = vaultPendingOf c0 otherRecKey := by
  induction hist with
  | refl =>
    exact ⟨prePfl, hPflLk, hOpen, .refl c0 prePfl, navPerShare_nonDecreasing_refl _ _,
      hLive, preRec, hRecLk, rfl, rfl, hRec, rfl, rfl⟩
  | snocCapital _ step ih =>
    obtain ⟨midPfl, hMidPfl, hOpenMid, hTrMid, _, hLiveMid,
      midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩ := ih
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta, _⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    have hTr := VaultLpNonNegPnlTrace.snocCapital hTrMid hLiveMid.2 hDelta
    exact ⟨postPfl, hPostPfl, hOpenPost, hTr, hTr.navPerShare_nonDecreasing, hLivePost,
      postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
      hShPost.trans hShMid, hPendPost.trans hPendMid⟩
  | snocMarket _ step hPnl ih =>
    obtain ⟨midPfl, hMidPfl, hOpenMid, hTrMid, _, hLiveMid,
      midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩ := ih
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta, _⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    have hTr := VaultLpNonNegPnlTrace.snocMarket hTrMid hLiveMid.2 hDelta
      (hPnl midPfl postPfl hMidPfl hPostPfl)
    exact ⟨postPfl, hPostPfl, hOpenPost, hTr, hTr.navPerShare_nonDecreasing, hLivePost,
      postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
      hShPost.trans hShMid, hPendPost.trans hPendMid⟩

/-- Active AMM vaults (`ammCtx.paused = 0`) can NEVER execute `VaultTakeoverLiquidate` (Op 4). -/
theorem vault_lp_amm_takeover_excluded {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hActiveAmm : ∀ (ammCtx : AccountView),
      s.readU32 (ammCtx.dataPtr + 0) = MAGIC_MRET →
      s.readU8 (ammCtx.dataPtr + AmmOff.paused) = 0) :
    handleVaultTakeoverLiquidate input s ≠ .ok () t :=
  amm_vault_cannot_takeover room hi hActiveAmm

#print axioms vault_lp_step_rule_bounded_ni
#print axioms vault_lp_history_rule_bounded_ni
#print axioms vault_lp_nonNegPnl_history_nav_ni
#print axioms vault_lp_amm_takeover_excluded

end Percolator.Verify.TypedVaultLpHistory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpHistory."
