import Percolator.Verify.TypedVaultLpStepProof

/-!
Headline multi-program non-interference theorems for Vault LP portfolios, committed vault share
supply / NAV-per-share non-dilution, and other LPs' receipts (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpHistory

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenOwnerScopedHistory
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultTrace
open Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpCoreFrame
open Percolator.Verify.TypedVaultLpCoreCpi Percolator.Verify.TypedVaultLpOracleAmmBound
open Percolator.Verify.TypedVaultLpTakeoverCert Percolator.Verify.TypedVaultLpTakeoverCore
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpStepProof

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

/-- Single-step linked multi-program rule-bounded non-interference for:
1. the Vault LP portfolio `cfg.lpPflKey`,
2. the live Vault state account `cfg.vaultKey` and its committed `vaultTotalShares`,
3. any protected other LP's receipt `otherRecKey`. -/
theorem vault_lp_step_rule_bounded_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c c' : AccountDb} {prePfl preRec : ChainAcct}
    (step : VaultLpStep cfg otherRecKey lpOwner c c')
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  cases step with
  | tick _ acctsEq =>
    have hP' : c'.accts cfg.lpPflKey = some prePfl := acctsEq ▸ hPflLk
    have hR' : c'.accts otherRecKey = some preRec := acctsEq ▸ hRecLk
    obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva (acctsEq ▸ hva) rfl rfl
    exact ⟨⟨prePfl, hP', openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl,
        .stutter rfl rfl hTot⟩, hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | externalTx extProg neCore neVault _ _ _ run =>
    obtain ⟨a, old, live, _⟩ := id hOpen
    cases Option.some.inj (old.symm.trans hPflLk)
    obtain ⟨lamP', hLamLeP, hP'⟩ := run.ownerRule cfg.lpPflKey prePfl hPflLk (live.1.symm ▸ neCore.symm)
    obtain ⟨⟨va, hva, vOwn, _, _⟩, _⟩ := id hLive
    obtain ⟨lamV', _, hV'⟩ := run.ownerRule cfg.vaultKey va hva (vOwn.symm ▸ neVault.symm)
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    obtain ⟨lam', hLamLe, hR'⟩ := run.ownerRule otherRecKey preRec hRecLk (rOwn.symm ▸ neVault.symm)
    exact ⟨⟨{ prePfl with lamports := lamP' }, hP',
        openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl,
        .ownerScopedCore (.lamportCreditOnly ⟨rfl, rfl, hLamLeP⟩) hTot⟩, hLive',
      ⟨{ preRec with lamports := lam' }, hR', rfl, rfl,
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
        | ok value post => exact open_core_dispatch_delta hOpen hPflLk absent bounds policy h22 run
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
    exact ⟨⟨postPfl, hP', hOpen', .ownerScopedCore hDelta hTot⟩, hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | coreOracleAmmFill metas signers ix cpi post absent bounds policy b target coreRun
      ammInput sQuote tQuote ammRun hAgree hVaultRO hRecRO =>
    obtain ⟨postPfl, hP', hDelta⟩ := open_tradeWithMatcher_delta hOpen hPflLk absent bounds policy coreRun
    have hOpen' := (openPortfolioRuleDelta_preserves_owner hDelta).2.2 hOpen hPflLk hP'
    obtain ⟨hEnabled, hAmmBound, settlePre, ctx, k, ctxAcc, reqSeq, maxQty,
      hkIx, hKLo, hKHi, hC16, hC24, hCtxKey, hMagC, hStatC, hSeqC, hPxEq, hQtyEq, hQtyLe,
      hLoop, hLeg0, hLim⟩ :=
      composed_oracleAmm_core_lp_fill_rules hOpen hPflLk absent bounds policy b target coreRun ammRun hAgree
    obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
    have hV' := (receipt_readOnly_frame c metas signers post hVaultRO).trans hva
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    have hR' := (receipt_readOnly_frame c metas signers post hRecRO).trans hRecLk
    exact ⟨⟨postPfl, hP', hOpen', .oracleAmmFill hDelta hEnabled
        (.mk metas signers ix post (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen)
          ammInput sQuote tQuote hAmmBound settlePre ctx k ctxAcc reqSeq maxQty
          hkIx hKLo hKHi hC16 hC24 hCtxKey hMagC hStatC hSeqC hPxEq hQtyEq hQtyLe
          hLoop hLeg0 hLim) hTot⟩, hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | vaultCancelQueue metas signers ix post bounds hNoSign hPflRO run =>
    have hP' := (receipt_readOnly_frame c metas signers post hPflRO).trans hPflLk
    obtain ⟨hLive', hTot⟩ := pv_cancel_preserves_vault_live bounds hLive run
    obtain ⟨hRecEq, hRec', hSh, hPend⟩ := pv_cancel_withdraw_preserves_other_receipt bounds hRec hNoSign run
    exact ⟨⟨prePfl, hP', openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl,
        .stutter rfl rfl hTot⟩, hLive', ⟨preRec, hRecEq.trans hRecLk, rfl, rfl, hRec', hSh, hPend⟩⟩
  | vaultDispatchRO metas signers ix hCpi bounds _ hVaultRO hPflRO hRecRO =>
    have hP' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hPflLk hPflRO
    obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
    have hV' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hva hVaultRO
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    have hR' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hRecLk hRecRO
    exact ⟨⟨prePfl, hP', openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl,
        .stutter rfl rfl hTot⟩, hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | vaultDepositCpi _ _ _ _ _ bPv hPvK0 _ _ hw0 hIxLen hPflROPv hRecROPv pvRun hRead hSupply
      hHdr0 hMag0 _ _ _ _ coreBounds hCoreLink coreRun =>
    exact step_vaultDepositCpi_ni bPv hPvK0 hw0 hIxLen hPflROPv hRecROPv pvRun hRead hSupply
      hHdr0 hMag0 coreBounds hCoreLink coreRun hOpen hPflLk hLive hRec hRecLk
  | vaultWithdrawCpi _ _ _ _ _ _ _ _ _ _ _ bPv hPvK0 _ _ hw0 _ hPflROPv hRecROPv hTotPre hCapLe
      hPvSp pvRun hHdr0 hMag0 hTotPost hCoreCpi =>
    exact step_vaultWithdrawCpi_ni bPv hPvK0 hw0 hPflROPv hRecROPv hTotPre hCapLe hPvSp pvRun
      hHdr0 hMag0 hTotPost hCoreCpi hOpen hPflLk hLive hRec hRecLk
  | vaultTakeoverCpi pvMetas pvSigners pvIx pvCpi tPv bPv hPvK0 _ _ hw0 hPflROPv hRecROPv pvRun
      hHdr0 hMag0 hTotSame coreMetas coreSigners coreIx cpi postCore hInv coreBounds policy h22
      hSig hScope _ hNotVictim coreRun =>
    have hTotNat := vault_slot0_pre_totalShares bPv (by decide) hPvK0 hw0.1 hLive
    obtain ⟨hLivePv, hTotPv⟩ := vault_slot0_commit_readback bPv (by decide) hPvK0 hw0 hHdr0 hLive hMag0
      hTotSame (hTotNat.symm ▸ hLive.2)
    have hPPv := (receipt_readOnly_frame c pvMetas pvSigners tPv hPflROPv).trans hPflLk
    have hRPv := (receipt_readOnly_frame c pvMetas pvSigners tPv hRecROPv).trans hRecLk
    have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
    obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
    obtain ⟨_, ⟨after, hLkA, hDelta⟩, hFor⟩ := core_liquidate_takeover_keeper_delta hInv hOpenPv hPPv
      coreBounds policy h22 hSig hScope cfg.hProgNeSpl coreRun hNotVictim
    obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
      hFor fk fa hFk (hOwn.symm ▸ cfg.hVaultNeCore) (hOwn.symm ▸ cfg.hVaultNeSpl) (hOwn.symm ▸ cfg.hVaultNe2022))
    obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
    cases Option.some.inj (hr.symm.trans hRPv)
    obtain ⟨postRec, hR', hROwn, hRData⟩ := hFor otherRecKey preRec hRPv
      (rOwn.symm ▸ cfg.hVaultNeCore) (rOwn.symm ▸ cfg.hVaultNeSpl) (rOwn.symm ▸ cfg.hVaultNe2022)
    obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' hROwn hRData
    have hSpRoom : 256 ≤ (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi).stackSp.toNat := by
      change 256 ≤ STACK_MEM_HI.toNat
      decide
    obtain ⟨vault, ammCtx, mkt, victim, fee, pfl, feed, mid, gap, gapFee, preFee, preRaw, postFee,
      sGap, s1, s2, _, _, hMatcherEq, _, _, _, hPaused, _, _, hSpotGap, hFeeChk, _, hPostIm⟩ :=
      takeoverLiquidate_compiled_gates hSpRoom (Nat.le_refl _) pvRun
    have hGate : VaultTakeoverGateCert := .mk ACC_MEM_LO _ tPv vault ammCtx mkt victim fee pfl feed
      mid gap gapFee preFee preRaw postFee sGap s1 s2 pvRun hPaused hMatcherEq hSpotGap hFeeChk hPostIm
    have hTotAll : vaultTotalShares
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore) cfg.vaultKey =
        vaultTotalShares c cfg.vaultKey := hTotCore.trans (hTotPv.trans hTotNat)
    refine ⟨?_, hLive', postRec, hR', hROwn, hRData, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
    rcases hDelta with ⟨hOwnA, hDataA⟩ | hKeeper
    · exact ⟨after, hLkA, openPortfolio_of_owner_data hOpenPv hPPv hLkA hOwnA hDataA,
        .stutter hOwnA hDataA hTotAll⟩
    · exact ⟨after, hLkA, hKeeper.preserves_open.1, .vaultTakeover _ hKeeper hTotAll hGate⟩
  | vaultSetMatcherCpi pvMetas pvSigners pvIx pvCpi tPv bPv hPvK0 _ _ hw0 hPflROPv hRecROPv pvRun
      hHdr0 hMag0 hTotSame coreMetas coreSigners coreIx postCore coreBounds hCoreLink coreRun =>
    have hTotNat := vault_slot0_pre_totalShares bPv (by decide) hPvK0 hw0.1 hLive
    obtain ⟨hLivePv, hTotPv⟩ := vault_slot0_commit_readback bPv (by decide) hPvK0 hw0 hHdr0 hLive hMag0
      hTotSame (hTotNat.symm ▸ hLive.2)
    have hPPv := (receipt_readOnly_frame c pvMetas pvSigners tPv hPflROPv).trans hPflLk
    have hRPv := (receipt_readOnly_frame c pvMetas pvSigners tPv hRecROPv).trans hRecLk
    have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
    obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
    obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
      core_setPortfolioMatcher_signed_delta hOpenPv hPPv coreBounds coreRun
    obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
      ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore hFk hOwn, rfl, rfl⟩)
    obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
    cases Option.some.inj (hr.symm.trans hRPv)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore hRPv rOwn
    obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' rfl rfl
    obtain ⟨_, vault, payer, vaultPfl, vaultAuthPda, percProg, mc, _, _, _, _, _, _, _, _, _, _,
      _, _, hWasZero, _, hMcSize, hMcMagic, _⟩ := setVaultMatcher_compiled_one_shot_gates pvRun
    have hGate : VaultSetMatcherGateCert :=
      .mk ACC_MEM_LO _ tPv vault payer vaultPfl vaultAuthPda percProg mc pvRun hWasZero hMcSize hMcMagic
    have hTotAll : vaultTotalShares
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore) cfg.vaultKey =
        vaultTotalShares c cfg.vaultKey := hTotCore.trans (hTotPv.trans hTotNat)
    refine ⟨?_, hLive', preRec, hR', rfl, rfl, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
    rcases hPflRes with hEqA | hBind
    · exact ⟨after, hLkA, hOpen',
        .stutter (congrArg ChainAcct.owner hEqA) (congrArg ChainAcct.data hEqA) hTotAll⟩
    · exact ⟨after, hLkA, hOpen', .vaultSetMatcher (bPv.key 5)
        (by simpa only [hCoreLink.2.2, Option.getD_some] using hBind) hTotAll hGate⟩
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
    exact ⟨⟨prePfl, hP', hOpen', .stutter rfl rfl hTot⟩, hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | insRewCoreCpi op hOp metas signers ix post bounds hTok coreRun =>
    obtain ⟨hP', hOpen', hFor⟩ := core_ins_rew_cpi_stutter hOp hOpen hPflLk bounds hTok coreRun
    obtain ⟨hLive', hTot⟩ := vault_eq_of_foreign hLive (fun fk fa hFk hOwn =>
      ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl hFk hOwn, rfl, rfl⟩)
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRecLk rOwn
    exact ⟨⟨prePfl, hP', hOpen', .stutter rfl rfl hTot⟩, hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩

/-- **Headline Multi-Program Non-Interference Theorem (Issue #131):**
Across ANY multi-program trace mixing Core, linked `OracleAmmMatcher` quote-to-Core Op 23 fills,
linked atomic `PercolatorVault` + `Core` CPIs, Insurance/Reward Core CPIs, queue ops, ticks, and
external non-owner steps:
1. `cfg.lpPflKey` stays a live `OpenPortfolioAt` under `cfg.vaultAuthPda` and evolves ONLY by
   rule-bounded `VaultLpPortfolioTrace` deltas (with actual committed `NavPerShareNonDecreasing`
   on every deposit and withdrawal and leg-0 `OracleAmmMatcher` quote consumption on LP fills),
2. `cfg.vaultKey` stays a live `VaultLiveAt` with strictly positive committed `vaultTotalShares`,
3. Every other LP's `ProtectedVaultReceipt` keeps its exact `owner`, `data`, `vaultSharesOf`, and
   `vaultPendingOf`. -/
theorem vault_lp_history_rule_bounded_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c0 cN : AccountDb} {prePfl preRec : ChainAcct}
    (hist : VaultLpHistory cfg otherRecKey lpOwner c0 cN)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c0 cfg.lpPflKey)
    (hPflLk : c0.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c0)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c0)
    (hRecLk : c0.accts otherRecKey = some preRec) :
    (∃ postPfl, cN.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda cN cfg.lpPflKey ∧
      VaultLpPortfolioTrace cfg c0 prePfl cN postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey cN ∧
    (∃ postRec, cN.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner cN ∧
      vaultSharesOf cN otherRecKey = vaultSharesOf c0 otherRecKey ∧
      vaultPendingOf cN otherRecKey = vaultPendingOf c0 otherRecKey) := by
  induction hist with
  | refl => exact ⟨⟨prePfl, hPflLk, hOpen, .refl c0 prePfl⟩, hLive,
      ⟨preRec, hRecLk, rfl, rfl, hRec, rfl, rfl⟩⟩
  | snoc _ step ih =>
    obtain ⟨⟨midPfl, hMidPfl, hOpenMid, hTrMid⟩, hLiveMid,
      ⟨midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩⟩ := ih
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    exact ⟨⟨postPfl, hPostPfl, hOpenPost, .snoc hTrMid hDelta⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
        hShPost.trans hShMid, hPendPost.trans hPendMid⟩⟩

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
#print axioms vault_lp_amm_takeover_excluded

end Percolator.Verify.TypedVaultLpHistory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpHistory."
