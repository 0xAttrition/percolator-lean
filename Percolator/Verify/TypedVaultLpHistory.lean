import Percolator.Verify.TypedVaultLpStep

/-!
Headline multi-program non-interference theorems for Vault LP portfolios and other LPs' receipts
(Issue #131). Proves across arbitrary traces mixing Core, `OracleAmmMatcher`-pinned fills,
`PercolatorVault` (including `vaultAuthPda`-signed writable `WithdrawVault`, `VaultTakeoverLiquidate`,
`DepositVault`, `SetVaultMatcher`, `InitVaultPfl`, plus queue/AMM-exit ops), Insurance/Reward CPIs,
ticks, and external steps:
- `vault_lp_step_rule_bounded_ni` / `vault_lp_history_rule_bounded_ni`: preserves `OpenPortfolioAt`,
  bounds all LP portfolio changes by `VaultLpPortfolioTrace` (compiled `OracleAmmMatcher` quote +
  `limitPrice = 0` vs `limitPrice ≠ 0` bounds, pro-rata `WithdrawVault` & `NavPerShareNonDecreasing`,
  compiled `VaultTakeoverLiquidate` gates & keeper IM), and preserves every other LP's
  `ProtectedVaultReceipt`, `vaultSharesOf`, and `vaultPendingOf`.
- `vault_lp_amm_takeover_excluded`: active AMM vaults (`ammCtx.paused = 0`) cannot run Op 4.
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
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpOracleAmmBound Percolator.Verify.TypedVaultLpTakeoverCert
open Percolator.Verify.TypedVaultLpTakeoverCore Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpStep

/-- Arbitrary-length multi-program history of `VaultLpStep` transitions. -/
inductive VaultLpHistory (cfg : VaultLpConfig) (otherRecKey lpOwner : Pubkey) :
    AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : VaultLpHistory cfg otherRecKey lpOwner c c
  | snoc {c0 c1 c2 : AccountDb} :
      VaultLpHistory cfg otherRecKey lpOwner c0 c1 →
      VaultLpStep cfg otherRecKey lpOwner c1 c2 →
      VaultLpHistory cfg otherRecKey lpOwner c0 c2

private theorem openPortfolio_of_owner_data {p d o k : Pubkey} {c c' : AccountDb}
    {before after : ChainAcct}
    (hOpen : OpenPortfolioAt p d o c k) (hPre : c.accts k = some before)
    (hPost : c'.accts k = some after) (hOwn : after.owner = before.owner)
    (hData : after.data = before.data) : OpenPortfolioAt p d o c' k := by
  obtain ⟨a, ha, live, dex, own⟩ := hOpen
  cases Option.some.inj (ha.symm.trans hPre)
  have hPfl : pflOf after = pflOf before := by simp only [pflOf, hData]
  exact ⟨after, hPost, ⟨hOwn.trans live.1, hData ▸ live.2.1, hPfl ▸ live.2.2⟩,
    hPfl ▸ dex, hPfl ▸ own⟩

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

/-- Single-step multi-program rule-bounded non-interference for BOTH the Vault LP portfolio
`cfg.lpPflKey` AND any protected other LP's receipt `otherRecKey`. -/
theorem vault_lp_step_rule_bounded_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c c' : AccountDb} {prePfl preRec : ChainAcct}
    (step : VaultLpStep cfg otherRecKey lpOwner c c')
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg c c' prePfl postPfl) ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  cases step with
  | tick _ acctsEq =>
    have hP' : c'.accts cfg.lpPflKey = some prePfl := acctsEq ▸ hPflLk
    have hR' : c'.accts otherRecKey = some preRec := acctsEq ▸ hRecLk
    exact ⟨⟨prePfl, hP', openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl, .stutter rfl rfl⟩,
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | externalTx extProg neCore neVault _ _ _ run =>
    obtain ⟨a, old, live, _⟩ := id hOpen
    cases Option.some.inj (old.symm.trans hPflLk)
    obtain ⟨lamP', hLamLeP, hP'⟩ := run.ownerRule cfg.lpPflKey prePfl hPflLk (live.1.symm ▸ neCore.symm)
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    obtain ⟨lam', hLamLe, hR'⟩ := run.ownerRule otherRecKey preRec hRecLk (rOwn.symm ▸ neVault.symm)
    exact ⟨⟨{ prePfl with lamports := lamP' }, hP',
        openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl,
        .ownerScopedCore (.lamportCreditOnly ⟨rfl, rfl, hLamLeP⟩)⟩,
      ⟨{ preRec with lamports := lam' }, hR', rfl, rfl,
        hRec.of_lamportCreditOnly hRecLk hR' ⟨rfl, rfl, hLamLe⟩⟩⟩
  | coreDispatchNonOwner metas signers ix cpi bounds policy h22 scope hRecRO =>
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
    have hR' := exec_acct_readonly Core.dispatch cfg.w.progId signers ix cpi hRecLk hRecRO
    exact ⟨⟨postPfl, hP', hOpen', .ownerScopedCore hDelta⟩,
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | coreOracleAmmFill metas signers ix cpi post absent bounds policy b target coreRun
      ammInput sQuote tQuote ammRun hLpKey hRecRO =>
    obtain ⟨postPfl, hP', hDelta⟩ := open_tradeWithMatcher_delta hOpen hPflLk absent bounds policy coreRun
    have hOpen' := (openPortfolioRuleDelta_preserves_owner hDelta).2.2 hOpen hPflLk hP'
    obtain ⟨hEnabled, hAmmBound, settlePre, ctx, k, hKLo, hKHi, hLoop, hLim⟩ :=
      composed_oracleAmm_core_lp_fill_rules hOpen hPflLk absent bounds policy b target coreRun ammRun hLpKey
    have hR' := (receipt_readOnly_frame c metas signers post hRecRO).trans hRecLk
    exact ⟨⟨postPfl, hP', hOpen', .oracleAmmFill hDelta hEnabled
        (.mk metas signers ix post (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen)
          ammInput sQuote tQuote hAmmBound settlePre ctx k hKLo hKHi hLoop hLim)⟩,
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | vaultCancelQueue metas signers ix post bounds hNoSign hPflRO run =>
    have hP' : (commitTx c metas signers post).accts cfg.lpPflKey = some prePfl :=
      (receipt_readOnly_frame c metas signers post hPflRO).trans hPflLk
    obtain ⟨hRecEq, hRec', hSh, hPend⟩ := pv_cancel_withdraw_preserves_other_receipt bounds hRec hNoSign run
    exact ⟨⟨prePfl, hP', openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl, .stutter rfl rfl⟩,
      ⟨preRec, hRecEq.trans hRecLk, rfl, rfl, hRec', hSh, hPend⟩⟩
  | vaultDispatchRO metas signers ix hCpi bounds env hPflRO hRecRO =>
    have hP' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hPflLk hPflRO
    have hR' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hRecLk hRecRO
    exact ⟨⟨prePfl, hP', openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl, .stutter rfl rfl⟩,
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | vaultDepositCpi metas signers ix post bounds hTok run =>
    obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
      core_depositCollateral_signed_delta hOpen hPflLk bounds hTok run
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRecLk rOwn
    refine ⟨?_, preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩
    rcases hPflRes with hEqA | hPos
    · exact ⟨after, hLkA, hOpen', .stutter (congrArg ChainAcct.owner hEqA) (congrArg ChainAcct.data hEqA)⟩
    · have hLock : (pflOf after).totalLockedMm = (pflOf prePfl).totalLockedMm := by
        simpa only using congrArg PortfolioHeader.totalLockedMm hPos.2.2.2.1
      have hEq : VaultRealizedEquity after = VaultRealizedEquity prePfl + (byteArrayReadU64 ix 1).toNat := by
        unfold VaultRealizedEquity
        have hCap := hPos.2.2.2.2.1
        rw [hLock]
        omega
      exact ⟨after, hLkA, hOpen', .vaultDeposit (byteArrayReadU64 ix 1) hPos hEq
        (fun totSh hShPos hPosE => hEq ▸ navPerShare_nonDecreasing_of_deposit hShPos hPosE rfl)⟩
  | vaultWithdrawCpi metas signers ix post bounds hTok coreRun a pvIx curSlot cap mk nm sPv tPv hPvSp pvRun =>
    obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
      core_withdrawCollateral_signed_delta hOpen hPflLk bounds hTok coreRun
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRecLk rOwn
    obtain ⟨hBurnPos, hBurnLeCur, hCurLeTot, hDead, payout, uPv, hProRata, hPayLe, hNav, hCpiTail⟩ :=
      withdraw_b1_prorata_and_nondilution hPvSp pvRun
    have hGate : VaultWithdrawGateCert := .mk a pvIx curSlot cap mk nm sPv tPv uPv payout pvRun
      hBurnPos (Nat.le_trans hBurnLeCur hCurLeTot) hDead hPayLe hProRata hNav hCpiTail
    refine ⟨?_, preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩
    rcases hPflRes with hEqA | hDeb
    · exact ⟨after, hLkA, hOpen', .stutter (congrArg ChainAcct.owner hEqA) (congrArg ChainAcct.data hEqA)⟩
    · have hLock : (pflOf after).totalLockedMm = (pflOf prePfl).totalLockedMm := by
        simpa only using congrArg PortfolioHeader.totalLockedMm hDeb.2.2.2.2.1
      have hEq : VaultRealizedEquity after = VaultRealizedEquity prePfl - (byteArrayReadU64 ix 1).toNat := by
        unfold VaultRealizedEquity
        have hLe := hDeb.2.1
        have hCap := hDeb.2.2.2.2.2.1
        rw [hLock]
        omega
      exact ⟨after, hLkA, hOpen', .vaultWithdraw (byteArrayReadU64 ix 1) hDeb hEq hGate⟩
  | vaultTakeoverCpi metas signers ix cpi post hInv bounds policy h22 hSig hScope coreRun hNotVictim
      pvIn sPv tPv hSpLo hSpHi pvRun =>
    obtain ⟨_, ⟨after, hLkA, hDelta⟩, hFor⟩ := core_liquidate_takeover_keeper_delta hInv hOpen hPflLk
      bounds policy h22 hSig hScope cfg.hProgNeSpl coreRun hNotVictim
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    obtain ⟨postRec, hR', hROwn, hRData⟩ := hFor otherRecKey preRec hRecLk
      (rOwn.symm ▸ cfg.hVaultNeCore) (rOwn.symm ▸ cfg.hVaultNeSpl) (rOwn.symm ▸ cfg.hVaultNe2022)
    obtain ⟨vault, ammCtx, mkt, victim, fee, pfl, feed, mid, gap, gapFee, preFee, preRaw, postFee,
      sGap, s1, s2, _, _, hMatcherEq, _, _, _, hPaused, _, _, hSpotGap, hFeeChk, _, hPostIm⟩ :=
      takeoverLiquidate_compiled_gates hSpLo hSpHi pvRun
    have hGate : VaultTakeoverGateCert := .mk pvIn sPv tPv vault ammCtx mkt victim fee pfl feed
      mid gap gapFee preFee preRaw postFee sGap s1 s2 pvRun hPaused hMatcherEq hSpotGap hFeeChk hPostIm
    refine ⟨?_, postRec, hR', hROwn, hRData, hRec.of_owner_data_eq hRecLk hR' hROwn hRData⟩
    rcases hDelta with ⟨hOwnA, hDataA⟩ | hKeeper
    · exact ⟨after, hLkA, openPortfolio_of_owner_data hOpen hPflLk hLkA hOwnA hDataA,
        .stutter hOwnA hDataA⟩
    · exact ⟨after, hLkA, hKeeper.preserves_open.1, .vaultTakeover hKeeper hGate⟩
  | vaultSetMatcherCpi metas signers ix post bounds coreRun pvIn sPv tPv pvRun =>
    obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
      core_setPortfolioMatcher_signed_delta hOpen hPflLk bounds coreRun
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore hRecLk rOwn
    obtain ⟨_, vault, payer, vaultPfl, vaultAuthPda, percProg, mc, _, _, _, _, _, _, _, _, _, _,
      _, _, hWasZero, _, hMcSize, hMcMagic, _⟩ := setVaultMatcher_compiled_one_shot_gates pvRun
    have hGate : VaultSetMatcherGateCert :=
      .mk pvIn sPv tPv vault payer vaultPfl vaultAuthPda percProg mc pvRun hWasZero hMcSize hMcMagic
    refine ⟨?_, preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩
    rcases hPflRes with hEqA | hBind
    · exact ⟨after, hLkA, hOpen', .stutter (congrArg ChainAcct.owner hEqA) (congrArg ChainAcct.data hEqA)⟩
    · exact ⟨after, hLkA, hOpen',
        .vaultSetMatcher ((metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero) hBind hGate⟩
  | vaultInitPflCpi metas signers ix post bounds coreRun =>
    obtain ⟨hP', hOpen', hFor⟩ := core_initPortfolio_signed_stutter hOpen hPflLk bounds coreRun
    obtain ⟨r, hr, _, hNz⟩ := hRec.initReceipt
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor otherRecKey preRec hRecLk hNz
    exact ⟨⟨prePfl, hP', hOpen', .stutter rfl rfl⟩,
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | insRewCoreCpi op hOp metas signers ix post bounds hTok coreRun =>
    obtain ⟨hP', hOpen', hFor⟩ := core_ins_rew_cpi_stutter hOp hOpen hPflLk bounds hTok coreRun
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRecLk rOwn
    exact ⟨⟨prePfl, hP', hOpen', .stutter rfl rfl⟩,
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩

/-- **Headline Multi-Program Non-Interference Theorem (Issue #131):**
Across ANY multi-program trace mixing Core steps, compiled `OracleAmmMatcher`-pinned LP fills,
`PercolatorVault` companion steps (including `vaultAuthPda`-signed LP-portfolio-writable
`WithdrawVault`, `VaultTakeoverLiquidate`, `DepositVault`, `SetVaultMatcher`, `InitVaultPfl`,
plus queue/AMM-exit ops), Insurance/Reward Core CPIs, ticks, and external non-owner steps:
1. The Vault LP portfolio stays a live `OpenPortfolioAt` under `cfg.vaultAuthPda`,
2. Its state evolves ONLY by rule-bounded `VaultLpPortfolioTrace` deltas,
3. Every other LP's `ProtectedVaultReceipt` keeps its exact `owner`, `data`, `vaultSharesOf`, and
   `vaultPendingOf`. -/
theorem vault_lp_history_rule_bounded_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c0 cN : AccountDb} {prePfl preRec : ChainAcct}
    (hist : VaultLpHistory cfg otherRecKey lpOwner c0 cN)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c0 cfg.lpPflKey)
    (hPflLk : c0.accts cfg.lpPflKey = some prePfl)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c0)
    (hRecLk : c0.accts otherRecKey = some preRec) :
    (∃ postPfl, cN.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda cN cfg.lpPflKey ∧
      VaultLpPortfolioTrace cfg c0 prePfl cN postPfl) ∧
    (∃ postRec, cN.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner cN ∧
      vaultSharesOf cN otherRecKey = vaultSharesOf c0 otherRecKey ∧
      vaultPendingOf cN otherRecKey = vaultPendingOf c0 otherRecKey) := by
  induction hist with
  | refl => exact ⟨⟨prePfl, hPflLk, hOpen, .refl c0 prePfl⟩, ⟨preRec, hRecLk, rfl, rfl, hRec, rfl, rfl⟩⟩
  | snoc _ step ih =>
    obtain ⟨⟨midPfl, hMidPfl, hOpenMid, hTrMid⟩,
      ⟨midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩⟩ := ih
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta⟩,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hRecMid hMidRec
    exact ⟨⟨postPfl, hPostPfl, hOpenPost, .snoc hTrMid hDelta⟩,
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
