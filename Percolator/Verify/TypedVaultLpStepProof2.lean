import Percolator.Verify.TypedVaultLpStepProof

/-!
Per-step proofs for linked atomic `vaultTakeoverCpi` and `vaultSetMatcherCpi` (Issue #131,
Astra 6.3 Findings #3, #4).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpStepProof2

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpTakeoverLink
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpOracleAmmBound Percolator.Verify.TypedVaultLpOracleAmmWriteback
open Percolator.Verify.TypedVaultLpTakeoverCert Percolator.Verify.TypedVaultLpTakeoverCore
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpStepProof
open Percolator.Verify.TypedVaultLpDeferredCpi

/-- Linked `vaultTakeoverCpi` step proof: writable `lpPflKey` allowed under `deferredCoreCpiHandler`,
exact 9-account Core Op 12 linkage with `mode = 1` at byte 1 and `qty` at byte 2. -/
theorem step_vaultTakeoverCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
    (hNd : ∀ i : Fin 13, bPv.nonDup i = true)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
    (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray}
    {cpi : VerifyCpiHandler} {postCore : SvmState}
    (hInv : cfg.w.Inv (commitTx c pvMetas pvSigners tPv))
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (policy : CpiPolicyAgave cfg.w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
    (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas coreSigners)
    (hScope : cfg.w.VaultSeedScope .liquidate coreMetas)
    (hNotVictim : ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
      coreIx cfg.w.progId 7, cfg.lpPflKey ≠ bC.key 2)
    (coreRun : handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId cpi) =
        .ok () postCore)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  obtain ⟨hLivePv, hTotPv, hOtherPv⟩ := pv_takeover_commit_frame bPv hNd hPvK0 hw0 hLive pvRun
  have hPPv := (hOtherPv cfg.lpPflKey prePfl hPflLk (lpPfl_ne_vaultKey hOpen hPflLk hLive)).trans hPflLk
  have hRPv := (hOtherPv otherRecKey preRec hRecLk (otherRec_ne_vaultKey hLive hRec hRecLk)).trans hRecLk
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
  have hSpRoom : 256 ≤ (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId
      deferredCoreCpiHandler).stackSp.toNat := by
    change 256 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨vault, ammCtx, mkt, victim, fee, pfl, feed, mid, gap, gapFee, preFee, preRaw, postFee,
    sGap, s1, s2, _, _, hMatcherEq, _, _, _, hPaused, _, _, hSpotGap, hFeeChk, _, hPostIm⟩ :=
    takeoverLiquidate_compiled_gates hSpRoom (Nat.le_refl _) pvRun
  have hGate : VaultTakeoverGateCert := .mk ACC_MEM_LO _ tPv vault ammCtx mkt victim fee pfl feed
    mid gap gapFee preFee preRaw postFee sGap s1 s2 pvRun hPaused hMatcherEq hSpotGap hFeeChk hPostIm
  have hTotAll := hTotCore.trans hTotPv
  refine ⟨?_, hLive', postRec, hR', hROwn, hRData, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
  rcases hDelta with ⟨hOwnA, hDataA⟩ | hKeeper
  · exact ⟨after, hLkA, openPortfolio_of_owner_data hOpenPv hPPv hLkA hOwnA hDataA,
      .stutter hOwnA hDataA hTotAll⟩
  · exact ⟨after, hLkA, hKeeper.preserves_open.1, .vaultTakeover _ hKeeper hTotAll hGate⟩

/-- Linked `vaultSetMatcherCpi` step proof: writable `lpPflKey` allowed under `deferredCoreCpiHandler`,
exact 3-account Core Op 22 linkage. -/
theorem step_vaultSetMatcherCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 6)
    (pvRun : handleSetVaultMatcher ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray} {postCore : SvmState}
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (hCoreK2 : (coreMetas[2]?).map TxAccMeta.key = some (bPv.key 5))
    (coreRun : handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
        .ok () postCore)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .capitalFlow c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have hPvFrame := pv_setMatcher_commit_frame bPv.hB pvRun
  obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
  obtain ⟨hLivePv, hTotPv⟩ := hLive.of_owner_data_eq hva ((hPvFrame cfg.vaultKey va hva).trans hva) rfl rfl
  have hPPv := (hPvFrame cfg.lpPflKey prePfl hPflLk).trans hPflLk
  have hRPv := (hPvFrame otherRecKey preRec hRecLk).trans hRecLk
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
  have hTotAll := hTotCore.trans hTotPv
  refine ⟨?_, hLive', preRec, hR', rfl, rfl, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
  rcases hPflRes with hEqA | hBind
  · exact ⟨after, hLkA, hOpen',
      .stutter (congrArg ChainAcct.owner hEqA) (congrArg ChainAcct.data hEqA) hTotAll⟩
  · exact ⟨after, hLkA, hOpen', .vaultSetMatcher (bPv.key 5)
      (by simpa only [hCoreK2, Option.getD_some] using hBind) hTotAll hGate⟩

/-- Linked `coreOracleAmmFill` step proof: composes Core Op 23 with compiled `OracleAmmMatcher`
via real `oracleAmmCpiHandler` and derived 32-byte `sysInvokeSignedC` writeback. -/
theorem step_coreOracleAmmFill_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ammInput : Ptr} {sSeed post : SvmState}
    (absent : cfg.vaultAuthPda ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave cfg.w.progId (oracleAmmCpiHandler ammInput sSeed))
    (b : TxSlotBundle c metas signers ix cfg.w.progId 6) (target : cfg.lpPflKey = b.key 3)
    (hLen5Max : ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).acct 5).data.size ≤
      MAX_ACCOUNT_DATA_LEN.toNat)
    (coreRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix cfg.w.progId
        (oracleAmmCpiHandler ammInput sSeed)) = .ok () post)
    (hAmmCtx : ∀ (sM : SvmState) (f : TypedReduceOnlyMultiLegDispatch.MatcherFront)
        (ctxAcc feedAcc lpPfl : AccountView) (ix' : LeanSVM.ByteSlice) (progId : Ptr),
      TypedReduceOnlyMultiLegDispatch.matcherFront ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix cfg.w.progId
          (oracleAmmCpiHandler ammInput sSeed)) = .ok f sM →
      Input.parseStrict3 ammInput PErr.aliasedAccounts { sSeed with mem := sM.mem } =
        .ok (ctxAcc, feedAcc, lpPfl, ix', progId) { sSeed with mem := sM.mem } →
      ctxAcc.dataPtr = (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 5 ∧
      SpanValid ctxAcc.dataPtr AmmOff.size ∧
      readPubkey { sSeed with mem := sM.mem } (AccountView.keyPtr ctxAcc) =
        (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).key 5 ∧
      readPubkey { sSeed with mem := sM.mem } (AccountView.keyPtr lpPfl) = cfg.lpPflKey)
    (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
    (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx c metas signers post
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  obtain ⟨postPfl, hP', hDelta⟩ := open_tradeWithMatcher_delta hOpen hPflLk absent bounds policy coreRun
  have hOpen' := (openPortfolioRuleDelta_preserves_owner hDelta).2.2 hOpen hPflLk hP'
  obtain ⟨hEnabled, hBandRules, f, sM, sC, settlePre, tQuote, ctxAcc, reqSeq, maxQty,
    hFront, hSys, hAmmRun, hBack, hLoop, hAmmBound, hkIx, hKLo, hKHi, hC16, hC24,
    hPtrEq, hCtxKey, hWrite32, hMagC, hStatC, hSeqC, hPxEq, hQtyEq, hQtyLe, hLim0, hLimAll⟩ :=
    composed_oracleAmm_core_lp_fill_rules hOpen hPflLk absent bounds policy b target hLen5Max
      coreRun hAmmCtx
  obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
  have hV' := (receipt_readOnly_frame c metas signers post hVaultRO).trans hva
  obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
  have hR' := (receipt_readOnly_frame c metas signers post hRecRO).trans hRecLk
  exact ⟨⟨postPfl, hP', hOpen', .oracleAmmFill hDelta hEnabled
      (.mk metas signers ix ammInput sSeed post (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen)
        coreRun rfl f sM sC settlePre tQuote ctxAcc reqSeq maxQty hFront hSys hAmmRun hBack hLoop
        hAmmBound hkIx hKLo hKHi hC16 hC24 hPtrEq hCtxKey hWrite32 hMagC hStatC hSeqC hPxEq
        hQtyEq hQtyLe hLim0 hLimAll hBandRules) hTot⟩, hLive',
    ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩

#print axioms step_vaultTakeoverCpi_ni
#print axioms step_vaultSetMatcherCpi_ni
#print axioms step_coreOracleAmmFill_ni

end Percolator.Verify.TypedVaultLpStepProof2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStepProof2."
