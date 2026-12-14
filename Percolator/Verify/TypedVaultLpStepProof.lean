import Percolator.Verify.TypedVaultLpStep

/-!
Per-step proofs for the four linked atomic `PercolatorVault` + `Core` CPI transitions
(`vaultDepositCpi`, `vaultWithdrawCpi`, `vaultTakeoverCpi`, `vaultSetMatcherCpi`) (Issue #131,
Astra 6.3 Findings #1, #2, #3, #4).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpStepProof

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpDepositLink
open Percolator.Verify.TypedVaultLpWithdrawLink Percolator.Verify.TypedVaultLpTakeoverLink
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpTakeoverCert Percolator.Verify.TypedVaultLpTakeoverCore
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpWithdrawPre

theorem openPortfolio_of_owner_data {p d o k : Pubkey} {c c' : AccountDb}
    {before after : ChainAcct}
    (hOpen : OpenPortfolioAt p d o c k) (hPre : c.accts k = some before)
    (hPost : c'.accts k = some after) (hOwn : after.owner = before.owner)
    (hData : after.data = before.data) : OpenPortfolioAt p d o c' k := by
  obtain ⟨a, ha, live, dex, own⟩ := hOpen
  cases Option.some.inj (ha.symm.trans hPre)
  have hPfl : pflOf after = pflOf before := by simp only [pflOf, hData]
  exact ⟨after, hPost, ⟨hOwn.trans live.1, hData ▸ live.2.1, hPfl ▸ live.2.2⟩,
    hPfl ▸ dex, hPfl ▸ own⟩

theorem vault_eq_of_foreign {cfg : VaultLpConfig} {c c' : AccountDb}
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hFor : ∀ fk fa, c.accts fk = some fa → fa.owner = cfg.vaultProgId →
      ∃ fa', c'.accts fk = some fa' ∧ fa'.owner = fa.owner ∧ fa'.data = fa.data) :
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey := by
  obtain ⟨⟨va, hva, vOwn, _, _⟩, _⟩ := id hLive
  obtain ⟨va', hva', hOwn', hData'⟩ := hFor cfg.vaultKey va hva vOwn
  exact hLive.of_owner_data_eq hva hva' hOwn' hData'

theorem otherRec_ne_vaultKey {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey} {c : AccountDb}
    {preRec : ChainAcct}
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) : otherRecKey ≠ cfg.vaultKey := by
  intro hEq
  obtain ⟨⟨va, hva, _, _, vMag⟩, _⟩ := hLive
  obtain ⟨r, hr, _, _, rMag, _⟩ := hRec.1
  rw [hEq] at hRecLk hr
  have h1 : va = preRec := Option.some.inj (hva.symm.trans hRecLk)
  have h2 : r = preRec := Option.some.inj (hr.symm.trans hRecLk)
  rw [h1] at vMag
  rw [h2] at rMag
  exact (by decide : MAGIC_PVAULT ≠ MAGIC_PVREC) (vMag.symm.trans rMag)

theorem lpPfl_ne_vaultKey {cfg : VaultLpConfig} {c : AccountDb} {prePfl : ChainAcct}
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c) : cfg.lpPflKey ≠ cfg.vaultKey := by
  intro hEq
  obtain ⟨a, ha, live, _, _⟩ := hOpen
  obtain ⟨⟨va, hva, vOwn, _, _⟩, _⟩ := hLive
  cases Option.some.inj (ha.symm.trans hPflLk)
  rw [hEq] at hPflLk
  cases Option.some.inj (hva.symm.trans hPflLk)
  exact cfg.hVaultNeCore (vOwn.symm.trans live.1)

/-- Linked `vaultDepositCpi` step proof (writable `lpPflKey` allowed in `pvMetas`, non-vacuous
`hMktCap`, exact 7-account Core Op 6 linkage). -/
theorem step_vaultDepositCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 10)
    (hNd : ∀ i : Fin 10, bPv.nonDup i = true)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK5 : bPv.key 5 = cfg.lpPflKey)
    (hw0 : TxCommitFrame.WritableSlot bPv 0) (hIxLen : 9 ≤ pvIx.size)
    (hRecNe : bPv.key 1 ≠ otherRecKey)
    (hMktCap : ∀ prePfl, c.accts cfg.lpPflKey = some prePfl →
      ((pflOf prePfl).totalIm = 0 → pvMetas.length ≤ 18) ∧ pvMetas.length ≤ 27)
    (pvRun : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray} {postCore : SvmState}
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (hCoreLink : bPv.key 2 ∈ coreSigners ∧
      TxBuilderAuto.byteArrayReadU8 coreIx 0 = IxOp.depositCollateral ∧
      byteArrayReadU64 coreIx 1 = byteArrayReadU64 pvIx 1 ∧
      ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
        coreIx cfg.w.progId 7,
        bC.key 0 = bPv.key 4 ∧ bC.key 1 = bPv.key 5 ∧ bC.key 2 = bPv.key 2 ∧
        bC.key 3 = bPv.key 3 ∧ bC.key 4 = bPv.key 6 ∧ bC.key 5 = bPv.key 7 ∧
        bC.key 6 = bPv.key 8 ∧ bC.key 6 = splTokenProgId)
    (coreRun : handleDepositCollateral ACC_MEM_LO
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
  have hPflSz : prePfl.data.size = PflOff.size.toNat := by
    obtain ⟨a, ha, live, _, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    exact live.2.1
  obtain ⟨mintSh, hMintC, hLivePv, hTotPv, _, hPflPvEq, hOtherPvEq⟩ :=
    pv_deposit_commit_supply_and_nav bPv hNd hPvK0 hPvK5 hw0 hIxLen hLive hPflLk hPflSz
      (hMktCap prePfl hPflLk) pvRun
  have hPPv := hPflPvEq.trans hPflLk
  have hRPv := (hOtherPvEq otherRecKey preRec hRecLk
    (otherRec_ne_vaultKey hLive hRec hRecLk) hRecNe.symm).trans hRecLk
  have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
  obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
  obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
    core_depositCollateral_signed_delta hOpenPv hPPv coreBounds
      (fun bC => (hCoreLink.2.2.2 bC).2.2.2.2.2.2.2) coreRun
  obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
    ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl hFk hOwn, rfl, rfl⟩)
  obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
  cases Option.some.inj (hr.symm.trans hRPv)
  have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRPv rOwn
  obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' rfl rfl
  refine ⟨?_, hLive', preRec, hR', rfl, rfl, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
  rcases hPflRes with ⟨hNoHit, _⟩ | hPos
  · exact False.elim (hNoHit (fun bC => hPvK5.symm.trans (hCoreLink.2.2.2 bC).2.1.symm))
  · have hLock : (pflOf after).totalLockedMm = (pflOf prePfl).totalLockedMm := by
      simpa only using congrArg PortfolioHeader.totalLockedMm hPos.2.2.2.1
    have hEq : VaultRealizedEquity after = VaultRealizedEquity prePfl + (byteArrayReadU64 pvIx 1).toNat := by
      unfold VaultRealizedEquity
      have hCap := hPos.2.2.2.2.1
      rw [hCoreLink.2.2.1] at hCap
      rw [hLock]
      omega
    exact ⟨after, hLkA, hOpen', .vaultDeposit (byteArrayReadU64 pvIx 1) mintSh
      (hCoreLink.2.2.1 ▸ hPos) hEq hMintC (hTotCore.trans hTotPv)⟩

/-- Linked `vaultWithdrawCpi` step proof: deterministic `pvWithdrawPreCpi` + `hwCpi` handling BOTH
`payout = 0` AND positive-payout (`0 < payout`) Core Op 7 debits with writable `lpPflKey`! -/
theorem step_vaultWithdrawCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c c' : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {a : TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 11)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK5 : bPv.key 5 = cfg.lpPflKey)
    (hRecNe1 : bPv.key 1 ≠ otherRecKey) (hRecNe2 : bPv.key 2 ≠ otherRecKey)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok (a, payout, mk, nm) uB2)
    (hCpiRun : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () tPv)
    (hCoreCpi :
      (payout = 0 ∧ c' = commitTx c pvMetas pvSigners tPv) ∨
      (0 < payout.toNat ∧ ∃ (coreMetas : List TxAccMeta) (coreSigners : List Pubkey)
          (coreIx : ByteArray) (postCore : SvmState),
        AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx ∧
        cfg.vaultAuthPda ∈ coreSigners ∧
        TxBuilderAuto.byteArrayReadU8 coreIx 0 = IxOp.withdrawCollateral ∧
        byteArrayReadU64 coreIx 1 = payout ∧
        (∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
          coreIx cfg.w.progId 7,
          bC.key 0 = bPv.key 4 ∧ bC.key 1 = bPv.key 5 ∧ bC.key 2 = bPv.key 6 ∧
          bC.key 3 = bPv.key 3 ∧ bC.key 4 = bPv.key 7 ∧ bC.key 5 = bPv.key 8 ∧
          bC.key 6 = bPv.key 9 ∧ bC.key 6 = splTokenProgId) ∧
        handleWithdrawCollateral ACC_MEM_LO
          (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
            .ok () postCore ∧
        c' = commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore))
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .capitalFlow c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have hPflSz : prePfl.data.size = PflOff.size.toNat := by
    obtain ⟨pa, ha, live, _, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    exact live.2.1
  have hK0 : (pvMetas[0]?).map TxAccMeta.key = some cfg.vaultKey := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    exact congrArg some hPvK0
  have hK5 : (pvMetas[5]?).map TxAccMeta.key = some cfg.lpPflKey := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    exact congrArg some hPvK5
  have hNe1 : (pvMetas[1]?).map TxAccMeta.key ≠ some otherRecKey := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    intro hEq
    exact hRecNe1 (Option.some.inj hEq)
  have hNe2 : (pvMetas[2]?).map TxAccMeta.key ≠ some otherRecKey := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    intro hEq
    exact hRecNe2 (Option.some.inj hEq)
  obtain ⟨hBurnPos, hBurnLe, hDead, hLivePv, hTotPv, hProRataE, hPayLe, _, hPflPvEq, hOtherPvEq⟩ :=
    pv_withdraw_commit_supply_and_nav bPv.hB hK0 hK5 hLive hPflLk hPflSz hPre hCpiRun
  have hPPv := hPflPvEq.trans hPflLk
  have hRPv := (hOtherPvEq otherRecKey preRec hRecLk
    (otherRec_ne_vaultKey hLive hRec hRecLk) hNe1 hNe2).trans hRecLk
  have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
  obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
  have hGate : VaultWithdrawGateCert cfg c (byteArrayReadU64 pvIx 1) payout :=
    .mk pvMetas pvSigners pvIx a mk nm uB2 tPv hPre hCpiRun
      (handleWithdrawVault_of_preCpi hPre hCpiRun) rfl hBurnPos hDead
  rcases hCoreCpi with ⟨rfl, rfl⟩ |
      ⟨hPPos, coreMetas, coreSigners, coreIx, postCore, coreBounds, _, _, hIxPay, hCoreLink, coreRun, rfl⟩
  · refine ⟨⟨prePfl, hPPv, hOpenPv, .vaultWithdraw (byteArrayReadU64 pvIx 1) 0
        (Or.inl ⟨rfl, rfl, rfl⟩) (by simp) hBurnLe hPayLe hTotPv hProRataE hGate⟩,
      hLivePv, preRec, hRPv, rfl, rfl, hRecPv, hShPv, hPendPv⟩
  · obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
      core_withdrawCollateral_signed_delta hOpenPv hPPv coreBounds
        (fun bC => (hCoreLink bC).2.2.2.2.2.2.2) coreRun
    obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
      ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl hFk hOwn, rfl, rfl⟩)
    obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
    cases Option.some.inj (hr.symm.trans hRPv)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRPv rOwn
    obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' rfl rfl
    refine ⟨?_, hLive', preRec, hR', rfl, rfl, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
    rcases hPflRes with ⟨hNoHit, _⟩ | hDeb
    · exact False.elim (hNoHit (fun bC => hPvK5.symm.trans (hCoreLink bC).2.1.symm))
    · have hLock : (pflOf after).totalLockedMm = (pflOf prePfl).totalLockedMm := by
        simpa only using congrArg PortfolioHeader.totalLockedMm hDeb.2.2.2.2.1
      have hEq : VaultRealizedEquity after = VaultRealizedEquity prePfl - payout.toNat := by
        unfold VaultRealizedEquity
        have hLe := hDeb.2.1
        have hCap := hDeb.2.2.2.2.2.1
        rw [hIxPay] at hLe hCap
        rw [hLock]
        omega
      exact ⟨after, hLkA, hOpen', .vaultWithdraw (byteArrayReadU64 pvIx 1) payout
        (Or.inr ⟨hPPos, hIxPay ▸ hDeb⟩) hEq hBurnLe hPayLe (hTotCore.trans hTotPv) hProRataE hGate⟩

#print axioms openPortfolio_of_owner_data
#print axioms vault_eq_of_foreign
#print axioms otherRec_ne_vaultKey
#print axioms lpPfl_ne_vaultKey
#print axioms step_vaultDepositCpi_ni
#print axioms step_vaultWithdrawCpi_ni

end Percolator.Verify.TypedVaultLpStepProof

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStepProof."
