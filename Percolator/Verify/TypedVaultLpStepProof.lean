import Percolator.Verify.TypedVaultLpStep

/-!
Per-step proofs for the four linked atomic `PercolatorVault` + `Core` CPI transitions
(`vaultDepositCpi`, `vaultWithdrawCpi`, `vaultTakeoverCpi`, `vaultSetMatcherCpi`) (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpStepProof

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpCoreFrame
open Percolator.Verify.TypedVaultLpCoreCpi Percolator.Verify.TypedVaultLpTakeoverCert
open Percolator.Verify.TypedVaultLpTakeoverCore Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpStep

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

/-- Linked `vaultDepositCpi` step proof: proves committed `VaultLiveAt`, exact `totalShares`
minting, actual committed `NavPerShareNonDecreasing`, and other-LP receipt preservation. -/
theorem step_vaultDepositCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {pvCpi : VerifyCpiHandler} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 10)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
    (hIxLen : 9 ≤ pvIx.size)
    (hPflROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
    (hRecROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ otherRecKey)
    (pvRun : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi) = .ok () tPv)
    (hRead : ∀ (prePfl : ChainAcct), c.accts cfg.lpPflKey = some prePfl →
      ∀ (receipt : Ptr) (vaultPfl : AccountView) (nMkts : UInt64)
        (pre navOut aligned : SvmState) (percProg : AccountView) (mCtx curSlot navDep : UInt64),
      loadFreshPvNav (bPv.dataPtr 0) vaultPfl percProg mCtx curSlot 1 pre = .ok (navDep, navDep) navOut →
      pvCheckDepositSpotAligned (bPv.dataPtr 0) vaultPfl percProg mCtx false navOut = .ok () aligned →
      DepositReadLayout (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi)
        (bPv.slotPtr 0) receipt vaultPfl ∧ nMkts.toNat ≤ 8 ∧ 8 ≤ aligned.stackSp.toNat ∧
        VaultRealizedEquity prePfl ≤ navDep.toNat)
    (hSupply : ∀ (receipt : Ptr) (vaultPfl percProg depositor depositorTok dex mint dexVault
        tokProg : AccountView) (curSlot amount mintSh newTotSh : UInt64) (sPre sPost : SvmState),
      pvApplyDepositReceipt (AccountView.dataPtr receipt) (bPv.dataPtr 0)
        ((serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi).readU32
          (AccountView.dataPtr receipt + PvRecOff.magic) != 0) curSlot amount
        mintSh newTotSh sPre = .ok () sPost →
      depositTransferTail percProg dex vaultPfl depositor depositorTok mint dexVault tokProg
        amount sPost = .ok () tPv →
      SpanValid (AccountView.dataPtr receipt) PvRecOff.size ∧
      SpanValid (bPv.dataPtr 0) PvOff.size ∧
      spansDisjoint (AccountView.dataPtr receipt) PvRecOff.size (bPv.dataPtr 0) PvOff.size ∧
      DepositSupplyLayout sPost (bPv.dataPtr 0)
        [dex, vaultPfl, depositor, depositorTok, mint, dexVault, tokProg])
    (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
    (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray} {postCore : SvmState}
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (hCoreLink : (∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
        coreIx cfg.w.progId 7, bC.key 0 = cfg.w.dexKey ∧ bC.key 1 = cfg.lpPflKey ∧
        bC.key 6 = splTokenProgId) ∧ byteArrayReadU64 coreIx 1 = byteArrayReadU64 pvIx 1)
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
      VaultLpPortfolioDelta cfg c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  obtain ⟨navDep, mintSh, _, hMintC, hLivePv, hTotPv, hNavPv⟩ :=
    pv_deposit_commit_supply_and_nav bPv hPvK0 hw0 hIxLen hLive pvRun (hRead prePfl hPflLk) hSupply hHdr0 hMag0
  have hPPv := (receipt_readOnly_frame c pvMetas pvSigners tPv hPflROPv).trans hPflLk
  have hRPv := (receipt_readOnly_frame c pvMetas pvSigners tPv hRecROPv).trans hRecLk
  have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
  obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
  obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
    core_depositCollateral_signed_delta hOpenPv hPPv coreBounds (fun bC => (hCoreLink.1 bC).2.2) coreRun
  obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
    ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl hFk hOwn, rfl, rfl⟩)
  obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
  cases Option.some.inj (hr.symm.trans hRPv)
  have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRPv rOwn
  obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' rfl rfl
  refine ⟨?_, hLive', preRec, hR', rfl, rfl, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
  rcases hPflRes with ⟨hNoHit, _⟩ | hPos
  · exact False.elim (hNoHit (fun bC => (hCoreLink.1 bC).2.1.symm))
  · have hLock : (pflOf after).totalLockedMm = (pflOf prePfl).totalLockedMm := by
      simpa only using congrArg PortfolioHeader.totalLockedMm hPos.2.2.2.1
    have hEq : VaultRealizedEquity after = VaultRealizedEquity prePfl + (byteArrayReadU64 pvIx 1).toNat := by
      unfold VaultRealizedEquity
      have hCap := hPos.2.2.2.2.1
      rw [hCoreLink.2] at hCap
      rw [hLock]
      omega
    have hTotAll : vaultTotalShares
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore) cfg.vaultKey =
        vaultTotalShares c cfg.vaultKey + mintSh.toNat := hTotCore.trans hTotPv
    have hNav' : NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity after)
        (vaultTotalShares c cfg.vaultKey)
        (vaultTotalShares (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
          cfg.vaultKey) := by
      rw [hEq, hTotCore]
      exact hNavPv
    exact ⟨after, hLkA, hOpen', .vaultDeposit (byteArrayReadU64 pvIx 1) navDep mintSh
      (hCoreLink.2 ▸ hPos) hEq hMintC hTotAll hNav'⟩

/-- Linked `vaultWithdrawCpi` step proof: handles both `payout = 0` (zero Core debit) and
`0 < payout` (exact linked Core Op 7 debit), proving committed `NavPerShareNonDecreasing`. -/
theorem step_vaultWithdrawCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c c' : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {a : TypedVaultWithdrawExists.Accs} {ixS : LeanSVM.ByteSlice} {curSlot cap mk nm : UInt64}
    {sPv tPv : SvmState} (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 11)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
    (hPflROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
    (hRecROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ otherRecKey)
    (hTotPre : sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares))
    (hCapLe : ∀ prePfl, c.accts cfg.lpPflKey = some prePfl → cap.toNat ≤ VaultRealizedEquity prePfl)
    (hPvSp : 8 ≤ sPv.stackSp.toNat)
    (pvRun : TypedVaultWithdrawExists.hwB1 a ixS curSlot cap mk nm sPv = .ok () tPv)
    (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
    (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
    (hTotPost : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) =
      sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) - sPv.readU64 (ixS.ptr + 1))
    (hCoreCpi : ∀ p u, TypedVaultWithdrawExists.hwCpi a p mk nm u = .ok () tPv →
      (p = 0 ∧ c' = commitTx c pvMetas pvSigners tPv) ∨
      (0 < p.toNat ∧ ∃ (coreMetas : List TxAccMeta) (coreSigners : List Pubkey)
          (coreIx : ByteArray) (postCore : SvmState),
        AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx ∧
        cfg.vaultAuthPda ∈ coreSigners ∧ byteArrayReadU64 coreIx 1 = p ∧
        (∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
          coreIx cfg.w.progId 7, bC.key 0 = cfg.w.dexKey ∧ bC.key 1 = cfg.lpPflKey ∧
          bC.key 6 = splTokenProgId) ∧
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
      VaultLpPortfolioDelta cfg c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  obtain ⟨hBurnPos, _, hDead, hLivePv, hTotPv, payout, uPv, hProRata, hPayLe, hNavPv, hCpi⟩ :=
    pv_withdraw_b1_commit_supply_and_nav bPv hPvK0 hw0 hLive hTotPre (hCapLe prePfl hPflLk)
      hPvSp pvRun hHdr0 hMag0 hTotPost
  have hPPv := (receipt_readOnly_frame c pvMetas pvSigners tPv hPflROPv).trans hPflLk
  have hRPv := (receipt_readOnly_frame c pvMetas pvSigners tPv hRecROPv).trans hRecLk
  have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
  obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
  have hTotNat : (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat =
      vaultTotalShares c cfg.vaultKey :=
    (congrArg UInt64.toNat hTotPre).trans (vault_slot0_pre_totalShares bPv (by decide) hPvK0 hw0.1 hLive)
  have hGate : VaultWithdrawGateCert (sPv.readU64 (ixS.ptr + 1)) payout :=
    .mk a ixS curSlot cap mk nm sPv tPv uPv pvRun rfl hBurnPos (hTotNat.symm ▸ hDead) hPayLe hCpi
  have hProRataE : payout.toNat * vaultTotalShares c cfg.vaultKey ≤
      (sPv.readU64 (ixS.ptr + 1)).toNat * VaultRealizedEquity prePfl :=
    Nat.le_trans hProRata (Nat.mul_le_mul_left _ (hCapLe prePfl hPflLk))
  rcases hCoreCpi payout uPv hCpi with ⟨rfl, rfl⟩ |
      ⟨hPPos, coreMetas, coreSigners, coreIx, postCore, coreBounds, _, hIxPay, hCoreLink, coreRun, rfl⟩
  · refine ⟨⟨prePfl, hPPv, hOpenPv, .vaultWithdraw (sPv.readU64 (ixS.ptr + 1)) 0
        (Or.inl ⟨rfl, rfl, rfl⟩) (by simp) hTotPv hProRataE (by simpa using hNavPv) hGate⟩,
      hLivePv, preRec, hRPv, rfl, rfl, hRecPv, hShPv, hPendPv⟩
  · obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
      core_withdrawCollateral_signed_delta hOpenPv hPPv coreBounds (fun bC => (hCoreLink bC).2.2) coreRun
    obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
      ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl hFk hOwn, rfl, rfl⟩)
    obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
    cases Option.some.inj (hr.symm.trans hRPv)
    have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl hRPv rOwn
    obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' rfl rfl
    refine ⟨?_, hLive', preRec, hR', rfl, rfl, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
    rcases hPflRes with ⟨hNoHit, _⟩ | hDeb
    · exact False.elim (hNoHit (fun bC => (hCoreLink bC).2.1.symm))
    · have hLock : (pflOf after).totalLockedMm = (pflOf prePfl).totalLockedMm := by
        simpa only using congrArg PortfolioHeader.totalLockedMm hDeb.2.2.2.2.1
      have hEq : VaultRealizedEquity after = VaultRealizedEquity prePfl - payout.toNat := by
        unfold VaultRealizedEquity
        have hLe := hDeb.2.1
        have hCap := hDeb.2.2.2.2.2.1
        rw [hIxPay] at hLe hCap
        rw [hLock]
        omega
      have hTotAll := hTotCore.trans hTotPv
      have hNav' : NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity after)
          (vaultTotalShares c cfg.vaultKey)
          (vaultTotalShares (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
            cfg.vaultKey) := by
        rw [hEq, hTotCore]
        exact hNavPv
      exact ⟨after, hLkA, hOpen', .vaultWithdraw (sPv.readU64 (ixS.ptr + 1)) payout
        (Or.inr ⟨hPPos, hIxPay ▸ hDeb⟩) hEq hTotAll hProRataE hNav' hGate⟩

#print axioms openPortfolio_of_owner_data
#print axioms vault_eq_of_foreign
#print axioms step_vaultDepositCpi_ni
#print axioms step_vaultWithdrawCpi_ni

end Percolator.Verify.TypedVaultLpStepProof

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStepProof."
