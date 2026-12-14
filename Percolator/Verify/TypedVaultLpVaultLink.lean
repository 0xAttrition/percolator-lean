import Percolator.Verify.TypedVaultLpVaultGates
import Percolator.Verify.TypedVaultLpReceiptNi

/-! Compiled `PercolatorVault` commit-level supply readbacks and Vault-to-Core linkage lemmas (Issue #131). -/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpVaultLink

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpReceiptNi
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Committed `handleCancelWithdrawVault` preserves `VaultLiveAt` and exact `vaultTotalShares`. -/
theorem pv_cancel_preserves_vault_live {vaultProgId vaultKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (run : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx c metas signers ix vaultProgId) = .ok () post) :
    VaultLiveAt vaultProgId vaultKey (commitTx c metas signers post) ∧
    vaultTotalShares (commitTx c metas signers post) vaultKey = vaultTotalShares c vaultKey := by
  obtain ⟨eff⟩ := vault_cancel_commit_effect (hCpi := defaultCpiHandler) bounds run
  obtain ⟨⟨va, hva, vOwn, vSz, vMag⟩, hPos⟩ := hLive
  by_cases hHit : vaultKey = eff.vault
  · subst hHit
    cases Option.some.inj (hva.symm.trans eff.oldVault)
    have hTot : vaultTotalShares (commitTx c metas signers post) eff.vault =
        vaultTotalShares c eff.vault := by
      unfold vaultTotalShares
      rw [acctOrEmpty_eq_of_lookup eff.oldVault, acctOrEmpty_eq_of_lookup eff.newVault, eff.totalEq]
    exact ⟨⟨⟨eff.afterVault, eff.newVault, eff.vaultOwnerEq.trans eff.vaultOwner,
      eff.vaultSizeEq.trans eff.vaultSize, eff.vaultMagicEq.trans eff.vaultMagic⟩,
      hTot.symm ▸ hPos⟩, hTot⟩
  · have hNeRec : vaultKey ≠ eff.receipt := by
      intro hEq
      subst hEq
      cases Option.some.inj (hva.symm.trans eff.oldRec)
      exact (by decide : MAGIC_PVAULT ≠ MAGIC_PVREC) (vMag.symm.trans eff.recMagic)
    obtain ⟨va', hva', hOwn', hData', _⟩ := eff.frame.present vaultKey va
      (fun h => h.elim hHit hNeRec) hva
    exact VaultLiveAt.of_owner_data_eq ⟨⟨va, hva, vOwn, vSz, vMag⟩, hPos⟩ hva hva' hOwn' hData'

/-- General slot-0 commit readback for a live `PercolatorVault` account updating `totalShares`. -/
theorem vault_slot0_commit_readback {vaultProgId vaultKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix vaultProgId n) (h0 : 0 < n)
    (hKey : b.key ⟨0, h0⟩ = vaultKey) (hw : TxCommitFrame.WritableSlot b ⟨0, h0⟩)
    (hHdr : AccMemUnchanged b.sPre t (b.slotPtr 0) 88)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hMag : t.readU32 (b.dataPtr 0 + 0) = MAGIC_PVAULT)
    {newTot : UInt64} (hTot : t.readU64 (b.dataPtr 0 + PvOff.totalShares) = newTot)
    (hPos : 0 < newTot.toNat) :
    VaultLiveAt vaultProgId vaultKey (commitTx c metas signers t) ∧
    vaultTotalShares (commitTx c metas signers t) vaultKey = newTot.toNat := by
  obtain ⟨⟨va, hva, vOwn, vSz, _⟩, _⟩ := hLive
  have hAcct0 : b.acct ⟨0, h0⟩ = va := by
    simp only [TxSlotBundle.acct, hKey, acctOrEmpty_eq_of_lookup hva]
  have rb := (TxCommitFrame.readback_of_header hw hHdr).1
  have hLk : (commitTx c metas signers t).accts vaultKey =
      some ((commitTx c metas signers t).acctOrEmpty vaultKey) := hKey ▸ rb.lookup
  have hOwn' : ((commitTx c metas signers t).acctOrEmpty vaultKey).owner = vaultProgId := by
    rw [← hKey, rb.owner_eq, hAcct0, vOwn]
  have hSz' : ((commitTx c metas signers t).acctOrEmpty vaultKey).data.size = PvOff.size.toNat := by
    rw [← hKey, rb.data_size_eq, hAcct0, vSz]
  have hDataLen : (b.acct ⟨0, h0⟩).data.size = PvOff.size.toNat := hAcct0 ▸ vSz
  have hSpanLt : (b.dataPtr (↑(⟨0, h0⟩ : Fin n))).toNat + (b.acct ⟨0, h0⟩).data.size < 2 ^ 64 := by
    have hU : UInt64.size = 2 ^ 64 := rfl
    exact hU ▸ rb.span_valid.2
  have hOffTot : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have hMag' : byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty vaultKey).data 0 =
      MAGIC_PVAULT := by
    rw [← hKey, rb.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (hDataLen ▸ (by decide : 0 + 4 ≤ PvOff.size.toNat)) (by omega)]
    simpa only [Fin.val_zero, show UInt64.ofNat 0 = 0 from rfl] using hMag
  have hTotEq : vaultTotalShares (commitTx c metas signers t) vaultKey = newTot.toNat := by
    unfold vaultTotalShares
    rw [← hKey, rb.data_eq, byteArrayReadU64_readByteArray _ _ _ _
      (hDataLen ▸ hOffTot) (by omega), UInt64.ofNat_toNat]
    exact congrArg UInt64.toNat hTot
  exact ⟨⟨⟨_, hLk, hOwn', hSz', hMag'⟩, hTotEq.symm ▸ hPos⟩, hTotEq⟩

/-- Pre-state `totalShares` read at serialized slot 0 equals `vaultTotalShares c vaultKey`. -/
theorem vault_slot0_pre_totalShares {vaultProgId vaultKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix vaultProgId n) (h0 : 0 < n)
    (hKey : b.key ⟨0, h0⟩ = vaultKey) (nd0 : b.nonDup ⟨0, h0⟩ = true)
    (hLive : VaultLiveAt vaultProgId vaultKey c) :
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat = vaultTotalShares c vaultKey := by
  obtain ⟨⟨va, hva, _, vSz, _⟩, _⟩ := hLive
  have hAcct0 : b.acct ⟨0, h0⟩ = va := by
    simp only [TxSlotBundle.acct, hKey, acctOrEmpty_eq_of_lookup hva]
  have hDataLen : (b.acct ⟨0, h0⟩).data.size = PvOff.size.toNat := hAcct0 ▸ vSz
  have hBytes := (b.slot_info nd0).2.2.2.2.2.2.2.2.2
  have byteEq (k : Nat) (hk : k < 8) :
      b.sPre.mem (b.dataPtr 0 + PvOff.totalShares + UInt64.ofNat k) =
        byteArrayRead (b.acct ⟨0, h0⟩).data (PvOff.totalShares.toNat + k) := by
    have hFit : PvOff.totalShares.toNat + k < (b.acct ⟨0, h0⟩).data.size := by
      rw [hDataLen]
      have : PvOff.totalShares.toNat = 152 := rfl
      have : PvOff.size.toNat = 304 := rfl
      omega
    have hEq := hBytes (PvOff.totalShares.toNat + k) hFit
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← u64_add_assoc] at hEq
    simpa only [Fin.val_zero, TxSlotBundle.dataPtr] using hEq
  have hRd32 (base : Nat) (hBase : base + 4 ≤ 8) :
      b.sPre.readU32 (b.dataPtr 0 + PvOff.totalShares + UInt64.ofNat base) =
        byteArrayReadU32 (b.acct ⟨0, h0⟩).data (PvOff.totalShares.toNat + base) := by
    have step (j : Nat) (hj : j < 4) :
        b.sPre.mem (b.dataPtr 0 + PvOff.totalShares + UInt64.ofNat base + UInt64.ofNat j) =
          byteArrayRead (b.acct ⟨0, h0⟩).data (PvOff.totalShares.toNat + base + j) := by
      rw [u64_add_assoc, ← UInt64.ofNat_add, Nat.add_assoc]
      exact byteEq (base + j) (by omega)
    unfold SvmState.readU32 byteArrayReadU32
    have s0 := step 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at s0
    rw [s0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, step 1 (by decide),
      show (2 : UInt64) = UInt64.ofNat 2 from rfl, step 2 (by decide),
      show (3 : UInt64) = UInt64.ofNat 3 from rfl, step 3 (by decide)]
  have hRd : b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      byteArrayReadU64 (b.acct ⟨0, h0⟩).data PvOff.totalShares.toNat := by
    unfold SvmState.readU64 byteArrayReadU64
    have r0 := hRd32 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at r0
    rw [r0, show (4 : UInt64) = UInt64.ofNat 4 from rfl, hRd32 4 (by decide)]
  unfold vaultTotalShares
  rw [acctOrEmpty_eq_of_lookup hva]
  rw [hAcct0] at hRd
  exact congrArg UInt64.toNat hRd

/-- Compiled `handleDepositVault` commits exact `vaultTotalShares cPv vaultKey = totSh + mintSh`
with `mintSh = amount * totSh / navDep`, proving `NavPerShareNonDecreasing` on the ACTUAL committed
`vaultTotalShares` whenever `VaultRealizedEquity prePfl ≤ navDep`. -/
theorem pv_deposit_commit_supply_and_nav {vaultProgId vaultKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {pvCpi : VerifyCpiHandler} {tPv : SvmState} {prePfl : ChainAcct}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 10)
    (hKey0 : bPv.key 0 = vaultKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
    (hIxLen : 9 ≤ pvIx.size) (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hRun : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId pvCpi) = .ok () tPv)
    (hRead : ∀ (receipt : Ptr) (vaultPfl : AccountView) (nMkts : UInt64)
        (pre navOut aligned : SvmState) (percProg : AccountView) (mCtx curSlot navDep : UInt64),
      loadFreshPvNav (bPv.dataPtr 0) vaultPfl percProg mCtx curSlot 1 pre =
        .ok (navDep, navDep) navOut →
      pvCheckDepositSpotAligned (bPv.dataPtr 0) vaultPfl percProg mCtx false navOut =
        .ok () aligned →
      DepositReadLayout (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId pvCpi)
        (bPv.slotPtr 0) receipt vaultPfl ∧
      nMkts.toNat ≤ 8 ∧ 8 ≤ aligned.stackSp.toNat ∧
      VaultRealizedEquity prePfl ≤ navDep.toNat)
    (hSupply : ∀ (receipt : Ptr) (vaultPfl percProg depositor depositorTok dex mint dexVault
        tokProg : AccountView) (curSlot amount mintSh newTotSh : UInt64) (sPre sPost : SvmState),
      pvApplyDepositReceipt (AccountView.dataPtr receipt) (bPv.dataPtr 0)
        ((serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId pvCpi).readU32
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
    (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT) :
    let cPv := commitTx c pvMetas pvSigners tPv
    let amount := byteArrayReadU64 pvIx 1
    ∃ (navDep mintSh : UInt64),
      VaultRealizedEquity prePfl ≤ navDep.toNat ∧
      mintSh.toNat = amount.toNat * vaultTotalShares c vaultKey / navDep.toNat ∧
      VaultLiveAt vaultProgId vaultKey cPv ∧
      vaultTotalShares cPv vaultKey = vaultTotalShares c vaultKey + mintSh.toNat ∧
      NavPerShareNonDecreasing (VaultRealizedEquity prePfl)
        (VaultRealizedEquity prePfl + amount.toNat)
        (vaultTotalShares c vaultKey) (vaultTotalShares cPv vaultKey) := by
  obtain ⟨_, n, vault, ixS, progId, receipt, vaultPfl, percProg, depositor, depositorTok, dex,
    mint, dexVault, tokProg, mCtx, nMkts, curSlot, navDep, ready, sC, sM, pre, navOut, aligned,
    amount, totSh, hParse, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNav, hAl, _, hInit,
    hAmt, hTotAl, hTail⟩ := handleDepositVault_spot_no_dilution hRun
  have valid := serializeTxWithCpi_valid_input_of_bounds c pvMetas pvSigners pvIx vaultProgId pvCpi bPv.hB
  have hPair := SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)
  have hV0 : vault = bPv.slotPtr 0 := congrArg (fun x => x.2.1) hPair.1
  subst hV0
  have hIxEq : ixS = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) + 8,
      UInt64.ofNat pvIx.size⟩ := congrArg (fun x => x.2.2.1) hPair.1
  have hAmtIx : amount = byteArrayReadU64 pvIx 1 := by
    rw [hAmt, hIxEq]
    simpa only [serializeTxWithCpi_readU64, show UInt64.ofNat 1 = 1 from rfl] using
      (serializeTx_ix_readU64 bPv.hB (progId := vaultProgId) (fun _ _ => rfl) (off := 1) hIxLen)
  obtain ⟨hDepLay, hNM, hSpAl, hNavGe⟩ :=
    hRead receipt vaultPfl nMkts pre navOut aligned percProg mCtx curSlot navDep hNav hAl
  have hTotPreS : totSh = bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares) := by
    have hEq := (hInit hDepLay hNM).2.1
    simpa only [hTotAl, serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.dataPtr] using hEq
  have hTotNat : totSh.toNat = vaultTotalShares c vaultKey :=
    (congrArg UInt64.toNat hTotPreS).trans (vault_slot0_pre_totalShares bPv (by decide) hKey0 hw0.1 hLive)
  have hTotNz : totSh ≠ 0 := by
    intro hZ
    have hPos := hLive.2
    rw [← hTotNat, hZ] at hPos
    exact Nat.lt_irrefl 0 hPos
  obtain ⟨mintSh, newTotSh, sPre, sPost, hApp, hTrTail, _, hSpanOut, hNzOut⟩ := hTail hSpAl
  obtain ⟨hRSp, hVSp, hDisj, hSupLay⟩ :=
    hSupply receipt vaultPfl percProg depositor depositorTok dex mint dexVault tokProg
      curSlot amount mintSh newTotSh sPre sPost hApp hTrTail
  have hTotPost : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) = newTotSh :=
    ((hSpanOut hRSp hVSp hDisj).2 hSupLay).1
  obtain ⟨_, hMintEq, hNewTotEq, _⟩ := hNzOut hTotNz
  have hNewTotNat : newTotSh.toNat = vaultTotalShares c vaultKey + mintSh.toNat := by
    rw [hNewTotEq, hTotNat]
  have hNewPos : 0 < newTotSh.toNat := by
    have hPos := hLive.2
    omega
  obtain ⟨hLive', hTotC'⟩ :=
    vault_slot0_commit_readback bPv (by decide) hKey0 hw0 hHdr0 hLive hMag0 hTotPost hNewPos
  have hMintC : mintSh.toNat =
      (byteArrayReadU64 pvIx 1).toNat * vaultTotalShares c vaultKey / navDep.toNat := by
    rw [hMintEq, hAmtIx, hTotNat]
  have hTotAdd : vaultTotalShares (commitTx c pvMetas pvSigners tPv) vaultKey =
      vaultTotalShares c vaultKey + mintSh.toNat := hTotC'.trans hNewTotNat
  refine ⟨navDep, mintSh, hNavGe, hMintC, hLive', hTotAdd, ?_⟩
  rw [hTotAdd]
  exact navPerShare_nonDecreasing_of_deposit_ge hNavGe hMintC

/-- Compiled `hwB1` withdrawal commits exact `vaultTotalShares cPv vaultKey = totSh - burnSh`,
exact pro-rata cap `payout * totSh ≤ burnSh * cap`, and `NavPerShareNonDecreasing` on the ACTUAL
committed share totals (including `payout = 0`). -/
theorem pv_withdraw_b1_commit_supply_and_nav {vaultProgId vaultKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {a : TypedVaultWithdrawExists.Accs} {ixS : LeanSVM.ByteSlice} {curSlot cap mk nm : UInt64}
    {sPv tPv : SvmState} {prePfl : ChainAcct}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 11)
    (hKey0 : bPv.key 0 = vaultKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hTotPre : sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares))
    (hCapLe : cap.toNat ≤ VaultRealizedEquity prePfl) (hSp : 8 ≤ sPv.stackSp.toNat)
    (hRun : TypedVaultWithdrawExists.hwB1 a ixS curSlot cap mk nm sPv = .ok () tPv)
    (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
    (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
    (hTotPost : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) =
      sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) - sPv.readU64 (ixS.ptr + 1)) :
    let cPv := commitTx c pvMetas pvSigners tPv
    let burnSh := sPv.readU64 (ixS.ptr + 1)
    0 < burnSh.toNat ∧ burnSh.toNat ≤ vaultTotalShares c vaultKey ∧
    DEAD_PV_SHARES.toNat ≤ vaultTotalShares c vaultKey - burnSh.toNat ∧
    VaultLiveAt vaultProgId vaultKey cPv ∧
    vaultTotalShares cPv vaultKey = vaultTotalShares c vaultKey - burnSh.toNat ∧
    ∃ (payout : UInt64) (uPv : SvmState),
      payout.toNat * vaultTotalShares c vaultKey ≤ burnSh.toNat * cap.toNat ∧
      payout.toNat ≤ cap.toNat ∧
      NavPerShareNonDecreasing (VaultRealizedEquity prePfl)
        (VaultRealizedEquity prePfl - payout.toNat)
        (vaultTotalShares c vaultKey) (vaultTotalShares cPv vaultKey) ∧
      TypedVaultWithdrawExists.hwCpi a payout mk nm uPv = .ok () tPv := by
  obtain ⟨hBurnPos, hBurnLeCur, hCurLeTot, hDead, payout, uPv, hProRata, hPayLe, _, hCpi⟩ :=
    withdraw_b1_prorata_and_nondilution hSp hRun
  have hTotNat : (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat =
      vaultTotalShares c vaultKey :=
    (congrArg UInt64.toNat hTotPre).trans (vault_slot0_pre_totalShares bPv (by decide) hKey0 hw0.1 hLive)
  have hBurnLeTot : sPv.readU64 (ixS.ptr + 1) ≤ sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) :=
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans hBurnLeCur hCurLeTot)
  have hSubNat : (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) - sPv.readU64 (ixS.ptr + 1)).toNat =
      vaultTotalShares c vaultKey - (sPv.readU64 (ixS.ptr + 1)).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hBurnLeTot, hTotNat]
  have hDeadPos : 0 < (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) -
      sPv.readU64 (ixS.ptr + 1)).toNat := by
    rw [hSubNat, ← hTotNat]
    have hD : 0 < DEAD_PV_SHARES.toNat := by decide
    omega
  obtain ⟨hLive', hTotC'⟩ :=
    vault_slot0_commit_readback bPv (by decide) hKey0 hw0 hHdr0 hLive hMag0 hTotPost hDeadPos
  have hTotSub : vaultTotalShares (commitTx c pvMetas pvSigners tPv) vaultKey =
      vaultTotalShares c vaultKey - (sPv.readU64 (ixS.ptr + 1)).toNat := hTotC'.trans hSubNat
  rw [hTotNat] at hCurLeTot hDead hProRata
  refine ⟨hBurnPos, Nat.le_trans hBurnLeCur hCurLeTot, hDead, hLive', hTotSub, payout, uPv,
    hProRata, hPayLe, ?_, hCpi⟩
  rw [hTotSub]
  exact navPerShare_nonDecreasing_of_withdraw_le hCapLe (Nat.le_trans hBurnLeCur hCurLeTot) hPayLe hProRata

#print axioms pv_cancel_preserves_vault_live
#print axioms vault_slot0_commit_readback
#print axioms vault_slot0_pre_totalShares
#print axioms pv_deposit_commit_supply_and_nav
#print axioms pv_withdraw_b1_commit_supply_and_nav

end Percolator.Verify.TypedVaultLpVaultLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpVaultLink."
