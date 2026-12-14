import Percolator.Verify.TypedVaultLpVaultFrames
import Percolator.Verify.TypedVaultLpWithdrawPreProof
import Percolator.Verify.TypedVaultLpVaultGates
import Percolator.Verify.TypedVaultLpReceiptNi

/-!
Core outer-Vault commit readbacks and general `MemStackOr` commit-preservation helper for
compiled `PercolatorVault` handlers under `deferredCoreCpiHandler` (Issue #131).

`commitTx_acct_unchanged_of_memStackOr` derives account preservation across `commitTx` directly
from handler memory frames EVEN WHEN the account is WRITABLE in `metas` (fixing Astra 6.3 #3).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpVaultLink

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpVaultFrames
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

/-- Any account whose serialized non-dup bytes lie outside `P` is preserved across `commitTx`
even when marked WRITABLE in `metas`. -/
theorem commitTx_acct_unchanged_of_memStackOr {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    {P : Ptr → Prop} {k : Pubkey} {a : ChainAcct}
    (bounds : AgaveTxBounds c metas signers ix) (ha : c.accts k = some a)
    (hFr : MemStackOr (serializeTx c metas signers ix progId) t P)
    (hOut : ∀ j (hj : j < metas.length), metas[j].key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]
                                           exact hj)).isDup = false →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
        (48 + a.data.size) x → ¬ P x) :
    (commitTx c metas signers t).accts k = c.accts k := by
  have hV := serializeTx_valid_input_of_bounds c metas signers ix progId bounds
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rw [commitTx_acct_unchanged_of_mem_agree c metas signers ix progId t k a bounds ha]
  · exact ha.symm
  · intro j hj hKeyJ hNdJ p x hx
    have hSpLen : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length ..
    have hPtr := hV.accPtr_toNat (k := j) (by omega)
    have hOff := accOffsetNat_le_total (accs := txAccSpecs c metas signers) (k := j) (by omega)
    have hB := bounds.2.2
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
      u64_add_toNat_noWrap (by change _ + 40 < 2 ^ 64
                               omega)
    have hGtStk : STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSpanNat at hx
      rw [h40] at hx
      omega
    exact hFr x (fun h => h.elim (by omega) (hOut j hj hKeyJ hNdJ x hx))

/-- Compiled `handleSetVaultMatcher` under `deferredCoreCpiHandler` preserves EVERY account in `c`
(even when `vault` and `lpPflKey` are WRITABLE in `pvMetas`). -/
theorem pv_setMatcher_commit_frame {vaultProgId : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bounds : AgaveTxBounds c pvMetas pvSigners pvIx)
    (hRun : handleSetVaultMatcher ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler) =
        .ok () tPv) :
    ∀ k a, c.accts k = some a → (commitTx c pvMetas pvSigners tPv).accts k = c.accts k := by
  have hFr0 := setVaultMatcher_deferred_frame (by change 336 ≤ STACK_MEM_HI.toNat
                                                  decide) (Nat.le_refl _) rfl hRun
  have hFr : MemStackOr (serializeTx c pvMetas pvSigners pvIx vaultProgId) tPv (fun _ => False) :=
    hFr0
  intro k a ha
  exact commitTx_acct_unchanged_of_memStackOr bounds ha hFr (fun _ _ _ _ _ _ h => h)

#print axioms pv_cancel_preserves_vault_live
#print axioms vault_slot0_commit_readback
#print axioms vault_slot0_pre_totalShares
#print axioms commitTx_acct_unchanged_of_memStackOr
#print axioms pv_setMatcher_commit_frame

end Percolator.Verify.TypedVaultLpVaultLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpVaultLink."
