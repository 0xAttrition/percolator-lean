import Percolator.Verify.TypedVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
# Shared `TxSlotBundle` Readback Helpers for `PercolatorVault` Queue Non-Interference
-/

namespace Percolator.Verify.TypedVaultQueueNiReadback

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiSteps

private theorem bundle_pre_readU64 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) (hNd : b.nonDup i = true)
    (off : UInt64) (hFit : off.toNat + 8 ≤ (b.acct i).data.size) :
    (serializeTxWithCpi c metas sg ix progId hCpi).readU64 (b.dataPtr i.val + off) =
      byteArrayReadU64 (b.acct i).data off.toNat := by
  rw [serializeTxWithCpi_readU64]
  simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
    TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
    serializeTx_slot_readU64 c metas sg ix progId b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hNd) off.toNat hFit

/-- Pre-state `totalShares` readback from a non-duplicate `TxSlotBundle` slot. -/
theorem bundle_pre_vaultTotalShares {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) (hNd : b.nonDup i = true)
    (hKey : b.key i = vault) (hLive : isLiveVault progId c vault) :
    ((serializeTxWithCpi c metas sg ix progId hCpi).readU64
      (b.dataPtr i.val + PvOff.totalShares)).toNat = vaultTotalShares c vault := by
  obtain ⟨a, ha, _, hSz, _⟩ := hLive
  have hAcct : b.acct i = a := by
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hRd := bundle_pre_readU64 (hCpi := hCpi) b i hNd PvOff.totalShares (by
    rw [hAcct, hSz]
    decide)
  rw [hRd, hAcct]
  unfold vaultTotalShares
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha]

/-- Pre-state `vaultCapNav` readback from a non-duplicate `TxSlotBundle` slot. -/
theorem bundle_pre_vaultCapNav {progId percProgId vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) (hNd : b.nonDup i = true)
    (hKey : b.key i = vaultPfl) (hLive : isLiveVaultPfl percProgId c vaultPfl) :
    vaultNavNat (serializeTxWithCpi c metas sg ix progId hCpi) (b.slotPtr i.val) =
      vaultCapNav c vaultPfl := by
  obtain ⟨a, ha, _, hSz, _⟩ := hLive
  have hAcct : b.acct i = a := by
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hCap := bundle_pre_readU64 (hCpi := hCpi) b i hNd PflOff.capital (by
    rw [hAcct, hSz]
    decide)
  have hLock := bundle_pre_readU64 (hCpi := hCpi) b i hNd PflOff.totalLockedMm (by
    rw [hAcct, hSz]
    decide)
  unfold vaultNavNat vaultCapNav
  change ((serializeTxWithCpi c metas sg ix progId hCpi).readU64
      (b.dataPtr i.val + PflOff.capital)).toNat +
    ((serializeTxWithCpi c metas sg ix progId hCpi).readU64
      (b.dataPtr i.val + PflOff.totalLockedMm)).toNat = _
  rw [hCap, hLock, hAcct, AgaveAuto.acctOrEmpty_eq_of_lookup ha]

/-- Pre-state `MAGIC_PVAULT` readback at offset 0 of a live vault slot. -/
theorem bundle_pre_vaultMagic {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) (hNd : b.nonDup i = true)
    (hKey : b.key i = vault) (hLive : isLiveVault progId c vault) :
    b.sPre.readU32 (b.dataPtr i.val) = MAGIC_PVAULT := by
  obtain ⟨a, ha, _, hSz, hMag⟩ := hLive
  have hAcct : c.acctOrEmpty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key = a := by
    change b.acct i = a
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hB := serializeTx_slot_readU32 c metas sg ix progId b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hNd) 0 (by
      rw [hAcct, hSz]
      decide)
  rw [hAcct, hMag] at hB
  simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, TxSlotBundle.sPre,
    TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using hB

private theorem slotReadback_readU64 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    {b : TxSlotBundle c metas sg ix progId n} {i : Fin n}
    (hRb : SlotReadback b post i) (off : UInt64) (hFit : off.toNat + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 ((commitTx c metas sg post).acctOrEmpty (b.key i)).data off.toNat =
      post.readU64 (b.dataPtr i.val + off) := by
  rw [hRb.data_eq, byteArrayReadU64_readByteArray post (b.dataPtr i.val) (b.acct i).data.size
    off.toNat hFit (by have := hRb.span_valid.2
                       omega), UInt64.ofNat_toNat]

/-- Post-state `isLiveVault` and `vaultTotalShares` readback across `commitTx`. -/
theorem slotReadback_isLiveVault {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    {b : TxSlotBundle c metas sg ix progId n} {i : Fin n}
    (hRb : SlotReadback b post i) (hKey : b.key i = vault) (hLive : isLiveVault progId c vault)
    (hMag : post.readU32 (b.dataPtr i.val) = MAGIC_PVAULT) :
    isLiveVault progId (commitTx c metas sg post) vault ∧
      vaultTotalShares (commitTx c metas sg post) vault =
        (post.readU64 (b.dataPtr i.val + PvOff.totalShares)).toNat := by
  obtain ⟨a, ha, hOwn, hSz, _⟩ := hLive
  have hAcct : b.acct i = a := by
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hSz' : ((commitTx c metas sg post).acctOrEmpty vault).data.size = PvOff.size.toNat := by
    rw [← hKey, hRb.data_size_eq, hAcct, hSz]
  have hMag' : byteArrayReadU32 ((commitTx c metas sg post).acctOrEmpty vault).data 0 =
      MAGIC_PVAULT := by
    rw [← hKey, hRb.data_eq, byteArrayReadU32_readByteArray post (b.dataPtr i.val)
      (b.acct i).data.size 0 (by rw [hAcct, hSz]
                                 decide) hRb.span_valid.2]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hMag
  refine ⟨⟨(commitTx c metas sg post).acctOrEmpty vault, hKey ▸ hRb.lookup,
    by rw [← hKey, hRb.owner_eq, hAcct, hOwn], hSz', hMag'⟩, ?_⟩
  unfold vaultTotalShares
  rw [← hKey, slotReadback_readU64 hRb PvOff.totalShares (by rw [hAcct, hSz]
                                                             decide)]

/-- Post-state `isLiveVaultPfl` and `vaultCapNav` readback across `commitTx`. -/
theorem slotReadback_isLiveVaultPfl {progId percProgId vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    {b : TxSlotBundle c metas sg ix progId n} {i : Fin n}
    (hRb : SlotReadback b post i) (hKey : b.key i = vaultPfl)
    (hLive : isLiveVaultPfl percProgId c vaultPfl)
    (hMag : post.readU32 (b.dataPtr i.val) = MAGIC_PORTFOLIO) :
    isLiveVaultPfl percProgId (commitTx c metas sg post) vaultPfl ∧
      vaultCapNav (commitTx c metas sg post) vaultPfl = vaultNavNat post (b.slotPtr i.val) := by
  obtain ⟨a, ha, hOwn, hSz, _⟩ := hLive
  have hAcct : b.acct i = a := by
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hSz' : ((commitTx c metas sg post).acctOrEmpty vaultPfl).data.size = PflOff.size.toNat := by
    rw [← hKey, hRb.data_size_eq, hAcct, hSz]
  have hMag' : byteArrayReadU32 ((commitTx c metas sg post).acctOrEmpty vaultPfl).data 0 =
      MAGIC_PORTFOLIO := by
    rw [← hKey, hRb.data_eq, byteArrayReadU32_readByteArray post (b.dataPtr i.val)
      (b.acct i).data.size 0 (by rw [hAcct, hSz]
                                 decide) hRb.span_valid.2]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hMag
  refine ⟨⟨(commitTx c metas sg post).acctOrEmpty vaultPfl, hKey ▸ hRb.lookup,
    by rw [← hKey, hRb.owner_eq, hAcct, hOwn], hSz', hMag'⟩, ?_⟩
  unfold vaultCapNav vaultNavNat
  rw [← hKey,
    slotReadback_readU64 hRb PflOff.capital (by rw [hAcct, hSz]
                                                decide),
    slotReadback_readU64 hRb PflOff.totalLockedMm (by rw [hAcct, hSz]
                                                      decide)]
  rfl

/-- Derive `SlotReadback` and preserved `MAGIC_PVAULT` from an unchanged 92-byte slot prefix. -/
theorem slot_readback_and_magic_of_unchanged92 {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    {b : TxSlotBundle c metas sg ix progId n} {i : Fin n}
    (hw : WritableSlot b i) (hKey : b.key i = vault) (hLive : isLiveVault progId c vault)
    (h92 : AccMemUnchanged b.sPre post (b.slotPtr i.val) 92) :
    SlotReadback b post i ∧ post.readU32 (b.dataPtr i.val) = MAGIC_PVAULT := by
  have hRb : SlotReadback b post i := (readback_of_header hw (fun x hx => h92 x (by
    unfold inSpan at hx ⊢
    change _ ≤ _ ∧ _ < _ + 88 at hx
    change _ ≤ _ ∧ _ < _ + 92
    omega))).1
  have hLo := (b.slot_info hw.1).1
  have hHi := (b.slot_info hw.1).2.1
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hSp92 : SpanValid (b.slotPtr i.val) 92 :=
    ⟨by omega, by change _ + 92 < 2 ^ 64
                  omega⟩
  have hEq := h92.readU32 hSp92 (off := 88) (by decide)
  exact ⟨hRb, hEq.symm.trans (bundle_pre_vaultMagic b i hw.1 hKey hLive)⟩

#print axioms bundle_pre_vaultTotalShares
#print axioms bundle_pre_vaultCapNav
#print axioms slotReadback_isLiveVault
#print axioms slotReadback_isLiveVaultPfl
#print axioms slot_readback_and_magic_of_unchanged92

end Percolator.Verify.TypedVaultQueueNiReadback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiReadback."
