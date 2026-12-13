import Percolator.Verify.TypedSameSlotPoolVaultPres

/-!
One-byte CPI commit helpers for `PercolatorVault` Op 1 (`SetVaultMatcher`),
Op 7 (`RequestVaultAmmExit`), and Op 8 (`CancelVaultAmmExit`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultCpiHelper

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace
open Percolator.Verify.TypedSameSlotPoolVaultPres

def matcherCpi (percProg vaultPfl vaultAuthPda mc : AccountView)
    (vk : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.setPortfolioMatcher
  writeMeta metas        vaultPfl     1 0
  writeMeta (metas + 16) vaultAuthPda 0 1
  writeMeta (metas + 32) mc           0 0
  writeAccountInfo infos         vaultPfl
  writeAccountInfo (infos + 56)  vaultAuthPda
  writeAccountInfo (infos + 112) mc
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writePvPdaSeeds sbuf vk bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

theorem amm_exit_commit_same_slot {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix p.program 5)
    {s t : SvmState} {vk : Ptr} {bump op : UInt8}
    (hk : p.kind = .vault) (inv : PoolLedger p c)
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict p.program s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr 4) = accKey s (b.slotPtr 3))
    (run : cpiVaultAmmExit (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 1) (b.slotPtr 2)
      vk bump op s = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have hdr (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) (nd i))
  have window (i : Fin 5) : AccWindow (b.slotPtr i.val) := by
    have h := b.slot_info (nd i)
    exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h.1,
      by have := h.2.1
         omega⟩
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_amm_exit_wire room hi (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact window 4
    · exact window 1
    · exact window 2) run
  have callPrep : MemStackOr s u (fun _ => False) := fun x outside =>
    wire.above x (by have := Nat.le_of_not_gt (fun h => outside (Or.inl h))
                     omega)
  have fullPrep : MemStackOr b.sPre u (fun _ => False) :=
    (prep.trans callPrep).weaken (fun _ h => h.elim id id)
  have hdrU (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (fullPrep.weaken (fun _ h => h.elim)) (nd i))
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have idx : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[0]? =
      some (expectedCpiMeta (b.slotPtr 4) 1 0) := by
    rw [wire.metas]
    rfl
  obtain ⟨info, found, hr⟩ := resolveMeta ok.privileges idx
  have resolved := wire.metaInfo 0
  change cpiMetaInfo u.mem _ 0 =
    resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s (buf + 88)
      [b.slotPtr 4, b.slotPtr 1, b.slotPtr 2]) (accKey u (b.slotPtr 4)) at resolved
  simp only [resolveKey, expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo,
    accKey, memReadPubkey_eq_readPubkey, beq_self_eq_true] at resolved
  have same : info = expectedCpiInfo s (buf + 88) (b.slotPtr 4) :=
    Option.some.inj (found.symm.trans resolved)
  subst info
  have envU : CpiAgaveStrict p.program u.cpiHandler := scratch.handler ▸ env
  have foreign : (b.acct 4).owner ≠ p.program := by
    have external := envU.noSelf _ _ _ ok.success
    have target := wire.programKey_window (window 3) hi
    change readPubkey u _ ≠ p.program at external
    rw [memReadPubkey_eq_readPubkey] at target
    have key3 : accKey s (b.slotPtr 3) = b.key 3 := (hdr 3).1
    rw [target, key3] at external
    have owner4 : accOwner s (b.slotPtr 4) = (b.acct 4).owner := (hdr 4).2.1
    rw [← owner4, owned, key3]
    exact external
  apply vault_same_slot_of_one_byte_cpi b 4 hk inv (nd 4) fullPrep envU ok.run wire.dataLen
    hr.member (hr.writeAllowed rfl) (wire.owned_of_accOwner hi (window 4) (window 3) owned)
  · apply vault_amm_exit_only_writable wire
    · have k1 : accKey u (b.slotPtr 1) = b.key 1 := (hdrU 1).1
      have k4 : accKey u (b.slotPtr 4) = b.key 4 := (hdrU 4).1
      rw [k1, k4]
      exact b.key_ne (by decide) (nd 1) (nd 4)
    · have k2 : accKey u (b.slotPtr 2) = b.key 2 := (hdrU 2).1
      have k4 : accKey u (b.slotPtr 4) = b.key 4 := (hdrU 4).1
      rw [k2, k4]
      exact b.key_ne (by decide) (nd 2) (nd 4)
  · have bound := wire.infosEnd
    change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at bound
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    change (buf + 88 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
    rw [u64_add_toNat_noWrap (by change (buf + 88).toNat + 16 < 2 ^ 64
                                 omega)]
    change (buf + 88).toNat + 16 + 8 ≤ STACK_MEM_HI.toNat
    omega
  · rfl
  · rfl
  · rfl
  · exact (hdr 4).2.2.1
  · exact foreign

theorem matcher_commit_same_slot {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix p.program 6)
    {s t : SvmState} {vk : Ptr} {bump : UInt8}
    (hk : p.kind = .vault) (inv : PoolLedger p c)
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict p.program s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr 2) = accKey s (b.slotPtr 4))
    (run : matcherCpi (b.slotPtr 4) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 5)
      vk bump s = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have hdr (i : Fin 6) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) (nd i))
  have window (i : Fin 6) : AccWindow (b.slotPtr i.val) := by
    have h := b.slot_info (nd i)
    exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h.1,
      by have := h.2.1
         omega⟩
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_matcher_wire room hi (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact window 2
    · exact window 3
    · exact window 5) run
  have callPrep : MemStackOr s u (fun _ => False) := fun x outside =>
    wire.above x (by have := Nat.le_of_not_gt (fun h => outside (Or.inl h))
                     omega)
  have fullPrep : MemStackOr b.sPre u (fun _ => False) :=
    (prep.trans callPrep).weaken (fun _ h => h.elim id id)
  have hdrU (i : Fin 6) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (fullPrep.weaken (fun _ h => h.elim)) (nd i))
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have idx : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[0]? =
      some (expectedCpiMeta (b.slotPtr 2) 1 0) := by
    rw [wire.metas]
    rfl
  obtain ⟨info, found, hr⟩ := resolveMeta ok.privileges idx
  have resolved := wire.metaInfo 0
  change cpiMetaInfo u.mem _ 0 =
    resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s (buf + 88)
      [b.slotPtr 2, b.slotPtr 3, b.slotPtr 5]) (accKey u (b.slotPtr 2)) at resolved
  simp only [resolveKey, expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo,
    accKey, memReadPubkey_eq_readPubkey, beq_self_eq_true] at resolved
  have same : info = expectedCpiInfo s (buf + 88) (b.slotPtr 2) :=
    Option.some.inj (found.symm.trans resolved)
  subst info
  have envU : CpiAgaveStrict p.program u.cpiHandler := scratch.handler ▸ env
  have foreign : (b.acct 2).owner ≠ p.program := by
    have external := envU.noSelf _ _ _ ok.success
    have target := wire.programKey_window (window 4) hi
    change readPubkey u _ ≠ p.program at external
    rw [memReadPubkey_eq_readPubkey] at target
    have key4 : accKey s (b.slotPtr 4) = b.key 4 := (hdr 4).1
    rw [target, key4] at external
    have owner2 : accOwner s (b.slotPtr 2) = (b.acct 2).owner := (hdr 2).2.1
    rw [← owner2, owned, key4]
    exact external
  apply vault_same_slot_of_one_byte_cpi b 2 hk inv (nd 2) fullPrep envU ok.run wire.dataLen
    hr.member (hr.writeAllowed rfl) (wire.owned_of_accOwner hi (window 2) (window 4) owned)
  · apply vault_matcher_only_writable wire
    · have k3 : accKey u (b.slotPtr 3) = b.key 3 := (hdrU 3).1
      have k2 : accKey u (b.slotPtr 2) = b.key 2 := (hdrU 2).1
      rw [k3, k2]
      exact b.key_ne (by decide) (nd 3) (nd 2)
    · have k5 : accKey u (b.slotPtr 5) = b.key 5 := (hdrU 5).1
      have k2 : accKey u (b.slotPtr 2) = b.key 2 := (hdrU 2).1
      rw [k5, k2]
      exact b.key_ne (by decide) (nd 5) (nd 2)
  · have bound := wire.infosEnd
    change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at bound
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    change (buf + 88 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
    rw [u64_add_toNat_noWrap (by change (buf + 88).toNat + 16 < 2 ^ 64
                                 omega)]
    change (buf + 88).toNat + 16 + 8 ≤ STACK_MEM_HI.toNat
    omega
  · rfl
  · rfl
  · rfl
  · exact (hdr 2).2.2.1
  · exact foreign

end Percolator.Verify.TypedSameSlotPoolVaultCpiHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultCpiHelper."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultCpiHelper.amm_exit_commit_same_slot
#print axioms Percolator.Verify.TypedSameSlotPoolVaultCpiHelper.matcher_commit_same_slot
