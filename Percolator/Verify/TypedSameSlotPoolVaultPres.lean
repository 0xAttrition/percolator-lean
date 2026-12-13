import Percolator.Verify.TypedSameSlotPoolTrace

/-!
Generic same-slot timing and withdrawal-rights preservation lemmas for
`PercolatorVault` compiled steps: `TakeoverAccountEq` readback, one-byte
external CPIs, original-slot `TakeoverCalls` with counter suffix, and single
original-slot CPI calls for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultPres

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace

theorem vault_rights_zero_of_cond_false {p : Pool} {c : Chain} {r : Pubkey}
    (hk : p.kind = .vault)
    (hf : (liveReceiptB vaultReceiptLayout p.program p.key c r &&
      (byteArrayReadPubkey (c.acctOrEmpty r).data PvRecOff.owner.toNat == p.owner)) = false) :
    rights p c r = 0 := by
  have hrc : receipt p c r = ⟨0, 0, 0, 0⟩ := by
    unfold receipt
    simp only [hk, hf, Bool.false_eq_true, ite_false]
  simp only [rights, hrc, eligible_zero_clock]

theorem vault_live_of_ledger {p : Pool} {c : Chain}
    (hk : p.kind = .vault) (inv : PoolLedger p c) :
    ∃ keys dead, VaultShareLedgerInv p.program p.key keys dead c := by
  unfold PoolLedger at inv
  simpa only [hk] using inv

/-- Preserved non-zero-magic owned accounts (modulo takeover counters) plus zero-magic/non-receipt
newly assigned accounts preserve both vault timing and every receipt's withdrawal rights. -/
theorem vault_same_slot_of_takeover_eq {p : Pool} {c post : Chain}
    (hk : p.kind = .vault) (hslot : post.slot = c.slot) (inv : PoolLedger p c)
    (owned : ∀ k a, c.accts k = some a → a.owner = p.program → byteArrayReadU32 a.data 0 ≠ 0 →
      ∃ b, post.accts k = some b ∧ TakeoverAccountEq a b)
    (assigned : ∀ k b, post.accts k = some b → b.owner = p.program →
      (∃ a, c.accts k = some a ∧ a.owner = p.program ∧ TakeoverAccountEq a b) ∨
        byteArrayReadU32 b.data 0 = 0 ∨ b.data.size ≠ PvRecOff.size.toNat) :
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) := by
  obtain ⟨keys, dead, invLed⟩ := vault_live_of_ledger hk inv
  obtain ⟨va, hva, hvaOwn, hvaSz, hvaMag⟩ := invLed.vaultLive
  have hmagNe : byteArrayReadU32 va.data 0 ≠ 0 := by
    change byteArrayReadU32 va.data 0 = MAGIC_PVAULT at hvaMag
    rw [hvaMag]
    decide
  obtain ⟨vb, hvb, heqV⟩ := owned p.key va hva hvaOwn hmagNe
  have htim : timing p post = timing p c := by
    unfold timing
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hva, AgaveAuto.acctOrEmpty_eq_of_lookup hvb]
    have hlock := heqV.word PvOff.lockupSlots.toNat (by rw [hvaSz]
                                                        decide) (by decide)
    have hdel := heqV.word PvOff.withdrawDelaySlots.toNat (by rw [hvaSz]
                                                              decide) (by decide)
    simp only [hk, hlock, hdel]
  refine ⟨htim, ?_⟩
  intro r
  cases hl : liveReceiptB vaultReceiptLayout p.program p.key post r
  · rw [vault_rights_zero_of_cond_false hk (by simp only [hl, Bool.false_and])]
    exact Nat.zero_le _
  · obtain ⟨b, hb, hbOwn, hbSz, hbMag, hbVault⟩ := liveReceiptB_iff.mp hl
    rcases assigned r b hb hbOwn with ⟨a, ha, haOwn, heqR⟩ | hzero | hnsz
    · have haSz : a.data.size = PvRecOff.size.toNat := heqR.size.symm.trans hbSz
      have hdata : b.data = a.data := heqR.receipt_data haSz
      have hlPre : liveReceiptB vaultReceiptLayout p.program p.key c r = true :=
        liveReceiptB_iff.mpr ⟨a, ha, haOwn, haSz, hdata ▸ hbMag, hdata ▸ hbVault⟩
      have hrec : receipt p post r = receipt p c r := by
        unfold receipt
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb]
        simp only [hk, hl, hlPre, hdata]
      unfold rights
      rw [htim, hslot, hrec]
      exact Nat.le_refl _
    · change byteArrayReadU32 b.data 0 = MAGIC_PVREC at hbMag
      rw [hzero] at hbMag
      exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_PVREC) hbMag)
    · exact False.elim (hnsz hbSz)

theorem vault_same_slot_of_external_slot {p : Pool} {changed : Pubkey} {c post : Chain}
    (hk : p.kind = .vault) (hslot : post.slot = c.slot) (inv : PoolLedger p c)
    (frame : AgaveAuto.AccountFrame c post (fun k => k = changed))
    (foreign : (c.acctOrEmpty changed).owner ≠ p.program)
    (assigned : ∀ a, post.accts changed = some a → a.owner = p.program →
      byteArrayReadU32 a.data 0 = 0) :
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) := by
  apply vault_same_slot_of_takeover_eq hk hslot inv
  · intro k a old owner _
    have clean : k ≠ changed := by
      intro eq
      subst k
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup old] at foreign
      exact foreign owner
    obtain ⟨b, lookup, sameOwner, sameData, _⟩ := frame.present k a clean old
    exact ⟨b, lookup, TakeoverAccountEq.of_data sameOwner sameData⟩
  · intro k b lookup owner
    by_cases eq : k = changed
    · subst k
      exact Or.inr (Or.inl (assigned b lookup owner))
    · cases old : c.accts k with
      | none =>
          obtain ⟨_, size⟩ := frame.absent k eq old b lookup
          refine Or.inr (Or.inr ?_)
          rw [size]
          decide
      | some a =>
          obtain ⟨d, hd, sameOwner, sameData, _⟩ := frame.present k a eq old
          have same : b = d := Option.some.inj (lookup.symm.trans hd)
          subst d
          exact Or.inl ⟨a, rfl, sameOwner.symm.trans owner,
            TakeoverAccountEq.of_data sameOwner sameData⟩

/-- Commit a stack-only preamble and one external writable 1-byte CPI account while preserving
both vault timing and withdrawal rights. -/
theorem vault_same_slot_of_one_byte_cpi {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix p.program n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (hk : p.kind = .vault) (inv : PoolLedger p c)
    (nd : b.nonDup j = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict p.program s.cpiHandler)
    (run : CpiStep call 0 s t) (short : (call.inv s).dataLen = 1)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (only : ∀ other ∈ (call.inv s).infos,
      cpiMetaAllowsWrite s.mem (call.inv s) other = true → other = info)
    (scratch : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ p.program) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have callFrame := cpi_preserves_other_slots b [j.val] run (by
    dsimp only
    intro other mem wr
    obtain rfl := only other mem wr
    exact ⟨j, List.mem_cons_self, nd, scratch, ownerPtr, lamportsPtr, dataPtr, dataLen⟩)
  have frame : MemStackOr b.sPre t (b.inDirtySlots [j.val]) :=
    (prep.trans callFrame.2.2.2.2.1).weaken (fun _ h => h.elim False.elim id)
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) := by
    apply AgaveAuto.accountFrame_of_avoid b.hB rfl frame
    apply AgaveAuto.SlotsAvoid.of_dirtySlots
    intro i hi
    have eq : i = j := Fin.ext (by simpa only [List.mem_singleton] using hi)
    subst i
    rfl
  apply vault_same_slot_of_external_slot (c := c) (post := commitTx c metas signers t)
    hk rfl inv accounts foreign
  intro a lookup owner
  by_cases wr : metaIsWritable metas (b.key j) = true
  · have committed := commitTx_writable_at_slot c metas signers t wr
      (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nd)
    rw [committed] at lookup
    cases lookup
    have hdr := b.slot_hdr_info_of_unchanged nd
      (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) nd)
    have slot := b.slot_info nd
    have hlim := slot.2.1
    have dataNat : info.dataLen.toNat = (b.acct j).data.size := by
      rw [dataLen, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have op : info.ownerPtr.toNat = (b.slotPtr j.val).toNat + 40 := by
      rw [ownerPtr]
      exact u64_add_toNat_noWrap (by change _ + 40 < 2 ^ 64
                                     omega)
    have lp : (info.lamportsPtr + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
      rw [lamportsPtr, u64_add_assoc]
      exact u64_add_toNat_noWrap (by change _ + 80 < 2 ^ 64
                                     omega)
    have dp : info.dataPtr.toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr ▸ dataPtr_toNat_of_lt (by omega)
    have before : readPubkey s info.ownerPtr ≠ p.program :=
      ownerPtr ▸ (show accOwner s (b.slotPtr j.val) ≠ p.program from hdr.2.1.symm ▸ foreign)
    have zero := vault_one_byte_cpi_assigned_zero env (CpiInvokeAuto.signedCall_of_run run)
      short member writable owned (by omega) (by omega) (by rw [dp, dataNat]
                                                            exact hlim) before (ownerPtr ▸ owner)
    simpa only [readChainAcctFromSlot, dataPtr, lamportsPtr, u64_add_assoc,
      show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl,
      TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
  · have readOnly := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr wr)
    rw [readOnly] at lookup
    have oldForeign : (c.acctOrEmpty (b.key j)).owner ≠ p.program := foreign
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at oldForeign
    exact (oldForeign owner).elim

/-- Committing the unchanged entry serialization preserves vault timing and withdrawal rights. -/
theorem vault_same_slot_of_entry_commit {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) :
    timing p (commitTx c metas signers (serializeTxWithCpi c metas signers ix p.program hCpi)) =
        timing p c ∧
      (∀ r, rights p
        (commitTx c metas signers (serializeTxWithCpi c metas signers ix p.program hCpi)) r =
        rights p c r) := by
  have frame : AgaveAuto.AccountFrame c
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix p.program hCpi))
      (fun _ => False) := by
    apply AgaveAuto.accountFrame_of_avoid (pid := p.program)
      (s := serializeTxWithCpi c metas signers ix p.program hCpi)
      (t := serializeTxWithCpi c metas signers ix p.program hCpi)
      bounds rfl (W := fun _ => False) (fun _ _ => rfl)
    intro j hj nd clean x inside
    exact id
  have htim := timing_eq_of_frame (p := p) frame (by simp)
  refine ⟨htim, fun r => ?_⟩
  have hrec := receipt_eq_of_frame (p := p) (r := r) frame (by simp)
  unfold rights
  rw [htim, hrec]
  rfl

/-- Bridge `commitTx c metas signers s` to `commitTx c metas signers t` given slot-level
`TakeoverAccountEq` on `p.program`-owned slots and zero magic on newly assigned slots. -/
theorem vault_same_slot_of_slot_bridge {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {s t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (inv : PoolLedger p (commitTx c metas signers s))
    (ownedSlot : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey)
      (exec : Bool),
      readPubkey s ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) = p.program →
      TakeoverAccountEq
        (readChainAcctFromSlot s key
          ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec)
        (readChainAcctFromSlot t key
          ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec))
    (assignedSlot : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey)
      (exec : Bool),
      readPubkey s ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) ≠ p.program →
      readPubkey t ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) = p.program →
      byteArrayReadU32 (readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).data 0 = 0) :
    timing p (commitTx c metas signers t) = timing p (commitTx c metas signers s) ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p (commitTx c metas signers s) r) := by
  let L := txSlotLayout c metas signers ix p.program hCpi bounds
  apply vault_same_slot_of_takeover_eq (c := commitTx c metas signers s)
    (post := commitTx c metas signers t) hk rfl inv
  · intro key a old owner _
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers s writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable = a :=
        Option.some.inj (lookup.symm.trans old)
      have initial : readPubkey s (L.ownerPtr i) = p.program := by
        change (readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable).owner =
          p.program
        rw [same, owner]
      have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
      rw [same] at eq
      exact ⟨_, commitTx_writable_at_slot c metas signers t writable hj keyEq nd, eq⟩
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers s readonly] at old
      exact ⟨a, (commitTx_readOnly_eq c metas signers t readonly).trans old,
        TakeoverAccountEq.of_data rfl rfl⟩
  · intro key b post owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers t writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable = b :=
        Option.some.inj (lookup.symm.trans post)
      by_cases initial : readPubkey s (L.ownerPtr i) = p.program
      · left
        have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
        rw [same] at eq
        exact ⟨_, commitTx_writable_at_slot c metas signers s writable hj keyEq nd, initial, eq⟩
      · right
        left
        have final : readPubkey t (L.ownerPtr i) = p.program := by
          change (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable).owner =
            p.program
          rw [same, owner]
        have zero := assignedSlot i key (c.acctOrEmpty key).executable initial final
        rwa [same] at zero
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers t readonly] at post
      exact Or.inl ⟨b, (commitTx_readOnly_eq c metas signers s readonly).trans post, owner,
        TakeoverAccountEq.of_data rfl rfl⟩

end Percolator.Verify.TypedSameSlotPoolVaultPres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultPres."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultPres.vault_same_slot_of_takeover_eq
#print axioms Percolator.Verify.TypedSameSlotPoolVaultPres.vault_same_slot_of_one_byte_cpi
#print axioms Percolator.Verify.TypedSameSlotPoolVaultPres.vault_same_slot_of_slot_bridge
