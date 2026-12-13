import Percolator.Verify.TypedShareLedgerVaultWithdraw

/-!
Serialized withdrawal frames, exact bookkeeping readback, and payout-stage extraction.

The prefix frame includes receipt and owner rent-transfer lamports. Zero-payout continuation
preservation follows from the exact bookkeeping fields. The full handler-to-commit composition
and positive-payout CPI preservation remain outstanding.
-/

namespace Percolator.Verify.TypedShareLedgerVaultWithdrawCommit

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw

/-- Rollback uses the original enumeration and dead shares. Successful runs use the supplied bridge. -/
theorem vault_compiled_withdraw_preserves_of_success {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (success : ∀ post, PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post →
      ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers post)) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  rcases vault_compiled_withdraw_cases bounds nonempty opcode with reverted | committed
  · rw [reverted]
    exact ⟨keys, inv⟩
  · obtain ⟨post, run, result⟩ := committed
    rw [result]
    exact success post run

/-- A successful checked prefix identifies eleven distinct serialized account slots. -/
theorem withdraw_entry_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : WithdrawEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) a) :
    ∃ b : TxSlotBundle c metas signers ix progId 11,
      a.vault = b.slotPtr 0 ∧
      a.receipt = b.slotPtr 1 ∧
      a.owner = b.slotPtr 2 ∧
      a.destTok = b.slotPtr 3 ∧
      a.dex = b.slotPtr 4 ∧
      a.vaultPfl = b.slotPtr 5 ∧
      a.vaultAuthPda = b.slotPtr 6 ∧
      a.mint = b.slotPtr 7 ∧
      a.dexVault = b.slotPtr 8 ∧
      a.tokProg = b.slotPtr 9 ∧
      a.percProg = b.slotPtr 10 := by
  let specs := txAccSpecs c metas signers
  have valid := bounds.valid_input_withCpi progId hCpi
  have parsed := valid.parseIxOnly_valid
  rw [entry.parsed] at parsed
  have count : entry.count = UInt64.ofNat specs.length := by
    exact congrArg (fun r => r.1) (SvmStep.ok.inj parsed).1
  have first : a.vault = accPtr ACC_MEM_LO specs 0 := by
    exact congrArg (fun r => r.2.1) (SvmStep.ok.inj parsed).1
  have enough : 11 ≤ specs.length := by
    have h := entry.enough.1
    rw [count] at h
    have conv : (UInt64.ofNat specs.length).toNat = specs.length :=
      UInt64.toNat_ofNat_of_lt valid.lenLt64
    have hn := UInt64.le_iff_toNat_le.mp h
    rw [conv] at hn
    exact hn
  have len : 11 ≤ (txAccSpecs c metas signers).length := enough
  have slot1 : a.receipt = accPtr ACC_MEM_LO specs 1 := by
    have step := entry.cursor0
    rw [first, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot2 : a.owner = accPtr ACC_MEM_LO specs 2 := by
    have step := entry.cursor1
    rw [slot1, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot3 : a.destTok = accPtr ACC_MEM_LO specs 3 := by
    have step := entry.cursor2
    rw [slot2, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot4 : a.dex = accPtr ACC_MEM_LO specs 4 := by
    have step := entry.cursor3
    rw [slot3, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot5 : a.vaultPfl = accPtr ACC_MEM_LO specs 5 := by
    have step := entry.cursor4
    rw [slot4, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot6 : a.vaultAuthPda = accPtr ACC_MEM_LO specs 6 := by
    have step := entry.cursor5
    rw [slot5, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot7 : a.mint = accPtr ACC_MEM_LO specs 7 := by
    have step := entry.cursor6
    rw [slot6, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot8 : a.dexVault = accPtr ACC_MEM_LO specs 8 := by
    have step := entry.cursor7
    rw [slot7, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot9 : a.tokProg = accPtr ACC_MEM_LO specs 9 := by
    have step := entry.cursor8
    rw [slot8, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot10 : a.percProg = accPtr ACC_MEM_LO specs 10 := by
    have step := entry.cursor9
    rw [slot9, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have nd : ∀ i : Fin 11, specs[i.val].isDup = false := by
    intro i
    apply nonDup_of_marker_on_validInput valid (by omega)
    have mark := entry.markers
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
    rcases cases with idx | idx | idx | idx | idx | idx | idx | idx | idx | idx | idx
    · have h := mark a.vault (by simp)
      rw [first] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.receipt (by simp)
      rw [slot1] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.owner (by simp)
      rw [slot2] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.destTok (by simp)
      rw [slot3] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.dex (by simp)
      rw [slot4] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.vaultPfl (by simp)
      rw [slot5] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.vaultAuthPda (by simp)
      rw [slot6] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.mint (by simp)
      rw [slot7] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.dexVault (by simp)
      rw [slot8] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.tokProg (by simp)
      rw [slot9] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.percProg (by simp)
      rw [slot10] at h
      simpa only [SvmState.readU8, idx] using h
  let b : TxSlotBundle c metas signers ix progId 11 :=
    ⟨bounds, by simpa only [specs, txAccSpecs_length] using enough, fun _ => true, fun i _ => nd i⟩
  refine ⟨b, first, slot1, slot2, slot3, slot4, slot5, slot6, slot7, slot8, slot9, slot10⟩

open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open LeanSVM.Verify.TxCommitFrame

/-- Receipt closure also writes the two rent-transfer lamport words. -/
def withdrawFootprint {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 11) : Ptr → Prop :=
  fun x => dirtyData b [0, 1] x ∨
    inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (b.slotPtr 2 + ABI.accLamportsOffset) 8 x

private theorem withdraw_header_avoids {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 11) {i : Fin 11}
    (nd : b.nonDup i = true) {x : Ptr} (hit : inSpan (b.slotPtr i.val) 88 x) :
    ¬ dirtyData b [0, 1] x := by
  rintro ⟨j, _, nj, inside⟩
  have hi := b.slot_info nd
  have hj := b.slot_info nj
  have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  unfold inSpan at hit
  change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x at inside
  unfold inSpanNat at inside
  rw [dp] at inside
  change _ ≤ _ ∧ _ < _ + 88 at hit
  by_cases eq : j = i
  · subst j
    omega
  · have disjoint := slotDisjoint eq nj nd
    unfold SlotDisjoint at disjoint
    change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disjoint
    rcases disjoint with before | after
    · omega
    · omega

/-- The widened prefix frame preserves owner and length fields, and all clean account data. -/
theorem withdraw_pre_cpi_facts {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr b.sPre t (withdrawFootprint b)) :
    (∀ i : Fin 11,
      accOwner t (b.slotPtr i.val) = (b.acct i).owner ∧
      (t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size) ∧
    AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key 0 ∨ k = b.key 1) := by
  have lamports (i j : Fin 11) (x : Ptr)
      (hit : inSlotHeaderOrData (b.slotPtr i.val) (b.acct i).data.size x) :
      ¬ inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x :=
    TypedSimpleWire.lamports_avoid b (nd j) (D := fun _ => False)
      i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) id x hit
  constructor
  · intro i
    have info := b.slot_info (nd i)
    have span : SpanValid (b.slotPtr i.val) 88 :=
      ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) info.1, by
        change _ + 88 < 2 ^ 64
        omega⟩
    have keep (x : Ptr) (hit : inSpan (b.slotPtr i.val) 88 x)
        (field : inSlotHeaderOrData (b.slotPtr i.val) (b.acct i).data.size x) :
        t.mem x = b.sPre.mem x := by
      apply frame x
      rintro (stack | data | rent | refund)
      · have low := span.1
        unfold inSpan at hit
        omega
      · exact withdraw_header_avoids b (nd i) hit data
      · exact lamports i 1 x field rent
      · exact lamports i 2 x field refund
    have owner : AccMemUnchanged b.sPre t (b.slotPtr i.val + ABI.accOwnerOffset) 32 := by
      intro x hit
      exact (keep x (span.inSpan_sub (by decide) hit) (Or.inl hit)).symm
    have len : AccMemUnchanged b.sPre t (b.slotPtr i.val + ABI.accDataLenOffset) 8 := by
      intro x hit
      exact (keep x (span.inSpan_sub (by decide) hit) (Or.inr (Or.inl hit))).symm
    refine ⟨?_, ?_⟩
    · have equal := owner.readPubkey
        (span.subspan (off := ABI.accOwnerOffset) (subSz := 32) (by decide))
        (off := 0) (by decide)
      simp only [u64_add_0] at equal
      exact equal.symm.trans info.2.2.2.2.1
    · have equal := (len.readU64
        (span.subspan (off := ABI.accDataLenOffset) (subSz := 8) (by decide)) (off := 0) (by decide)).symm
      simp only [u64_add_0] at equal
      rw [equal, info.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        have bound := info.2.1
        omega)]
  · apply AgaveAuto.accountFrame_of_avoid b.hB rfl frame
    apply AgaveAuto.SlotsAvoid.union
    · apply AgaveAuto.SlotsAvoid.of_dirtyData
      intro k member
      simpa only [dirtyKeys, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        using member
    · exact (TypedSimpleWire.lamports_avoid b (nd 1)).union
        (TypedSimpleWire.lamports_avoid b (nd 2))

open Percolator.PercolatorVault

private theorem withdraw_receipt_frame {receipt owner : AccountView} {remaining burn : UInt64}
    {s t : SvmState} (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88)
    (_disjoint : spansDisjoint receipt 240 owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvApplyWithdrawReceipt receipt owner remaining burn s = .ok () t) :
    MemStackOr s t (fun x => inSpan receipt.dataPtr PvRecOff.size x ∨
      inSpan (receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (owner + ABI.accLamportsOffset) 8 x) := by
  have data : SpanValid receipt.dataPtr PvRecOff.size := rspan.subspan (by decide)
  by_cases nonzero : remaining ≠ 0
  · have effect := vault_apply_partial_effect data room hi nonzero run
    apply effect.1.weaken
    intro x hit
    exact Or.inl (data.inSpan_sub (by decide) hit)
  · have zero : remaining = 0 := Classical.not_not.mp nonzero
    subst remaining
    unfold pvApplyWithdrawReceipt at run
    simp only [beq_self_eq_true, ite_true] at run
    obtain ⟨_, z, zeroRun, run⟩ := (bind_ok_iff ..).mp run
    have effect := LeanSVM.CPI.zeroWords_exact receipt.dataPtr 0 (PvRecOff.size >>> 3) s z (by
      have bound := data.2
      change receipt.dataPtr.toNat + 0 + 19 * 8 < 2 ^ 64
      change receipt.dataPtr.toNat + 152 < 2 ^ 64 at bound
      omega) zeroRun
    have zeroFrame : MemStackOr s z (inSpan receipt.dataPtr PvRecOff.size) := by
      intro x outside
      apply effect.2.2 x
      have avoids : ¬ inSpan receipt.dataPtr PvRecOff.size x := fun hit => outside (Or.inr hit)
      change ¬ (receipt.dataPtr.toNat ≤ x.toNat ∧ x.toNat < receipt.dataPtr.toNat + 152) at avoids
      change x.toNat < receipt.dataPtr.toNat + 0 ∨ receipt.dataPtr.toNat + 0 + 19 * 8 ≤ x.toNat
      omega
    svm_symexec run
    svm_frame_close

/-- Successful arithmetic and queue validation expose the receipt mutation and payout continuation. -/
theorem withdraw_b1_execution
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {slot cap mk nm : UInt64} {s t : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (disjoint : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 16 ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        s.readU64 (a.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB2 a (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)) payout mk nm u = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB1
    Percolator.Verify.TypedVaultWithdrawExists.hwB1b pvQueuedPayout pvExitCapLimit accruePvReceipt at run
  svm_symexec +split run
  all_goals
    refine ⟨_, _, ?_, ?_, ?_, ?_, ?_, run⟩
    · svm_frame_close
    · first
      | exact hstack.mono (by decide)
      | exact MathSpecs.StackStep.refl _ _
    · exact hreq.1.1.2
    · exact UInt64.le_trans hreq.1.1.2 hreq.1.2
    · svm_pres_close

/-- Exact ledger fields after withdrawal bookkeeping and before the optional payment. -/
structure WithdrawLedgerFields {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 11) (burn : Nat) (t : SvmState) : Prop where
  poolWritable : WritableSlot b 0
  recWritable : WritableSlot b 1
  poolOwner : (b.acct 0).owner = progId
  recOwner : (b.acct 1).owner = progId
  poolSize : (b.acct 0).data.size = PvOff.size.toNat
  recSize : (b.acct 1).data.size = PvRecOff.size.toNat
  oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC
  oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0
  covered : burn ≤ (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat
  poolMagic : t.readU32 (b.dataPtr 0 + PvOff.magic) = MAGIC_PVAULT
  total : (t.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat - burn
  pendingTotal : (t.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat =
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat -
      min burn (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat
  shares : (t.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat =
    (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn
  pending : (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
    (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat - burn
  retained : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn ≠ 0 →
    t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey t (b.dataPtr 1 + PvRecOff.vault) = b.key 0
  closed : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn = 0 →
    t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED

private theorem withdraw_clean_receipt_iff {progId vault k : Pubkey} {c c' : Chain}
    {dirty : Pubkey → Prop} (frame : AgaveAuto.AccountFrame c c' dirty) (clean : ¬ dirty k) :
    VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
  constructor
  · rintro ⟨a', post, owner, size, magic, binding⟩
    cases old : c.accts k with
    | none =>
      have zero := (frame.absent k clean old a' post).2
      change a'.data.size = PvRecOff.size.toNat at size
      rw [zero] at size
      contradiction
    | some a =>
      obtain ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
      have eq := Option.some.inj (post.symm.trans hb)
      subst b
      exact ⟨a, old, ho ▸ owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩
  · rintro ⟨a, old, owner, size, magic, binding⟩
    obtain ⟨b, post, ho, hd, _⟩ := frame.present k a clean old
    exact ⟨b, post, ho.trans owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩

/-- The widened rent-refund frame suffices for the exact committed ledger update. -/
theorem withdraw_bookkeeping_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead burn : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (fields : WithdrawLedgerFields b burn t)
    (frame : MemStackOr b.sPre t (withdrawFootprint b)) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  obtain ⟨headers, accounts⟩ := withdraw_pre_cpi_facts b nd frame
  have pool := readback_of_fields fields.poolWritable (headers 0).1 (headers 0).2
  have receiptRead := readback_of_fields fields.recWritable (headers 1).1 (headers 1).2
  apply vault_withdraw_commit_preserves b inv pool receiptRead fields.poolOwner fields.recOwner
    fields.poolSize fields.recSize fields.oldMagic fields.oldBinding fields.covered fields.poolMagic
    fields.total fields.pendingTotal fields.shares fields.pending fields.retained fields.closed
  · intro k notPool notRec
    exact withdraw_clean_receipt_iff accounts (not_or.mpr ⟨notPool, notRec⟩)
  · intro k a notPool notRec old _
    obtain ⟨a', post, owner, data, _⟩ := accounts.present k a (not_or.mpr ⟨notPool, notRec⟩) old
    exact ⟨a', post, owner, data⟩

/-- The zero-payout continuation commits bookkeeping without an intervening CPI. -/
theorem withdraw_zero_payout_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead burn : Nat} {s t : SvmState}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {mk nm : UInt64}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (fields : WithdrawLedgerFields b burn s)
    (frame : MemStackOr b.sPre s (withdrawFootprint b))
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a 0 mk nm s = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  obtain rfl := vault_withdraw_zero_cpi_state run
  exact withdraw_bookkeeping_preserves b nd inv fields frame

/-- Receipt bookkeeping exposes the optional payout and its exact burn and pending deltas. -/
theorem withdraw_b2_execution
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {current burn payout mk nm : UInt64}
    {s t : SvmState} (rspan : SpanValid a.receipt 240) (ospan : SpanValid a.owner 88)
    (disjoint : spansDisjoint a.receipt 240 a.owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (covered : burn ≤ current)
    (queued : s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ≤ current)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn current payout mk nm s = .ok () t) :
    ∃ u : SvmState,
      MemStackOr s u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
        inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨
        inSpan (a.owner + ABI.accLamportsOffset) 8 x) ∧
      MathSpecs.StackStep s u 8 ∧
      (u.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat = current.toNat - burn.toNat ∧
      (u.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat ∧
      (current = burn → u.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_CLOSED) ∧
      (current ≠ burn → u.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
        s.readU32 (a.receipt.dataPtr + PvRecOff.magic) ∧
        readPubkey u (a.receipt.dataPtr + PvRecOff.vault) =
          readPubkey s (a.receipt.dataPtr + PvRecOff.vault)) ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB2 at run
  obtain ⟨_, u, applyRun, tail⟩ := (bind_ok_iff ..).mp run
  have frame := withdraw_receipt_frame rspan ospan disjoint room hi applyRun
  have step := (Percolator.Verify.TypedVaultWithdrawExists.app_pl
    a.receipt a.owner (current - burn) burn s () u room applyRun).2
  obtain ⟨shares, pending, closed, retained⟩ :=
    vault_receipt_burn_effect rspan ospan disjoint room hi covered queued applyRun
  refine ⟨u, frame, step, shares, pending, closed, ?_, tail⟩
  intro different
  refine ⟨retained different, ?_⟩
  have remaining : current - burn ≠ 0 := by
    intro zero
    have sub := u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp covered)
    have same := congrArg UInt64.toNat zero
    rw [sub] at same
    apply different
    apply UInt64.toNat_inj.mp
    have bound := UInt64.le_iff_toNat_le.mp covered
    change current.toNat - burn.toNat = 0 at same
    omega
  have data : SpanValid a.receipt.dataPtr PvRecOff.size := rspan.subspan (by decide)
  have partialFrame := (vault_apply_partial_effect data room hi remaining applyRun).1
  exact partialFrame.readPubkey_outside data (by decide) (by
    intro x hit write
    have fit := data.field_noWrap (by decide :
      PvRecOff.shares.toNat + (64 : UInt64).toNat ≤ PvRecOff.size.toNat)
    have binding := data.field_noWrap (by decide :
      PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat)
    unfold inSpan at hit write
    rw [fit.1] at write
    rw [binding.1] at hit
    change _ + 8 ≤ _ ∧ _ < _ + 8 + 32 at hit
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at write
    omega)

/-- A positive payout prepares seven account pointers, executes its transfer, and checks the exit gate. -/
theorem withdraw_pos_payout_execution
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {s t : SvmState} (positive : payout > 0)
    (room : 56 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm s = .ok () t) :
    ∃ (accs : Ptr) (bump : UInt8) (u : SvmState),
      MemStackOr s u (fun _ => False) ∧ MathSpecs.StackStep s u 56 ∧
      ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs + k)) =
        [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] ∧
      cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout a.vault.keyPtr bump 1 mk nm u =
        .ok () t ∧ u.cpiHandler = s.cpiHandler ∧
      u.linkedCalleeProgs = s.linkedCalleeProgs := by
  have writeLinked (q : SvmState) (p value : UInt64) :
      (q.writeU64 p value).linkedCalleeProgs = q.linkedCalleeProgs := rfl
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwCpi at run
  simp only [positive, ite_true] at run
  svm_symexec run
  obtain ⟨_, after, transfer, gate⟩ := (bind_ok_iff ..).mp run
  obtain rfl := vault_withdraw_exit_gate_state gate
  refine ⟨_, _, _, ?_, hstack, ?_, transfer, ?_, ?_⟩
  · svm_frame_close
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals svm_pres_close
  · simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeU64_cpiHandler]
  · simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeLinked]

end Percolator.Verify.TypedShareLedgerVaultWithdrawCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultWithdrawCommit."
