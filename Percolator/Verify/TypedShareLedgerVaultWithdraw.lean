import Percolator.Verify.TypedShareLedgerVaultTakeover
import Percolator.Verify.TypedShareLedgerVaultDeposit

/-!
Withdrawal execution stages and exact share-ledger accounting.

Full burns close receipts and remove their keys. Partial burns retain the receipt and consume
only the burned part of its pending request. The ledger update below keeps dead shares fixed
and preserves the exact aggregate pending equation in both cases.

The account-check prefix, early queue aggregate update, stack-only NAV validation, receipt
mutations, checked signed invocation, and single-CPI owner frame are proved separately.
The serialized handler-to-commit composition remains outstanding.
-/

namespace Percolator.Verify.TypedShareLedgerVaultWithdraw

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto

/-- Successful opcode 3 dispatch reaches the withdrawal handler. -/
theorem vault_dispatch_withdraw_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 3) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleWithdrawVault input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Every error path rolls back all account changes, including changes before CPI. -/
theorem vault_compiled_withdraw_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3)
    (failed : handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error state => rfl
  | ok result state =>
    cases result
    have selected := vault_dispatch_withdraw_run parsed read run
    rw [failed] at selected
    contradiction

/-- Rollback preserves the same keys, exact dead shares, and exact aggregate pending shares. -/
theorem vault_compiled_withdraw_revert_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3)
    (failed : handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  rw [vault_compiled_withdraw_revert bounds nonempty opcode failed]
  exact inv

/-- A covered burn preserves the exact dead contribution in the supply equation. -/
theorem vault_withdraw_exact_dead {progId vault rec : Pubkey} {c : Chain} {keys : List Pubkey}
    {dead burn : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipt : VaultRecBound progId vault c rec) (covered : burn ≤ vaultSharesOf c rec) :
    vaultTotalShares c vault - burn = (vaultSharesSum c keys - burn) + dead ∧
      dead ≤ vaultTotalShares c vault - burn := by
  have member := inv.receipts.complete rec receipt
  have bound : vaultSharesOf c rec ≤ vaultSharesSum c keys := le_sumMap_of_mem member
  have equation := inv.totalShares_eq
  omega

/-- Closed magic excludes a receipt from the live enumeration, even if its account remains present. -/
theorem vault_closed_not_receipt {progId vault rec : Pubkey} {c : Chain}
    (closed : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = MAGIC_CLOSED) :
    ¬ VaultRecBound progId vault c rec := by
  rintro ⟨a, lookup, _, _, magic, _⟩
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at closed
  have different : MAGIC_CLOSED ≠ MAGIC_PVREC := by decide
  exact different (closed.symm.trans magic)

/-- Keeping a closed receipt in the original keys contradicts the required invariant. -/
theorem vault_closed_precludes_same_keys {progId vault rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipt : VaultRecBound progId vault c rec)
    (closed : byteArrayReadU32 (c'.acctOrEmpty rec).data 0 = MAGIC_CLOSED) :
    ¬ VaultShareLedgerInv progId vault keys dead c' := by
  intro after
  exact vault_closed_not_receipt closed
    (after.receipts.sound rec (inv.receipts.complete rec receipt))

/-- The real queue delta also covers partial burns and removal of an empty receipt. -/
theorem vault_withdraw_pending_accounting {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = (keys.map g).sum :=
  withdraw_pending_sum nodup member supply changed frame

/-- The compiled queue update subtracts a partial burn without clearing the remainder. -/
theorem vault_commit_partial_pending {rData : Ptr} {burn : UInt64} {s t : SvmState}
    (valid : SpanValid rData PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (positive : s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0)
    (less : burn < s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (run : pvCommitExitQueue rData burn s = .ok () t) :
    t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
      s.readU64 (rData + PvRecOff.pendingWithdrawShares) - burn := by
  have notDrained : ¬ burn ≥ s.readU64 (rData + PvRecOff.pendingWithdrawShares) :=
    UInt64.not_le.mpr less
  unfold pvCommitExitQueue at run
  svm_symexec +split run
  all_goals svm_pres_close

/-- A strictly partial queued burn leaves pending shares, rather than clearing them. -/
theorem vault_partial_pending_nonzero {pending burn : Nat} (less : burn < pending) :
    pending - burn ≠ 0 := by
  omega

/-- Every successful queue commit subtracts the burn with natural-number truncation. -/
theorem vault_commit_pending_effect {rData : Ptr} {burn : UInt64} {s t : SvmState}
    (valid : SpanValid rData PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvCommitExitQueue rData burn s = .ok () t) :
    MemStackOr s t (inSpan (rData + PvRecOff.pendingWithdrawShares) 40) ∧
      (t.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat := by
  unfold pvCommitExitQueue at run
  svm_symexec +split run
  all_goals
    refine ⟨by svm_frame_close, ?_⟩
    first
    | have stored : t.readU64 (rData + PvRecOff.pendingWithdrawShares) = 0 := by svm_pres_close
      rw [stored]
      have drained : burn ≥ s.readU64 (rData + PvRecOff.pendingWithdrawShares) := by assumption
      have bound := UInt64.le_iff_toNat_le.mp drained
      change 0 = _
      omega
    | have stored : t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
          s.readU64 (rData + PvRecOff.pendingWithdrawShares) - burn := by svm_pres_close
      rw [stored]
      apply u64_sub_toNat_noWrap
      have less := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hc_1)
      omega
    | have empty : ¬ s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0 := by assumption
      have zero : (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat = 0 := by
        change ¬ (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat > 0 at empty
        omega
      simp only [hpost, zero, Nat.zero_sub]

/-- A partial receipt burn writes the remaining shares and consumes exactly the used request. -/
theorem vault_apply_partial_effect {receipt owner : AccountView} {remaining burn : UInt64}
    {s t : SvmState} (valid : SpanValid (AccountView.dataPtr receipt) PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nonzero : remaining ≠ 0)
    (run : pvApplyWithdrawReceipt receipt owner remaining burn s = .ok () t) :
    MemStackOr s t (inSpan (AccountView.dataPtr receipt + PvRecOff.shares) 64) ∧
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = remaining ∧
      (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat := by
  unfold pvApplyWithdrawReceipt at run
  simp only [beq_iff_eq, nonzero, ite_false] at run
  svm_symexec run
  have queue := vault_commit_pending_effect valid (by
    have low := hstack.1
    omega) (by
    have high := hstack.2
    omega) run
  have frame := queue.1
  have before : s₂.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
      s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) := by svm_pres_close
  refine ⟨by svm_frame_close, by svm_pres_close, ?_⟩
  simpa only [before] using queue.2

/-- Full burns clear both ledger words, mark the receipt closed, and refund its lamports. -/
theorem vault_apply_full_effect {receipt owner : AccountView} {burn : UInt64} {s t : SvmState}
    (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88)
    (disjoint : spansDisjoint receipt 240 owner 88)
    (run : pvApplyWithdrawReceipt receipt owner 0 burn s = .ok () t) :
    MemStackOr s t (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) ∧
      t.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = 0 ∧
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      t.readU64 (receipt + ABI.accLamportsOffset) = 0 ∧
      t.readU64 (owner + ABI.accLamportsOffset) =
        s.readU64 (owner + ABI.accLamportsOffset) + s.readU64 (receipt + ABI.accLamportsOffset) := by
  have data : SpanValid (AccountView.dataPtr receipt) PvRecOff.size := by
    change SpanValid (receipt + 88) 152
    exact rspan.subspan (by decide)
  unfold pvApplyWithdrawReceipt at run
  simp only [beq_self_eq_true, ite_true] at run
  obtain ⟨_, z, zeroRun, run⟩ := (bind_ok_iff ..).mp run
  have zero := zeroWords_exact (AccountView.dataPtr receipt) 0 (PvRecOff.size >>> 3) s z (by
    have bound := data.2
    change (AccountView.dataPtr receipt).toNat + 0 + 19 * 8 < 2 ^ 64
    change (AccountView.dataPtr receipt).toNat + 152 < 2 ^ 64 at bound
    omega) zeroRun
  have zeroFrame : MemStackOr s z (inSpan (AccountView.dataPtr receipt) PvRecOff.size) := by
    intro x outside
    apply zero.2.2 x
    have avoids : ¬ inSpan (AccountView.dataPtr receipt) PvRecOff.size x :=
      fun hit => outside (Or.inr hit)
    change ¬ ((AccountView.dataPtr receipt).toNat ≤ x.toNat ∧
      x.toNat < (AccountView.dataPtr receipt).toNat + 152) at avoids
    change x.toNat < (AccountView.dataPtr receipt).toNat + 0 ∨
      (AccountView.dataPtr receipt).toNat + 0 + 19 * 8 ≤ x.toNat
    omega
  have readZero (off : UInt64) (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      z.readU64 (AccountView.dataPtr receipt + off) = 0 := by
    have same : z.readU64 (AccountView.dataPtr receipt + off) =
        ({ mem := fun _ => 0 } : SvmState).readU64 (AccountView.dataPtr receipt + off) := by
      apply readU64_eq_of_memEqRange (data.field_noWrap fit).2.1
      intro x hit
      have inside := data.inSpan_sub fit hit
      apply zero.2.1 x
      · exact inside.1
      · exact inside.2
    exact same.trans (by simp [SvmState.readU64, SvmState.readU32])
  have sharesZero := readZero PvRecOff.shares (by decide)
  have pendingZero := readZero PvRecOff.pendingWithdrawShares (by decide)
  svm_symexec run
  refine ⟨by svm_frame_close, by svm_pres_close, ?_, ?_, by svm_pres_close, ?_⟩
  · calc
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) =
          z.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) := by svm_pres_close
      _ = 0 := sharesZero
  · calc
      t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
          z.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) := by svm_pres_close
      _ = 0 := pendingZero
  · have ownBefore : z₁.readU64 (owner + ABI.accLamportsOffset) =
        s.readU64 (owner + ABI.accLamportsOffset) := by svm_pres_close
    have recBefore : z₁.readU64 (receipt + ABI.accLamportsOffset) =
        s.readU64 (receipt + ABI.accLamportsOffset) := by svm_pres_close
    have stored : t.readU64 (owner + ABI.accLamportsOffset) =
        z₁.readU64 (owner + ABI.accLamportsOffset) + z₁.readU64 (receipt + ABI.accLamportsOffset) := by
      svm_pres_close
    rw [stored, ownBefore, recBefore]

/-- Both receipt branches realize the same exact natural-number burn and queue subtraction. -/
theorem vault_receipt_burn_effect {receipt owner : AccountView} {current burn : UInt64}
    {s t : SvmState} (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88)
    (disjoint : spansDisjoint receipt 240 owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (covered : burn ≤ current)
    (queued : s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) ≤ current)
    (run : pvApplyWithdrawReceipt receipt owner (current - burn) burn s = .ok () t) :
    (t.readU64 (AccountView.dataPtr receipt + PvRecOff.shares)).toNat = current.toNat - burn.toNat ∧
      (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat ∧
      (current = burn → t.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED) ∧
      (current ≠ burn → t.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) =
        s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic)) := by
  have coveredNat := UInt64.le_iff_toNat_le.mp covered
  have difference := u64_sub_toNat_noWrap coveredNat
  have data : SpanValid (AccountView.dataPtr receipt) PvRecOff.size := by
    change SpanValid (receipt + 88) 152
    exact rspan.subspan (by decide)
  by_cases empty : current - burn = 0
  · have equal : current = burn := by
      have zero : (current - burn).toNat = 0 := congrArg UInt64.toNat empty
      rw [difference] at zero
      apply UInt64.toNat_inj.mp
      omega
    rw [empty] at run
    obtain ⟨frame, magic, shares, pending, _, _⟩ := vault_apply_full_effect rspan ospan disjoint run
    have queuedNat := UInt64.le_iff_toNat_le.mp queued
    refine ⟨?_, ?_, fun _ => magic, fun different => False.elim (different equal)⟩
    · rw [shares, equal]
      simp only [UInt64.toNat_zero, Nat.sub_self]
    · rw [pending]
      change 0 = _
      have equalNat := congrArg UInt64.toNat equal
      omega
  · obtain ⟨frame, shares, pending⟩ := vault_apply_partial_effect data room hi empty run
    refine ⟨?_, pending, ?_, fun _ => ?_⟩
    · rw [shares, difference]
    · intro equal
      rw [equal, UInt64.sub_self] at empty
      exact False.elim (empty rfl)
    · svm_pres_close

/-- Successful delayed payout validation covers the entire burn by the pending request. -/
theorem vault_delayed_burn_covered {rData : Ptr} {delay burn live slot payout : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (positive : 0 < delay) (run : pvQueuedPayout rData delay burn live slot s = .ok payout t) :
    burn ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares) := by
  unfold pvQueuedPayout at run
  rw [ite_eq_left positive] at run
  unfold pvExitCapLimit at run
  svm_symexec run
  all_goals assumption

/-- In delayed mode the aggregate consumes exactly the burn, including a strictly partial request. -/
theorem vault_delayed_pending_delta {total pending burn : Nat}
    (covered : burn ≤ pending) : total - min burn pending = total - burn := by
  rw [Nat.min_eq_left covered]

/-- The fixed account views and checks made before any account mutation. -/
structure WithdrawEntry (input : Ptr) (s : SvmState)
    (a : Percolator.Verify.TypedVaultWithdrawExists.Accs) where
  count : UInt64
  slice : LeanSVM.ByteSlice
  program : Ptr
  parsed : Input.parseIxOnly input s = .ok (count, a.vault, slice, program) s
  enough : 11 ≤ count ∧ 9 ≤ slice.len
  cursor0 : AccountView.nextCursor a.vault s = .ok a.receipt s
  cursor1 : AccountView.nextCursor a.receipt s = .ok a.owner s
  cursor2 : AccountView.nextCursor a.owner s = .ok a.destTok s
  cursor3 : AccountView.nextCursor a.destTok s = .ok a.dex s
  cursor4 : AccountView.nextCursor a.dex s = .ok a.vaultPfl s
  cursor5 : AccountView.nextCursor a.vaultPfl s = .ok a.vaultAuthPda s
  cursor6 : AccountView.nextCursor a.vaultAuthPda s = .ok a.mint s
  cursor7 : AccountView.nextCursor a.mint s = .ok a.dexVault s
  cursor8 : AccountView.nextCursor a.dexVault s = .ok a.tokProg s
  cursor9 : AccountView.nextCursor a.tokProg s = .ok a.percProg s
  markers : ∀ v ∈ [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl,
    a.vaultAuthPda, a.mint, a.dexVault, a.tokProg, a.percProg], s.readU8 v = ABI.nonDupMarker
  vaultWritable : s.readU8 (a.vault + ABI.accIsWritableOffset) ≠ 0
  receiptWritable : s.readU8 (a.receipt + ABI.accIsWritableOffset) ≠ 0
  ownerWritable : s.readU8 (a.owner + ABI.accIsWritableOffset) ≠ 0
  vaultOwner : accOwner s a.vault = readPubkey s program
  vaultSize : s.readU64 (a.vault + ABI.accDataLenOffset) = PvOff.size
  vaultMagic : s.readU32 (a.vault.dataPtr + PvOff.magic) = MAGIC_PVAULT
  receiptOwner : accOwner s a.receipt = readPubkey s program
  receiptSize : s.readU64 (a.receipt + ABI.accDataLenOffset) = PvRecOff.size
  receiptMagic : s.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) = MAGIC_PVREC
  receiptVault : readPubkey s (AccountView.dataPtr a.receipt + PvRecOff.vault) = accKey s a.vault

/-- Successful execution passes the exact account-check prefix and the clock syscall. -/
theorem vault_withdraw_entry {input : Ptr} {s t : SvmState}
    (run : handleWithdrawVault input s = .ok () t) :
    ∃ (a : Percolator.Verify.TypedVaultWithdrawExists.Accs)
      (entry : WithdrawEntry input s a) (slot : UInt64) (u : SvmState),
      PercolatorVault.getClockSlot s = .ok slot u ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwNav a entry.count entry.slice slot u = .ok () t := by
  rw [Percolator.Verify.TypedVaultWithdrawExists.handle_split] at run
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwPre at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  obtain ⟨slot, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  let a : Percolator.Verify.TypedVaultWithdrawExists.Accs :=
    ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
  refine ⟨a, {
    count := n
    slice := ix
    program := progId
    parsed := hparse
    enough := hreq
    cursor0 := hcursor
    cursor1 := hcursor_1
    cursor2 := hcursor_2
    cursor3 := hcursor_3
    cursor4 := hcursor_4
    cursor5 := hcursor_5
    cursor6 := hcursor_6
    cursor7 := hcursor_7
    cursor8 := hcursor_8
    cursor9 := hcursor_9
    markers := ?_
    vaultWritable := by assumption
    receiptWritable := by assumption
    ownerWritable := by assumption
    vaultOwner := by assumption
    vaultSize := by assumption
    vaultMagic := by assumption
    receiptOwner := by assumption
    receiptSize := by assumption
    receiptMagic := by assumption
    receiptVault := by assumption }, slot, u, clock, tail⟩
  intro v member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

/-- The queue aggregate is updated before fresh NAV validation, which has only stack effects. -/
theorem vault_withdraw_nav_execution
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (valid : SpanValid a.vault.dataPtr PvOff.size)
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
          min (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      SymExec.SymFrame (fun _ => False) u v ∧
      MathSpecs.StackStep s v 216 ∧
      SymExec.SymFrame (fun _ => False) v aligned ∧
      MathSpecs.StackStep s aligned 2296 ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true v = .ok () aligned ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwNav
    Percolator.Verify.TypedVaultWithdrawExists.hwN2 at run
  svm_symexec +split run
  all_goals
    obtain ⟨⟨cap, nav⟩, v, navRun, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
    have navEffect := vault_nav_stack (by
      have low := hstack.1
      omega) (by
      have high := hstack.2
      omega) navRun
    have navFrame := navEffect.1
    have count : (v.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : v.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      rw [stored]
      apply Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_count_bound _ _ hpvDepositMktCount
      · rw [u64_sub_toNat_noWrap (a := n) (b := 1) (by
          change 1 ≤ n.toNat
          omega)]
        change n.toNat - 1 ≤ 255
        omega
      · rw [u64_sub_toNat_noWrap (a := n) (b := 1) (by
          change 1 ≤ n.toNat
          omega)]
        change 10 ≤ n.toNat - 1
        omega
    have spotEffect := Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_spot_stack
      (by
        have low := hstack.1
        have navLow := navEffect.2.1
        omega) (by
        have high := hstack.2
        have navHigh := navEffect.2.2
        omega) count spotRun
    refine ⟨_, _, cap, nav, _, _, v, aligned, ?_, ?_, navRun, navEffect.1, ?_,
      spotEffect.1, ?_, spotRun, tail⟩
    · svm_frame_close
    · have stored : s₅.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
          s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥
            s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) then
              s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) := by svm_pres_close
      rw [stored, u64_sub_toNat_noWrap hsub]
      split
      · rename_i ge
        have geNat := UInt64.le_iff_toNat_le.mp ge
        rw [Nat.min_eq_right geNat]
      · rename_i less
        have lessNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp less)
        rw [Nat.min_eq_left (Nat.le_of_lt lessNat)]
    · have prefixLo := hstack.1
      have prefixHi := hstack.2
      have navLo := navEffect.2.1
      have navHi := navEffect.2.2
      constructor
      · omega
      · omega
    · have prefixStack : MathSpecs.StackStep s v 216 := by
        have prefixLo := hstack.1
        have prefixHi := hstack.2
        have navLo := navEffect.2.1
        have navHi := navEffect.2.2
        constructor
        · omega
        · omega
      exact MathSpecs.StackStep.trans (k1 := 216) (k2 := 2080) prefixStack spotEffect.2

/-- The withdrawal transfer reaches one checked signed invocation, including trailing markets. -/
theorem vault_withdraw_signed_call {perc : AccountView} {accs vk trail : Ptr}
    {amount count : UInt64} {bump : UInt8} {s t : SvmState}
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail count s = .ok () t) :
    ∃ (buf seed : Ptr) (u : SvmState),
      SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, seed, 1⟩ u t := by
  unfold cpiVaultTransfer7 at run
  iterate 8
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  obtain ⟨buf, u, _, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  iterate 16
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  split at run
  · obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
    change (do
      let seed ← writePvPdaSeeds (buf + 1136) vk bump
      let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t at run
    obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨buf, seed, u, signedCall_of_checked tail⟩
  · obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
    change (do
      let seed ← writePvPdaSeeds (buf + 1136) vk bump
      let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t at run
    obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨buf, seed, u, signedCall_of_checked tail⟩

/-- A single call is clamped against the unchanged transaction-entry length. -/
theorem withdraw_single_cpi_data_bound {ι : Type} {L : OriginalSlotLayout ι}
    {info : CpiAccountInfo} {i : ι} {proposed : Ptr → UInt8}
    (entry : info.dataLen.toNat = L.origLen i) :
    (cpiWritebackDataLen info.dataLen (memReadU64 proposed (info.infoPtr + 16))).toNat ≤
      L.capacity i := by
  have fits := L.fits i
  have noWrap : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [entry]
    change L.origLen i + 10240 < 2 ^ 64
    omega
  have sum := u64_add_toNat_noWrap noWrap
  have monotone : info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
    rw [UInt64.le_iff_toNat_le, sum]
    omega
  have bound := UInt64.le_iff_toNat_le.mp (cpiWritebackDataLen_le
    (newLen := memReadU64 proposed (info.infoPtr + 16)) monotone)
  rw [sum, entry] at bound
  exact bound

/-- No callback reallocation premise is needed to protect caller-owned slots in one CPI. -/
theorem withdraw_single_cpi_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} {i : ι}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j ∧ info.dataLen.toNat = L.origLen j)
    (owner : readPubkey s (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x := by
  have external := env.noSelf _ _ _ ok.success
  change readPubkey s (call.inv s).progKeyPtr ≠ progId at external
  intro x inside noLamports
  have high : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (L.above i) inside.1
  rw [ok.writeback x, direct]
  split
  · rename_i hit
    obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
    obtain ⟨j, binds, entry⟩ := binding info member
    have bound (_owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) :
        (cpiWritebackDataLen info.dataLen
          (memReadU64 (proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity j :=
      withdraw_single_cpi_data_bound entry
    by_cases same : j = i
    · subst j
      obtain ⟨_, regions⟩ := originalSlot_cpi_write_fields binds bound writable
      rcases regions with lamports | ⟨owned, _⟩
      · exact False.elim (noLamports lamports)
      · have eq := (memEq32_iff_readPubkey s _ _).mp owned
        rw [binds.2.1, owner] at eq
        exact False.elim (external eq.symm)
    · have hitJ := originalSlot_cpi_write_in_window binds high bound writable
      exact False.elim (L.window_disjoint same hitJ inside)
  · rfl

/-- The successful ledger update keeps the receipt exactly when it retains shares. -/
theorem vault_withdraw_ledger_of_fields {progId vault rec : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead burn : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipt : VaultRecBound progId vault c rec)
    (covered : burn ≤ vaultSharesOf c rec)
    (live : isLiveVault progId post vault)
    (total : vaultTotalShares post vault = vaultTotalShares c vault - burn)
    (pendingTotal : vaultTotalPendingShares post vault =
      vaultTotalPendingShares c vault - min burn (vaultPendingOf c rec))
    (shares : vaultSharesOf post rec = vaultSharesOf c rec - burn)
    (pending : vaultPendingOf post rec = vaultPendingOf c rec - burn)
    (others : ∀ k, k ≠ rec → (VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k))
    (cleanShares : ∀ k ∈ keys, k ≠ rec → vaultSharesOf post k = vaultSharesOf c k)
    (cleanPending : ∀ k ∈ keys, k ≠ rec → vaultPendingOf post k = vaultPendingOf c k)
    (retained : vaultSharesOf c rec - burn ≠ 0 → VaultRecBound progId vault post rec)
    (closed : vaultSharesOf c rec - burn = 0 → ¬ VaultRecBound progId vault post rec) :
    let keys' := if vaultSharesOf c rec - burn = 0 then keys.filter (fun k => k != rec) else keys
    VaultShareLedgerInv progId vault keys' dead post := by
  have member := inv.receipts.complete rec receipt
  have bound : burn ≤ vaultSharesSum c keys :=
    Nat.le_trans covered (le_sumMap_of_mem member)
  have phase : DeadPhase DEAD_PV_SHARES.toNat (vaultTotalShares post vault) dead := by
    rw [total]
    exact withdraw_dead_phase inv.phase inv.totalShares_eq bound
  have order : vaultPendingOf post rec ≤ vaultSharesOf post rec := by
    rw [shares, pending]
    exact withdraw_pending_le (inv.pending_le rec member)
  obtain ⟨a, lookup, owner, size, magic⟩ := live
  have owned : (post.acctOrEmpty vault).owner = progId := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
    exact owner
  dsimp only
  split
  · rename_i empty
    have enumeration := inv.receipts.close (closed empty) others
    have zero : vaultSharesOf post rec = 0 := shares.trans empty
    have pendingZero : vaultPendingOf post rec = 0 := Nat.eq_zero_of_le_zero (zero ▸ order)
    refine ⟨enumeration, ⟨a, lookup⟩, owned, ⟨a, lookup, owner, size, magic⟩, ?_, phase, ?_, ?_⟩
    · rw [total]
      exact withdraw_closed_share_sum inv.receipts.nodup member inv.totalShares_eq covered shares zero cleanShares
    · rw [pendingTotal]
      exact withdraw_closed_pending_sum inv.receipts.nodup member inv.totalPendingShares_eq
        pending pendingZero cleanPending
    · intro k hk
      obtain ⟨hk, different⟩ := List.mem_filter.mp hk
      have ne : k ≠ rec := by simpa using different
      rw [cleanShares k hk ne, cleanPending k hk ne]
      exact inv.pending_le k hk
  · rename_i nonempty
    have enumeration : ReceiptEnumeration vaultReceiptLayout progId vault keys post := by
      apply inv.receipts.topup
      intro k
      by_cases same : k = rec
      · subst k
        exact ⟨fun _ => receipt, fun _ => retained nonempty⟩
      · exact others k same
    refine ⟨enumeration, ⟨a, lookup⟩, owned, ⟨a, lookup, owner, size, magic⟩, ?_, phase, ?_, ?_⟩
    · rw [total]
      exact withdraw_share_sum inv.receipts.nodup member inv.totalShares_eq covered shares cleanShares
    · rw [pendingTotal]
      exact withdraw_pending_sum inv.receipts.nodup member inv.totalPendingShares_eq pending cleanPending
    · intro k hk
      by_cases same : k = rec
      · exact same ▸ order
      · rw [cleanShares k hk same, cleanPending k hk same]
        exact inv.pending_le k hk

/-- Field readback preserves every tracked vault, including a withdrawal from another vault. -/
theorem vault_withdraw_ledger_cases {progId vault target rec : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead burn : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (oldSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (postSize : PvOff.size.toNat ≤ (post.acctOrEmpty target).data.size)
    (receipt : VaultRecBound progId target c rec)
    (covered : burn ≤ vaultSharesOf c rec)
    (live : target = vault → isLiveVault progId post target)
    (total : vaultTotalShares post target = vaultTotalShares c target - burn)
    (pendingTotal : vaultTotalPendingShares post target =
      vaultTotalPendingShares c target - min burn (vaultPendingOf c rec))
    (shares : vaultSharesOf post rec = vaultSharesOf c rec - burn)
    (pending : vaultPendingOf post rec = vaultPendingOf c rec - burn)
    (identity : ∀ k, k ≠ target → k ≠ rec →
      (VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', post.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (retained : vaultSharesOf c rec - burn ≠ 0 → VaultRecBound progId target post rec)
    (closed : vaultSharesOf c rec - burn = 0 →
      byteArrayReadU32 (post.acctOrEmpty rec).data 0 = MAGIC_CLOSED) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead post := by
  have oldNotReceipt {bound : Pubkey} : ¬ VaultRecBound progId bound c target := by
    rintro ⟨a, lookup, _, size, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at oldSize
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) oldSize
  have postNotReceipt {bound : Pubkey} : ¬ VaultRecBound progId bound post target := by
    rintro ⟨a, lookup, _, size, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at postSize
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) postSize
  have oldBinding {bound : Pubkey} (boundRec : VaultRecBound progId bound c rec) : bound = target := by
    obtain ⟨a, lookup, _, _, _, binding⟩ := boundRec
    obtain ⟨b, before, _, _, _, targetBinding⟩ := receipt
    have equal := Option.some.inj (lookup.symm.trans before)
    subst b
    exact binding.symm.trans targetBinding
  have postBinding {bound : Pubkey} (boundRec : VaultRecBound progId bound post rec) : bound = target := by
    by_cases empty : vaultSharesOf c rec - burn = 0
    · exact False.elim (vault_closed_not_receipt (closed empty) boundRec)
    · obtain ⟨a, lookup, _, _, _, binding⟩ := boundRec
      obtain ⟨b, after, _, _, _, targetBinding⟩ := retained empty
      have equal := Option.some.inj (lookup.symm.trans after)
      subst b
      exact binding.symm.trans targetBinding
  have dataSame {k : Pubkey} (notTarget : k ≠ target) (notRec : k ≠ rec)
      (account : ∃ a, c.accts k = some a ∧ a.owner = progId) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, lookup, owner⟩ := account
    obtain ⟨a', after, _, data⟩ := owned k a notTarget notRec lookup owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, AgaveAuto.acctOrEmpty_eq_of_lookup after]
    exact data
  have receiptData {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have boundRec := inv.receipts.sound k member
    have notTarget : k ≠ target := fun equal => oldNotReceipt (equal ▸ boundRec)
    obtain ⟨a, lookup, owner, _⟩ := boundRec
    exact dataSame notTarget notRec ⟨a, lookup, owner⟩
  have cleanShares (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      vaultSharesOf post k = vaultSharesOf c k :=
    congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat)
      (receiptData member notRec)
  have cleanPending (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      vaultPendingOf post k = vaultPendingOf c k :=
    congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData member notRec)
  have receipts (k : Pubkey) (notRec : k ≠ rec) :
      VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    by_cases equal : k = target
    · subst k
      exact iff_of_false postNotReceipt oldNotReceipt
    · exact identity k equal notRec
  by_cases tracked : target = vault
  · subst target
    refine ⟨_, vault_withdraw_ledger_of_fields inv receipt covered (live rfl) total pendingTotal
      shares pending receipts cleanShares cleanPending retained ?_⟩
    intro empty
    exact vault_closed_not_receipt (closed empty)
  · have notRec : vault ≠ rec := by
      intro equal
      obtain ⟨a, lookup, _, size, _⟩ := inv.vaultLive
      obtain ⟨b, before, _, recSize, _⟩ := receipt
      rw [← equal, lookup] at before
      have same := Option.some.inj before
      subst b
      change a.data.size = 304 at size
      change a.data.size = 152 at recSize
      omega
    obtain ⟨a, lookup, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨a', after, ownerEq, dataEq⟩ := owned vault a (Ne.symm tracked) notRec lookup owner
    have vaultLive : isLiveVault progId post vault :=
      ⟨a', after, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
    have vaultData := dataSame (Ne.symm tracked) notRec ⟨a, lookup, owner⟩
    have allReceipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
      by_cases equal : k = rec
      · subst k
        exact iff_of_false (fun boundRec => tracked (postBinding boundRec).symm)
          (fun boundRec => tracked (oldBinding boundRec).symm)
      · exact receipts k equal
    have listedNotRec (k : Pubkey) (member : k ∈ keys) : k ≠ rec := by
      intro equal
      subst k
      exact tracked (oldBinding (inv.receipts.sound rec member)).symm
    refine ⟨keys, vault_ledger_of_fields allReceipts vaultLive ?_ ?_
      (fun k member => cleanShares k member (listedNotRec k member))
      (fun k member => cleanPending k member (listedNotRec k member)) inv⟩
    · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat) vaultData
    · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat) vaultData

/-- Original-slot readback transfers the burn and queue equations through `commitTx`. -/
theorem vault_withdraw_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead burn : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (pool : TxCommitFrame.SlotReadback b t 0) (rec : TxCommitFrame.SlotReadback b t 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : (b.acct 0).data.size = PvOff.size.toNat)
    (recSize : (b.acct 1).data.size = PvRecOff.size.toNat)
    (oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (covered : burn ≤ (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat)
    (poolMagic : t.readU32 (b.dataPtr 0 + PvOff.magic) = MAGIC_PVAULT)
    (total : (t.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat - burn)
    (pendingTotal : (t.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat -
        min burn (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat)
    (shares : (t.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn)
    (pending : (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat - burn)
    (retained : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn ≠ 0 →
      t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
        readPubkey t (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (closed : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn = 0 →
      t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED)
    (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (VaultRecBound progId vault (commitTx c metas signers t) k ↔ VaultRecBound progId vault c k))
    (owned : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  have nd0 := pool.writable.1
  have nd1 := rec.writable.1
  have pre32 (i : Fin 11) (nd : b.nonDup i = true) (off : UInt64)
      (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      b.sPre.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU32 c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit
  have pre64 (i : Fin 11) (nd : b.nonDup i = true) (off : UInt64)
      (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      b.sPre.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU64 c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit
  have preKey : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) =
      byteArrayReadPubkey (b.acct 1).data PvRecOff.vault.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readPubkey c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le (by decide : 1 < 11) b.hLen) (b.hNonDup 1 nd1)
        PvRecOff.vault.toNat (by
          change PvRecOff.vault.toNat + 32 ≤ (b.acct 1).data.size
          rw [recSize]
          decide)
  have post32 (i : Fin 11) (readback : TxCommitFrame.SlotReadback b t i) (off : UInt64)
      (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        t.readU32 (b.dataPtr i.val + off) := by
    rw [readback.data_eq, byteArrayReadU32_readByteArray _ _ _ _ fit (by
      have := readback.span_valid.2
      omega), UInt64.ofNat_toNat]
  have post64 (i : Fin 11) (readback : TxCommitFrame.SlotReadback b t i) (off : UInt64)
      (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        t.readU64 (b.dataPtr i.val + off) := by
    rw [readback.data_eq, byteArrayReadU64_readByteArray _ _ _ _ fit (by
      have := readback.span_valid.2
      omega), UInt64.ofNat_toNat]
  have postKey : byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data
      PvRecOff.vault.toNat = readPubkey t (b.dataPtr 1 + PvRecOff.vault) := by
    rw [rec.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ (by
      rw [recSize]
      decide) (by
      have := rec.span_valid.2
      omega), UInt64.ofNat_toNat]
    rfl
  have oldLookup : c.accts (b.key 1) = some (b.acct 1) := by
    cases lookup : c.accts (b.key 1) with
    | none =>
      have zero : (b.acct 1).data.size = 0 := by
        change (c.acctOrEmpty (b.key 1)).data.size = 0
        simp [Chain.acctOrEmpty, lookup]
      rw [recSize] at zero
      exact False.elim ((by decide : PvRecOff.size.toNat ≠ 0) zero)
    | some a =>
      have account : b.acct 1 = a := AgaveAuto.acctOrEmpty_eq_of_lookup lookup
      rw [account]
  have oldRec : VaultRecBound progId (b.key 0) c (b.key 1) := by
    refine ⟨b.acct 1, oldLookup, recOwner, recSize, ?_, ?_⟩
    · exact (pre32 1 nd1 PvRecOff.magic (by
      rw [recSize]
      decide)).symm.trans oldMagic
    · exact preKey.symm.trans oldBinding
  have oldShares := pre64 1 nd1 PvRecOff.shares (by
    rw [recSize]
    decide)
  have oldPending := pre64 1 nd1 PvRecOff.pendingWithdrawShares (by
    rw [recSize]
    decide)
  have oldTotal := pre64 0 nd0 PvOff.totalShares (by
    rw [poolSize]
    decide)
  have oldQueue := pre64 0 nd0 PvOff.totalPendingShares (by
    rw [poolSize]
    decide)
  simp only [Fin.val_zero, Fin.val_one] at oldShares oldPending oldTotal oldQueue
  rw [oldShares] at covered shares retained closed
  rw [oldPending] at pending pendingTotal
  rw [oldTotal] at total
  rw [oldQueue] at pendingTotal
  apply vault_withdraw_ledger_cases (target := b.key 0) (rec := b.key 1) (burn := burn) inv
  · exact Nat.le_of_eq poolSize.symm
  · rw [pool.data_size_eq, poolSize]
    exact Nat.le_refl _
  · exact oldRec
  · exact covered
  · intro _
    refine ⟨_, pool.lookup, pool.owner_eq.trans poolOwner, pool.data_size_eq.trans poolSize, ?_⟩
    exact (post32 0 pool PvOff.magic (by
      rw [poolSize]
      decide)).trans poolMagic
  · unfold vaultTotalShares
    rw [post64 0 pool PvOff.totalShares (by
      rw [poolSize]
      decide)]
    exact total
  · unfold vaultTotalPendingShares vaultPendingOf
    rw [post64 0 pool PvOff.totalPendingShares (by
      rw [poolSize]
      decide)]
    exact pendingTotal
  · unfold vaultSharesOf
    rw [post64 1 rec PvRecOff.shares (by
      rw [recSize]
      decide)]
    exact shares
  · unfold vaultPendingOf
    rw [post64 1 rec PvRecOff.pendingWithdrawShares (by
      rw [recSize]
      decide)]
    exact pending
  · exact identity
  · exact owned
  · intro nonempty
    obtain ⟨magic, binding⟩ := retained nonempty
    refine ⟨_, rec.lookup, rec.owner_eq.trans recOwner, rec.data_size_eq.trans recSize, ?_, ?_⟩
    · exact (post32 1 rec PvRecOff.magic (by
      rw [recSize]
      decide)).trans magic
    · exact postKey.trans binding
  · intro empty
    exact (post32 1 rec PvRecOff.magic (by
      rw [recSize]
      decide)).trans (closed empty)

/-- Exit-gate validation has no state effects, including when its checked addition succeeds. -/
theorem vault_withdraw_exit_gate_state
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout : UInt64} {s t : SvmState}
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwGate a payout s = .ok () t) : t = s := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwGate pvRequireExitGate at run
  svm_symexec run
  exact hpost

/-- The zero-payout tail performs no CPI and leaves the state unchanged. -/
theorem vault_withdraw_zero_cpi_state
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {mk nm : UInt64} {s t : SvmState}
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a 0 mk nm s = .ok () t) : t = s := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwCpi at run
  simp only [show ¬ (0 : UInt64) > 0 from by decide, ite_false] at run
  exact vault_withdraw_exit_gate_state run

/-- Compiled execution either rolls back or commits the exact successful withdrawal-handler state. -/
theorem vault_compiled_withdraw_cases {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c ∨
      ∃ t, handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t ∧
        executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi =
          commitTx c metas signers t := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  cases dispatched : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error state =>
    apply Or.inl
    simp only [executeChainTxnWithCpi, dispatched]
  | ok result state =>
    cases result
    refine Or.inr ⟨state, vault_dispatch_withdraw_run parsed read dispatched, ?_⟩
    simp only [executeChainTxnWithCpi, dispatched]

/-- Decode the PDA-signed seven-account withdrawal transfer and its exact staging frame. -/
theorem withdraw_cpi_decode {s t : SvmState}
    {program dex pfl pda token mint dexVault tokenProgram : AccountView}
    {accs amount vk trail : UInt64} {bump : UInt8}
    (room : MathSpecs.StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, pda, token, mint, dexVault, tokenProgram], WireAuto.CpiBufAuto.inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = pfl ∧
      s.readU64 (accs + 16) = pda ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = dexVault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiVaultTransfer7 program accs IxOp.withdrawCollateral amount vk bump 1 trail 0 s = .ok () t) :
    let buf := s.stackSp - 1208
    let L := Percolator.Verify.TypedVaultWithdrawCpi.vtLayout buf dex pfl pda token mint dexVault tokenProgram
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 1120, 9⟩ L.entries L.views ∧
      SignedCpiCallSpec L.call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
      Percolator.Verify.TypedVaultWithdrawCpi.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = IxOp.withdrawCollateral ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf L
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, scX, cfgX, metasR, infosR, hdrR, bytesR, _⟩ :=
    Percolator.Verify.TypedVaultWithdrawCpi.marshal_stage
      (percProg := program) (op := IxOp.withdrawCollateral) (amount := amount) bg mems
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have base := bg.bNat
    have := room.1
    change buf.toNat = s.stackSp.toNat - 1208 at base
    omega
  have sb : (buf + 1136).toNat = buf.toNat + 1136 := u64_add_toNat_noWrap (by
    have := room.2
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    change buf.toNat + 1136 < 2 ^ 64
    omega)
  obtain ⟨u, hS, cfgS, trS, prS, spS, hdS, cpS, txS, slS, _, fr⟩ :=
    Percolator.Verify.TypedVaultWithdrawCpi.seeds_run (buf + 1136) vk bump sX (by
      rw [sb]
      have := room.2
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega)
  have scratch : CpiScratchFrame buf s.stackSp s u := by
    refine ⟨spS.trans scX.sp, hdS.trans scX.handler, cpS.trans scX.caller, txS.trans scX.txAlloc,
      slS.trans scX.slot, trS.trans scX.trace, prS.trans scX.privileges, fun x hx => ?_⟩
    rw [fr x (by
      unfold inSpanNat
      rw [sb]
      change ¬ (buf.toNat + 1136 ≤ x.toNat ∧ x.toNat < buf.toNat + 1136 + 72)
      omega)]
    exact scX.outside x hx
  have avoid (off width : Nat) (fit : off + width ≤ 1136)
      (addr : (buf + UInt64.ofNat off).toNat = buf.toNat + off)
      (x : Ptr) (hit : inSpanNat (buf + UInt64.ofNat off) width x) :
      ¬ inSpanNat (buf + 1136) 72 x := by
    unfold inSpanNat at hit ⊢
    rw [addr] at hit
    rw [sb]
    omega
  have addr (off : Nat) (fit : off ≤ 1136) :
      (buf + UInt64.ofNat off).toNat = buf.toNat + off := by
    have := room.2
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have offFit : off < 2 ^ 64 := by omega
    have offNat : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' offFit
    rw [u64_add_toNat_noWrap (by
      rw [offNat]
      omega), offNat]
  have metas := metasR.preserve fr (avoid 40 112 (by decide) (addr 40 (by decide)))
  have infos := infosR.preserve fr (avoid 280 392 (by decide) (addr 280 (by decide)))
  have hdr := hdrR.preserve fr (by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      avoid 0 40 (by decide) (addr 0 (by decide)))
  have bytes := bytesR.preserve fr (by
    simpa only [List.length_append, List.length_cons, List.length_nil, u64ToLeBytes, List.length,
      Nat.reduceAdd, show UInt64.ofNat 1120 = 1120 from rfl] using avoid 1120 9 (by decide) (addr 1120 (by decide)))
  have wire : CpiInvokeSpec s u L.call program ⟨buf + 1120, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scratch metas infos hdr
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at run
  rw [table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail at run
  obtain ⟨_, _, allocated, run⟩ := (bind_ok_iff ..).mp run
  have alloc : stackAlloc 1208 s = .ok buf { s with stackSp := buf } := rfl
  rw [alloc] at allocated
  cases allocated
  have grouped : (do
      (storeU8 (buf + 1120) 0 IxOp.withdrawCollateral >>= fun _ => storeU64 (buf + 1120) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr 7 (buf + 1120) 9
      let seed ← writePvPdaSeeds (buf + 1136) vk bump
      let rc ← sysInvokeSignedC buf (buf + 280) 7 seed 1
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, Percolator.Verify.TypedVaultWithdrawCpi.vtLayout,
      Percolator.Verify.TypedVaultWithdrawCpi.vtEntries, writeMetasList, writeInfosList,
      bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] using run
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOp] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  change writeMetasList (buf + 40) L.entries s2 = _ at before
  rw [hM] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  change writeInfosList (buf + 280) L.views sM = _ at before
  rw [hI] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  change CPI.writeInstruction buf program.keyPtr (buf + 40) 7 (buf + 1120) 9 sI = _ at before
  rw [hX] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  rw [hS] at before
  have seedEq := (SvmStep.ok.inj before).1
  have stateEq := (SvmStep.ok.inj before).2
  rw [← seedEq, ← stateEq] at checked
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = IxOp.withdrawCollateral :: _ at payload
  have low : buf.toNat ≤ s.stackSp.toNat := by omega
  have frame : AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩
  exact ⟨u, wire, signed, scratch, cfgS.trans cfgX, (List.cons.inj payload).1, frame⟩


open Percolator.Verify.TypedShareLedgerVaultTakeover

private def cpiAdvance (p step : Ptr) : Nat → Ptr
  | 0 => p
  | n + 1 => cpiAdvance (p + step) step n

private theorem decode_metas_split (mem : Ptr → UInt8) (p : Ptr) (n m : Nat) :
    decodeCpiMetas mem p (n + m) =
      decodeCpiMetas mem p n ++ decodeCpiMetas mem (cpiAdvance p 16 n) m := by
  induction n generalizing p with
  | zero => simp only [Nat.zero_add, decodeCpiMetas, cpiAdvance, List.nil_append]
  | succ n ih =>
    simp only [Nat.succ_add, decodeCpiMetas, cpiAdvance, List.cons_append, ih]

private theorem decode_infos_split (mem : Ptr → UInt8) (p : Ptr) (n m : Nat) :
    decodeCpiInfos mem p (n + m) =
      decodeCpiInfos mem p n ++ decodeCpiInfos mem (cpiAdvance p 56 n) m := by
  induction n generalizing p with
  | zero => simp only [Nat.zero_add, decodeCpiInfos, cpiAdvance, List.nil_append]
  | succ n ih =>
    simp only [Nat.succ_add, decodeCpiInfos, cpiAdvance, List.cons_append, ih]

private theorem expected_metas_append (xs ys : List MetaEntry) :
    expectedCpiMetasList (xs ++ ys) = expectedCpiMetasList xs ++ expectedCpiMetasList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, w, sg⟩ := x
    simp only [List.cons_append, expectedCpiMetasList, ih]

private theorem expected_infos_append (s : SvmState) (p : Ptr) (xs ys : List AccountView) :
    expectedCpiInfosList s p (xs ++ ys) =
      expectedCpiInfosList s p xs ++ expectedCpiInfosList s (cpiAdvance p 56 xs.length) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, expectedCpiInfosList, List.length_cons, cpiAdvance, ih]

private theorem metas_ready_append {s : SvmState} {p : Ptr} {xs ys : List MetaEntry}
    (bound : p.toNat + 16 * (xs ++ ys).length ≤ STACK_MEM_HI.toNat)
    (left : MetasReady s p xs) (right : MetasReady s (cpiAdvance p 16 xs.length) ys) :
    MetasReady s p (xs ++ ys) := by
  refine ⟨bound, ?_⟩
  rw [List.length_append, decode_metas_split, left.2, right.2, expected_metas_append]

private theorem infos_ready_append {s u : SvmState} {p : Ptr} {xs ys : List AccountView}
    (bound : p.toNat + 56 * (xs ++ ys).length ≤ STACK_MEM_HI.toNat)
    (left : InfosReady s u p xs) (right : InfosReady s u (cpiAdvance p 56 xs.length) ys) :
    InfosReady s u p (xs ++ ys) := by
  refine ⟨bound, ?_⟩
  rw [List.length_append, decode_infos_split, left.2, right.2, expected_infos_append]

private theorem cpiAdvance_offset (p step : Ptr) (n : Nat) :
    cpiAdvance p step n = p + UInt64.ofNat n * step := by
  induction n generalizing p with
  | zero => simp [cpiAdvance]
  | succ n ih =>
    rw [cpiAdvance, ih]
    simp only [UInt64.ofNat_add, UInt64.ofNat_one, UInt64.add_mul, UInt64.one_mul]
    exact u64_add_assoc .. |>.trans (congrArg (p + ·) (UInt64.add_comm ..))

private theorem withdraw_append_trail {s v z w : SvmState} {buf : Ptr} {trail : AccountView}
    {entries : List MetaEntry} {views : List AccountView} {n : Nat}
    (bg : CpiScratchBudget s 1208 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 280) views)
    (ne : entries.length = n) (nv : views.length = n) (bound : n < 15) (window : AccWindow trail)
    (rM : writeMeta (buf + UInt64.ofNat (40 + 16 * n)) trail 0 0 v = .ok () z)
    (rI : writeAccountInfo (buf + UInt64.ofNat (280 + 56 * n)) trail z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ [(trail, 0, 0)]) ∧
    InfosReady s w (buf + 280) (views ++ [trail]) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + 1120).toNat ≤ x.toNat → w.mem x = v.mem x := by
  have off (k : Ptr) (hk : k.toNat ≤ 1208) : (buf + k).toNat = buf.toNat + k.toNat :=
    bg.off_toNat hk
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have bNat := bg.bNat
    have room := bg.room.1
    change buf.toNat = s.stackSp.toNat - 1208 at bNat
    change 1208 ≤ s.stackSp.toNat at room
    omega
  have b40 : (buf + 40).toNat = buf.toNat + 40 := off 40 (by decide)
  have b184 : (buf + UInt64.ofNat (40 + 16 * n)).toNat = buf.toNat + (40 + 16 * n) := by
    apply u64_add_ofNat_toNat_noWrap
    have := s.stackSp.toNat_lt
    omega
  have b440 : (buf + 280).toNat = buf.toNat + 280 := off 280 (by decide)
  have b944 : (buf + UInt64.ofNat (280 + 56 * n)).toNat = buf.toNat + (280 + 56 * n) := by
    apply u64_add_ofNat_toNat_noWrap
    have := s.stackSp.toNat_lt
    omega
  have hi := bg.room.2
  have mRun : writeMetasList (buf + UInt64.ofNat (40 + 16 * n)) [(trail, 0, 0)] v = .ok () z := by
    exact bind_unit_ok rM rfl
  have iRun : writeInfosList (buf + UInt64.ofNat (280 + 56 * n)) [trail] z = .ok () w := by
    exact bind_unit_ok rI rfl
  have scZ := sc.step_writeMetasList (by
    simp only [List.length_cons, List.length_nil]
    rw [b184]
    omega) mRun
  have windowList : ∀ a ∈ [trail], AccWindow a := by
    intro a member
    simpa only [List.mem_singleton.mp member] using window
  have scW := scZ.step_writeInfosList (by
    simp only [List.length_cons, List.length_nil]
    rw [b944]
    omega) hi windowList iRun
  have ms := writeMetasList_ok_spec [(trail, 0, 0)] (buf + UInt64.ofNat (40 + 16 * n)) v z (by
    simp only [List.length_cons, List.length_nil]
    rw [b184]
    have := s.stackSp.toNat_lt
    omega) mRun
  have ispec := writeInfosList_accMem_spec (by
    simp only [List.length_cons, List.length_nil]
    rw [b944]
    omega) windowList (scZ.agreeAccMem hi) iRun
  have metasZ := metas.preserve ms.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b40, ne] at hx
    rw [b184] at hy
    simp only [List.length_cons, List.length_nil] at hy
    omega)
  have infosZ := infos.preserve ms.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b440, nv] at hx
    rw [b184] at hy
    simp only [List.length_cons, List.length_nil] at hy
    omega)
  have extraM := MetasReady.of_write (by
    simp only [List.length_cons, List.length_nil]
    rw [b184]
    omega) mRun
  have allM : MetasReady z (buf + 40) (entries ++ [(trail, 0, 0)]) := by
    apply metas_ready_append (by
      simp only [List.length_append, List.length_cons, List.length_nil, ne]
      rw [b40]
      omega) metasZ
    rw [ne, cpiAdvance_offset]
    simpa only [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_mul,
      UInt64.reduceOfNat, UInt64.mul_comm] using extraM
  have metasW := allM.preserve ispec.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b40] at hx
    simp only [List.length_append, List.length_cons, List.length_nil, ne] at hx
    rw [b944] at hy
    simp only [List.length_cons, List.length_nil] at hy
    omega)
  have infosW := infosZ.preserve ispec.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b440, nv] at hx
    rw [b944] at hy
    simp only [List.length_cons, List.length_nil] at hy
    omega)
  have extraI : InfosReady s w (buf + UInt64.ofNat (280 + 56 * n)) [trail] := ⟨by
    simp only [List.length_cons, List.length_nil]
    rw [b944]
    omega, ispec.2.2.2.2.2.2.1⟩
  refine ⟨metasW, ?_, scW, ?_⟩
  · apply infos_ready_append (by
      simp only [List.length_append, List.length_cons, List.length_nil, nv]
      rw [b440]
      omega) infosW
    rw [nv, cpiAdvance_offset]
    simpa only [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_mul,
        UInt64.reduceOfNat, UInt64.mul_comm] using extraI
  · intro x above
    rw [ispec.2.2.2.2.2.2.2 x (by
      unfold inSpanNat
      rw [b944]
      simp only [List.length_cons, List.length_nil]
      have bp := off 1120 (by decide)
      change (buf + 1120).toNat = buf.toNat + 1120 at bp
      rw [bp] at above
      omega), ms.2.2.2.2.2.2 x (by
      unfold inSpanNat
      rw [b184]
      simp only [List.length_cons, List.length_nil]
      have bp := off 1120 (by decide)
      change (buf + 1120).toNat = buf.toNat + 1120 at bp
      rw [bp] at above
      omega)]

private theorem withdraw_cursor_scratch {s v : SvmState} {buf cur next : Ptr}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (sc : CpiScratchFrame buf s.stackSp s v) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v := by
  have agree := sc.agreeAccMem hi
  have byte : v.readU8 cur = s.readU8 cur := agree cur window.1
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (by
      change cur.toNat + 80 < 2 ^ 64
      have := window.2
      omega)
  have word : v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange (by
      rw [addr]
      have := window.2
      omega)
    intro x hit
    apply agree x
    unfold inSpan at hit
    rw [addr] at hit
    omega
  simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte] at cursor ⊢
  split at cursor
  all_goals simp_all [rawLoadU64, SolanaM.bind]

/-- Every successful iteration extends the two arrays inside the 15-account scratch layout. -/
theorem withdraw_trail_loop_wire
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1208 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 280) views)
    (ne : entries.length = 7 + i.toNat) (nv : views.length = 7 + i.toNat)
    (countBound : count.toNat ≤ 8) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + 152) (buf + 672) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + 280) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + 1120).toNat ≤ x.toNat → w.mem x = v.mem x := by
  induction path generalizing i entries views v with
  | nil cur =>
    have le : ¬ i < count := by
      apply UInt64.not_lt.mpr
      apply UInt64.le_iff_toNat_le.mpr
      simp only [List.length_nil, Nat.add_zero] at remaining
      omega
    rw [appendTrailReadonlyLoop] at run
    split at run
    · try simp only [le, ite_false] at run
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      refine ⟨?_, ?_, sc, fun _ _ => rfl⟩
      · simpa only [List.map_nil, List.append_nil] using metas
      · simpa only [List.append_nil] using infos
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      refine ⟨?_, ?_, sc, fun _ _ => rfl⟩
      · simpa only [List.map_nil, List.append_nil] using metas
      · simpa only [List.append_nil] using infos
  | last cur window =>
    simp only [List.length_cons, List.length_nil] at remaining
    have lt16 : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 16
      omega)
    have lt : i < count := UInt64.lt_iff_toNat_lt.mpr (by
      omega)
    have inc : (i + 1).toNat = i.toNat + 1 := u64_add_ofNat_toNat_noWrap (by
      have bound : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp lt16
      change i.toNat + 1 < 2 ^ 64
      omega)
    have stop : ¬ i + 1 < count := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by
      omega))
    rw [appendTrailReadonlyLoop] at run
    simp only [lt16, lt, stop, ite_true, ite_false] at run
    obtain ⟨_, z0, req, run⟩ := (bind_ok_iff ..).mp run
    have unchanged : z0 = v := ((require_ok_iff ..).mp req).2
    subst z0
    obtain ⟨_, z, rm, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, w0, ri, done⟩ := (bind_ok_iff ..).mp run
    have unchanged : w0 = w := ((pure_ok_iff ..).mp done).2.symm
    subst w0
    have mp : buf + 152 + i * 16 = buf + UInt64.ofNat (40 + 16 * (7 + i.toNat)) := by
      simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
        UInt64.reduceOfNat, UInt64.reduceMul]
      rw [UInt64.mul_comm, u64_add_assoc, ← u64_add_assoc (40 : Ptr)]
      rfl
    have ip : buf + 672 + i * 56 = buf + UInt64.ofNat (280 + 56 * (7 + i.toNat)) := by
      simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
        UInt64.reduceOfNat, UInt64.reduceMul]
      rw [UInt64.mul_comm, u64_add_assoc, ← u64_add_assoc (280 : Ptr)]
      rfl
    rw [mp] at rm
    rw [ip] at ri
    exact withdraw_append_trail bg sc metas infos ne nv (by omega) window rm ri
  | @step cur next rest window cursor path ih =>
    simp only [List.length_cons] at remaining
    have lt16 : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 16
      omega)
    have lt : i < count := UInt64.lt_iff_toNat_lt.mpr (by
      omega)
    have inc : (i + 1).toNat = i.toNat + 1 := u64_add_ofNat_toNat_noWrap (by
      have bound : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp lt16
      change i.toNat + 1 < 2 ^ 64
      omega)
    have more : i + 1 < count := UInt64.lt_iff_toNat_lt.mpr (by
      omega)
    rw [appendTrailReadonlyLoop] at run
    simp only [lt16, lt, more, ite_true] at run
    obtain ⟨_, z0, req, run⟩ := (bind_ok_iff ..).mp run
    have unchanged : z0 = v := ((require_ok_iff ..).mp req).2
    subst z0
    obtain ⟨_, z, rm, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, z1, ri, run⟩ := (bind_ok_iff ..).mp run
    have mp : buf + 152 + i * 16 = buf + UInt64.ofNat (40 + 16 * (7 + i.toNat)) := by
      simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
        UInt64.reduceOfNat, UInt64.reduceMul]
      rw [UInt64.mul_comm, u64_add_assoc, ← u64_add_assoc (40 : Ptr)]
      rfl
    have ip : buf + 672 + i * 56 = buf + UInt64.ofNat (280 + 56 * (7 + i.toNat)) := by
      simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
        UInt64.reduceOfNat, UInt64.reduceMul]
      rw [UInt64.mul_comm, u64_add_assoc, ← u64_add_assoc (280 : Ptr)]
      rfl
    rw [mp] at rm
    rw [ip] at ri
    obtain ⟨mz, iz, scz, bytesz⟩ := withdraw_append_trail bg sc metas infos ne nv (by omega) window rm ri
    rw [bind_ok_iff] at run
    obtain ⟨next0, z2, nc, run⟩ := run
    rw [withdraw_cursor_scratch bg.room.2 scz window cursor] at nc
    cases nc
    have result := ih scz mz iz (by
      simp only [List.length_append, List.length_singleton, ne]
      omega) (by
      simp only [List.length_append, List.length_singleton, nv]
      omega) (by
      simp only [List.length_cons]
      omega) run
    refine ⟨?_, ?_, result.2.2.1, fun x hx => (result.2.2.2 x hx).trans (bytesz x hx)⟩
    · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using result.1
    · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using result.2.1


private theorem withdraw_finish_wire
    {s v w u t : SvmState} {buf seed vk count : Ptr} {perc : AccountView} {bump : UInt8}
    {amount : UInt64} {entries : List MetaEntry} {views : List AccountView}
    (bg : CpiScratchBudget s 1208 buf)
    (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries)
    (infos : InfosReady s v (buf + 280) views)
    (bytes : BytesReady v (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes amount))
    (ne : entries.length ≤ 15) (nv : views.length ≤ 15)
    (ec : UInt64.ofNat entries.length = 7 + count)
    (vc : UInt64.ofNat views.length = 7 + count)
    (hdrRun : writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9 v = .ok () w)
    (seeds : writePvPdaSeeds (buf + 1136) vk bump w = .ok seed u)
    (tail : (do
      let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t) :
    CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
      entries views ∧
    SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
    CpiScratchFrame buf s.stackSp s u ∧
    u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
      IxOp.withdrawCollateral := by
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have bNat := bg.bNat
    have room := bg.room.1
    change 1208 ≤ s.stackSp.toNat at room
    change buf.toNat = s.stackSp.toNat - 1208 at bNat
    omega
  have b40 := bg.off_toNat (k := 40) (by decide)
  have b440 := bg.off_toNat (k := 280) (by decide)
  have b1856 := bg.off_toNat (k := 1136) (by decide)
  simp only [UInt64.reduceToNat] at b40 b440 b1856
  have hdrBound : buf.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := bg.room.2
    omega
  have hdr := IxHdrReady.of_write hdrBound hdrRun
  have hs := writeInstruction_ok_spec buf perc.keyPtr (buf + 40) (7 + count)
    (buf + 1120) 9 v w (Nat.le_trans hdrBound (by decide)) hdrRun
  have scW := sc.step_writeInstruction (by omega) hdrRun
  have metasW := metas.preserve hs.2.2.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b40] at hx
    omega)
  have infosW := infos.preserve hs.2.2.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b440] at hx
    omega)
  have bytesW := bytes.preserve hs.2.2.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    have bp := bg.off_toNat (k := 1120) (by decide)
    change (buf + 1120).toNat = buf.toNat + 1120 at bp
    rw [bp] at hx
    omega)
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 1136) TAG_PV_AUTH vk bump w u seed
      (by rw [b1856]
          have := s.stackSp.toNat_lt
          omega) seeds
  subst seed
  have traceEq : u.cpiTrace = w.cpiTrace := by
    cases seeds
    rfl
  have privEq : u.callerSlotPrivileges = w.callerSlotPrivileges := by
    cases seeds
    rfl
  have scU := scW.stepSpan (p := buf + 1136) (w := 72) (by
    rw [b1856]
    omega)
    spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {n : Nat} (bound : p.toNat + n ≤ (buf + 1136).toNat) :
      ∀ x, inSpanNat p n x → ¬ inSpanNat (buf + 1136) 72 x := by
    intro x hx hy
    exact Nat.not_lt_of_ge (Nat.le_trans bound hy.1) hx.2
  have metasU := metasW.preserve outside (safe (by
    rw [b40, b1856]
    omega))
  have infosU := infosW.preserve outside (safe (by
    rw [b440, b1856]
    omega))
  have hdrU := hdr.preserve outside (safe (by
    rw [b1856]
    omega))
  have bytesU := bytesW.preserve outside (safe (by
    rw [bg.off_toNat (k := 1120) (by decide), b1856]
    change buf.toNat + 1120 + 9 ≤ buf.toNat + 1136
    omega))
  let layout : CpiBufLayout := ⟨buf, buf + 40, buf + 280, entries, views, buf + 1136 + 56, 1⟩
  have hdrFinal : IxHdrReady u buf perc.keyPtr (buf + 40)
      (UInt64.ofNat entries.length) (buf + 1120) 9 := by
    rw [ec]
    exact hdrU
  have wire := CpiInvokeSpec.of_slices (L := layout) (program := perc)
    (ix := ⟨buf + 1120, 9⟩) scU metasU infosU hdrFinal
  have finalWire : CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩
      perc ⟨buf + 1120, 9⟩ entries views := by
    simpa only [layout, CpiBufLayout.call, vc] using wire
  have payload := finalWire.bytes_of_ready_len (n := 9) bytesU (by simp [u64ToLeBytes])
  change u.mem _ :: _ = IxOp.withdrawCollateral :: _ at payload
  exact ⟨finalWire, signedCall_of_checked tail, scU, (List.cons.inj payload).1⟩


private def withdrawBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))

private def withdrawBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 0, 1), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0)]

/-- Successful withdrawal marshals the seven base accounts and all eight possible trailing accounts. -/
theorem withdraw_cpi_wire_trail
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 8) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧
      u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
        IxOp.withdrawCollateral := by
  unfold cpiVaultTransfer7 at run
  have hreq : ∀ f : Unit → SolanaM Unit,
      (SolanaM.require (count <= MAX_LEGS) PErr.invalidParams >>= f) s = f () s := by
    intro f
    have bound : count ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr trailing
    simp only [SolanaM.require, bound, decide_true, ite_true]
    rfl
  rw [hreq] at run
  iterate 7
    rw [Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq] at run
  obtain ⟨buf, s1, alloc, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s2, w2, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s3, w3, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s4, w4, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s5, w5, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s6, w6, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s7, w7, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s8, w8, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s9, w9, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s10, w10, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s11, w11, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s12, w12, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s13, w13, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s14, w14, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s15, w15, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s16, w16, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s17, w17, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  have allocSpec := SplTokenSpecs.stackAlloc_ok (by decide) (by
    change 1208 ≤ s.stackSp.toNat
    omega) alloc
  have bg : CpiScratchBudget s 1208 buf := by
    refine ⟨⟨?_, hi⟩, ?_, allocSpec.1⟩
    · change 1208 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 1208 < s.stackSp.toNat
        omega)
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have bNat := bg.bNat
    change buf.toNat = s.stackSp.toNat - 1208 at bNat
    omega
  have off (k : Ptr) (hk : k.toNat ≤ 1208) : (buf + k).toNat = buf.toNat + k.toNat :=
    bg.off_toNat hk
  have sc1 : CpiScratchFrame buf s.stackSp s s1 := CpiScratchFrame.of_alloc (by decide) alloc
  have sc2 := sc1.step_storeU8 (by
    rw [u64_add_0, off 1120 (by decide)]
    change buf.toNat ≤ buf.toNat + 1120 ∧ buf.toNat + 1120 + 1 ≤ s.stackSp.toNat
    omega) w2
  have sc4 := sc2.step_storeU64 (by
    rw [u64_add_assoc, show (1120 : Ptr) + 1 = 1121 from rfl, off 1121 (by decide)]
    change buf.toNat ≤ buf.toNat + 1121 ∧ buf.toNat + 1121 + 8 ≤ s.stackSp.toNat
    omega) w3
  have opEffects := bg.step_op_u64 sc1 (k := 1120) (by decide) w2 w3
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w5
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w6
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w7
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w8
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w9
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w10
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w11
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w12
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w13
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w14
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w15
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w16
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w17
  have metasRun : writeMetasList (buf + 40) (withdrawBaseEntries s accs) s3 = .ok () s10 := by
    simp only [withdrawBaseEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd,
      bind_ok_iff, pure_ok_iff]
    exact ⟨(), s4, w4, (), s5, w5, (), s6, w6, (), s7, w7, (), s8, w8, (), s9, w9,
      (), s10, w10, True.intro, rfl⟩
  have infosRun : writeInfosList (buf + 280) (withdrawBaseViews s accs) s10 = .ok () s17 := by
    simp only [withdrawBaseViews, List.map_cons, List.map_nil, writeInfosList,
      u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s11, w11, (), s12, w12, (), s13, w13, (), s14, w14, (), s15, w15,
      (), s16, w16, (), s17, w17, True.intro, rfl⟩
  have baseWindows : ∀ a ∈ withdrawBaseViews s accs, AccWindow a := by
    intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact windows k hk
  have mBound : (buf + 40).toNat + 16 * (withdrawBaseEntries s accs).length ≤ s.stackSp.toNat := by
    rw [off 40 (by decide)]
    change buf.toNat + 40 + 16 * 7 ≤ s.stackSp.toNat
    omega
  have iBound : (buf + 280).toNat + 56 * (withdrawBaseViews s accs).length ≤ s.stackSp.toNat := by
    rw [off 280 (by decide)]
    change buf.toNat + 280 + 56 * 7 ≤ s.stackSp.toNat
    omega
  have sc13 := sc4.step_writeMetasList ⟨by
    rw [off 40 (by decide)]
    change buf.toNat ≤ buf.toNat + 40
    omega, mBound⟩ metasRun
  have sc22 := sc13.step_writeInfosList ⟨by
    rw [off 280 (by decide)]
    change buf.toNat ≤ buf.toNat + 280
    omega, iBound⟩ hi baseWindows infosRun
  have mReady := MetasReady.of_write (Nat.le_trans mBound hi) metasRun
  have iSpec := writeInfosList_accMem_spec (Nat.le_trans iBound hi)
    baseWindows (sc13.agreeAccMem hi) infosRun
  have iReady : InfosReady s s17 (buf + 280) (withdrawBaseViews s accs) :=
    ⟨Nat.le_trans iBound hi, iSpec.2.2.2.2.2.2.1⟩
  have mReady22 := mReady.preserve iSpec.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [off 40 (by decide)] at hx
    rw [off 280 (by decide)] at hy
    change buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 40 + 16 * 7 at hx
    change buf.toNat + 280 ≤ x.toNat ∧ x.toNat < buf.toNat + 280 + 56 * 7 at hy
    omega)
  have payloadBase := opEffects.2.1.of_eqOn (fun x hx =>
    (iSpec.2.2.2.2.2.2.2 x (by
      unfold inSpanNat at hx ⊢
      rw [off 1120 (by decide)] at hx
      change buf.toNat + 1120 ≤ x.toNat ∧ x.toNat < buf.toNat + 1120 + 9 at hx
      rw [off 280 (by decide)]
      change ¬ (buf.toNat + 280 ≤ x.toNat ∧ x.toNat < buf.toNat + 280 + 56 * 7)
      omega)).trans ((writeMetasList_ok_spec _ _ _ _ (by
        exact Nat.lt_of_le_of_lt mBound s.stackSp.toNat_lt) metasRun).2.2.2.2.2.2 x (by
          unfold inSpanNat at hx ⊢
          rw [off 1120 (by decide)] at hx
          change buf.toNat + 1120 ≤ x.toNat ∧ x.toNat < buf.toNat + 1120 + 9 at hx
          rw [off 40 (by decide)]
          change ¬ (buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 40 + 16 * 7)
          omega)))
  have lengthE : (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))).length =
      7 + count.toNat := by
    simp only [List.length_append, List.length_map, withdrawBaseEntries, List.length_cons,
      List.length_nil, trailLength]
  have lengthV : (withdrawBaseViews s accs ++ trails).length = 7 + count.toNat := by
    simp only [List.length_append, withdrawBaseViews, List.length_map, List.length_cons,
      List.length_nil, trailLength]
  have castLength : UInt64.ofNat (7 + count.toNat) = 7 + count := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  have finish {v : SvmState} (scV : CpiScratchFrame buf s.stackSp s v)
      (mf : MetasReady v (buf + 40)
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))))
      (ifinal : InfosReady s v (buf + 280) (withdrawBaseViews s accs ++ trails))
      (payload : BytesReady v (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes qty))
      (run : (do
        writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9
        let seed ← writePvPdaSeeds (buf + 1136) vk bump
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
        SolanaM.require (rc == 0) rc) v = .ok () t) :
      ∃ u, CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩
        perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
        SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
        CpiScratchFrame buf s.stackSp s u ∧
      u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
        IxOp.withdrawCollateral := by
    obtain ⟨_, w, hdrRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
    refine ⟨u, withdraw_finish_wire bg scV mf ifinal payload
      (by omega) (by omega) ?_ ?_ hdrRun seeds tail⟩
    · rw [lengthE, castLength]
    · rw [lengthV, castLength]
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd] at trailRun
    obtain ⟨mf, ifinal, scV, bytesV⟩ := withdraw_trail_loop_wire bg sc22 mReady22 iReady
      (by simp [withdrawBaseEntries]) (by simp [withdrawBaseViews]) trailing
      (by simpa only [UInt64.reduceToNat, Nat.zero_add] using trailLength) trailPath trailRun
    obtain ⟨u, wire⟩ := finish scV mf ifinal (by
      apply payloadBase.of_eqOn
      intro x hx
      exact bytesV x hx.1) run
    exact ⟨buf, u, wire⟩
  · simp only [positive, ite_false] at run
    have zero : count.toNat = 0 := by
      have := UInt64.not_lt.mp positive
      have bound : count.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp this
      omega
    have empty : trails = [] := List.eq_nil_of_length_eq_zero (trailLength.trans zero)
    obtain ⟨u, wire⟩ := finish sc22 (by simpa only [empty, List.map_nil, List.append_nil] using mReady22)
      (by simpa only [empty, List.append_nil] using iReady) payloadBase run
    exact ⟨buf, u, wire⟩


private theorem withdraw_expected_infos_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView}
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views, ∃ i, L.Binds info i ∧ info.dataLen.toNat = L.origLen i := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    intro info member
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    simp only [List.length_cons, Nat.mul_succ] at room
    rcases List.mem_cons.mp member with head | tail
    · subst info
      obtain ⟨i, rfl⟩ := slots a List.mem_cons_self
      refine ⟨i, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
      · change (p + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
        rw [u64_add_toNat_noWrap (by
          change p.toNat + 16 < 2 ^ 64
          omega)]
        change p.toNat + 16 + 8 ≤ STACK_MEM_HI.toNat
        omega
      · simpa only [expectedCpiInfo, OriginalSlotLayout.lamportsPtr,
          u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] using lengths i
    · have addr : (p + 56).toNat = p.toNat + 56 :=
        u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
      apply ih (p := p + 56) (by omega) (fun b hb => slots b (List.mem_cons_of_mem a hb)) info tail


/-- Decode every withdrawal info against the immutable serialized transaction layout. -/
theorem withdraw_cpi_decode_trail {ι : Type} {L : OriginalSlotLayout ι}
    {perc trail : AccountView} {accs amount vk nExtra : Ptr} {bump : UInt8}
    {s t : SvmState} {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : nExtra.toNat ≤ 8) (trailLength : trails.length = nExtra.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail nExtra s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧
      u.mem ((⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
        IxOp.withdrawCollateral ∧
      ∀ info ∈ ((⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).infos,
        ∃ i, L.Binds info i ∧ info.dataLen.toNat = L.origLen i := by
  have window {a : AccountView} (slot : ∃ i, a = L.slotPtr i) : AccWindow a := by
    obtain ⟨i, rfl⟩ := slot
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, scratch, opcode⟩ := withdraw_cpi_wire_trail room hi
    (fun k hk => window (slots k hk)) trailing trailLength trailPath run
  refine ⟨buf, u, wire, ok, scratch, opcode, ?_⟩
  rw [wire.infos]
  apply withdraw_expected_infos_bind lengths wire.infosEnd
  intro a member
  rcases List.mem_append.mp member with base | extra
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
    exact slots k hk
  · exact trailSlots a extra

/-- The withdrawal opcode cannot be SPL MintTo when the first account is the Core dex. -/
theorem withdraw_cpi_default_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    {dex : CpiAccountInfo} {rest : List CpiAccountInfo}
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = IxOp.withdrawCollateral)
    (infos : inv.infos = dex :: rest) (dexSize : dex.dataLen ≠ 82) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
    opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ite_false]
    cases isSplTokenV1
    · rfl
    · simp -zeta [opSpl, opcode, IxOp.withdrawCollateral, length, infos]
      cases rest with
      | nil => rfl
      | cons dst tail =>
        cases tail with
        | nil => rfl
        | cons auth tail => simp -zeta [validMintSize, dexSize]
  · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
    repeat' split
    all_goals rfl

/-- A newly assigned account cannot become a live receipt through the withdrawal callback. -/
theorem withdraw_cpi_assigned_not_receipt {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info dex : CpiAccountInfo} {rest : List CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler) (ok : SignedCpiCallSpec call s t)
    (infos : (call.inv s).infos = dex :: rest) (dexSize : dex.dataLen ≠ 82)
    (length : (call.inv s).dataLen = 9)
    (opcode : s.mem (call.inv s).dataPtr = IxOp.withdrawCollateral)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 ≠ MAGIC_PVREC := by
  have zero := vault_external_cpi_assigned_zero env ok (withdraw_cpi_default_rejects length opcode infos dexSize)
    member writable owned ownerFit lengthFit dataFit before after
  rw [zero]
  decide

end Percolator.Verify.TypedShareLedgerVaultWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultWithdraw."
