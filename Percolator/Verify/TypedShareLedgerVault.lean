import Percolator.Verify.TypedShareLedgerOps

/-!
Accounting lemmas for the vault share ledger.

Opcodes 0, 1 and 5 through 8 have end-to-end serialized dispatch preservation with the same
receipt keys and exact dead shares, including withdrawal requests with trailing market accounts.
The AMM-exit handlers share a one-byte external-CPI commit bridge with zero magic on
new owner assignments. Fresh NAV validation also has a local stack-frame proof.
Deposit, withdraw and takeover handler ledger refinements remain outstanding.
Trace composition therefore still has an explicit execution premise.

The strict CPI environment is inhabited by the canonical runtime callback and by
the external identity callback with self invocation rejected.

The current dispatch uses opcodes 7 and 8 for requesting and cancelling an AMM
exit. Receipt closure is part of opcode 3, rather than a separate opcode 7.
-/

namespace Percolator.Verify.TypedShareLedgerVault

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps

/-- Exact dead-share stability composes across the virgin-to-funded transition. -/
theorem dead_stability_trans {a b c : Nat}
    (first : a = 0 ∨ b = a) (second : b = 0 ∨ c = b) : a = 0 ∨ c = a := by
  rcases first with zero | fixed
  · exact Or.inl zero
  · rcases second with zero | fixed'
    · exact Or.inl (fixed.symm.trans zero)
    · exact Or.inr (fixed'.trans fixed)

/-- A virgin ledger may contain live receipts with zero balances. -/
theorem virgin_receipts_zero {progId vault : Pubkey} {keys : List Pubkey} {c : Chain}
    (inv : VaultShareLedgerInv progId vault keys 0 c)
    (virgin : vaultTotalShares c vault = 0) :
    ∀ k ∈ keys, vaultSharesOf c k = 0 ∧ vaultPendingOf c k = 0 := by
  intro k member
  have total := inv.totalShares_eq
  have bound := le_sumMap_of_mem (f := vaultSharesOf c) member
  have pending := inv.pending_le k member
  change vaultTotalShares c vault = (keys.map (vaultSharesOf c)).sum + 0 at total
  omega

/-- Pending requests add to the stored aggregate and the receipt sum in lockstep. -/
theorem request_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total requested : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (empty : f k = 0)
    (changed : g k = requested) (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total + requested = (keys.map g).sum := by
  have sums := sumMap_replace nodup member frame
  omega

/-- Cancellation removes precisely the unique receipt's pending balance. -/
theorem cancel_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = 0)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - f k = (keys.map g).sum := by
  have sums := sumMap_replace nodup member frame
  have bound := le_sumMap_of_mem (f := f) member
  omega

/-- Both instant and delayed withdrawals consume the minimum of burn and pending. -/
theorem withdraw_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = (keys.map g).sum := by
  have sums := sumMap_replace nodup member frame
  have bound := le_sumMap_of_mem (f := f) member
  have consumed : min burn (f k) ≤ f k := Nat.min_le_right _ _
  have remaining : f k - burn = f k - min burn (f k) := by omega
  omega

/-- Subtracting a burn from both receipt words preserves their ordering. -/
theorem withdraw_pending_le {pending shares burn : Nat} (bound : pending ≤ shares) :
    pending - burn ≤ shares - burn := by
  omega

/-- Removing a zero-balance receipt does not change an accounting sum. -/
theorem sumMap_filter_zero {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (zero : f k = 0) :
    ((keys.filter (fun x => x != k)).map f).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    by_cases equal : x = k
    · subst x
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
      simp only [List.map_cons, List.sum_cons, zero, Nat.zero_add]
      exact ih
    · have different : (x != k) = true := by simpa using equal
      simp only [List.filter_cons, different, ite_true, List.map_cons, List.sum_cons, ih]

/-- Auto-close retains exact dead shares after first proving the covered burn equation. -/
theorem withdraw_closed_share_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn dead : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum + dead) (covered : burn ≤ f k)
    (changed : g k = f k - burn) (closed : g k = 0)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - burn = ((keys.filter (fun x => x != k)).map g).sum + dead := by
  rw [sumMap_filter_zero closed]
  exact withdraw_share_sum nodup member supply covered changed frame

/-- Auto-close also removes the zero pending contribution from the complete enumeration. -/
theorem withdraw_closed_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn) (closed : g k = 0)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = ((keys.filter (fun x => x != k)).map g).sum := by
  rw [sumMap_filter_zero closed]
  exact withdraw_pending_sum nodup member supply changed frame

/-- Exact first-deposit slack also applies when old live receipts have zero balances. -/
theorem first_deposit_share_sum {keys : List Pubkey} {g : Pubkey → Nat} {k : Pubkey}
    {nav amount total : Nat} (amount_gt : DEAD_PV_SHARES.toNat < amount)
    (minted : g k = amount - DEAD_PV_SHARES.toNat)
    (supply : total = nav + amount) (frame : ∀ x ∈ keys, g x = 0) :
    total = ((k :: keys).map g).sum + (nav + DEAD_PV_SHARES.toNat) := by
  have zeros : (keys.map g).sum = 0 := by
    induction keys with
    | nil => rfl
    | cons x xs ih =>
      have head := frame x List.mem_cons_self
      have tail := ih (fun y hy => frame y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons, head, tail, Nat.zero_add]
  simp only [List.map_cons, List.sum_cons, zeros, Nat.add_zero]
  exact first_deposit_slack amount_gt minted supply

/-- Positive dead shares remain in the fixed phase after a covered burn. -/
theorem withdraw_dead_phase {total live dead burn : Nat}
    (phase : DeadPhase DEAD_PV_SHARES.toNat total dead)
    (supply : total = live + dead) (covered : burn ≤ live) :
    DeadPhase DEAD_PV_SHARES.toNat (total - burn) dead := by
  rcases phase with virgin | fixed
  · exact Or.inl ⟨virgin.1, by omega⟩
  · exact Or.inr fixed

/-- An external instruction preserves the exact existing enumeration and dead amount. -/
theorem vault_external_step_preserves_share_ledger
    {progId vault ext : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (different : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧
      (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_external_preserves different run inv, Or.inr rfl⟩

/-- A frame step preserves the exact existing enumeration and dead amount. -/
theorem vault_frame_step_preserves_share_ledger
    {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (accounts : c'.accts = c.accts) (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧
      (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_frame_preserves accounts inv, Or.inr rfl⟩

/-- A reverted dispatch preserves the original ledger, including exact dead shares. -/
theorem vault_reverted_step_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_compiled_revert_preserves run inv, Or.inr rfl⟩

/-- Unsupported vault opcodes revert before executing a handler. -/
theorem vault_dispatch_unsupported {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (unsupported : 9 ≤ (s.readU8 ix.ptr).toNat) :
    ∃ error, PercolatorVault.dispatch input s = .err error s := by
  unfold PercolatorVault.dispatch
  by_cases enough : ix.len ≥ 1
  · have b0 : (s.readU8 ix.ptr == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b1 : (s.readU8 ix.ptr == 1) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b2 : (s.readU8 ix.ptr == 2) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b3 : (s.readU8 ix.ptr == 3) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b4 : (s.readU8 ix.ptr == 4) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b5 : (s.readU8 ix.ptr == 5) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b6 : (s.readU8 ix.ptr == 6) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b7 : (s.readU8 ix.ptr == 7) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    have b8 : (s.readU8 ix.ptr == 8) = false := by
      simp only [beq_eq_false_iff_ne]
      intro eq
      rw [eq] at unsupported
      contradiction
    exact ⟨PErr.invalidInstruction, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_true,
        ite_true, SolanaM.pure, loadU8, rawLoadU8, u64_add_0, b0, b1, b2, b3, b4, b5, b6, b7, b8,
        Bool.false_eq_true, ite_false, SolanaM.fail]⟩
  · exact ⟨Err.invalidInstructionData, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_false,
        Bool.false_eq_true, ite_false, SolanaM.fail]⟩

/-- Empty instruction data fails before reading an opcode or touching account memory. -/
theorem vault_dispatch_short {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (short : ix.len = 0) :
    PercolatorVault.dispatch input s = .err Err.invalidInstructionData s := by
  unfold PercolatorVault.dispatch
  simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, short, UInt64.le_iff_toNat_le]
  rfl

/-- Short instructions and unsupported opcodes preserve the whole chain by atomic rollback. -/
theorem vault_compiled_invalid_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (invalid : ix.size = 0 ∨ 9 ≤ (byteArrayRead ix 0).toNat) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  rcases invalid with short | unsupported
  · apply compiled_revert (vault_dispatch_short parsed ?_)
    change UInt64.ofNat ix.size = 0
    rw [short]
    rfl
  · by_cases short : ix.size = 0
    · apply compiled_revert (vault_dispatch_short parsed ?_)
      change UInt64.ofNat ix.size = 0
      rw [short]
      rfl
    · have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
      have op : 9 ≤ ((serializeTxWithCpi c metas signers ix progId hCpi).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)).toNat := by
        change 9 ≤ ((serializeTx c metas signers ix progId).readU8 _).toNat
        rw [read]
        exact unsupported
      obtain ⟨error, run⟩ := vault_dispatch_unsupported parsed op
      exact compiled_revert run

/-- Empty instructions and unknown opcodes preserve the exact enumeration and dead amount. -/
theorem vault_compiled_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (invalid : ix.size = 0 ∨ 9 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rw [vault_compiled_invalid_eq bounds invalid]
  exact ⟨keys, dead, inv, Or.inr rfl⟩

private theorem clean_vault_receipt_iff {progId vault k : Pubkey} {c c' : Chain}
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

/-- Preserving the ledger's observable fields preserves its exact enumeration and dead shares. -/
theorem vault_ledger_of_fields {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault)
    (total : vaultTotalShares c' vault = vaultTotalShares c vault)
    (pendingTotal : vaultTotalPendingShares c' vault = vaultTotalPendingShares c vault)
    (shares : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k)
    (pending : ∀ k ∈ keys, vaultPendingOf c' k = vaultPendingOf c k)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  obtain ⟨a, post, owner, size, magic⟩ := live
  refine ⟨⟨inv.receipts.nodup, fun k hk => (receipts k).mpr (inv.receipts.sound k hk),
    fun k hk => inv.receipts.complete k ((receipts k).mp hk)⟩, ⟨a, post⟩, ?_,
    ⟨a, post, owner, size, magic⟩, ?_, ?_, ?_, ?_⟩
  · rw [AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact owner
  · rw [total, show vaultSharesSum c' keys = vaultSharesSum c keys from sumMap_congr shares]
    exact inv.totalShares_eq
  · rw [total]
    exact inv.phase
  · rw [pendingTotal, show vaultPendingSum c' keys = vaultPendingSum c keys from sumMap_congr pending]
    exact inv.totalPendingShares_eq
  · intro k hk
    rw [shares k hk, pending k hk]
    exact inv.pending_le k hk

/-- Initializing a zero-magic vault frames every existing live vault ledger. -/
theorem vault_init_ledger {progId vault fresh : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a : ChainAcct} (old : c.accts fresh = some a)
    (zero : byteArrayReadU32 a.data 0 = 0)
    (noReceipt : ¬ VaultRecBound progId vault c' fresh)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = fresh))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have notReceipt : ¬ VaultRecBound progId vault c fresh := by
    rintro ⟨b, hb, _, _, magic, _⟩
    have same := Option.some.inj (old.symm.trans hb)
    subst b
    rw [zero] at magic
    exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) magic
  have equiv (k : Pubkey) : VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
    by_cases eq : k = fresh
    · subst k
      exact iff_of_false noReceipt notReceipt
    · exact clean_vault_receipt_iff frame eq
  obtain ⟨pa, hpa, po, ps, pm⟩ := inv.vaultLive
  have different : vault ≠ fresh := by
    intro eq
    subst fresh
    have same := Option.some.inj (old.symm.trans hpa)
    subst pa
    rw [zero] at pm
    exact (by decide : (0 : UInt32) ≠ MAGIC_PVAULT) pm
  obtain ⟨pb, hpb, pbo, pbd, _⟩ := frame.present vault pa different hpa
  have vaultData : (c'.acctOrEmpty vault).data = (c.acctOrEmpty vault).data := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpa, AgaveAuto.acctOrEmpty_eq_of_lookup hpb]
    exact pbd
  have receiptData (k : Pubkey) (member : k ∈ keys) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have neq : k ≠ fresh := by
      intro eq
      exact notReceipt (eq ▸ inv.receipts.sound k member)
    obtain ⟨b, hb, _, _, _, _⟩ := inv.receipts.sound k member
    obtain ⟨d, hd, _, same, _⟩ := frame.present k b neq hb
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hb, AgaveAuto.acctOrEmpty_eq_of_lookup hd]
    exact same
  apply vault_ledger_of_fields equiv ⟨pb, hpb, pbo.trans po, pbd ▸ ps, pbd ▸ pm⟩
  · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat) vaultData
  · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat) vaultData
  · intro k hk
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (receiptData k hk)
  · intro k hk
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData k hk)
  · exact inv

/-- A single pending update preserves the ledger when its aggregate changes by the same amount. -/
theorem vault_queue_ledger {progId vault rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault)
    (total : vaultTotalShares c' vault = vaultTotalShares c vault)
    (shares : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k)
    (member : rec ∈ keys)
    (pending : vaultPendingOf c' rec ≤ vaultSharesOf c rec)
    (clean : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k)
    (aggregate : vaultTotalPendingShares c' vault + vaultPendingOf c rec =
      vaultTotalPendingShares c vault + vaultPendingOf c' rec) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have sums := sumMap_replace inv.receipts.nodup member clean
  obtain ⟨a, post, owner, size, magic⟩ := live
  refine ⟨⟨inv.receipts.nodup, fun k hk => (receipts k).mpr (inv.receipts.sound k hk),
    fun k hk => inv.receipts.complete k ((receipts k).mp hk)⟩, ⟨a, post⟩, ?_,
    ⟨a, post, owner, size, magic⟩, ?_, ?_, ?_, ?_⟩
  · rw [AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact owner
  · rw [total, show vaultSharesSum c' keys = vaultSharesSum c keys from sumMap_congr shares]
    exact inv.totalShares_eq
  · rw [total]
    exact inv.phase
  · have before := inv.totalPendingShares_eq
    change vaultTotalPendingShares c vault = (keys.map (vaultPendingOf c)).sum at before
    change vaultTotalPendingShares c' vault = (keys.map (vaultPendingOf c')).sum
    omega
  · intro k hk
    rw [shares k hk]
    by_cases equal : k = rec
    · subst k
      exact pending
    · rw [clean k hk equal]
      exact inv.pending_le k hk

/-- Committed account observations shared by request and cancellation. -/
structure VaultQueueEffect (progId : Pubkey) (c c' : Chain) where
  vault : Pubkey
  receipt : Pubkey
  beforeVault : ChainAcct
  afterVault : ChainAcct
  beforeRec : ChainAcct
  afterRec : ChainAcct
  oldVault : c.accts vault = some beforeVault
  newVault : c'.accts vault = some afterVault
  oldRec : c.accts receipt = some beforeRec
  newRec : c'.accts receipt = some afterRec
  vaultOwner : beforeVault.owner = progId
  vaultSize : beforeVault.data.size = PvOff.size.toNat
  vaultMagic : byteArrayReadU32 beforeVault.data 0 = MAGIC_PVAULT
  vaultOwnerEq : afterVault.owner = beforeVault.owner
  vaultSizeEq : afterVault.data.size = beforeVault.data.size
  vaultMagicEq : byteArrayReadU32 afterVault.data 0 = byteArrayReadU32 beforeVault.data 0
  totalEq : byteArrayReadU64 afterVault.data PvOff.totalShares.toNat =
    byteArrayReadU64 beforeVault.data PvOff.totalShares.toNat
  recOwner : beforeRec.owner = progId
  recSize : beforeRec.data.size = PvRecOff.size.toNat
  recMagic : byteArrayReadU32 beforeRec.data 0 = MAGIC_PVREC
  recBinding : byteArrayReadPubkey beforeRec.data PvRecOff.vault.toNat = vault
  recOwnerEq : afterRec.owner = beforeRec.owner
  recSizeEq : afterRec.data.size = beforeRec.data.size
  recMagicEq : byteArrayReadU32 afterRec.data 0 = byteArrayReadU32 beforeRec.data 0
  recBindingEq : byteArrayReadPubkey afterRec.data PvRecOff.vault.toNat =
    byteArrayReadPubkey beforeRec.data PvRecOff.vault.toNat
  sharesEq : byteArrayReadU64 afterRec.data PvRecOff.shares.toNat =
    byteArrayReadU64 beforeRec.data PvRecOff.shares.toNat
  pendingBound : (byteArrayReadU64 afterRec.data PvRecOff.pendingWithdrawShares.toNat).toNat ≤
    (byteArrayReadU64 beforeRec.data PvRecOff.shares.toNat).toNat
  aggregate : (byteArrayReadU64 afterVault.data PvOff.totalPendingShares.toNat).toNat +
    (byteArrayReadU64 beforeRec.data PvRecOff.pendingWithdrawShares.toNat).toNat =
    (byteArrayReadU64 beforeVault.data PvOff.totalPendingShares.toNat).toNat +
    (byteArrayReadU64 afterRec.data PvRecOff.pendingWithdrawShares.toNat).toNat
  frame : AgaveAuto.AccountFrame c c' (fun k => k = vault ∨ k = receipt)

/-- A committed queue update preserves every vault ledger, including unrelated vaults. -/
theorem VaultQueueEffect.preserves {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (effect : VaultQueueEffect progId c c') (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have beforeLive : isLiveVault progId c effect.vault :=
    ⟨effect.beforeVault, effect.oldVault, effect.vaultOwner, effect.vaultSize, effect.vaultMagic⟩
  have afterLive : isLiveVault progId c' effect.vault :=
    ⟨effect.afterVault, effect.newVault, effect.vaultOwnerEq.trans effect.vaultOwner,
      effect.vaultSizeEq.trans effect.vaultSize, effect.vaultMagicEq.trans effect.vaultMagic⟩
  have beforeReceipt : VaultRecBound progId effect.vault c effect.receipt :=
    ⟨effect.beforeRec, effect.oldRec, effect.recOwner, effect.recSize, effect.recMagic, effect.recBinding⟩
  have afterReceipt : VaultRecBound progId effect.vault c' effect.receipt :=
    ⟨effect.afterRec, effect.newRec, effect.recOwnerEq.trans effect.recOwner,
      effect.recSizeEq.trans effect.recSize, effect.recMagicEq.trans effect.recMagic,
      effect.recBindingEq.trans effect.recBinding⟩
  have equiv (k : Pubkey) : VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
    by_cases atVault : k = effect.vault
    · subst k
      exact iff_of_false (fun h => (afterLive.ne_receipt h) rfl)
        (fun h => (beforeLive.ne_receipt h) rfl)
    by_cases atRec : k = effect.receipt
    · subst k
      constructor
      · rintro ⟨a, ha, _, _, _, binding⟩
        have eq := Option.some.inj (effect.newRec.symm.trans ha)
        subst a
        exact ⟨effect.beforeRec, effect.oldRec, effect.recOwner, effect.recSize, effect.recMagic,
          effect.recBindingEq.symm.trans binding⟩
      · rintro ⟨a, ha, _, _, _, binding⟩
        have eq := Option.some.inj (effect.oldRec.symm.trans ha)
        subst a
        exact ⟨effect.afterRec, effect.newRec, effect.recOwnerEq.trans effect.recOwner,
          effect.recSizeEq.trans effect.recSize, effect.recMagicEq.trans effect.recMagic,
          effect.recBindingEq.trans binding⟩
    · exact clean_vault_receipt_iff effect.frame (not_or.mpr ⟨atVault, atRec⟩)
  have cleanData (k : Pubkey) (member : k ∈ keys) (clean : k ≠ effect.receipt) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have notVault : k ≠ effect.vault := by
      intro eq
      exact (beforeLive.ne_receipt (inv.receipts.sound k member)) eq.symm
    obtain ⟨a, ha, _, _, _, _⟩ := inv.receipts.sound k member
    obtain ⟨b, hb, _, data, _⟩ := effect.frame.present k a (not_or.mpr ⟨notVault, clean⟩) ha
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb]
    exact data
  have shares (k : Pubkey) (member : k ∈ keys) : vaultSharesOf c' k = vaultSharesOf c k := by
    by_cases eq : k = effect.receipt
    · subst k
      unfold vaultSharesOf
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup effect.oldRec,
        AgaveAuto.acctOrEmpty_eq_of_lookup effect.newRec, effect.sharesEq]
    · exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat)
        (cleanData k member eq)
  have cleanPending (k : Pubkey) (member : k ∈ keys) (clean : k ≠ effect.receipt) :
      vaultPendingOf c' k = vaultPendingOf c k :=
    congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (cleanData k member clean)
  by_cases same : vault = effect.vault
  · subst vault
    have member := inv.receipts.complete effect.receipt beforeReceipt
    apply vault_queue_ledger inv equiv afterLive ?_ shares member ?_ cleanPending ?_
    · unfold vaultTotalShares
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup effect.oldVault,
        AgaveAuto.acctOrEmpty_eq_of_lookup effect.newVault, effect.totalEq]
    · simpa only [vaultPendingOf, vaultSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup effect.oldRec,
        AgaveAuto.acctOrEmpty_eq_of_lookup effect.newRec] using effect.pendingBound
    · simpa only [vaultTotalPendingShares, vaultPendingOf,
        AgaveAuto.acctOrEmpty_eq_of_lookup effect.oldRec,
        AgaveAuto.acctOrEmpty_eq_of_lookup effect.newRec,
        AgaveAuto.acctOrEmpty_eq_of_lookup effect.oldVault,
        AgaveAuto.acctOrEmpty_eq_of_lookup effect.newVault] using effect.aggregate
  · have notRec := inv.vaultLive.ne_receipt beforeReceipt
    obtain ⟨a, ha, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨b, hb, ho, hd, _⟩ := effect.frame.present vault a (not_or.mpr ⟨same, notRec⟩) ha
    have data : (c'.acctOrEmpty vault).data = (c.acctOrEmpty vault).data := by
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb]
      exact hd
    apply vault_ledger_of_fields equiv ⟨b, hb, ho.trans owner, hd ▸ size, hd ▸ magic⟩
    · exact congrArg (fun bytes => (byteArrayReadU64 bytes PvOff.totalShares.toNat).toNat) data
    · exact congrArg (fun bytes => (byteArrayReadU64 bytes PvOff.totalPendingShares.toNat).toNat) data
    · exact shares
    · intro k member
      apply cleanPending k member
      intro eq
      subst k
      obtain ⟨a, ha, _, _, _, binding⟩ := inv.receipts.sound effect.receipt member
      have eq := Option.some.inj (effect.oldRec.symm.trans ha)
      subst a
      exact same (binding.symm.trans effect.recBinding)
    · exact inv

private theorem vault_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (PercolatorVault.getClockSlot >>= f) s = .ok r t) :
    ∃ u, LeanSVM.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  apply AgaveAuto.step_getClockSlot room
  obtain ⟨v, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  refine (bind_ok_iff ..).mpr ⟨v, u, ?_, tail⟩
  unfold PercolatorVault.getClockSlot at clock
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using clock

/-- Cancellation changes only the aggregate pending word and receipt queue, timers and rewards. -/
theorem vault_cancel_effect {input : Ptr} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleCancelWithdrawVault input s = .ok () t) :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = PvRecOff.size ∧
      s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (receipt.dataPtr + PvRecOff.vault) = readPubkey s vault.keyPtr ∧
      (SpanValid vault.dataPtr PvOff.size → SpanValid receipt.dataPtr PvRecOff.size →
        spansDisjoint vault.dataPtr PvOff.size receipt.dataPtr PvRecOff.size →
        STACK_MEM_HI.toNat ≤ (vault + ABI.accIsWritableOffset).toNat →
        s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
        MemStackOr s t (fun x => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 x ∨
          inSpan (receipt.dataPtr + PvRecOff.pendingWithdrawShares) 64 x) ∧
        t.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0 ∧
        (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat) := by
  unfold handleCancelWithdrawVault at run
  svm_symexec run using [checkPvVault, vault_clock, accruePvReceipt]
  refine ⟨vault, receipt, owner, _, progId, hparse, hreq, hreq_2, hreq_3,
    hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, ?_⟩
  intro vaultSpan receiptSpan disjoint header
  have writable : s₁.readU8 (vault + ABI.accIsWritableOffset) =
      s.readU8 (vault + ABI.accIsWritableOffset) := by svm_pres_close
  refine ⟨writable ▸ hreq_10, ?_⟩
  constructor
  · svm_pres_close
  constructor
  · svm_pres_close
  have stored : t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
      (s₁.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
        s₁.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)) := by
    svm_pres_close
  have vaultRead : s₁.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
      s.readU64 (vault.dataPtr + PvOff.totalPendingShares) := by svm_pres_close
  have receiptRead : s₁.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) := by svm_pres_close
  rw [vaultRead, receiptRead] at hsub
  rw [stored, vaultRead, receiptRead, u64_sub_toNat_noWrap hsub]
  omega

private theorem strict3_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {vault receipt owner : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok (vault, receipt, owner, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 3,
      (∀ i, b.nonDup i = true) ∧ vault = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, rfl, nd0, nd1, nd2⟩ := valid.parseStrict3_ok parsed
  let b : TxSlotBundle c metas signers ix progId 3 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := by
      intro i _
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases cases with eq | eq | eq
      · simpa only [eq] using nd0
      · simpa only [eq] using nd1
      · simpa only [eq] using nd2 }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl⟩

private theorem queue_vault_clean {vault receipt off width : Ptr}
    (vs : SpanValid vault PvOff.size) (rs : SpanValid receipt PvRecOff.size)
    (disjoint : spansDisjoint vault PvOff.size receipt PvRecOff.size)
    (fit : off.toNat + width.toNat ≤ PvOff.totalPendingShares.toNat) :
    ∀ x, inSpan (vault + off) width x →
      ¬ (inSpan (vault + PvOff.totalPendingShares) 8 x ∨
        inSpan (receipt + PvRecOff.pendingWithdrawShares) 64 x) := by
  intro x hx
  have fitVault : off.toNat + width.toNat ≤ PvOff.size.toNat := by
    change off.toNat + width.toNat ≤ 304
    change off.toNat + width.toNat ≤ 296 at fit
    omega
  rintro (hv | hr)
  · exact not_inSpan_of_spansDisjoint
      (FrameAuto.fields_disjoint vs fitVault (by decide) (Or.inl fit)).symm hx hv
  · exact vs.disj_other rs fitVault (by decide) disjoint hx hr

private theorem queue_receipt_clean {vault receipt off width : Ptr}
    (vs : SpanValid vault PvOff.size) (rs : SpanValid receipt PvRecOff.size)
    (disjoint : spansDisjoint vault PvOff.size receipt PvRecOff.size)
    (fit : off.toNat + width.toNat ≤ PvRecOff.pendingWithdrawShares.toNat) :
    ∀ x, inSpan (receipt + off) width x →
      ¬ (inSpan (vault + PvOff.totalPendingShares) 8 x ∨
        inSpan (receipt + PvRecOff.pendingWithdrawShares) 64 x) := by
  intro x hx
  have fitReceipt : off.toNat + width.toNat ≤ PvRecOff.size.toNat := by
    change off.toNat + width.toNat ≤ 152
    change off.toNat + width.toNat ≤ 88 at fit
    omega
  rintro (hv | hr)
  · exact rs.disj_other vs fitReceipt (by decide) disjoint.symm hx hv
  · exact not_inSpan_of_spansDisjoint
      (FrameAuto.fields_disjoint rs fitReceipt (by decide) (Or.inl fit)).symm hx hr

private theorem queue_data_frame {progId : Pubkey} {c : Chain} {n : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (b : TxSlotBundle c metas signers ix progId (n + 3))
    (nd : ∀ i, b.nonDup i = true) {va ra : ChainAcct}
    (vold : c.accts (b.key 0) = some va) (rold : c.accts (b.key 1) = some ra)
    (vs : va.data.size = PvOff.size.toNat) (rs : ra.data.size = PvRecOff.size.toNat)
    (vspan : SpanValid (b.dataPtr 0) PvOff.size) (rspan : SpanValid (b.dataPtr 1) PvRecOff.size)
    (frame : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
      (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
        inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x)) :
    MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t (b.inDirtyDataSlots [0, 1]) := by
  have vacct : b.acct 0 = va := AgaveAuto.acctOrEmpty_eq_of_lookup vold
  have racct : b.acct 1 = ra := AgaveAuto.acctOrEmpty_eq_of_lookup rold
  apply frame.weaken
  intro x hx
  rcases hx with hv | hr
  · refine ⟨0, by simp, nd 0, ?_⟩
    have inside := vspan.inSpan_sub (by decide : PvOff.totalPendingShares.toNat + (8 : UInt64).toNat ≤
      PvOff.size.toNat) hv
    change inSpanNat (b.dataPtr 0) ((b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat) x
    rw [vacct, vs]
    refine ⟨inside.1, ?_⟩
    have upper := inside.2
    change x.toNat < (b.dataPtr 0).toNat + 304 at upper
    change x.toNat < (b.dataPtr 0).toNat + (304 + 10240)
    omega
  · refine ⟨1, by simp, nd 1, ?_⟩
    have inside := rspan.inSpan_sub (by decide : PvRecOff.pendingWithdrawShares.toNat +
      (64 : UInt64).toNat ≤ PvRecOff.size.toNat) hr
    change inSpanNat (b.dataPtr 1) ((b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat) x
    rw [racct, rs]
    refine ⟨inside.1, ?_⟩
    have upper := inside.2
    change x.toNat < (b.dataPtr 1).toNat + 152 at upper
    change x.toNat < (b.dataPtr 1).toNat + (152 + 10240)
    omega

private theorem queue_commit {progId : Pubkey} {c : Chain} {n : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (b : TxSlotBundle c metas signers ix progId (n + 3))
    (nd : ∀ i, b.nonDup i = true) {va ra : ChainAcct}
    (vold : c.accts (b.key 0) = some va) (rold : c.accts (b.key 1) = some ra)
    (vm : b.sPre.readU32 (b.dataPtr 0) = MAGIC_PVAULT)
    (rm : b.sPre.readU32 (b.dataPtr 1) = MAGIC_PVREC)
    (vo : va.owner = progId) (vs : va.data.size = PvOff.size.toNat)
    (vmag : byteArrayReadU32 va.data 0 = MAGIC_PVAULT)
    (ro : ra.owner = progId) (rs : ra.data.size = PvRecOff.size.toNat)
    (rmag : byteArrayReadU32 ra.data 0 = MAGIC_PVREC)
    (vspan : SpanValid (b.dataPtr 0) PvOff.size) (rspan : SpanValid (b.dataPtr 1) PvRecOff.size)
    (disjoint : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size)
    (vwritable : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0)
    (rwritable : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (binding : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (b.dataPtr 1 + PvRecOff.vault) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.keyPtr (b.slotPtr 0)))
    (frame : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
      (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
        inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x))
    (pending : (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ≤
      ((serializeTxWithCpi c metas signers ix progId hCpi).readU64
        (b.dataPtr 1 + PvRecOff.shares)).toNat)
    (aggregate : (t.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat +
      ((serializeTxWithCpi c metas signers ix progId hCpi).readU64
        (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
      ((serializeTxWithCpi c metas signers ix progId hCpi).readU64
        (b.dataPtr 0 + PvOff.totalPendingShares)).toNat +
      (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  have bounds := b.hB
  have dataFrame := queue_data_frame b nd vold rold vs rs vspan rspan frame
  have writable (i : Fin (n + 3)) (guard : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) : metaIsWritable metas (b.key i) = true := by
    apply (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp
    change (serializeTx c metas signers ix progId).mem _ ≠ 0 at guard
    exact guard
  obtain ⟨vb, vpost, voe, vse, _, _, _, v32, v64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame (nd 0) vold (writable 0 vwritable)
  obtain ⟨rb, rpost, roe, rse, _, _, _, r32, r64, rkey⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame (nd 1) rold (writable 1 rwritable)
  have keepV32 : t.readU32 (b.dataPtr 0 + 0) =
      (serializeTxWithCpi c metas signers ix progId hCpi).readU32 (b.dataPtr 0 + 0) :=
    frame.readU32_outside vspan (by decide) (queue_vault_clean vspan rspan disjoint (by decide))
  have keepR32 : t.readU32 (b.dataPtr 1 + 0) =
      (serializeTxWithCpi c metas signers ix progId hCpi).readU32 (b.dataPtr 1 + 0) :=
    frame.readU32_outside rspan (by decide) (queue_receipt_clean vspan rspan disjoint (by decide))
  have keepTotal : t.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      (serializeTxWithCpi c metas signers ix progId hCpi).readU64 (b.dataPtr 0 + PvOff.totalShares) :=
    frame.readU64_outside vspan (by decide) (queue_vault_clean vspan rspan disjoint (by decide))
  have keepShares : t.readU64 (b.dataPtr 1 + PvRecOff.shares) =
      (serializeTxWithCpi c metas signers ix progId hCpi).readU64 (b.dataPtr 1 + PvRecOff.shares) :=
    frame.readU64_outside rspan (by decide) (queue_receipt_clean vspan rspan disjoint (by decide))
  have keepBinding : readPubkey t (b.dataPtr 1 + PvRecOff.vault) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 1 + PvRecOff.vault) :=
    frame.readPubkey_outside rspan (by decide) (queue_receipt_clean vspan rspan disjoint (by decide))
  simp only [serializeTxWithCpi_readU32, u64_add_0] at keepV32 keepR32
  simp only [TxSlotBundle.sPre] at vm rm
  have fitV (off width : Nat) (h : off + width ≤ PvOff.size.toNat) : off + width ≤ va.data.size := by
    rw [vs]
    exact h
  have fitR (off width : Nat) (h : off + width ≤ PvRecOff.size.toNat) : off + width ≤ ra.data.size := by
    rw [rs]
    exact h
  have preV64 (off : UInt64) (fit : off.toNat + 8 ≤ va.data.size) :
      (serializeTxWithCpi c metas signers ix progId hCpi).readU64 (b.dataPtr 0 + off) =
        byteArrayReadU64 va.data off.toNat :=
    (serializeTxWithCpi_readU64 ..).trans (ChainLiveness.serializeTx_slot_readU64_at
      c metas signers ix progId bounds (Nat.lt_of_lt_of_le (by omega : 0 < n + 3) b.hLen)
      (b.hNonDup 0 (nd 0)) vold off fit)
  have preR64 (off : UInt64) (fit : off.toNat + 8 ≤ ra.data.size) :
      (serializeTxWithCpi c metas signers ix progId hCpi).readU64 (b.dataPtr 1 + off) =
        byteArrayReadU64 ra.data off.toNat :=
    (serializeTxWithCpi_readU64 ..).trans (ChainLiveness.serializeTx_slot_readU64_at
      c metas signers ix progId bounds (Nat.lt_of_lt_of_le (by omega : 1 < n + 3) b.hLen)
      (b.hNonDup 1 (nd 1)) rold off fit)
  have preKey : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (b.dataPtr 1 + PvRecOff.vault) = byteArrayReadPubkey ra.data PvRecOff.vault.toNat := by
    rw [serializeTxWithCpi_readPubkey]
    exact ChainLiveness.serializeTx_slot_readPubkey_at c metas signers ix progId bounds
      (Nat.lt_of_lt_of_le (by omega : 1 < n + 3) b.hLen) (b.hNonDup 1 (nd 1)) rold _ (fitR _ _ (by decide))
  have keyRead := b.lift_read_keyPtr (nd 0)
  simp only [Fin.val_zero, TxSlotBundle.sPre] at keyRead
  have bindKey : byteArrayReadPubkey ra.data PvRecOff.vault.toNat = b.key 0 :=
    preKey.symm.trans (binding.trans ((serializeTxWithCpi_readPubkey ..).trans keyRead))
  refine ⟨{
    vault := b.key 0
    receipt := b.key 1
    beforeVault := va
    afterVault := vb
    beforeRec := ra
    afterRec := rb
    oldVault := vold
    newVault := vpost
    oldRec := rold
    newRec := rpost
    vaultOwner := vo
    vaultSize := vs
    vaultMagic := vmag
    vaultOwnerEq := voe
    vaultSizeEq := vse
    vaultMagicEq := ?_
    totalEq := ?_
    recOwner := ro
    recSize := rs
    recMagic := rmag
    recBinding := bindKey
    recOwnerEq := roe
    recSizeEq := rse
    recMagicEq := ?_
    recBindingEq := ?_
    sharesEq := ?_
    pendingBound := ?_
    aggregate := ?_
    frame := ?_ }⟩
  · rw [v32 0 (fitV _ _ (by decide))]
    simpa only [Fin.val_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      keepV32.trans (vm.trans vmag.symm)
  · rw [v64 _ (fitV _ _ (by decide))]
    exact keepTotal.trans (preV64 _ (fitV _ _ (by decide)))
  · rw [r32 0 (fitR _ _ (by decide))]
    simpa only [Fin.val_one, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      keepR32.trans (rm.trans rmag.symm)
  · rw [rkey _ (fitR _ _ (by decide))]
    exact keepBinding.trans preKey
  · rw [r64 _ (fitR _ _ (by decide))]
    exact keepShares.trans (preR64 _ (fitR _ _ (by decide)))
  · rw [r64 _ (fitR _ _ (by decide))]
    rw [preR64 PvRecOff.shares (fitR _ _ (by decide))] at pending
    exact pending
  · rw [v64 _ (fitV _ _ (by decide)), r64 _ (fitR _ _ (by decide))]
    rw [preR64 PvRecOff.pendingWithdrawShares (fitR _ _ (by decide)),
      preV64 PvOff.totalPendingShares (fitV _ _ (by decide))] at aggregate
    exact aggregate
  · apply AgaveAuto.accountFrame_of_avoid bounds rfl dataFrame
    apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with eq | eq
    · exact Or.inl (congrArg b.key (Fin.ext eq))
    · exact Or.inr (congrArg b.key (Fin.ext eq))

/-- The serialized cancellation handler commits the same pending subtraction to both accounts. -/
theorem vault_cancel_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  have room : 41 ≤ (serializeTxWithCpi c metas signers ix progId hCpi).stackSp.toNat := by
    change 41 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨vault, receipt, owner, slice, pid, parsed, rwritable, vowned, vlen, vmagic,
    rowned, rlen, rmagic, binding, effect⟩ := vault_cancel_effect room (Nat.le_refl _) run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict3_bundle bounds parsed
  have own (i : Fin 3) (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi)
      (b.slotPtr i.val) = readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr) :
      accOwner b.sPre (b.slotPtr i.val) = progId := by
    simp only [accOwner, serializeTxWithCpi_readPubkey] at owned
    change readPubkey b.sPre _ = readPubkey b.sPre _ at owned
    exact owned.trans b.lift_progId
  have vl : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using vlen
  have rl : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using rlen
  have vm : b.sPre.readU32 (b.dataPtr 0) = MAGIC_PVAULT := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      PvOff.magic, u64_add_0] using vmagic
  have rm : b.sPre.readU32 (b.dataPtr 1) = MAGIC_PVREC := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      PvRecOff.magic, u64_add_0] using rmagic
  obtain ⟨va, vold, vo, vs, vmag, vspan⟩ := b.unpack_owned_magic_slot (nd 0) (by decide) (own 0 vowned) vl vm
  obtain ⟨ra, rold, ro, rs, rmag, rspan⟩ := b.unpack_owned_magic_slot (nd 1) (by decide) (own 1 rowned) rl rm
  have vacct : b.acct 0 = va := AgaveAuto.acctOrEmpty_eq_of_lookup vold
  have racct : b.acct 1 = ra := AgaveAuto.acctOrEmpty_eq_of_lookup rold
  have disjoint : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (by decide) (nd 0) (nd 1)
      (by simp only [vacct, vs, Nat.le_refl]) (by simp only [racct, rs, Nat.le_refl])
  have header : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have info := b.slot_info (nd 0)
    simp only [Fin.val_zero] at info
    have fit : ABI.accIsWritableOffset.toNat ≤ 88 := by decide
    have add : (b.slotPtr 0 + ABI.accIsWritableOffset).toNat =
        (b.slotPtr 0).toNat + ABI.accIsWritableOffset.toNat :=
      u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accIsWritableOffset) (by omega)
    have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  obtain ⟨vwritable, frame, pending, aggregate⟩ := effect vspan rspan disjoint header
  apply queue_commit b nd vold rold vm rm vo vs vmag ro rs rmag
    vspan rspan disjoint vwritable rwritable binding frame
  · change (t.readU64 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.pendingWithdrawShares)).toNat ≤ _
    rw [pending]
    exact Nat.zero_le _
  · simpa only [TxSlotBundle.dataPtr, pending, UInt64.toNat_zero, Nat.add_zero] using aggregate

/-- Successful opcode 0 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_init_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 0) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleInitVault input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Successful opcode 1 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_set_matcher_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 1) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleSetVaultMatcher input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Successful opcode 4 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_takeover_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 4) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleVaultTakeoverLiquidate input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Successful opcode 5 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_request_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 5) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleRequestWithdrawVault input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Successful opcode 6 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_cancel_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 6) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleCancelWithdrawVault input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Successful opcode 7 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_request_amm_exit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 7) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleRequestVaultAmmExit input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Successful opcode 8 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_cancel_amm_exit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 8) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleCancelVaultAmmExit input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- Opcode 6 preserves all vault ledgers with the same keys and exact dead shares. -/
theorem vault_compiled_cancel_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 6) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    have selected := vault_dispatch_cancel_run parsed read run
    obtain ⟨effect⟩ := vault_cancel_commit_effect bounds selected
    exact effect.preserves inv

/-- Cancellation and invalid instructions preserve the exact enumeration and dead amount. -/
theorem vault_compiled_cancel_or_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 6 ∨ 9 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rcases opcode with short | cancel | unsupported
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
  · by_cases short : ix.size = 0
    · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
    · exact ⟨keys, dead, vault_compiled_cancel_preserves bounds (by omega) cancel inv, Or.inr rfl⟩
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inr unsupported) inv

/-- Trace composition, with successful serialized execution refinement explicitly outstanding. -/
theorem vault_compiled_trace_preserves_share_ledger_of_execute
    {progId vault : Pubkey}
    (execute : ∀ (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler),
      AgaveTxBounds c metas signers ix → CpiAgaveStrict progId hCpi → progId ≠ splTokenProgId →
      ∀ (keys : List Pubkey) (dead : Nat), VaultShareLedgerInv progId vault keys dead c →
      ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
        (dead = 0 ∨ dead' = dead))
    {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (trace : VaultCompiledTraceNoSelf progId c c')
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧
      (dead = 0 ∨ dead' = dead) := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, Or.inr rfl⟩
  | @snoc c1 c2 _ step ih =>
    obtain ⟨ks, d, before, stable⟩ := ih
    have after : ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c2 ∧
        (d = 0 ∨ dead' = d) := by
      cases step with
      | execute metas signers ix hCpi bounds env distinct =>
        exact execute c1 metas signers ix hCpi bounds env distinct ks d before
      | external ext distinct isOffCurve isProgPda allowedSigners run =>
        exact vault_external_step_preserves_share_ledger distinct run before
      | frame accounts => exact vault_frame_step_preserves_share_ledger accounts before
    obtain ⟨ks', d', after, stable'⟩ := after
    exact ⟨ks', d', after, dead_stability_trans stable stable'⟩

/-- Read back liquidity fields after a CPI segment that frames both account data spans.
The intermediate state may already contain the deposit or withdrawal's share updates.
Owner and length agreement is required separately because commit uses those headers. -/
theorem vault_liquidity_commit_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) {v r : Fin n} {s t : SvmState}
    (vw : TxCommitFrame.WritableSlot b v) (rw : TxCommitFrame.WritableSlot b r)
    (vh : AccMemUnchanged b.sPre t (b.slotPtr v.val) 88)
    (rh : AccMemUnchanged b.sPre t (b.slotPtr r.val) 88)
    (vs : (b.acct v).data.size = PvOff.size.toNat)
    (rs : (b.acct r).data.size = PvRecOff.size.toNat)
    (vf : AccMemUnchanged s t (b.dataPtr v.val) PvOff.size)
    (rf : AccMemUnchanged s t (b.dataPtr r.val) PvRecOff.size) :
    let post := commitTx c metas signers t
    post.accts (b.key v) = some (post.acctOrEmpty (b.key v)) ∧
    post.accts (b.key r) = some (post.acctOrEmpty (b.key r)) ∧
    byteArrayReadU64 (post.acctOrEmpty (b.key v)).data PvOff.totalShares.toNat =
      s.readU64 (b.dataPtr v.val + PvOff.totalShares) ∧
    byteArrayReadU64 (post.acctOrEmpty (b.key v)).data PvOff.withdrawDelaySlots.toNat =
      s.readU64 (b.dataPtr v.val + PvOff.withdrawDelaySlots) ∧
    byteArrayReadU64 (post.acctOrEmpty (b.key r)).data PvRecOff.shares.toNat =
      s.readU64 (b.dataPtr r.val + PvRecOff.shares) ∧
    byteArrayReadU64 (post.acctOrEmpty (b.key r)).data PvRecOff.pendingWithdrawShares.toNat =
      s.readU64 (b.dataPtr r.val + PvRecOff.pendingWithdrawShares) ∧
    byteArrayReadU32 (post.acctOrEmpty (b.key r)).data PvRecOff.magic.toNat =
      s.readU32 (b.dataPtr r.val + PvRecOff.magic) ∧
    byteArrayReadPubkey (post.acctOrEmpty (b.key r)).data PvRecOff.vault.toNat =
      readPubkey s (b.dataPtr r.val + PvRecOff.vault) := by
  dsimp only
  have vr := (TxCommitFrame.readback_of_header vw vh).1
  have rr := (TxCommitFrame.readback_of_header rw rh).1
  have vspan : SpanValid (b.dataPtr v.val) PvOff.size := by
    have span := vr.span_valid
    rw [vs] at span
    exact span
  have rspan : SpanValid (b.dataPtr r.val) PvRecOff.size := by
    have span := rr.span_valid
    rw [rs] at span
    exact span
  have vu64 (off : UInt64) (fit : off.toNat + 8 ≤ PvOff.size.toNat) :
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key v)).data off.toNat =
        s.readU64 (b.dataPtr v.val + off) := by
    rw [vr.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (vs ▸ fit) (by
        have := vr.span_valid.2
        omega),
      UInt64.ofNat_toNat]
    exact (vf.readU64 vspan fit).symm
  have ru64 (off : UInt64) (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key r)).data off.toNat =
        s.readU64 (b.dataPtr r.val + off) := by
    rw [rr.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (rs ▸ fit) (by
        have := rr.span_valid.2
        omega),
      UInt64.ofNat_toNat]
    exact (rf.readU64 rspan fit).symm
  refine ⟨vr.lookup, rr.lookup, vu64 _ (by decide), vu64 _ (by decide),
    ru64 _ (by decide), ru64 _ (by decide), ?_, ?_⟩
  · have fit : PvRecOff.magic.toNat + 4 ≤ (b.acct r).data.size := by
      rw [rs]
      decide
    rw [rr.data_eq, byteArrayReadU32_readByteArray _ _ _ _ fit (by
        have := rr.span_valid.2
        omega), UInt64.ofNat_toNat]
    exact (rf.readU32 rspan (by decide)).symm
  · have fit : PvRecOff.vault.toNat + 32 ≤ (b.acct r).data.size := by
      rw [rs]
      decide
    rw [rr.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ fit (by
        have := rr.span_valid.2
        omega), UInt64.ofNat_toNat]
    exact (rf.readPubkey rspan (by decide)).symm

/-- The canonical runtime callback inhabits the witness program's strict environment. -/
theorem vault_deposit_program_strict_environment :
    CpiAgaveStrict (⟨303, 0, 0, 0⟩ : Pubkey) defaultCpiHandler :=
  defaultCpiHandler_cpiAgaveStrict (by decide) (by decide)

/-- The external identity callback also inhabits that environment after rejecting self calls. -/
theorem vault_deposit_program_identity_strict_environment :
    CpiAgaveStrict (⟨303, 0, 0, 0⟩ : Pubkey)
      (rejectSelfCpi ⟨303, 0, 0, 0⟩ externalIdentityCpi) :=
  externalIdentityCpi_cpiAgaveStrict (by decide) (by decide)

/-- A successful external CPI preserves every span outside its Agave owner-write footprint. -/
theorem vault_cpi_span {progId : Pubkey} {s t : SvmState}
    {ip ap al seedPtr sl base width : UInt64}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (inv : CpiInvocation)
    (decoded : inv = decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)
    (notToken : ¬ isSplTokenV1Inv s.mem inv) (notSystem : ¬ isSystemProgInv s.mem inv)
    (safe : ∀ x, inSpan base width x → ∀ info ∈ inv.infos,
      cpiMetaAllowsWrite s.mem inv info = true → ¬ cpiAccountWritableByte s.mem inv info x) :
    AccMemUnchanged s t base width := by
  subst inv
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim ip ap al seedPtr sl s t run
  have external := successful_cpi_not_self env.noSelf run
  have frame := (env.policy.2 s.mem proposed _ notToken notSystem external callback).1
  intro x hx
  have eq : proposed x = s.mem x := by
    apply frame x
    · intro info member writable owned inside
      exact safe x hx info member writable (Or.inr ⟨owned, Or.inl inside⟩)
    · intro info member writable inside
      exact safe x hx info member writable (Or.inl inside)
    · intro info member writable owned
      constructor
      · intro inside
        exact safe x hx info member writable (Or.inr ⟨owned, Or.inr (Or.inl inside)⟩)
      · intro inside
        exact safe x hx info member writable (Or.inr ⟨owned, Or.inr (Or.inr (Or.inl inside))⟩)
    · intro info member writable owned zero inside
      exact safe x hx info member writable (Or.inr ⟨owned, Or.inr (Or.inr (Or.inr ⟨zero, inside⟩))⟩)
  rw [writeback x]
  split
  · exact eq.symm
  · rfl

private theorem vault_margin_stack {eff oi raw mark bps floor q : UInt64} {s t : SvmState}
    (room : 16 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 16 := by
  unfold pvComputeMarginWithAdlFloor at run
  svm_symexec +split run
  · subst t
    exact ⟨SymExec.SymFrame.refl _ _, MathSpecs.StackStep.refl _ _⟩
  · exact ⟨hframe, hstack⟩


private theorem vault_margin_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (room : 16 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 16 ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_margin_stack room hi head
  exact ⟨q, u, head, effect.1, effect.2, tail⟩

private theorem vault_market_stack {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 := by
  unfold verifyLegMarketEntryKLoop at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, vault_margin_step]
  all_goals
    first
    | exact ⟨hframe, ⟨by have := hstack.1
                         omega, hstack.2⟩⟩
    | exact vault_market_stack room hi run
    | cases run
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hc
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
    change 1 ≤ rem.toNat
    omega))]
  change rem.toNat - 1 < rem.toNat
  omega

private theorem vault_market_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (verifyLegMarketEntryKLoop mkt lp perc slot rem mode >>= f) s = .ok r t) :
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 24 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_market_stack room hi head
  exact ⟨u, head, effect.1, effect.2, tail⟩

private theorem vault_scan_stack {data ctx slot idx acc q : UInt64} {mode : UInt8} {s t : SvmState}
    (room : (MAX_LEGS.toNat - idx.toNat) * 24 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q t) :
    SymExec.SymFrame (fun _ => False) s t ∧
      MathSpecs.StackStep s t ((MAX_LEGS.toNat - idx.toNat) * 24) := by
  by_cases active : idx < MAX_LEGS
  · have less : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp active
    have next : (idx + 1).toNat = idx.toNat + 1 := by
      apply u64_add_toNat_noWrap
      change idx.toNat + 1 < 2 ^ 64
      change idx.toNat < 8 at less
      omega
    unfold scanPvPflPosPnlLoop at run
    simp only [active, ↓reduceDIte] at run
    svm_symexec +split run using [vault_market_step]
    all_goals
      try have lower := hstack.1
      try have upper := hstack.2
      have tail := vault_scan_stack (by omega) (by omega) run
      have frameTail := tail.1
      refine ⟨by svm_pres_close, ?_⟩
      have tailLo := tail.2.1
      have tailHi := tail.2.2
      constructor
      · omega
      · omega
  · unfold scanPvPflPosPnlLoop at run
    simp only [active, ↓reduceDIte] at run
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨SymExec.SymFrame.refl _ _, MathSpecs.StackStep.refl _ _⟩
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by all_goals omega


private theorem vault_scan_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data ctx slot idx acc : UInt64} {mode : UInt8} {s t : SvmState}
    (room : (MAX_LEGS.toNat - idx.toNat) * 24 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (scanPvPflPosPnlLoop data ctx slot idx acc mode >>= f) s = .ok r t) :
    ∃ q u, scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u ((MAX_LEGS.toNat - idx.toNat) * 24) ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_scan_stack room hi head
  exact ⟨q, u, head, effect.1, effect.2, tail⟩

/-- Fresh NAV validation changes only stack memory, using at most 24 bytes per portfolio leg. -/
theorem vault_nav_stack {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 192 := by
  unfold loadFreshPvNav at run
  svm_symexec run using [vault_scan_step]
  exact ⟨hframe, hstack⟩

private theorem vault_nav_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (loadFreshPvNav data pfl perc ctx slot mode >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot mode s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 192 ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_nav_stack room hi head
  exact ⟨q, u, head, effect.1, effect.2, tail⟩

private theorem request_add_readback {old requested pre post : UInt64}
    (bound : old.toNat + requested.toNat < 2 ^ 64)
    (stored : post = old + requested) (same : old = pre) :
    post.toNat = pre.toNat + requested.toNat := by
  rw [stored, u64_add_toNat_noWrap bound, same]

private theorem vault_cursor_choice {β : Type} {f : Ptr → SolanaM β} {r : β}
    {cond : Prop} [Decidable cond] {cursor : AccountView} {s t : SvmState}
    (run : (if cond then AccountView.nextCursor cursor >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ p, f p s = .ok r t := by
  split at run
  · obtain ⟨p, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have eq := SvmPeel.PureOp.pureM s p u head
    exact ⟨p, eq ▸ tail⟩
  · exact ⟨0, run⟩

private theorem vault_cap_choice {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {cond : Prop} [Decidable cond] {a b d : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (run : (if cond then pure 0 >>= f else Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 8 ∧ f q u = .ok r t := by
  split at run
  · exact ⟨0, s, SymExec.SymFrame.refl _ _, MathSpecs.StackStep.refl _ _, run⟩
  · obtain ⟨q, u, _, _, _, frame, step, tail⟩ := SymExec.step_mulDiv64 room run
    exact ⟨q, u, frame, step, tail⟩

/-- Requests change only the vault queue aggregate and the covered receipt queue and timers. -/
theorem vault_request_effect {input : Ptr} {s t : SvmState}
    (room : 272 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleRequestWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt owner pfl perc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, pid) s ∧
      AccountView.nextCursor vault s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok perc s ∧
      5 ≤ n.toNat ∧
      (∀ a ∈ [vault, receipt, owner, pfl, perc], s.readU8 a = ABI.nonDupMarker) ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = PvRecOff.size ∧
      s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (AccountView.dataPtr receipt + PvRecOff.vault) = readPubkey s vault.keyPtr ∧
      (SpanValid vault.dataPtr PvOff.size → SpanValid (AccountView.dataPtr receipt) PvRecOff.size →
        spansDisjoint vault.dataPtr PvOff.size (AccountView.dataPtr receipt) PvRecOff.size →
        STACK_MEM_HI.toNat ≤ (vault + ABI.accIsWritableOffset).toNat →
        s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
        MemStackOr s t (fun x => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 x ∨
          inSpan (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) 64 x) ∧
        (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + PvRecOff.shares)).toNat ∧
        (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat) := by
  unfold handleRequestWithdrawVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, vault_clock]
  have clockLo := hstack.1
  have clockHi := hstack.2
  obtain ⟨mktStart, run⟩ := vault_cursor_choice run
  svm_symexec run using [vault_nav_step]
  have navLo := hstack.1
  have navHi := hstack.2
  obtain ⟨capPayout, before, capFrame, capStack, run⟩ := vault_cap_choice (by omega) run
  svm_symexec run using [accruePvReceipt]
  all_goals
    refine ⟨n, vault, receipt, owner, vaultPfl, percProg, ix, progId, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq.1, ?_,
      hreq_7, hreq_8, hreq_9, hreq_10, hreq_12, hreq_13, hreq_14, hreq_15, ?_⟩
    · intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with eq | eq | eq | eq | eq
      all_goals subst a
      all_goals assumption
    · intro vs rs disjoint header
      have writable : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 := by
        suffices eq : _ = s.readU8 (vault + ABI.accIsWritableOffset) from eq ▸ hreq_19
        svm_pres_close
      have pending : t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
          s.readU64 (ix.ptr + 1) := by svm_pres_close
      have stored : t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
          before.readU64 (vault.dataPtr + PvOff.totalPendingShares) + s.readU64 (ix.ptr + 1) := by
        svm_pres_close
      have total : (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat =
          (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
            (s.readU64 (ix.ptr + 1)).toNat := by
        apply request_add_readback hadd_1 stored
        svm_pres_close
      refine ⟨writable, by svm_pres_close, ?_, ?_⟩
      · rw [pending]
        exact UInt64.le_iff_toNat_le.mp hreq_17.1.1.2
      · rw [pending, total, hreq_18]
        simp only [UInt64.toNat_zero, Nat.add_zero]

private theorem request_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {vault receipt owner pfl perc : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (n, vault, slice, pid) (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor1 : AccountView.nextCursor vault (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok receipt (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor2 : AccountView.nextCursor receipt (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok owner (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor3 : AccountView.nextCursor owner (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok pfl (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor4 : AccountView.nextCursor pfl (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok perc (serializeTxWithCpi c metas signers ix progId hCpi))
    (count : 5 ≤ n.toNat)
    (markers : ∀ a ∈ [vault, receipt, owner, pfl, perc],
      (serializeTxWithCpi c metas signers ix progId hCpi).readU8 a = ABI.nonDupMarker) :
    ∃ b : TxSlotBundle c metas signers ix progId 5,
      (∀ i, b.nonDup i = true) ∧ vault = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 5 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
    exact count
  have c1 := valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)
  have c2 := valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)
  have c3 := valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)
  have c4 := valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)
  rw [c1] at cursor1
  cases cursor1
  rw [c2] at cursor2
  cases cursor2
  rw [c3] at cursor3
  cases cursor3
  rw [c4] at cursor4
  cases cursor4
  let b : TxSlotBundle c metas signers ix progId 5 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases cases with eq | eq | eq | eq | eq
      all_goals simp only [eq]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp
      · simp
      · simp }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl⟩
/-- A serialized withdrawal request commits a covered queue change and the matching aggregate. -/
theorem vault_request_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleRequestWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  have room : 272 ≤ (serializeTxWithCpi c metas signers ix progId hCpi).stackSp.toNat := by
    change 272 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨n, vault, receipt, owner, pfl, perc, slice, pid, parsed, c1, c2, c3, c4, count, markers,
    rwritable, vowned, vlen, vmagic, rowned, rlen, rmagic, binding, effect⟩ :=
    vault_request_effect room (Nat.le_refl _) run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := request_bundle bounds parsed c1 c2 c3 c4 count markers
  have own (i : Fin 5) (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi)
      (b.slotPtr i.val) = readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr) :
      accOwner b.sPre (b.slotPtr i.val) = progId := by
    simp only [accOwner, serializeTxWithCpi_readPubkey] at owned
    change readPubkey b.sPre _ = readPubkey b.sPre _ at owned
    exact owned.trans b.lift_progId
  have vl : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using vlen
  have rl : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using rlen
  have vm : b.sPre.readU32 (b.dataPtr 0) = MAGIC_PVAULT := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      PvOff.magic, u64_add_0] using vmagic
  have rm : b.sPre.readU32 (b.dataPtr 1) = MAGIC_PVREC := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      PvRecOff.magic, u64_add_0] using rmagic
  obtain ⟨va, vold, vo, vs, vmag, vspan⟩ := b.unpack_owned_magic_slot (nd 0) (by decide) (own 0 vowned) vl vm
  obtain ⟨ra, rold, ro, rs, rmag, rspan⟩ := b.unpack_owned_magic_slot (nd 1) (by decide) (own 1 rowned) rl rm
  have vacct : b.acct 0 = va := AgaveAuto.acctOrEmpty_eq_of_lookup vold
  have racct : b.acct 1 = ra := AgaveAuto.acctOrEmpty_eq_of_lookup rold
  have disjoint : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (by decide) (nd 0) (nd 1)
      (by simp only [vacct, vs, Nat.le_refl]) (by simp only [racct, rs, Nat.le_refl])
  have header : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have info := b.slot_info (nd 0)
    simp only [Fin.val_zero] at info
    have fit : ABI.accIsWritableOffset.toNat ≤ 88 := by decide
    have add : (b.slotPtr 0 + ABI.accIsWritableOffset).toNat =
        (b.slotPtr 0).toNat + ABI.accIsWritableOffset.toNat :=
      u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accIsWritableOffset) (by omega)
    have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  obtain ⟨vwritable, frame, pending, aggregate⟩ := effect vspan rspan disjoint header
  exact queue_commit b nd vold rold vm rm vo vs vmag ro rs rmag
    vspan rspan disjoint vwritable rwritable binding frame pending aggregate

/-- Opcode 5 preserves the exact receipt enumeration and dead-share amount. -/
theorem vault_compiled_request_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    have selected := vault_dispatch_request_run parsed read run
    obtain ⟨effect⟩ := vault_request_commit_effect bounds selected
    exact effect.preserves inv

private theorem vault_default_one_byte_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    (short : inv.dataLen = 1) : defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys _ _ opSpl
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
    cases isSplTokenV1
    · rfl
    · simp -zeta only [↓reduceIte, short, UInt64.reduceLT]
      repeat' split
      all_goals rfl
  · simp -zeta only [↓reduceIte, short, UInt64.reduceLT]
/-- A successful one-byte callback is external to both canonical built-in programs. -/
theorem vault_one_byte_cpi_external {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {mem proposed : Ptr → UInt8} {inv : CpiInvocation}
    (env : CpiAgaveStrict progId hCpi) (short : inv.dataLen = 1)
    (run : hCpi mem inv = (0, proposed)) :
    ¬ isSystemProgInv mem inv ∧ ¬ isSplTokenV1Inv mem inv := by
  have reject := vault_default_one_byte_rejects (mem := mem) short
  have impossible (canonical : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) : False := by
    rw [env.policy.1 mem inv canonical, reject] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  exact ⟨fun system => impossible (Or.inr system), fun token => impossible (Or.inl token)⟩

/-- Newly assigned external accounts have zero magic, even when their data length is positive. -/
theorem vault_external_assign_zero_magic {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {mem proposed : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId hCpi) (short : inv.dataLen = 1)
    (run : hCpi mem inv = (0, proposed)) (member : info ∈ inv.infos)
    (before : readPubkey { mem := mem } info.ownerPtr ≠ progId)
    (after : readPubkey { mem := proposed } info.ownerPtr = progId)
    (size : 4 ≤ (memReadU64 proposed (info.lamportsPtr + 8)).toNat) :
    memReadU32 proposed info.dataPtr = 0 := by
  have canonical := vault_one_byte_cpi_external env short run
  have zero := env.assignZero mem inv proposed canonical.1 canonical.2 run
    (env.noSelf mem inv proposed run) info member before after
  have b0 := zero 0 (by omega)
  have b1 := zero 1 (by omega)
  have b2 := zero 2 (by omega)
  have b3 := zero 3 (by omega)
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at b0
  change proposed (info.dataPtr + 1) = 0 at b1
  change proposed (info.dataPtr + 2) = 0 at b2
  change proposed (info.dataPtr + 3) = 0 at b3
  simp only [memReadU32, b0, b1, b2, b3]
  rfl

/-- An owner frame and zero magic on new assignments preserve the exact vault ledger. -/
theorem vault_ledger_of_external_frame {progId vault : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat}
    (owned : ∀ k a, c.accts k = some a → a.owner = progId → 0 < a.data.size →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (assigned : ∀ k b, post.accts k = some b → b.owner = progId →
      (∃ a, c.accts k = some a ∧ a.owner = progId ∧ 0 < a.data.size) ∨
        byteArrayReadU32 b.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    constructor
    · rintro ⟨b, hb, bo, bs, bm, bv⟩
      rcases assigned k b hb bo with ⟨a, ha, ao, az⟩ | zero
      · obtain ⟨d, hd, _, data⟩ := owned k a ha ao az
        have same := Option.some.inj (hb.symm.trans hd)
        subst d
        exact ⟨a, ha, ao, data ▸ bs, data ▸ bm, data ▸ bv⟩
      · change byteArrayReadU32 b.data 0 = MAGIC_PVREC at bm
        rw [zero] at bm
        exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_PVREC) bm)
    · rintro ⟨a, ha, ao, size, magic, binding⟩
      have positive : 0 < a.data.size := by
        change a.data.size = PvRecOff.size.toNat at size
        rw [size]
        decide
      obtain ⟨b, hb, bo, data⟩ := owned k a ha ao positive
      exact ⟨b, hb, bo.trans ao, data ▸ size, data ▸ magic, data ▸ binding⟩
  obtain ⟨a, ha, ao, size, magic⟩ := inv.vaultLive
  have positive : 0 < a.data.size := by
    change a.data.size = PvOff.size.toNat at size
    rw [size]
    decide
  obtain ⟨b, hb, bo, data⟩ := owned vault a ha ao positive
  have vaultData : (post.acctOrEmpty vault).data = (c.acctOrEmpty vault).data := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb]
    exact data
  have receiptData (k : Pubkey) (hk : k ∈ keys) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, ha, ao, size, _, _⟩ := inv.receipts.sound k hk
    have positive : 0 < a.data.size := by
      change a.data.size = PvRecOff.size.toNat at size
      rw [size]
      decide
    obtain ⟨b, hb, _, data⟩ := owned k a ha ao positive
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb]
    exact data
  apply vault_ledger_of_fields receipts ⟨b, hb, bo.trans ao, data ▸ size, data ▸ magic⟩
  · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat) vaultData
  · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat) vaultData
  · intro k hk
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (receiptData k hk)
  · intro k hk
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData k hk)
  · exact inv

/-- A single external writable key cannot alter old caller-owned ledger accounts. -/
theorem vault_ledger_of_external_slot {progId vault changed : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat}
    (frame : AgaveAuto.AccountFrame c post (fun k => k = changed))
    (foreign : (c.acctOrEmpty changed).owner ≠ progId)
    (assigned : ∀ a, post.accts changed = some a → a.owner = progId →
      byteArrayReadU32 a.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  apply vault_ledger_of_external_frame
  · intro k a old owner _
    have clean : k ≠ changed := by
      intro eq
      subst k
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup old] at foreign
      exact foreign owner
    obtain ⟨b, lookup, sameOwner, sameData, _⟩ := frame.present k a clean old
    exact ⟨b, lookup, sameOwner, sameData⟩
  · intro k b lookup owner
    by_cases eq : k = changed
    · subst k
      exact Or.inr (assigned b lookup owner)
    · cases old : c.accts k with
      | none =>
        obtain ⟨_, size⟩ := frame.absent k eq old b lookup
        right
        have empty : b.data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp size
        rw [empty]
        rfl
      | some a =>
        obtain ⟨d, hd, sameOwner, sameData, _⟩ := frame.present k a eq old
        have same : b = d := Option.some.inj (lookup.symm.trans hd)
        subst d
        by_cases positive : 0 < a.data.size
        · exact Or.inl ⟨a, rfl, sameOwner.symm.trans owner, positive⟩
        · right
          have empty : a.data = ByteArray.empty :=
            ByteArray.size_eq_zero_iff.mp (by omega)
          rw [sameData, empty]
          rfl
  · exact inv

/-- A successful one-byte syscall exposes the external Agave span frame directly. -/
theorem vault_one_byte_cpi_span {progId : Pubkey} {s t : SvmState}
    {ip ap al seedPtr sl base width : UInt64}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (short : (decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).dataLen = 1)
    (safe : ∀ x, inSpan base width x → ∀ info ∈
      (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info = true →
      ¬ cpiAccountWritableByte s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info x) :
    AccMemUnchanged s t base width := by
  obtain ⟨_, _, _, proposed, callback, _⟩ := sysInvokeSignedC_ok0_elim ip ap al seedPtr sl s t run
  have canonical := vault_one_byte_cpi_external env short callback
  exact vault_cpi_span env run _ rfl canonical.2 canonical.1 safe

/-- Owned writable CPI fields read back the callback proposal, including reassigned owner bytes. -/
theorem vault_cpi_owned_header {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64) :
    readPubkey t info.ownerPtr = readPubkey { mem := CpiInvokeAuto.proposal call s } info.ownerPtr ∧
      t.readU64 (info.lamportsPtr + 8) =
        memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) := by
  constructor
  · apply readPubkey_eq_of_memEqRange ownerFit
    intro x hx
    have inside : x - info.ownerPtr < 32 := by
      rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap hx.1]
      change _ < 32
      have := hx.2
      change x.toNat < info.ownerPtr.toNat + 32 at this
      omega
    have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s) x = true := by
      apply List.any_eq_true.mpr
      refine ⟨info, member, ?_⟩
      simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
        Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains,
        Bool.true_and, ite_true, inside, decide_true, Bool.or_true]
    rw [ok.writeback x, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
    rfl
  · change t.readU64 (info.lamportsPtr + 8) =
      ({ mem := CpiInvokeAuto.proposal call s } : SvmState).readU64 (info.lamportsPtr + 8)
    apply readU64_eq_of_memEqRange lengthFit
    intro x hx
    have inside : x - (info.lamportsPtr + 8) < 8 := by
      rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap hx.1]
      change _ < 8
      have := hx.2
      change x.toNat < (info.lamportsPtr + 8).toNat + 8 at this
      omega
    have allow := cpiAddrWritable_of_owned_dataLen s.mem (CpiInvokeAuto.proposal call s)
      (call.inv s) info x member writable owned inside
    rw [ok.writeback x, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
    rfl

/-- One-byte external assignment remains zero after syscall writeback, even after growth. -/
theorem vault_one_byte_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (short : (call.inv s).dataLen = 1)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have header := vault_cpi_owned_header ok member writable owned ownerFit lengthFit
  have canonical := vault_one_byte_cpi_external env short ok.success
  have zero := env.assignZero s.mem (call.inv s) (CpiInvokeAuto.proposal call s)
    canonical.1 canonical.2 ok.success (env.noSelf _ _ _ ok.success) info member before
    (header.1.symm.trans after)
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  have newLen := lengths.1.1.2
  have growth := lengths.1.2
  have maxLen := lengths.2
  have bound : memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) ≤
      cpiWritebackDataLen info.dataLen
        (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
    rw [← newLen]
    have oldMax := lengths.1.1.1.2
    have addBound : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) ≤
        info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega)]
      exact growth
    by_cases grow : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) > info.dataLen
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_true, addBound, maxLen]
      exact UInt64.le_refl _
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_false, oldMax, ite_true]
      apply UInt64.le_iff_toNat_le.mpr
      have ng := grow
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at ng
      omega
  have bytes (j : Nat) (fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat) :
      t.mem (info.dataPtr + UInt64.ofNat j) = 0 := by
    have jFit : j < (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat := by
      rwa [header.2] at fit
    have j64 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
      change j < 2 ^ 64
      have := (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat_lt
      omega)
    have inside : info.dataPtr + UInt64.ofNat j - info.dataPtr <
        cpiWritebackDataLen info.dataLen
          (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
      have sub : info.dataPtr + UInt64.ofNat j - info.dataPtr = UInt64.ofNat j := by
        rw [UInt64.add_comm info.dataPtr, UInt64.add_sub_cancel]
      rw [sub, UInt64.lt_iff_toNat_lt, j64]
      have := UInt64.le_iff_toNat_le.mp bound
      omega
    have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s)
        (info.dataPtr + UInt64.ofNat j) = true := by
      apply List.any_eq_true.mpr
      refine ⟨info, member, ?_⟩
      simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
        Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains,
        Bool.true_and, ite_true, inside, decide_true, Bool.or_true]
    rw [ok.writeback _, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
    exact zero j jFit
  have readZero (j : Nat) : byteArrayRead
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) j = 0 := by
    by_cases fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat
    · rw [byteArrayRead_readByteArray _ _ _ _ fit]
      exact bytes j fit
    · simp [byteArrayRead, readByteArray_size, fit]
  simp only [byteArrayReadU32, readZero]
  rfl

/-- Commit a stack-only preamble and one external writable CPI account without changing the ledger. -/
theorem vault_one_byte_cpi_commit_frame {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    {keys : List Pubkey} {dead : Nat}
    (nd : b.nonDup j = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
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
    (foreign : (b.acct j).owner ≠ progId)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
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
  apply vault_ledger_of_external_slot accounts foreign
  · intro a lookup owner
    by_cases wr : metaIsWritable metas (b.key j) = true
    · have committed := commitTx_writable_at_slot c metas signers t wr
        (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nd)
      rw [committed] at lookup
      cases lookup
      have hdr := b.slot_hdr_info_of_unchanged nd
        (b.hdr_unchanged_of_inDirtyDataSlots
          (dirty := []) (prep.weaken (fun _ h => h.elim)) nd)
      have slot := b.slot_info nd
      have dataNat : info.dataLen.toNat = (b.acct j).data.size := by
        rw [dataLen, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by
          have := slot.2.1
          omega)
      have op : info.ownerPtr.toNat = (b.slotPtr j.val).toNat + 40 := by
        rw [ownerPtr]
        exact u64_add_toNat_noWrap (by
          have := slot.2.1
          change _ + 40 < 2 ^ 64
          omega)
      have lp : (info.lamportsPtr + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
        rw [lamportsPtr, u64_add_assoc]
        exact u64_add_toNat_noWrap (by
          have := slot.2.1
          change _ + 80 < 2 ^ 64
          omega)
      have dp : info.dataPtr.toNat = (b.slotPtr j.val).toNat + 88 := by
        rw [dataPtr]
        exact dataPtr_toNat_of_lt (by
          have := slot.2.1
          omega)
      have before : readPubkey s info.ownerPtr ≠ progId := by
        rw [ownerPtr]
        change accOwner s (b.slotPtr j.val) ≠ progId
        rw [hdr.2.1]
        exact foreign
      have after : readPubkey t info.ownerPtr = progId := by
        rw [ownerPtr]
        exact owner
      have zero := vault_one_byte_cpi_assigned_zero env (CpiInvokeAuto.signedCall_of_run run)
        short member writable owned (by
          rw [op]
          have := slot.2.1
          omega)
        (by
          rw [lp]
          have := slot.2.1
          omega)
        (by
          rw [dp, dataNat]
          exact slot.2.1) before after
      simpa only [readChainAcctFromSlot, dataPtr, lamportsPtr, u64_add_assoc,
        show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl,
        TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
    · have readOnly := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr wr)
      rw [readOnly] at lookup
      have oldForeign : (c.acctOrEmpty (b.key j)).owner ≠ progId := foreign
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at oldForeign
      exact (oldForeign owner).elim
  · exact inv

theorem vault_amm_exit_call_run {matcher amm pfl auth : AccountView}
    {vk : Ptr} {bump op : UInt8} {s t : SvmState}
    (room : 336 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : cpiVaultAmmExit matcher amm pfl auth vk bump op s = .ok () t) :
    ∃ (ip ap seed : Ptr) (u : SvmState), sysInvokeSignedC ip ap 3 seed 1 u = .ok 0 t := by
  unfold cpiVaultAmmExit at run
  svm_symexec run
  obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, v, call, finish⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨zero, same⟩ := SplTokenSpecs.require_ok_elim finish
  have rcZero : rc = 0 := by simpa only [beq_iff_eq] using zero
  subst rc
  subst t
  exact ⟨buf, buf + 88, seed, u, call⟩

open CpiInvokeAuto

/-- The shared AMM-exit helper has a one-byte wire and an entirely stack-only preamble. -/
theorem vault_amm_exit_wire {matcher amm pfl auth : AccountView}
    {vk : Ptr} {bump op : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : cpiVaultAmmExit matcher amm pfl auth vk bump op s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 0, 0), (auth, 0, 1)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  unfold cpiVaultAmmExit at run
  svm_symexec run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  have bg : CpiScratchBudget s 336 buf := by
    refine ⟨⟨?_, hi⟩, ?_, hbuf⟩
    · change 336 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 336 < s.stackSp.toNat
        omega)
  let L : CpiBufLayout := ⟨buf, buf + 40, buf + 88,
    [(amm, 1, 0), (pfl, 0, 0), (auth, 0, 1)], [amm, pfl, auth], buf + 264 + 56, 1⟩
  have fit : L.Fits buf s.stackSp := by
    apply CpiBufLayout.Fits.of_metasFirst
      (buf := buf) (entries := [(amm, 1, 0), (pfl, 0, 0), (auth, 0, 1)])
      (views := [amm, pfl, auth]) (groups := buf + 264 + 56) (count := 1) (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 3 + 56 * 3 ≤ s.stackSp.toNat
      omega) hi (by exact (by decide : 3 ≤ 255)) (by exact (by decide : 3 ≤ 255))
  have start : CpiScratchFrame buf s.stackSp s s₁ := by
    rw [hs₁]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have opRun : storeU8 (buf + 256) 0 op s₁ = .ok () s₂ := by
    rw [hs₂]
    rfl
  have sc2 : CpiScratchFrame buf s.stackSp s s₂ :=
    start.step_storeU8 (by
      rw [u64_add_0, bg.off_toNat (k := 256) (by decide)]
      constructor
      · omega
      · change buf.toNat + 256 + 1 ≤ s.stackSp.toNat
        omega) opRun
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_1 hwriteMeta_2
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_1 hwriteAccountInfo_2
  have metas : writeMetasList (buf + 40) L.entries s₂ = .ok () s₅ := by
    simp only [L, writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₃, hwriteMeta, (), s₄, hwriteMeta_1, (), s₅, hwriteMeta_2, True.intro, rfl⟩
  have infos : writeInfosList (buf + 88) L.views s₅ = .ok () s₈ := by
    simp only [L, writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₆, hwriteAccountInfo, (), s₇, hwriteAccountInfo_1,
      (), s₈, hwriteAccountInfo_2, True.intro, rfl⟩
  obtain ⟨wire, _, sc9, _⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 256)
    (kM := 40) (kI := 88) matcher ⟨buf + 256, 1⟩ fit sc2 windows rfl rfl rfl rfl rfl
    (by decide) (by decide) (by exact (by decide : 40 + 16 * 3 ≤ 256))
    (by exact (by decide : 88 + 56 * 3 ≤ 256)) metas infos hwriteInstruction
  have sb : (buf + 264).toNat = buf.toNat + 264 :=
    u64_add_toNat_noWrap (by
      change buf.toNat + 264 < 2 ^ 64
      have := s.stackSp.toNat_lt
      omega)
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 264) TAG_PV_AUTH vk bump s₉ u seed
      (by rw [sb]
          have := s.stackSp.toNat_lt
          omega) seeds
  subst seed
  have traceEq : u.cpiTrace = s₉.cpiTrace := by
    cases seeds
    rfl
  have privEq : u.callerSlotPrivileges = s₉.callerSlotPrivileges := by
    cases seeds
    rfl
  have scU : CpiScratchFrame buf s.stackSp s u := by
    apply sc9.stepSpan (p := buf + 264) (w := 72) (by
      rw [sb]
      omega)
      spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {w : Nat} (endBound : p.toNat + w ≤ (buf + 264).toNat) :
      ∀ x, inSpanNat p w x → ¬ inSpanNat (buf + 264) 72 x := by
    intro x hx hy
    exact Nat.not_lt_of_ge (Nat.le_trans endBound hy.1) hx.2
  have metas9 : MetasReady s₉ L.metasPtr L.entries := by
    refine ⟨Nat.le_trans fit.metasBounds.2 hi, ?_⟩
    have hdr := IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
    have eq := wire.metas
    change decodeCpiMetas s₉.mem (s₉.readU64 (buf + 8)) (s₉.readU64 (buf + 16)).toNat = _ at eq
    rw [hdr.2.2.1, hdr.2.2.2.1] at eq
    exact eq
  have infos9 : InfosReady s s₉ L.infosPtr L.views := ⟨wire.infosEnd, wire.infos⟩
  have hdr9 := IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
  have metasU := metas9.preserve outside (safe (by
    change (buf + 40).toNat + 16 * 3 ≤ (buf + 264).toNat
    rw [bg.off_toNat (k := 40) (by decide), sb]
    change buf.toNat + 40 + 16 * 3 ≤ buf.toNat + 264
    omega))
  have infosU := infos9.preserve outside (safe (by
    change (buf + 88).toNat + 56 * 3 ≤ (buf + 264).toNat
    rw [bg.off_toNat (k := 88) (by decide), sb]
    change buf.toNat + 88 + 56 * 3 ≤ buf.toNat + 264
    omega))
  have hdrU := hdr9.preserve outside (safe (by
    change buf.toNat + 40 ≤ (buf + 264).toNat
    rw [sb]
    omega))
  exact ⟨buf, u, CpiInvokeSpec.of_slices (L := L) scU metasU infosU hdrU,
    signedCall_of_checked tail, scU⟩

/-- The AMM-exit wire gives writable access only to its first account-info record. -/
theorem vault_amm_exit_only_writable {s u : SvmState} {call : CpiCallArgs}
    {matcher amm pfl auth : AccountView} {slice : LeanSVM.ByteSlice}
    (wire : CpiInvokeSpec s u call matcher slice
      [(amm, 1, 0), (pfl, 0, 0), (auth, 0, 1)] [amm, pfl, auth])
    (pflKey : accKey u pfl ≠ accKey u amm) (authKey : accKey u auth ≠ accKey u amm) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr amm := by
  intro info member writable
  rw [wire.infos] at member
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    unfold cpiMetaAllowsWrite at writable
    split at writable
    · cases writable
    · rw [wire.metas] at writable
      simp only [expectedCpiMetasList, expectedCpiMeta, List.any_cons, List.any_nil,
        show ((1 : UInt8) != 0) = true from rfl, bne_self_eq_false,
        Bool.false_and, Bool.or_false, Bool.true_and, expectedCpiInfo] at writable
      first
      | exact pflKey ((memEq32_iff_memReadPubkey ..).mp writable)
      | exact authKey ((memEq32_iff_memReadPubkey ..).mp writable)

/-- The shared AMM-exit CPI helper preserves the exact ledger after any stack-only handler prefix. -/
theorem vault_amm_exit_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 5)
    {s t : SvmState} {vk : Ptr} {bump op : UInt8} {keys : List Pubkey} {dead : Nat}
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr 4) = accKey s (b.slotPtr 3))
    (run : cpiVaultAmmExit (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 1) (b.slotPtr 2)
      vk bump op s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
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
  have callPrep : MemStackOr s u (fun _ => False) := by
    intro x outside
    apply wire.above x
    have bound : STACK_MEM_HI.toNat ≤ x.toNat :=
      Nat.le_of_not_gt (fun h => outside (Or.inl h))
    omega
  have fullPrep : MemStackOr b.sPre u (fun _ => False) :=
    (prep.trans callPrep).weaken (fun _ h => h.elim id id)
  have hdrU (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (fullPrep.weaken (fun _ h => h.elim)) (nd i))
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have idx : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[0]? =
        some (expectedCpiMeta (b.slotPtr 4) 1 0) := by
    rw [wire.metas]
    rfl
  obtain ⟨info, found, rights⟩ := resolveMeta ok.privileges idx
  have resolved := wire.metaInfo 0
  change cpiMetaInfo u.mem _ 0 =
    resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s (buf + 88)
      [b.slotPtr 4, b.slotPtr 1, b.slotPtr 2]) (accKey u (b.slotPtr 4)) at resolved
  simp only [resolveKey, expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo,
    accKey, memReadPubkey_eq_readPubkey, beq_self_eq_true] at resolved
  have same : info = expectedCpiInfo s (buf + 88) (b.slotPtr 4) :=
    Option.some.inj (found.symm.trans resolved)
  subst info
  have callee : memEq32 u.mem (AccountView.ownerPtr (b.slotPtr 4))
      (call.inv u).progKeyPtr = true :=
    wire.owned_of_accOwner hi (window 4) (window 3) owned
  have envU : CpiAgaveStrict progId u.cpiHandler := scratch.handler ▸ env
  have foreign : (b.acct 4).owner ≠ progId := by
    have external := envU.noSelf _ _ _ ok.success
    have target := wire.programKey_window (window 3) hi
    change readPubkey u _ ≠ progId at external
    rw [memReadPubkey_eq_readPubkey] at target
    have key3 : accKey s (b.slotPtr 3) = b.key 3 := (hdr 3).1
    rw [target, key3] at external
    have owner4 : accOwner s (b.slotPtr 4) = (b.acct 4).owner := (hdr 4).2.1
    rw [← owner4, owned, key3]
    exact external
  apply vault_one_byte_cpi_commit_frame b 4 (nd 4) fullPrep envU ok.run wire.dataLen
    rights.member (rights.writeAllowed rfl) callee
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
    exact Nat.le_trans (by
      have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      rw [u64_add_toNat_noWrap (by
        change (buf + 88).toNat + 16 < 2 ^ 64
        omega)]
      change (buf + 88).toNat + 16 + 8 ≤ (buf + 88).toNat + 56 * 3
      omega) bound
  · rfl
  · rfl
  · rfl
  · exact (hdr 4).2.2.1
  · exact foreign
  · exact inv

private theorem vault_amm_exit_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {vault receipt owner pfl perc : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (n, vault, slice, pid) (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor1 : AccountView.nextCursor vault (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok receipt (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor2 : AccountView.nextCursor receipt (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok owner (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor3 : AccountView.nextCursor owner (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok pfl (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor4 : AccountView.nextCursor pfl (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok perc (serializeTxWithCpi c metas signers ix progId hCpi))
    (count : 5 ≤ n.toNat)
    (markers : ∀ a ∈ [vault, receipt, owner, pfl, perc],
      (serializeTxWithCpi c metas signers ix progId hCpi).readU8 a = ABI.nonDupMarker) :
    ∃ b : TxSlotBundle c metas signers ix progId 5,
      (∀ i, b.nonDup i = true) ∧ vault = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧
      owner = b.slotPtr 2 ∧ pfl = b.slotPtr 3 ∧ perc = b.slotPtr 4 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 5 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
    exact count
  have c1 := valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)
  have c2 := valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)
  have c3 := valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)
  have c4 := valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)
  rw [c1] at cursor1
  cases cursor1
  rw [c2] at cursor2
  cases cursor2
  rw [c3] at cursor3
  cases cursor3
  rw [c4] at cursor4
  cases cursor4
  let b : TxSlotBundle c metas signers ix progId 5 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases cases with eq | eq | eq | eq | eq
      all_goals simp only [eq]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp
      · simp
      · simp }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Successful opcode 7 reaches the shared external CPI commit bridge. -/
theorem vault_amm_exit_request_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleRequestVaultAmmExit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have room : 8 ≤ (serializeTxWithCpi c metas signers ix progId hCpi).stackSp.toNat := by
    change 8 ≤ STACK_MEM_HI.toNat
    decide
  let initial := serializeTxWithCpi c metas signers ix progId hCpi
  unfold handleRequestVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  have markers : ∀ a ∈ [vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx],
      initial.readU8 a = ABI.nonDupMarker := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hreq_1
    · exact hreq_2
    · exact hreq_3
    · exact hreq_4
    · exact hreq_5
  obtain ⟨b, nd, rfl, rfl, rfl, rfl, rfl, rfl⟩ := vault_amm_exit_bundle bounds hparse
    hcursor hcursor_1 hcursor_2 hcursor_3 (UInt64.le_iff_toNat_le.mp hreq) markers
  have mdMeta := MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
  have handler : s₁.cpiHandler = hCpi := mdMeta.2.2.2.2.2.2.2
  have pre : MemStackOr b.sPre s₁ (fun _ => False) := hframe.to_memStackOr (Nat.le_refl _)
  apply vault_amm_exit_commit_preserves b nd pre (handler ▸ env) (run := run) (inv := inv)
  · have stackLower := hstack.1
    change STACK_MEM_HI.toNat - 8 ≤ s₁.stackSp.toNat at stackLower
    have lo : 345 ≤ STACK_MEM_HI.toNat := by decide
    omega
  · exact Nat.le_trans hstack.2 (Nat.le_refl _)
  · have h4 := b.slot_info (nd 4)
    have h3 := b.slot_info (nd 3)
    change accOwner s₁ (b.slotPtr 4) = accKey s₁ (b.slotPtr 3)
    have hdr (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
      (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (pre.weaken (fun _ h => h.elim)) (nd i))
    have owner4 : accOwner s₁ (b.slotPtr 4) = (b.acct 4).owner := (hdr 4).2.1
    have key3 : accKey s₁ (b.slotPtr 3) = b.key 3 := (hdr 3).1
    rw [owner4, key3]
    have own := hreq_15.trans hreq_9.symm
    simp only [serializeTxWithCpi_readPubkey] at own
    change accOwner b.sPre (b.slotPtr 4) = accKey b.sPre (b.slotPtr 3) at own
    have initialOwner : accOwner b.sPre (b.slotPtr 4) = (b.acct 4).owner := h4.2.2.2.2.1
    have initialKey : accKey b.sPre (b.slotPtr 3) = b.key 3 := h3.2.2.2.1
    exact initialOwner.symm.trans (own.trans initialKey)

/-- Successful opcode 8 reaches the shared external CPI commit bridge. -/
theorem vault_amm_exit_cancel_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleCancelVaultAmmExit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have room : 8 ≤ (serializeTxWithCpi c metas signers ix progId hCpi).stackSp.toNat := by
    change 8 ≤ STACK_MEM_HI.toNat
    decide
  let initial := serializeTxWithCpi c metas signers ix progId hCpi
  unfold handleCancelVaultAmmExit at run
  svm_symexec +split run using [checkPvVault, PercolatorVault.requireNonDup]
  all_goals
    have markers : ∀ a ∈ [vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx],
        initial.readU8 a = ABI.nonDupMarker := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact hreq_1
      · exact hreq_2
      · exact hreq_3
      · exact hreq_4
      · exact hreq_5
    obtain ⟨b, nd, rfl, rfl, rfl, rfl, rfl, rfl⟩ := vault_amm_exit_bundle bounds hparse
      hcursor hcursor_1 hcursor_2 hcursor_3 (UInt64.le_iff_toNat_le.mp hreq) markers
  · have pre : MemStackOr b.sPre initial
        (fun _ => False) := fun _ _ => rfl
    apply vault_amm_exit_commit_preserves b nd pre env (run := run) (inv := inv)
    · exact (by decide : 337 ≤ STACK_MEM_HI.toNat)
    · exact Nat.le_refl _
    · exact hreq_15.trans hreq_9.symm
  · have mdMeta := MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
    have handler : s₁.cpiHandler = hCpi := mdMeta.2.2.2.2.2.2.2
    have pre : MemStackOr b.sPre s₁ (fun _ => False) := hframe.to_memStackOr (Nat.le_refl _)
    apply vault_amm_exit_commit_preserves b nd pre (handler ▸ env) (run := run) (inv := inv)
    · have stackLower := hstack.1
      change STACK_MEM_HI.toNat - 8 ≤ s₁.stackSp.toNat at stackLower
      have lo : 345 ≤ STACK_MEM_HI.toNat := by decide
      omega
    · exact Nat.le_trans hstack.2 (Nat.le_refl _)
    · have h4 := b.slot_info (nd 4)
      have h3 := b.slot_info (nd 3)
      change accOwner s₁ (b.slotPtr 4) = accKey s₁ (b.slotPtr 3)
      have hdr (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
        (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (pre.weaken (fun _ h => h.elim)) (nd i))
      have owner4 : accOwner s₁ (b.slotPtr 4) = (b.acct 4).owner := (hdr 4).2.1
      have key3 : accKey s₁ (b.slotPtr 3) = b.key 3 := (hdr 3).1
      rw [owner4, key3]
      have own := hreq_15.trans hreq_9.symm
      simp only [serializeTxWithCpi_readPubkey] at own
      change accOwner b.sPre (b.slotPtr 4) = accKey b.sPre (b.slotPtr 3) at own
      have initialOwner : accOwner b.sPre (b.slotPtr 4) = (b.acct 4).owner := h4.2.2.2.2.1
      have initialKey : accKey b.sPre (b.slotPtr 3) = b.key 3 := h3.2.2.2.1
      exact initialOwner.symm.trans (own.trans initialKey)

/-- Opcode 7 preserves the exact vault receipt enumeration and dead-share amount. -/
theorem vault_compiled_amm_exit_request_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 7)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    have selected := vault_dispatch_request_amm_exit_run parsed read run
    exact vault_amm_exit_request_commit_preserves bounds env selected inv

/-- Opcode 8 preserves the exact vault receipt enumeration and dead-share amount. -/
theorem vault_compiled_amm_exit_cancel_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 8)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    have selected := vault_dispatch_cancel_amm_exit_run parsed read run
    exact vault_amm_exit_cancel_commit_preserves bounds env selected inv

/-- Both queue opcodes and invalid instructions retain the exact keys and dead shares. -/
theorem vault_compiled_queue_or_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨
      9 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rcases opcode with short | request | cancel | unsupported
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
  · by_cases short : ix.size = 0
    · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
    · exact ⟨keys, dead, vault_compiled_request_preserves bounds (by omega) request inv, Or.inr rfl⟩
  · exact vault_compiled_cancel_or_invalid_preserves_share_ledger bounds (Or.inr (Or.inl cancel)) inv
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inr unsupported) inv

open LeanSVM.CPI LeanSVM.Verify.DoStep

private def vault_matcher_cpi (percProg vaultPfl vaultAuthPda mc : AccountView)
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

theorem vault_matcher_wire {matcher amm pfl auth : AccountView}
    {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : vault_matcher_cpi matcher amm pfl auth vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 0, 1), (auth, 0, 0)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  unfold vault_matcher_cpi at run
  svm_symexec run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  have bg : CpiScratchBudget s 336 buf := by
    refine ⟨⟨?_, hi⟩, ?_, hbuf⟩
    · change 336 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 336 < s.stackSp.toNat
        omega)
  let L : CpiBufLayout := ⟨buf, buf + 40, buf + 88,
    [(amm, 1, 0), (pfl, 0, 1), (auth, 0, 0)], [amm, pfl, auth], buf + 264 + 56, 1⟩
  have fit : L.Fits buf s.stackSp := by
    apply CpiBufLayout.Fits.of_metasFirst
      (buf := buf) (entries := [(amm, 1, 0), (pfl, 0, 1), (auth, 0, 0)])
      (views := [amm, pfl, auth]) (groups := buf + 264 + 56) (count := 1) (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 3 + 56 * 3 ≤ s.stackSp.toNat
      omega) hi (by exact (by decide : 3 ≤ 255)) (by exact (by decide : 3 ≤ 255))
  have start : CpiScratchFrame buf s.stackSp s s₁ := by
    rw [hs₁]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have opRun : storeU8 (buf + 256) 0 IxOp.setPortfolioMatcher s₁ = .ok () s₂ := by
    rw [hs₂]
    rfl
  have sc2 : CpiScratchFrame buf s.stackSp s s₂ :=
    start.step_storeU8 (by
      rw [u64_add_0, bg.off_toNat (k := 256) (by decide)]
      constructor
      · omega
      · change buf.toNat + 256 + 1 ≤ s.stackSp.toNat
        omega) opRun
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_1 hwriteMeta_2
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_1 hwriteAccountInfo_2
  have metas : writeMetasList (buf + 40) L.entries s₂ = .ok () s₅ := by
    simp only [L, writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₃, hwriteMeta, (), s₄, hwriteMeta_1, (), s₅, hwriteMeta_2, True.intro, rfl⟩
  have infos : writeInfosList (buf + 88) L.views s₅ = .ok () s₈ := by
    simp only [L, writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₆, hwriteAccountInfo, (), s₇, hwriteAccountInfo_1,
      (), s₈, hwriteAccountInfo_2, True.intro, rfl⟩
  obtain ⟨wire, _, sc9, _⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 256)
    (kM := 40) (kI := 88) matcher ⟨buf + 256, 1⟩ fit sc2 windows rfl rfl rfl rfl rfl
    (by decide) (by decide) (by exact (by decide : 40 + 16 * 3 ≤ 256))
    (by exact (by decide : 88 + 56 * 3 ≤ 256)) metas infos hwriteInstruction
  have sb : (buf + 264).toNat = buf.toNat + 264 :=
    u64_add_toNat_noWrap (by
      change buf.toNat + 264 < 2 ^ 64
      have := s.stackSp.toNat_lt
      omega)
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 264) TAG_PV_AUTH vk bump s₉ u seed
      (by rw [sb]
          have := s.stackSp.toNat_lt
          omega) seeds
  subst seed
  have traceEq : u.cpiTrace = s₉.cpiTrace := by
    cases seeds
    rfl
  have privEq : u.callerSlotPrivileges = s₉.callerSlotPrivileges := by
    cases seeds
    rfl
  have scU : CpiScratchFrame buf s.stackSp s u := by
    apply sc9.stepSpan (p := buf + 264) (w := 72) (by
      rw [sb]
      omega)
      spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {w : Nat} (endBound : p.toNat + w ≤ (buf + 264).toNat) :
      ∀ x, inSpanNat p w x → ¬ inSpanNat (buf + 264) 72 x := by
    intro x hx hy
    exact Nat.not_lt_of_ge (Nat.le_trans endBound hy.1) hx.2
  have metas9 : MetasReady s₉ L.metasPtr L.entries := by
    refine ⟨Nat.le_trans fit.metasBounds.2 hi, ?_⟩
    have hdr := IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
    have eq := wire.metas
    change decodeCpiMetas s₉.mem (s₉.readU64 (buf + 8)) (s₉.readU64 (buf + 16)).toNat = _ at eq
    rw [hdr.2.2.1, hdr.2.2.2.1] at eq
    exact eq
  have infos9 : InfosReady s s₉ L.infosPtr L.views := ⟨wire.infosEnd, wire.infos⟩
  have hdr9 := IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
  have metasU := metas9.preserve outside (safe (by
    change (buf + 40).toNat + 16 * 3 ≤ (buf + 264).toNat
    rw [bg.off_toNat (k := 40) (by decide), sb]
    change buf.toNat + 40 + 16 * 3 ≤ buf.toNat + 264
    omega))
  have infosU := infos9.preserve outside (safe (by
    change (buf + 88).toNat + 56 * 3 ≤ (buf + 264).toNat
    rw [bg.off_toNat (k := 88) (by decide), sb]
    change buf.toNat + 88 + 56 * 3 ≤ buf.toNat + 264
    omega))
  have hdrU := hdr9.preserve outside (safe (by
    change buf.toNat + 40 ≤ (buf + 264).toNat
    rw [sb]
    omega))
  exact ⟨buf, u, CpiInvokeSpec.of_slices (L := L) scU metasU infosU hdrU,
    signedCall_of_checked tail, scU⟩

theorem vault_matcher_only_writable {s u : SvmState} {call : CpiCallArgs}
    {matcher amm pfl auth : AccountView} {slice : LeanSVM.ByteSlice}
    (wire : CpiInvokeSpec s u call matcher slice
      [(amm, 1, 0), (pfl, 0, 1), (auth, 0, 0)] [amm, pfl, auth])
    (pflKey : accKey u pfl ≠ accKey u amm) (authKey : accKey u auth ≠ accKey u amm) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr amm := by
  intro info member writable
  rw [wire.infos] at member
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    unfold cpiMetaAllowsWrite at writable
    split at writable
    · cases writable
    · rw [wire.metas] at writable
      simp only [expectedCpiMetasList, expectedCpiMeta, List.any_cons, List.any_nil,
        show ((1 : UInt8) != 0) = true from rfl, bne_self_eq_false,
        Bool.false_and, Bool.or_false, Bool.true_and, expectedCpiInfo] at writable
      first
      | exact pflKey ((memEq32_iff_memReadPubkey ..).mp writable)
      | exact authKey ((memEq32_iff_memReadPubkey ..).mp writable)

theorem vault_matcher_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 6)
    {s t : SvmState} {vk : Ptr} {bump : UInt8} {keys : List Pubkey} {dead : Nat}
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr 2) = accKey s (b.slotPtr 4))
    (run : vault_matcher_cpi (b.slotPtr 4) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 5)
      vk bump s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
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
  have callPrep : MemStackOr s u (fun _ => False) := by
    intro x outside
    apply wire.above x
    have bound : STACK_MEM_HI.toNat ≤ x.toNat :=
      Nat.le_of_not_gt (fun h => outside (Or.inl h))
    omega
  have fullPrep : MemStackOr b.sPre u (fun _ => False) :=
    (prep.trans callPrep).weaken (fun _ h => h.elim id id)
  have hdrU (i : Fin 6) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (fullPrep.weaken (fun _ h => h.elim)) (nd i))
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have idx : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[0]? =
        some (expectedCpiMeta (b.slotPtr 2) 1 0) := by
    rw [wire.metas]
    rfl
  obtain ⟨info, found, rights⟩ := resolveMeta ok.privileges idx
  have resolved := wire.metaInfo 0
  change cpiMetaInfo u.mem _ 0 =
    resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s (buf + 88)
      [b.slotPtr 2, b.slotPtr 3, b.slotPtr 5]) (accKey u (b.slotPtr 2)) at resolved
  simp only [resolveKey, expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo,
    accKey, memReadPubkey_eq_readPubkey, beq_self_eq_true] at resolved
  have same : info = expectedCpiInfo s (buf + 88) (b.slotPtr 2) :=
    Option.some.inj (found.symm.trans resolved)
  subst info
  have callee : memEq32 u.mem (AccountView.ownerPtr (b.slotPtr 2))
      (call.inv u).progKeyPtr = true :=
    wire.owned_of_accOwner hi (window 2) (window 4) owned
  have envU : CpiAgaveStrict progId u.cpiHandler := scratch.handler ▸ env
  have foreign : (b.acct 2).owner ≠ progId := by
    have external := envU.noSelf _ _ _ ok.success
    have target := wire.programKey_window (window 4) hi
    change readPubkey u _ ≠ progId at external
    rw [memReadPubkey_eq_readPubkey] at target
    have key3 : accKey s (b.slotPtr 4) = b.key 4 := (hdr 4).1
    rw [target, key3] at external
    have owner4 : accOwner s (b.slotPtr 2) = (b.acct 2).owner := (hdr 2).2.1
    rw [← owner4, owned, key3]
    exact external
  apply vault_one_byte_cpi_commit_frame b 2 (nd 2) fullPrep envU ok.run wire.dataLen
    rights.member (rights.writeAllowed rfl) callee
  · apply vault_matcher_only_writable wire
    · have k1 : accKey u (b.slotPtr 3) = b.key 3 := (hdrU 3).1
      have k4 : accKey u (b.slotPtr 2) = b.key 2 := (hdrU 2).1
      rw [k1, k4]
      exact b.key_ne (by decide) (nd 3) (nd 2)
    · have k2 : accKey u (b.slotPtr 5) = b.key 5 := (hdrU 5).1
      have k4 : accKey u (b.slotPtr 2) = b.key 2 := (hdrU 2).1
      rw [k2, k4]
      exact b.key_ne (by decide) (nd 5) (nd 2)
  · have bound := wire.infosEnd
    change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at bound
    exact Nat.le_trans (by
      have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      rw [u64_add_toNat_noWrap (by
        change (buf + 88).toNat + 16 < 2 ^ 64
        omega)]
      change (buf + 88).toNat + 16 + 8 ≤ (buf + 88).toNat + 56 * 3
      omega) bound
  · rfl
  · rfl
  · rfl
  · exact (hdr 2).2.2.1
  · exact foreign
  · exact inv

private theorem vault_matcher_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {vault receipt owner pfl perc mc : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (n, vault, slice, pid) (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor1 : AccountView.nextCursor vault (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok receipt (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor2 : AccountView.nextCursor receipt (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok owner (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor3 : AccountView.nextCursor owner (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok pfl (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor4 : AccountView.nextCursor pfl (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok perc (serializeTxWithCpi c metas signers ix progId hCpi))
    (cursor5 : AccountView.nextCursor perc (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok mc (serializeTxWithCpi c metas signers ix progId hCpi))
    (count : 6 ≤ n.toNat)
    (markers : ∀ a ∈ [vault, receipt, owner, pfl, perc, mc],
      (serializeTxWithCpi c metas signers ix progId hCpi).readU8 a = ABI.nonDupMarker) :
    ∃ b : TxSlotBundle c metas signers ix progId 6,
      (∀ i, b.nonDup i = true) ∧ vault = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧
      owner = b.slotPtr 2 ∧ pfl = b.slotPtr 3 ∧ perc = b.slotPtr 4 ∧ mc = b.slotPtr 5 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 6 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
    exact count
  have c1 := valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)
  have c2 := valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)
  have c3 := valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)
  have c4 := valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)
  have c5 := valid.nextCursor_at (by omega : 4 < (txAccSpecs c metas signers).length)
  rw [c1] at cursor1
  cases cursor1
  rw [c2] at cursor2
  cases cursor2
  rw [c3] at cursor3
  cases cursor3
  rw [c4] at cursor4
  cases cursor4
  rw [c5] at cursor5
  cases cursor5
  let b : TxSlotBundle c metas signers ix progId 6 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq
      all_goals simp only [eq]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp
      · simp
      · simp
      · simp }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


private theorem vault_subset_pure (vData markets : Ptr) (count i n : UInt64) :
    PureM (checkSubsetMarketsLoop vData markets count i n) := by
  induction i using checkSubsetMarketsLoop.induct (mcCount := n) with
  | case1 i hi ih =>
    rw [checkSubsetMarketsLoop, dite_eq_left hi]
    exact .bind (.loadU64 _ _) fun _ =>
      .bind (Percolator.Verify.TypedVaultAmmRewards.pure_checkPvMarketAllowedLoop _ _ _ _) fun _ => ih
  | case2 i hi =>
    rw [checkSubsetMarketsLoop, dite_eq_right hi]
    exact PureM.pure _

private theorem vault_no_custom_pure (d : Ptr) (i n : UInt64) :
    PureM (checkAmmNoCustomFeedLoop d i n) := by
  induction i using checkAmmNoCustomFeedLoop.induct d n with
  | case1 i hi ih =>
    rw [checkAmmNoCustomFeedLoop, dite_eq_left hi]
    exact .bind (.loadU8 _ _) fun _ => .bind (.loadU64 _ _) fun _ =>
      .bind (.loadU64 _ _) fun _ => .bind (.require _ _) fun _ => ih
  | case2 i hi =>
    rw [checkAmmNoCustomFeedLoop, dite_eq_right hi]
    exact PureM.pure _

private theorem vault_matcher_handler_commit_preserves {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (run : handleSetVaultMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  unfold handleSetVaultMatcher at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  obtain ⟨⟨⟩, _, run⟩ := (do_bind_pure_ok_iff (vault_subset_pure _ _ _ _ _) ..).mp run
  obtain ⟨⟨⟩, _, run⟩ := (do_bind_pure_ok_iff (vault_no_custom_pure _ _ _) ..).mp run
  svm_peel_ext_all run
  change vault_matcher_cpi percProg vaultPfl vaultAuthPda mc vault.keyPtr
    ((serializeTxWithCpi c metas signers ix caller hCpi).readU8 (vault.dataPtr + PvOff.pdaBump))
    (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t at run
  have markers : ∀ a ∈ [vault, payer, vaultPfl, vaultAuthPda, percProg, mc],
      (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreq_1
    · exact hreq_2
    · exact hreq_3
    · exact hreq_4
    · exact hreq_5
    · exact hreq_6
  obtain ⟨b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := vault_matcher_bundle bounds hparse
    hcursor hcursor_1 hcursor_2 hcursor_3 hcursor_4 (UInt64.le_iff_toNat_le.mp hreq) markers
  apply vault_matcher_commit_preserves b (s := serializeTxWithCpi c metas signers ix caller hCpi)
    nd (by intro x _
           rfl) env
    (by change 337 ≤ STACK_MEM_HI.toNat
        decide) (Nat.le_refl _) (run := run) (inv := inv)
  exact hreq_14



/-- Opcode 1 retains the same receipt keys and exact dead shares through Core opcode 22. -/
theorem vault_compiled_set_matcher_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    exact vault_matcher_handler_commit_preserves bounds env (vault_dispatch_set_matcher_run parsed read run) inv

private theorem vault_cpi_committed_assigned_zero {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo} {dirty : List Nat}
    (nd : b.nonDup j = true) (prep : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t) (short : (call.inv s).dataLen = 1)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId) :
    ∀ a, (commitTx c metas signers t).accts (b.key j) = some a → a.owner = progId →
      byteArrayReadU32 a.data 0 = 0 := by
  intro a lookup owner
  by_cases wr : metaIsWritable metas (b.key j) = true
  · have committed := commitTx_writable_at_slot c metas signers t wr
      (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nd)
    rw [committed] at lookup
    cases lookup
    have hdr := b.slot_hdr_info_of_unchanged nd
      (b.hdr_unchanged_of_inDirtyDataSlots
        prep nd)
    have slot := b.slot_info nd
    have dataNat : info.dataLen.toNat = (b.acct j).data.size := by
      rw [dataLen, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by
        have := slot.2.1
        omega)
    have op : info.ownerPtr.toNat = (b.slotPtr j.val).toNat + 40 := by
      rw [ownerPtr]
      exact u64_add_toNat_noWrap (by
        have := slot.2.1
        change _ + 40 < 2 ^ 64
        omega)
    have lp : (info.lamportsPtr + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
      rw [lamportsPtr, u64_add_assoc]
      exact u64_add_toNat_noWrap (by
        have := slot.2.1
        change _ + 80 < 2 ^ 64
        omega)
    have dp : info.dataPtr.toNat = (b.slotPtr j.val).toNat + 88 := by
      rw [dataPtr]
      exact dataPtr_toNat_of_lt (by
        have := slot.2.1
        omega)
    have before : readPubkey s info.ownerPtr ≠ progId := by
      rw [ownerPtr]
      change accOwner s (b.slotPtr j.val) ≠ progId
      rw [hdr.2.1]
      exact foreign
    have after : readPubkey t info.ownerPtr = progId := by
      rw [ownerPtr]
      exact owner
    have zero := vault_one_byte_cpi_assigned_zero env (CpiInvokeAuto.signedCall_of_run run)
      short member writable owned (by
        rw [op]
        have := slot.2.1
        omega)
      (by
        rw [lp]
        have := slot.2.1
        omega)
      (by
        rw [dp, dataNat]
        exact slot.2.1) before after
    simpa only [readChainAcctFromSlot, dataPtr, lamportsPtr, u64_add_assoc,
      show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl,
      TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
  · have readOnly := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr wr)
    rw [readOnly] at lookup
    have oldForeign : (c.acctOrEmpty (b.key j)).owner ≠ progId := foreign
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at oldForeign
    exact (oldForeign owner).elim

private def vault_init_fill (vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg : AccountView)
    (pdaBump nAllowed8 : UInt8) (lockupSlots depositCap minDeposit withdrawDelaySlots : UInt64)
    (markets : Ptr) : SolanaM Unit := do
  let nAllowed := nAllowed8.toUInt64
  let vData := AccountView.dataPtr vault
  zeroWords vData 0 (PvOff.size >>> 3)
  storeU32 vData PvOff.magic MAGIC_PVAULT
  storeU8  vData PvOff.pdaBump pdaBump
  storeU8  vData PvOff.allowedCount nAllowed8
  pubkeyCopy (vData + PvOff.percProg)           (AccountView.keyPtr percProg)
  pubkeyCopy (vData + PvOff.dex)                (AccountView.keyPtr dex)
  pubkeyCopy (vData + PvOff.vaultPortfolio)     (AccountView.keyPtr vaultPfl)
  pubkeyCopy (vData + PvOff.vaultFeeTok)        (AccountView.keyPtr vaultFeeTok)
  pubkeyCopy (vData + PvOff.allowedMatcherProg) (AccountView.keyPtr allowedMatcherProg)
  storeU64 vData PvOff.lockupSlots lockupSlots
  storeU64 vData PvOff.depositCap  depositCap
  storeU64 vData PvOff.minDeposit  minDeposit
  storeU64 vData PvOff.withdrawDelaySlots withdrawDelaySlots
  copyPvMarketsLoop (vData + PvOff.allowedMarkets) markets 0 nAllowed

theorem vault_init_wire {matcher amm pfl auth : AccountView}
    {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : cpiInitPvPortfolio matcher amm pfl auth vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 1, 0), (auth, 0, 1)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  unfold cpiInitPvPortfolio at run
  svm_symexec run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  have bg : CpiScratchBudget s 336 buf := by
    refine ⟨⟨?_, hi⟩, ?_, hbuf⟩
    · change 336 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 336 < s.stackSp.toNat
        omega)
  let L : CpiBufLayout := ⟨buf, buf + 40, buf + 88,
    [(amm, 1, 0), (pfl, 1, 0), (auth, 0, 1)], [amm, pfl, auth], buf + 264 + 56, 1⟩
  have fit : L.Fits buf s.stackSp := by
    apply CpiBufLayout.Fits.of_metasFirst
      (buf := buf) (entries := [(amm, 1, 0), (pfl, 1, 0), (auth, 0, 1)])
      (views := [amm, pfl, auth]) (groups := buf + 264 + 56) (count := 1) (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 3 + 56 * 3 ≤ s.stackSp.toNat
      omega) hi (by exact (by decide : 3 ≤ 255)) (by exact (by decide : 3 ≤ 255))
  have start : CpiScratchFrame buf s.stackSp s s₁ := by
    rw [hs₁]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have opRun : storeU8 (buf + 256) 0 IxOp.initPortfolio s₁ = .ok () s₂ := by
    rw [hs₂]
    rfl
  have sc2 : CpiScratchFrame buf s.stackSp s s₂ :=
    start.step_storeU8 (by
      rw [u64_add_0, bg.off_toNat (k := 256) (by decide)]
      constructor
      · omega
      · change buf.toNat + 256 + 1 ≤ s.stackSp.toNat
        omega) opRun
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_1 hwriteMeta_2
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_1 hwriteAccountInfo_2
  have metas : writeMetasList (buf + 40) L.entries s₂ = .ok () s₅ := by
    simp only [L, writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₃, hwriteMeta, (), s₄, hwriteMeta_1, (), s₅, hwriteMeta_2, True.intro, rfl⟩
  have infos : writeInfosList (buf + 88) L.views s₅ = .ok () s₈ := by
    simp only [L, writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₆, hwriteAccountInfo, (), s₇, hwriteAccountInfo_1,
      (), s₈, hwriteAccountInfo_2, True.intro, rfl⟩
  obtain ⟨wire, _, sc9, _⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 256)
    (kM := 40) (kI := 88) matcher ⟨buf + 256, 1⟩ fit sc2 windows rfl rfl rfl rfl rfl
    (by decide) (by decide) (by exact (by decide : 40 + 16 * 3 ≤ 256))
    (by exact (by decide : 88 + 56 * 3 ≤ 256)) metas infos hwriteInstruction
  have sb : (buf + 264).toNat = buf.toNat + 264 :=
    u64_add_toNat_noWrap (by
      change buf.toNat + 264 < 2 ^ 64
      have := s.stackSp.toNat_lt
      omega)
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 264) TAG_PV_AUTH vk bump s₉ u seed
      (by rw [sb]
          have := s.stackSp.toNat_lt
          omega) seeds
  subst seed
  have traceEq : u.cpiTrace = s₉.cpiTrace := by
    cases seeds
    rfl
  have privEq : u.callerSlotPrivileges = s₉.callerSlotPrivileges := by
    cases seeds
    rfl
  have scU : CpiScratchFrame buf s.stackSp s u := by
    apply sc9.stepSpan (p := buf + 264) (w := 72) (by
      rw [sb]
      omega)
      spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {w : Nat} (endBound : p.toNat + w ≤ (buf + 264).toNat) :
      ∀ x, inSpanNat p w x → ¬ inSpanNat (buf + 264) 72 x := by
    intro x hx hy
    exact Nat.not_lt_of_ge (Nat.le_trans endBound hy.1) hx.2
  have metas9 : MetasReady s₉ L.metasPtr L.entries := by
    refine ⟨Nat.le_trans fit.metasBounds.2 hi, ?_⟩
    have hdr := IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
    have eq := wire.metas
    change decodeCpiMetas s₉.mem (s₉.readU64 (buf + 8)) (s₉.readU64 (buf + 16)).toNat = _ at eq
    rw [hdr.2.2.1, hdr.2.2.2.1] at eq
    exact eq
  have infos9 : InfosReady s s₉ L.infosPtr L.views := ⟨wire.infosEnd, wire.infos⟩
  have hdr9 := IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
  have metasU := metas9.preserve outside (safe (by
    change (buf + 40).toNat + 16 * 3 ≤ (buf + 264).toNat
    rw [bg.off_toNat (k := 40) (by decide), sb]
    change buf.toNat + 40 + 16 * 3 ≤ buf.toNat + 264
    omega))
  have infosU := infos9.preserve outside (safe (by
    change (buf + 88).toNat + 56 * 3 ≤ (buf + 264).toNat
    rw [bg.off_toNat (k := 88) (by decide), sb]
    change buf.toNat + 88 + 56 * 3 ≤ buf.toNat + 264
    omega))
  have hdrU := hdr9.preserve outside (safe (by
    change buf.toNat + 40 ≤ (buf + 264).toNat
    rw [sb]
    omega))
  exact ⟨buf, u, CpiInvokeSpec.of_slices (L := L) scU metasU infosU hdrU,
    signedCall_of_checked tail, scU⟩

private theorem vault_opt_pure (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (OracleAmmMatcher.ammOptIxU64 ix minLen off) := by
  unfold OracleAmmMatcher.ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)

private theorem vault_init_split {input : Ptr} {s t : SvmState}
    (run : handleInitVault input s = .ok () t) :
    ∃ (vault payer dex pfl auth fee core matcher : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (delay : UInt64) (u : SvmState),
      Input.parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, pfl, auth, fee, core, matcher, ix, pid) s ∧
      s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 vault.dataPtr = 0 ∧ accOwner s dex = accKey s core ∧
      (s.readU8 (ix.ptr + 2)).toUInt64 ≤ MAX_LEGS ∧
      vault_init_fill vault dex pfl fee core matcher (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2))
        (s.readU64 (ix.ptr + 4)) (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay
        (ix.ptr + 28) s = .ok () u ∧
      cpiInitPvPortfolio core dex pfl auth vault.keyPtr (s.readU8 (ix.ptr + 1)) u = .ok () t := by
  unfold handleInitVault at run
  svm_symexec run
  obtain ⟨delay, _, run⟩ := (do_bind_pure_ok_iff (vault_opt_pure _ _ _) ..).mp run
  unfold checkSplTokenOwnerPtr at run
  svm_peel_ext_all run
  have joined : (vault_init_fill vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg
    (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2)) (s.readU64 (ix.ptr + 4))
    (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay (ix.ptr + 28) >>= fun _ =>
      cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda vault.keyPtr (s.readU8 (ix.ptr + 1))) s = .ok () t := by
    simpa only [vault_init_fill, bind_assoc] using run
  obtain ⟨⟨⟩, u, fill, cpi⟩ := (bind_ok_iff ..).mp joined
  refine ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg,
    ix, progId, delay, u, hparse, hreq_2, hreq_3, hreq_4, ?_, ?_, hreq_6.1.2, fill, cpi⟩
  · simpa only [u64_add_0] using hreq_5
  · assumption



private theorem vault_copy_frame (d src : Ptr) (i n : UInt64) (bound : n ≤ MAX_LEGS)
    (valid : SpanValid d 64) : ∀ s t,
    copyPvMarketsLoop d src i n s = .ok () t →
    MemStackOr s t (inSpan d 64) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  induction i using copyPvMarketsLoop.induct (count := n) with
  | case1 i hi ih =>
    intro s t run
    rw [copyPvMarketsLoop, dite_eq_left hi] at run
    svm_symexec run
    have index : i.toNat < 8 := by
      have := UInt64.lt_iff_toNat_lt.mp hi
      have := UInt64.le_iff_toNat_le.mp bound
      change n.toNat ≤ 8 at this
      omega
    have mul : (i * 8).toNat = i.toNat * 8 := by
      rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have storeFrame : MemStackOr s s₁ (inSpan d 64) := by svm_pres_close
    obtain ⟨frame, stack, handler⟩ := ih _ _ run
    refine ⟨storeFrame.trans_same frame, ?_, ?_⟩
    · exact stack.trans (by rw [hs₁]
                            rfl)
    · exact handler.trans (by rw [hs₁]
                              rfl)
  | case2 i hi =>
    intro s t run
    rw [copyPvMarketsLoop, dite_eq_right hi] at run
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨MemStackOr.refl _ _, rfl, rfl⟩

private theorem vault_copy_handler {dst src : Ptr} {s t : SvmState}
    (run : pubkeyCopy dst src s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold pubkeyCopy at run
  svm_symexec run
  rw [hs₄, hs₃, hs₂, hs₁]
  rfl

private theorem vault_init_fill_frame
    {vault dex pfl fee core matcher : AccountView} {bump count : UInt8}
    {lockup cap minimum delay : UInt64} {markets : Ptr} {s t : SvmState}
    (valid : SpanValid vault.dataPtr PvOff.size) (bound : count.toUInt64 ≤ MAX_LEGS)
    (run : vault_init_fill vault dex pfl fee core matcher bump count lockup cap minimum delay markets s = .ok () t) :
    MemStackOr s t (inSpan vault.dataPtr PvOff.size) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  unfold vault_init_fill at run
  svm_symexec run
  obtain ⟨copyFrame, stack, handler⟩ := vault_copy_frame _ _ _ _ bound
    (valid.subspan (off := PvOff.allowedMarkets) (by decide)) _ _ run
  have fillFrame : MemStackOr s s₁₃ (inSpan vault.dataPtr PvOff.size) := by svm_pres_close
  have copyWide := copyFrame.weaken fun _ h => valid.inSpan_sub (by decide) h
  refine ⟨fillFrame.trans_same copyWide, ?_, ?_⟩
  · have before : s₁₃.stackSp = s.stackSp := UInt64.toNat_inj.mp (by
      have := hstack.1
      have := hstack.2
      omega)
    exact stack.trans before
  · have z := (zeroWords_metaPres _ _ _).cpiHandler hzero
    have before : s₁₃.cpiHandler = s.cpiHandler := by
      simp only [hs₁₃, hs₁₂, hs₁₁, hs₁₀, SvmState.writeU64, SvmState.writeU32,
        SvmState.writeU16, SvmState.writeU8]
      rw [vault_copy_handler hcopy_4, vault_copy_handler hcopy_3, vault_copy_handler hcopy_2,
        vault_copy_handler hcopy_1, vault_copy_handler hcopy]
      simpa only [hs₄, hs₃, hs₂, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8] using z
    exact handler.trans before

private theorem vault_info_byte_in_slot {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) {info : CpiAccountInfo}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {x : Ptr}
    (nd : b.nonDup j = true) (high : STACK_MEM_HI.toNat ≤ x.toNat)
    (scratch : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (hit : cpiAccountWritableByte mem inv info x) :
    inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
  have slot := b.slot_info nd
  have sz := slot.2.1
  have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have op : (AccountView.ownerPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 40 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j.val).toNat + 40 < 2 ^ 64
      omega)
  have lp : (b.slotPtr j.val + ABI.accLamportsOffset).toNat = (b.slotPtr j.val).toNat + 72 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j.val).toNat + 72 < 2 ^ 64
      omega)
  have len : (b.slotPtr j.val + ABI.accLamportsOffset + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
    rw [u64_add_assoc]
    exact u64_add_toNat_noWrap (by
      change (b.slotPtr j.val).toNat + 80 < 2 ^ 64
      omega)
  have size : info.dataLen.toNat = (b.acct j).data.size := by
    rw [dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold cpiAccountWritableByte at hit
  unfold inSlotFull inSpanNat
  rcases hit with lam | ⟨_, data | small | length | ⟨_, owner⟩⟩
  · rw [lamportsPtr] at lam
    change (b.slotPtr j.val + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val + ABI.accLamportsOffset).toNat + 8 at lam
    rw [lp] at lam
    change (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size + 10240)
    omega
  · rw [dataPtr, size] at data
    unfold inSpanNat at data
    rw [dp] at data
    change (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size + 10240)
    change (b.slotPtr j.val).toNat + 88 ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + 88 + ((b.acct j).data.size + 10240) at data
    omega
  · change (info.infoPtr + 16).toNat ≤ x.toNat ∧ x.toNat < (info.infoPtr + 16).toNat + 8 at small
    omega
  · rw [lamportsPtr] at length
    change (b.slotPtr j.val + ABI.accLamportsOffset + 8).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val + ABI.accLamportsOffset + 8).toNat + 8 at length
    rw [len] at length
    change (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size + 10240)
    omega
  · rw [ownerPtr] at owner
    change (AccountView.ownerPtr (b.slotPtr j.val)).toNat ≤ x.toNat ∧
      x.toNat < (AccountView.ownerPtr (b.slotPtr j.val)).toNat + 32 at owner
    rw [op] at owner
    change (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size + 10240)
    omega

private theorem vault_cpi_mem_frame {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    {W : Ptr → Prop} (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t) (short : (call.inv s).dataLen = 1)
    (safe : ∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨ W x) → ∀ info ∈ (call.inv s).infos,
      cpiMetaAllowsWrite s.mem (call.inv s) info = true → ¬ cpiAccountWritableByte s.mem (call.inv s) info x) :
    MemStackOr s t W := by
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ := sysInvokeSignedC_ok0_elim
    call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s t run
  have canonical := vault_one_byte_cpi_external env short callback
  have frame := (env.policy.2 s.mem proposed _ canonical.2 canonical.1
    (successful_cpi_not_self env.noSelf run) callback).1
  intro x outside
  have avoid := safe x outside
  have eq : proposed x = s.mem x := frame x
    (fun info mem wr own hit => avoid info mem wr (Or.inr ⟨own, Or.inl hit⟩))
    (fun info mem wr hit => avoid info mem wr (Or.inl hit))
    (fun info mem wr own => ⟨fun hit => avoid info mem wr (Or.inr ⟨own, Or.inr (Or.inl hit)⟩),
      fun hit => avoid info mem wr (Or.inr ⟨own, Or.inr (Or.inr (Or.inl hit))⟩)⟩)
    (fun info mem wr own zero hit => avoid info mem wr (Or.inr ⟨own, Or.inr (Or.inr (Or.inr ⟨zero, hit⟩))⟩))
  rw [writeback x]
  split
  · exact eq
  · rfl

private theorem vault_excluded_ledger {progId vault : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat} {D : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c post D) (cleanVault : ¬ D vault)
    (oldNone : ∀ k, D k → ¬ VaultRecBound progId vault c k)
    (newNone : ∀ k, D k → ¬ VaultRecBound progId vault post k)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    by_cases dirty : D k
    · exact iff_of_false (newNone k dirty) (oldNone k dirty)
    · exact clean_vault_receipt_iff frame dirty
  obtain ⟨a, old, owner, size, magic⟩ := inv.vaultLive
  obtain ⟨b, lookup, bo, bd, _⟩ := frame.present vault a cleanVault old
  have data : (post.acctOrEmpty vault).data = (c.acctOrEmpty vault).data := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
    exact bd
  have recData (k : Pubkey) (hk : k ∈ keys) : (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have clean : ¬ D k := fun hit => oldNone k hit (inv.receipts.sound k hk)
    obtain ⟨r, hr, _, _, _, _⟩ := inv.receipts.sound k hk
    obtain ⟨r', hr', _, same, _⟩ := frame.present k r clean hr
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hr, AgaveAuto.acctOrEmpty_eq_of_lookup hr']
    exact same
  apply vault_ledger_of_fields receipts ⟨b, lookup, bo.trans owner, bd ▸ size, bd ▸ magic⟩
  · exact congrArg (fun bytes => (byteArrayReadU64 bytes PvOff.totalShares.toNat).toNat) data
  · exact congrArg (fun bytes => (byteArrayReadU64 bytes PvOff.totalPendingShares.toNat).toNat) data
  · intro k hk
    exact congrArg (fun bytes => (byteArrayReadU64 bytes PvRecOff.shares.toNat).toNat) (recData k hk)
  · intro k hk
    exact congrArg (fun bytes => (byteArrayReadU64 bytes PvRecOff.pendingWithdrawShares.toNat).toNat) (recData k hk)
  · exact inv

private theorem vault_init_only_writable {s u : SvmState} {call : CpiCallArgs}
    {core dex pfl auth : AccountView} {slice : LeanSVM.ByteSlice}
    (wire : CpiInvokeSpec s u call core slice
      [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1)] [dex, pfl, auth])
    (dexKey : accKey u auth ≠ accKey u dex) (pflKey : accKey u auth ≠ accKey u pfl) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr dex ∨ info = expectedCpiInfo s (call.infosPtr + 56) pfl := by
  intro info member writable
  rw [wire.infos] at member
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    unfold cpiMetaAllowsWrite at writable
    split at writable
    · cases writable
    · rw [wire.metas] at writable
      simp only [expectedCpiMetasList, expectedCpiMeta, List.any_cons, List.any_nil,
        show ((1 : UInt8) != 0) = true from rfl, bne_self_eq_false,
        Bool.false_and, Bool.or_false, Bool.true_and, expectedCpiInfo] at writable
      rcases Bool.or_eq_true_iff.mp writable with hit | hit
      · exact dexKey ((memEq32_iff_memReadPubkey ..).mp hit)
      · exact pflKey ((memEq32_iff_memReadPubkey ..).mp hit)

private theorem vault_init_cpi_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 8) (nd : ∀ i, b.nonDup i = true)
    {s t : SvmState} {vk : Ptr} {bump : UInt8} {a : ChainAcct} {keys : List Pubkey} {dead : Nat}
    (old : c.accts (b.key 0) = some a) (size : a.data.size = PvOff.size.toNat)
    (zero : byteArrayReadU32 a.data 0 = 0) (writable : metaIsWritable metas (b.key 0) = true)
    (prep : MemStackOr b.sPre s (b.inDirtyDataSlots [0]))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : cpiInitPvPortfolio (b.slotPtr 6) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4) vk bump s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have hdr (i : Fin 8) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots prep (nd i))
  have window (i : Fin 8) : AccWindow (b.slotPtr i.val) := by
    have h := b.slot_info (nd i)
    exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h.1, by
      have := h.2.1
      omega⟩
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_init_wire room hi (by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact window 2
    · exact window 3
    · exact window 4) run
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have stackPrep : MemStackOr s u (fun _ => False) := by
    intro x outside
    apply wire.above x
    have high : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_gt fun hit => outside (Or.inl hit)
    omega
  have fullPrep : MemStackOr b.sPre u (b.inDirtyDataSlots [0]) :=
    (prep.trans stackPrep).weaken fun _ hit => hit.elim id False.elim
  have hdrU (i : Fin 8) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots fullPrep (nd i))
  let info (j : Fin 8) := expectedCpiInfo s
    (if j = 2 then call.infosPtr else call.infosPtr + 56) (b.slotPtr j.val)
  have cover : ∀ other ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) other = true →
      ∃ j : Fin 8, j ∈ [2, 3] ∧ other = info j := by
    intro other member wr
    have only := vault_init_only_writable wire (by
      have k4 : accKey u (b.slotPtr 4) = b.key 4 := (hdrU 4).1
      have k2 : accKey u (b.slotPtr 2) = b.key 2 := (hdrU 2).1
      rw [k4, k2]
      exact b.key_ne (by decide) (nd 4) (nd 2)) (by
      have k4 : accKey u (b.slotPtr 4) = b.key 4 := (hdrU 4).1
      have k3 : accKey u (b.slotPtr 3) = b.key 3 := (hdrU 3).1
      rw [k4, k3]
      exact b.key_ne (by decide) (nd 4) (nd 3)) other member wr
    rcases only with eq | eq
    · exact ⟨2, by decide, eq⟩
    · exact ⟨3, by decide, eq⟩
  have fields (j : Fin 8) (member : j ∈ [2, 3]) :
      (info j).ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) ∧
      (info j).lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset ∧
      (info j).dataPtr = b.dataPtr j.val ∧
      (info j).dataLen = UInt64.ofNat (b.acct j).data.size ∧
      ((info j).infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    refine ⟨rfl, rfl, rfl, (hdr j).2.2.1, ?_⟩
    have endBound := wire.infosEnd
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at endBound
    have second : (buf + 88 + 56).toNat = (buf + 88).toNat + 56 :=
      u64_add_toNat_noWrap (by
      change (buf + 88).toNat + 56 < 2 ^ 64
      omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change (buf + 88 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
      rw [u64_add_toNat_noWrap (by
      change (buf + 88).toNat + 16 < 2 ^ 64
      omega)]
      change (buf + 88).toNat + 16 + 8 ≤ STACK_MEM_HI.toNat
      omega
    · change (buf + 88 + 56 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
      rw [u64_add_toNat_noWrap (by
        rw [second]
        change (buf + 88).toNat + 56 + 16 < 2 ^ 64
        omega), second]
      change (buf + 88).toNat + 56 + 16 + 8 ≤ STACK_MEM_HI.toNat
      omega
  have envU : CpiAgaveStrict progId u.cpiHandler := scratch.handler ▸ env
  let dirty : List (Fin 8) := [2, 3].filter fun j =>
    cpiMetaAllowsWrite u.mem (call.inv u) (info j) && memEq32 u.mem (info j).ownerPtr (call.inv u).progKeyPtr
  let slots := 0 :: dirty.map Fin.val
  let D : Pubkey → Prop := fun k => k = b.key 0 ∨ ∃ j ∈ dirty, k = b.key j
  let W := fun x => b.inDirtySlots slots x ∨
    inSpan (b.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr 3 + ABI.accLamportsOffset) 8 x
  have callFrame : MemStackOr u t W := by
    apply vault_cpi_mem_frame envU ok.run wire.dataLen
    intro x outside other member wr hit
    obtain ⟨j, memberJ, rfl⟩ := cover other member wr
    obtain ⟨op, lp, dp, dl, small⟩ := fields j memberJ
    rcases hit with lam | ⟨owned, rest⟩
    · apply outside
      right
      right
      rw [lp] at lam
      simp only [List.mem_cons, List.not_mem_nil, or_false] at memberJ
      rcases memberJ with rfl | rfl
      · exact Or.inl lam
      · exact Or.inr lam
    · have dj : j ∈ dirty := List.mem_filter.mpr ⟨memberJ, by
        change cpiMetaAllowsWrite u.mem (call.inv u) (info j) &&
          memEq32 u.mem (info j).ownerPtr (call.inv u).progKeyPtr = true
        rw [wr, owned]
        rfl⟩
      have inside := vault_info_byte_in_slot b j (nd j)
        (Nat.le_of_not_gt fun h => outside (Or.inl h)) small op lp dp dl (Or.inr ⟨owned, rest⟩)
      exact outside (Or.inr (Or.inl ⟨j, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, dj, rfl⟩), nd j, inside⟩))
  have allFrame : MemStackOr b.sPre t W := (fullPrep.trans callFrame).weaken fun x hit => by
    rcases hit with localWrite | callWrite
    · obtain ⟨j, member, nj, inside⟩ := b.inDirtyDataSlots_sub_inDirtySlots localWrite
      exact Or.inl ⟨j, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp member)), nj, inside⟩
    · exact callWrite
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) D := by
    apply AgaveAuto.accountFrame_of_avoid b.hB rfl allFrame
    apply AgaveAuto.SlotsAvoid.union
    · apply AgaveAuto.SlotsAvoid.of_dirtySlots
      intro j member
      rcases List.mem_cons.mp member with eq | tail
      · exact Or.inl (congrArg b.key (Fin.ext eq))
      · obtain ⟨i, memberI, eq⟩ := List.mem_map.mp tail
        have same : i = j := Fin.ext eq
        subst j
        exact Or.inr ⟨i, memberI, rfl⟩
    · exact (TypedSimpleWire.lamports_avoid b (nd 2)).union (TypedSimpleWire.lamports_avoid b (nd 3))
  have foreign (j : Fin 8) (member : j ∈ dirty) : (b.acct j).owner ≠ progId := by
    obtain ⟨memberJ, flags⟩ := List.mem_filter.mp member
    have owned := (Bool.and_eq_true_iff.mp flags).2
    have target := envU.noSelf _ _ _ ok.success
    have ownEq := (memEq32_iff_memReadPubkey ..).mp owned
    change readPubkey u (info j).ownerPtr = readPubkey u (call.inv u).progKeyPtr at ownEq
    rw [(fields j memberJ).1] at ownEq
    change accOwner u (b.slotPtr j.val) = _ at ownEq
    rw [(hdrU j).2.1] at ownEq
    exact fun eq => target (ownEq.symm.trans eq)
  have initialNone (k : Pubkey) (dk : D k) : ¬ VaultRecBound progId vault c k := by
    rcases dk with rfl | ⟨j, member, rfl⟩
    · rintro ⟨r, hr, _, _, magic, _⟩
      have same := Option.some.inj (old.symm.trans hr)
      subst r
      rw [zero] at magic
      exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) magic
    · rintro ⟨r, hr, owner, _, _, _⟩
      have same : b.acct j = r := AgaveAuto.acctOrEmpty_eq_of_lookup hr
      exact foreign j member (same.symm ▸ owner)
  have broad := cpi_preserves_other_slots b [2, 3] ok.run (by
    dsimp only
    intro other member wr
    obtain ⟨j, memberJ, rfl⟩ := cover other member wr
    obtain ⟨op, lp, dp, dl, small⟩ := fields j memberJ
    have memberNat : j.val ∈ ([2, 3] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at memberJ
      rcases memberJ with rfl | rfl
      · decide
      · decide
    exact ⟨j, memberNat, nd j, small, op, lp, dp, dl⟩)
  have keep0 := (b.slot_unchanged_of_memStackOr broad.2.2.2.2.1 (nd 0) (by decide)).1
  have before0 := b.hdr_unchanged_of_inDirtyDataSlots fullPrep (nd 0)
  have keepHeader : AccMemUnchanged u t (b.slotPtr 0) 88 := by
    have kept := keep0.subspan (b.slot_spanValid (nd 0)).2 (off := 0) (subSz := 88) (by
      have := (b.slot_info (nd 0)).2.1
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      change 0 + 88 ≤ 88 + (b.acct 0).data.size
      omega)
    simpa only [u64_add_0, Fin.val_zero] using kept
  have header0 : AccMemUnchanged b.sPre t (b.slotPtr 0) 88 := before0.trans keepHeader
  have headerValid : SpanValid (b.slotPtr 0) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := 0) (by
      change 88 ≤ 88 + (b.acct 0).data.size + 10240
      omega)) (nd 0)
  obtain ⟨a', lookup, _, sizeEq, _, _, _, _, _, _⟩ := b.commitTx_dirty_readback t (nd 0) old writable
    (fun x hx => (header0 x (headerValid.inSpanNat_sub (off := 40) (w := 32) (by decide) (by
      simpa only [Fin.val_zero] using hx))).symm)
    (fun x hx => (header0 x (headerValid.inSpanNat_sub (off := 80) (w := 8) (by decide) (by
      simpa only [Fin.val_zero] using hx))).symm)
  have finalNone (k : Pubkey) (dk : D k) : ¬ VaultRecBound progId vault (commitTx c metas signers t) k := by
    rcases dk with rfl | ⟨j, member, rfl⟩
    · rintro ⟨r, hr, _, rs, _, _⟩
      have same := Option.some.inj (lookup.symm.trans hr)
      subst r
      rw [sizeEq, size] at rs
      exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) rs
    · obtain ⟨memberJ, flags⟩ := List.mem_filter.mp member
      obtain ⟨wr, owned⟩ := Bool.and_eq_true_iff.mp flags
      obtain ⟨op, lp, dp, dl, _⟩ := fields j memberJ
      have memberInfo : info j ∈ (call.inv u).infos := by
        rw [wire.infos]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at memberJ
        rcases memberJ with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      have assigned := vault_cpi_committed_assigned_zero b j (nd j) fullPrep envU ok.run wire.dataLen
        memberInfo wr owned op lp dp dl (foreign j member)
      rintro ⟨r, hr, owner, _, magic, _⟩
      rw [assigned r hr owner] at magic
      exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) magic
  by_cases noExternal : dirty = []
  · have clean (k : Pubkey) (ne : k ≠ b.key 0) : ¬ D k := by
      rintro (eq | ⟨j, member, _⟩)
      · exact ne eq
      · rw [noExternal] at member
        exact List.not_mem_nil member
    have frame : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key 0) :=
      ⟨fun k a ne before => accounts.present k a (clean k ne) before,
        fun k ne before a after => accounts.absent k (clean k ne) before a after⟩
    exact vault_init_ledger old zero (finalNone _ (Or.inl rfl)) frame inv
  apply vault_excluded_ledger accounts ?_ initialNone finalNone inv
  rintro (eq | ⟨j, member, eq⟩)
  · obtain ⟨r, hr, _, _, magic⟩ := inv.vaultLive
    rw [eq] at hr
    have same := Option.some.inj (old.symm.trans hr)
    subst r
    rw [zero] at magic
    exact (by decide : (0 : UInt32) ≠ MAGIC_PVAULT) magic
  · obtain ⟨r, hr, owner, _, _⟩ := inv.vaultLive
    rw [eq] at hr
    have same : b.acct j = r := AgaveAuto.acctOrEmpty_eq_of_lookup hr
    exact foreign j member (same.symm ▸ owner)

private theorem vault_strict8_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pool payer market dex mint core system matcher : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict8 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok
        (pool, payer, market, dex, mint, core, system, matcher, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 8,
      (∀ i, b.nonDup i = true) ∧ pool = b.slotPtr 0 ∧ payer = b.slotPtr 1 ∧ market = b.slotPtr 2 ∧ dex = b.slotPtr 3 ∧
      mint = b.slotPtr 4 ∧ core = b.slotPtr 5 ∧ system = b.slotPtr 6 ∧ matcher = b.slotPtr 7 ∧
      pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩ :=
    valid.parseStrict8_ok parsed
  let b : TxSlotBundle c metas signers ix progId 8 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := by
      intro i _
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨
          i.val = 7 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq | eq | eq
      · simpa only [eq] using nd0
      · simpa only [eq] using nd1
      · simpa only [eq] using nd2
      · simpa only [eq] using nd3
      · simpa only [eq] using nd4
      · simpa only [eq] using nd5
      · simpa only [eq] using nd6
      · simpa only [eq] using nd7 }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vault_init_handler_commit_preserves {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (run : handleInitVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  obtain ⟨fresh, payer, dex, pfl, auth, fee, core, matcher, slice, pid, delay, u,
    parsed, writable, owner, length, zero, _, count, fill, cpi⟩ := vault_init_split run
  obtain ⟨b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := vault_strict8_bundle bounds parsed
  have own : accOwner b.sPre (b.slotPtr 0) = caller := by
    simp only [accOwner, serializeTxWithCpi_readPubkey] at owner
    exact owner.trans b.lift_progId
  have len : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using length
  have magic : b.sPre.readU32 (b.dataPtr 0) = 0 := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr] using zero
  obtain ⟨a, old, _, size, initialZero, valid⟩ := b.unpack_owned_magic_slot (nd 0) (by decide) own len magic
  obtain ⟨frame, stack, handler⟩ := vault_init_fill_frame valid count fill
  have dataFrame : MemStackOr b.sPre u (b.inDirtyDataSlots [0]) := by
    apply frame.weaken
    intro x hit
    refine ⟨0, by decide, nd 0, ?_⟩
    have acctEq : b.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup old
    change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + _
    change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + PvOff.size.toNat at hit
    rw [acctEq, size]
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  have writeMeta : metaIsWritable metas (b.key 0) = true := by
    apply (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp
    exact writable
  apply vault_init_cpi_commit_preserves b nd old size initialZero writeMeta dataFrame (handler ▸ env)
    (run := cpi) (inv := inv)
  · rw [stack]
    change 337 ≤ STACK_MEM_HI.toNat
    decide
  · rw [stack]
    exact Nat.le_refl _

/-- Opcode 0 frames every existing vault ledger with the same keys and exact dead shares. -/
theorem vault_compiled_init_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    exact vault_init_handler_commit_preserves bounds env (vault_dispatch_init_run parsed read run) inv

/-- All vault opcodes except deposit, withdraw and takeover preserve the exact ledger. -/
theorem vault_compiled_nontrading_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (opcode : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 4))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  by_cases short : ix.size = 0
  · rw [vault_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  have nonempty : 0 < ix.size := by omega
  have allowed := opcode.resolve_left short
  by_cases init : byteArrayRead ix 0 = 0
  · exact vault_compiled_init_preserves bounds env nonempty init inv
  by_cases matcher : byteArrayRead ix 0 = 1
  · exact vault_compiled_set_matcher_preserves bounds env nonempty matcher inv
  by_cases request : byteArrayRead ix 0 = 5
  · exact vault_compiled_request_preserves bounds nonempty request inv
  by_cases cancel : byteArrayRead ix 0 = 6
  · exact vault_compiled_cancel_preserves bounds nonempty cancel inv
  by_cases ammRequest : byteArrayRead ix 0 = 7
  · exact vault_compiled_amm_exit_request_preserves bounds env nonempty ammRequest inv
  by_cases ammCancel : byteArrayRead ix 0 = 8
  · exact vault_compiled_amm_exit_cancel_preserves bounds env nonempty ammCancel inv
  have unsupported : 9 ≤ (byteArrayRead ix 0).toNat := by
    have ne (v : UInt8) (eq : (byteArrayRead ix 0).toNat = v.toNat) : byteArrayRead ix 0 = v :=
      UInt8.toNat_inj.mp eq
    have h0 := fun h => init (ne 0 h)
    have h1 := fun h => matcher (ne 1 h)
    have h2 := fun h => allowed.1 (ne 2 h)
    have h3 := fun h => allowed.2.1 (ne 3 h)
    have h4 := fun h => allowed.2.2 (ne 4 h)
    have h5 := fun h => request (ne 5 h)
    have h6 := fun h => cancel (ne 6 h)
    have h7 := fun h => ammRequest (ne 7 h)
    have h8 := fun h => ammCancel (ne 8 h)
    change (byteArrayRead ix 0).toNat ≠ 0 at h0
    change (byteArrayRead ix 0).toNat ≠ 1 at h1
    change (byteArrayRead ix 0).toNat ≠ 2 at h2
    change (byteArrayRead ix 0).toNat ≠ 3 at h3
    change (byteArrayRead ix 0).toNat ≠ 4 at h4
    change (byteArrayRead ix 0).toNat ≠ 5 at h5
    change (byteArrayRead ix 0).toNat ≠ 6 at h6
    change (byteArrayRead ix 0).toNat ≠ 7 at h7
    change (byteArrayRead ix 0).toNat ≠ 8 at h8
    omega
  rw [vault_compiled_invalid_eq bounds (Or.inr unsupported)]
  exact inv

end Percolator.Verify.TypedShareLedgerVault

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVault."
