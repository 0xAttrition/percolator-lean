import Percolator.Verify.TypedShareLedgerVaultTakeover

/-!
Committed share-ledger preservation for the compiled vault takeover.
`CpiAgaveStrict` supplies the per-call policy. `CpiTxReallocBounded` separately
bounds every accepted proposal by the immutable transaction-entry capacities.

Accepted original-slot calls preserve caller-owned accounts and exclude receipt magic
on new owner assignments. Concrete marshaling, including all sixteen possible readonly
trail accounts, connects the compiled liquidation and optional fee sweep to those facts.
The counter suffix preserves every ledger field, and reverted execution rolls back.

The final dispatch theorem covers every vault opcode except deposit and withdrawal.
The repeated-growth calculation records why the transaction-wide capacity condition
is needed in addition to Agave's individual-call growth allowance.
-/

namespace Percolator.Verify.TypedShareLedgerVaultTakeoverCommit

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeover

/-- The transaction-entry geometry, shared by every CPI rather than rebuilt after each call. -/
def txSlotLayout (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (bounds : AgaveTxBounds c metas signers ix) :
    OriginalSlotLayout (OriginalSlotIndex (txAccSpecs c metas signers)) :=
  originalSlotLayoutOfValid
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds)

/-- Agave's per-call owner policy together with its transaction-wide original-length cap. -/
def CpiAgaveTxStrict {ι : Type} (progId : Pubkey) (L : OriginalSlotLayout ι)
    (hCpi : VerifyCpiHandler) : Prop :=
  CpiAgaveStrict progId hCpi ∧ CpiTxReallocBounded L hCpi

/-- Serialization starts within every original slot's single realloc allowance. -/
theorem txSlotLayout_capacity (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (bounds : AgaveTxBounds c metas signers ix) :
    (txSlotLayout c metas signers ix progId hCpi bounds).Capacity
      (serializeTxWithCpi c metas signers ix progId hCpi) :=
  originalSlotLayoutOfValid_capacity _

/-- A bundle and the transaction layout have exactly the same immutable slot geometry. -/
theorem txSlotLayout_of_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler) :
    txSlotLayout c metas signers ix progId hCpi b.hB = originalSlotLayoutOfBundle b hCpi := rfl

/-- The original layout is independent of the callback and proof witnesses. -/
theorem txSlotLayout_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix ix' : ByteArray} {progId progId' : Pubkey} {hCpi hCpi' : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (bounds' : AgaveTxBounds c metas signers ix') :
    txSlotLayout c metas signers ix progId hCpi bounds =
      txSlotLayout c metas signers ix' progId' hCpi' bounds' := by
  unfold txSlotLayout originalSlotLayoutOfValid
  congr

/-- A protected original window retains its owner, serialized length, and complete data. -/
theorem originalSlot_protected_readback {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (key : Pubkey) (executable : Bool)
    (capacity : L.Capacity s)
    (frame : ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  have fits := L.fits i
  have lengthAddr : L.slotPtr i + ABI.accDataLenOffset = L.lamportsPtr i + 8 := by
    change _ = L.slotPtr i + ABI.accLamportsOffset + 8
    rw [u64_add_assoc]
    rfl
  have length : t.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
      s.readU64 (L.slotPtr i + ABI.accDataLenOffset) := by
    rw [lengthAddr]
    apply readU64_eq_of_memEqRange (by
      rw [L.lengthPtr_toNat]
      omega)
    intro x hit
    have lp := L.lamportsPtr_toNat i
    have len := L.lengthPtr_toNat i
    have inside : L.inWindow i x := by
      unfold inSpan at hit
      rw [len] at hit
      unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit
      omega
    apply frame x inside
    intro lamports
    unfold inSpan at hit lamports
    rw [len] at hit
    rw [lp] at lamports
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit lamports
    omega
  constructor
  · change readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i)
    apply readPubkey_eq_of_memEqRange (by
      rw [L.ownerPtr_toNat]
      omega)
    intro x hit
    have region := originalSlot_owner_region L i hit
    exact frame x region.1 region.2
  · change readByteArray t (L.dataPtr i) (t.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat =
      readByteArray s (L.dataPtr i) (s.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat
    rw [length]
    apply byteArray_ext_of_read_eq (by simp only [readByteArray_size])
    intro off bound
    simp only [readByteArray_size] at bound
    rw [byteArrayRead_readByteArray _ _ _ _ bound, byteArrayRead_readByteArray _ _ _ _ bound]
    change t.mem (L.dataPtr i + UInt64.ofNat off) = s.mem (L.dataPtr i + UInt64.ofNat off)
    have cap := capacity i
    rw [← lengthAddr] at cap
    have dp := L.dataPtr_toNat i
    have lp := L.lamportsPtr_toNat i
    have off64 : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' (by
      have := (s.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat_lt
      change off < 2 ^ 64
      omega)
    have addr : (L.dataPtr i + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 88 + off := by
      rw [u64_add_toNat_noWrap (by
        rw [dp, off64]
        unfold OriginalSlotLayout.capacity at cap
        omega), dp, off64]
    apply frame
    · unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
      rw [addr]
      unfold OriginalSlotLayout.capacity at cap
      omega
    · intro lamports
      unfold inSpan at lamports
      rw [lp, addr] at lamports
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at lamports
      omega

/-- A successful original-slot CPI preserves the complete data of every caller-owned slot. -/
theorem takeover_one_cpi_owned_readback {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (capacity : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  exact originalSlot_protected_readback i key executable capacity
    (takeover_one_cpi_owned_frame i env step capacity owner)

/-- Two successful original-slot CPIs retain caller-owned data using one entry capacity. -/
theorem takeover_two_cpis_owned_readback {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (capacity : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot s3 key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s0 key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot s3 key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s0 key (L.slotPtr i) executable).data := by
  exact originalSlot_protected_readback i key executable capacity
    (takeover_two_cpis_owned_frame i env1 env2 call1 call2 scratch capacity owner)

/-- Commit reads both CPI results through the original slots, retaining caller-owned account data. -/
theorem takeover_two_cpis_commit_owned {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) first s0 s1)
    (call2 : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False))
    (capacity : (txSlotLayout c metas signers ix progId hCpi bounds).Capacity s0)
    (key : Pubkey) (a : ChainAcct)
    (old : (commitTx c metas signers s0).accts key = some a) (owner : a.owner = progId) :
    ∃ b, (commitTx c metas signers s3).accts key = some b ∧ b.owner = a.owner ∧ b.data = a.data := by
  by_cases writable : metaIsWritable metas key = true
  · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers s0 writable
    let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
      ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
    have same : readChainAcctFromSlot s0 key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable = a :=
      Option.some.inj (lookup.symm.trans old)
    have initialOwner : readPubkey s0
        ((txSlotLayout c metas signers ix progId hCpi bounds).ownerPtr i) = progId := by
      change (readChainAcctFromSlot s0 key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).owner = progId
      rw [same, owner]
    have readback := takeover_two_cpis_owned_readback i key (c.acctOrEmpty key).executable
      env1 env2 call1 call2 scratch capacity initialOwner
    change (readChainAcctFromSlot s3 key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).owner =
        (readChainAcctFromSlot s0 key
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).owner ∧
      (readChainAcctFromSlot s3 key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).data =
        (readChainAcctFromSlot s0 key
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty key).executable).data at readback
    rw [same] at readback
    exact ⟨_, commitTx_writable_at_slot c metas signers s3 writable hj keyEq nd,
      readback.1, readback.2⟩
  · have readonly := Bool.eq_false_iff.mpr writable
    rw [commitTx_readOnly_eq c metas signers s0 readonly] at old
    exact ⟨a, (commitTx_readOnly_eq c metas signers s3 readonly).trans old, rfl, rfl⟩

/-- External owner assignment retains zero magic after syscall writeback and length capping. -/
theorem takeover_external_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have header := vault_cpi_owned_header ok member writable owned ownerFit lengthFit
  have canonical := vault_rejected_cpi_external env reject ok.success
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
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by
        have oldMax := UInt64.le_iff_toNat_le.mp lengths.1.1.1.2
        change info.dataLen.toNat ≤ 10485760 at oldMax
        change info.dataLen.toNat + 10240 < 2 ^ 64
        omega)]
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

/-- A slot without writable callee-owned infos retains its owner and data bytes. -/
theorem takeover_cpi_unowned_fields_frame {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s t : SvmState} {i : ι}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j)
    (before : L.Capacity s)
    (inactive : ∀ info ∈ (call.inv s).infos, L.Binds info i →
      cpiMetaAllowsWrite s.mem (call.inv s) info = true →
      memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr ≠ true) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x := by
  have after := bounded s.mem (call.inv s) (CpiInvokeAuto.proposal call s) ok.success binding before
  intro x inside noLamports
  have high : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (L.above i) inside.1
  rw [ok.writeback x, direct]
  split
  · rename_i hit
    obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
    obtain ⟨j, binds⟩ := binding info member
    have write : cpiMetaAllowsWrite s.mem (call.inv s) info = true := by
      cases flag : cpiMetaAllowsWrite s.mem (call.inv s) info
      · simp only [cpiAccountWritable, cpiWriteWindowOf, flag, Bool.not_false, ite_true] at writable
        cases writable
      · rfl
    have bound (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) :
        (cpiWritebackDataLen info.dataLen
          (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity j := by
      apply originalSlot_cpi_data_bound ok before binds member write owned
      rw [binds.2.2.1]
      exact after info member j binds
    by_cases same : j = i
    · subst j
      obtain ⟨_, regions⟩ := originalSlot_cpi_write_fields binds bound writable
      rcases regions with lamports | ⟨owned, _⟩
      · exact False.elim (noLamports lamports)
      · exact False.elim (inactive info member binds write owned)
    · have hitJ := originalSlot_cpi_write_in_window binds high bound writable
      exact False.elim (L.window_disjoint same hitJ inside)
  · rfl

/-- A foreign original slot assigned to the caller has zero receipt magic after writeback. -/
theorem takeover_one_cpi_assigned_zero {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (capacity : L.Capacity s)
    (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (before : readPubkey s (L.ownerPtr i) ≠ progId)
    (after : readPubkey t (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) executable).data 0 = 0 := by
  by_cases active : ∃ info ∈ (call.inv s).infos, L.Binds info i ∧
      cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧
      memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true
  · obtain ⟨info, member, binds, writable, owned⟩ := active
    have zero := takeover_external_cpi_assigned_zero env step.ok reject member writable owned
      (by
        rw [binds.2.1, L.ownerPtr_toNat]
        have := L.fits i
        omega)
      (by
        rw [binds.2.2.1, L.lengthPtr_toNat]
        have := L.fits i
        omega)
      (binds.2.1 ▸ before) (binds.2.1 ▸ after)
    rw [binds.2.2.1, binds.2.2.2.1] at zero
    have lengthAddr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
      change L.slotPtr i + ABI.accLamportsOffset + 8 = _
      rw [u64_add_assoc]
      rfl
    rw [lengthAddr] at zero
    exact zero
  · have frame := takeover_cpi_unowned_fields_frame step.ok step.direct step.bounded
      step.binding capacity (fun info member binds writable owned =>
        active ⟨info, member, binds, writable, owned⟩)
    have same := (originalSlot_protected_readback i key executable capacity frame).1
    change readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i) at same
    exact False.elim (before (same.symm.trans after))

/-- A stack-only interval retains the original slot's complete account data and owner. -/
theorem takeover_stack_readback {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (capacity : L.Capacity s) (scratch : MemStackOr s t (fun _ => False)) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  exact originalSlot_protected_readback i key executable capacity
    (fun x inside _ => originalSlot_stack_bytes scratch i x inside)

/-- Assignments in either CPI cannot introduce a receipt owned by the caller. -/
theorem takeover_two_cpis_assigned_zero {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (capacity : L.Capacity s0)
    (reject1 : defaultCpiHandler s0.mem (first.inv s0) = (1, s0.mem))
    (reject2 : defaultCpiHandler s2.mem (second.inv s2) = (1, s2.mem))
    (before : readPubkey s0 (L.ownerPtr i) ≠ progId)
    (after : readPubkey s3 (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot s3 key (L.slotPtr i) executable).data 0 = 0 := by
  have cap1 := (originalSlot_cpi_preserves call1.ok call1.direct call1.bounded call1.binding capacity).1
  have cap2 := originalSlot_capacity_of_stack_frame scratch cap1
  by_cases owned : readPubkey s2 (L.ownerPtr i) = progId
  · have middle := takeover_stack_readback i key executable cap1 scratch
    have owner1 : readPubkey s1 (L.ownerPtr i) = progId := middle.1.symm.trans owned
    have zero := takeover_one_cpi_assigned_zero i key executable env1 call1 capacity reject1 before owner1
    have keep := takeover_one_cpi_owned_readback i key executable env2 call2 cap2 owned
    rw [keep.2, middle.2]
    exact zero
  · exact takeover_one_cpi_assigned_zero i key executable env2 call2 cap2 reject2 owned after

/-- Account fields observed by the vault ledger, allowing only the two takeover counters to vary. -/
structure TakeoverAccountEq (a b : ChainAcct) : Prop where
  owner : b.owner = a.owner
  size : b.data.size = a.data.size
  bytes : ∀ off, off < a.data.size → (off < 280 ∨ 296 ≤ off) →
    byteArrayRead b.data off = byteArrayRead a.data off

namespace TakeoverAccountEq

theorem of_data {a b : ChainAcct} (owner : b.owner = a.owner) (data : b.data = a.data) :
    TakeoverAccountEq a b :=
  ⟨owner, congrArg ByteArray.size data, fun _ _ _ => congrArg (fun d => byteArrayRead d _) data⟩

theorem trans {a b c : ChainAcct} (ab : TakeoverAccountEq a b) (bc : TakeoverAccountEq b c) :
    TakeoverAccountEq a c := by
  refine ⟨bc.owner.trans ab.owner, bc.size.trans ab.size, ?_⟩
  intro off fit outside
  exact (bc.bytes off (ab.size ▸ fit) outside).trans (ab.bytes off fit outside)

theorem byte {a b : ChainAcct} (eq : TakeoverAccountEq a b) (off : Nat)
    (outside : off < 280 ∨ 296 ≤ off) : byteArrayRead b.data off = byteArrayRead a.data off := by
  by_cases fit : off < a.data.size
  · exact eq.bytes off fit outside
  · simp only [byteArrayRead, eq.size, fit, dite_false]

theorem magic {a b : ChainAcct} (eq : TakeoverAccountEq a b) :
    byteArrayReadU32 b.data 0 = byteArrayReadU32 a.data 0 := by
  apply byteArrayReadU32_eq_of_bytes
  intro i hi
  exact eq.byte (0 + i) (Or.inl (by omega))

theorem word {a b : ChainAcct} (eq : TakeoverAccountEq a b) (off : Nat)
    (fit : off + 8 ≤ a.data.size) (outside : off + 8 ≤ 280 ∨ 296 ≤ off) :
    byteArrayReadU64 b.data off = byteArrayReadU64 a.data off := by
  apply byteArrayReadU64_eq_of_bytes
  intro i hi
  apply eq.bytes (off + i) (by omega)
  omega

theorem receipt_data {a b : ChainAcct} (eq : TakeoverAccountEq a b)
    (size : a.data.size = PvRecOff.size.toNat) : b.data = a.data := by
  apply byteArray_ext_of_read_eq eq.size
  intro off fit
  rw [eq.size] at fit
  apply eq.bytes off fit
  left
  change a.data.size = 152 at size
  omega

end TakeoverAccountEq

/-- The exact ledger follows from preserved owned fields and exclusion of new receipt magic. -/
theorem takeover_ledger_of_account_fields {progId vault : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat}
    (owned : ∀ k a, c.accts k = some a → a.owner = progId →
      ∃ b, post.accts k = some b ∧ TakeoverAccountEq a b)
    (assigned : ∀ k b, post.accts k = some b → b.owner = progId →
      (∃ a, c.accts k = some a ∧ a.owner = progId ∧ TakeoverAccountEq a b) ∨
        byteArrayReadU32 b.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    constructor
    · rintro ⟨b, hb, bo, bs, bm, bv⟩
      rcases assigned k b hb bo with ⟨a, ha, ao, eq⟩ | zero
      · have size : a.data.size = PvRecOff.size.toNat := eq.size.symm.trans bs
        have data := eq.receipt_data size
        exact ⟨a, ha, ao, size, data ▸ bm, data ▸ bv⟩
      · change byteArrayReadU32 b.data 0 = MAGIC_PVREC at bm
        rw [zero] at bm
        exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_PVREC) bm)
    · rintro ⟨a, ha, ao, size, magic, binding⟩
      obtain ⟨b, hb, eq⟩ := owned k a ha ao
      have data := eq.receipt_data size
      exact ⟨b, hb, eq.owner.trans ao, eq.size.trans size, data ▸ magic, data ▸ binding⟩
  obtain ⟨a, ha, ao, size, magic⟩ := inv.vaultLive
  obtain ⟨b, hb, eq⟩ := owned vault a ha ao
  have receiptData (k : Pubkey) (hk : k ∈ keys) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨r, hr, ro, rs, _, _⟩ := inv.receipts.sound k hk
    obtain ⟨r', hr', req⟩ := owned k r hr ro
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hr, AgaveAuto.acctOrEmpty_eq_of_lookup hr']
    exact req.receipt_data rs
  apply vault_ledger_of_fields receipts ⟨b, hb, eq.owner.trans ao, eq.size.trans size,
    eq.magic.trans magic⟩
  · unfold vaultTotalShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb,
      eq.word PvOff.totalShares.toNat (by
      rw [size]
      decide) (by decide)]
  · unfold vaultTotalPendingShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb,
      eq.word PvOff.totalPendingShares.toNat (by
      rw [size]
      decide) (by decide)]
  · intro k hk
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (receiptData k hk)
  · intro k hk
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData k hk)
  · exact inv

/-- Every counter byte remains inside the vault's immutable original slot window. -/
theorem takeover_counter_in_window {ι : Type} (L : OriginalSlotLayout ι) (i : ι) {x : Ptr}
    (hit : inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16 x) : L.inWindow i x := by
  have dp := L.dataPtr_toNat i
  have fits := L.fits i
  have addr : (L.dataPtr i + PvOff.totalTakeoverFees).toNat = (L.slotPtr i).toNat + 368 := by
    rw [u64_add_toNat_noWrap (by
      rw [dp]
      change (L.slotPtr i).toNat + 88 + 280 < 2 ^ 64
      omega), dp]
    rfl
  unfold inSpan at hit
  rw [addr] at hit
  change _ ≤ _ ∧ _ < _ + (16 : Nat) at hit
  unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
  omega

/-- Counter-only writes preserve a slot byte whenever it is outside that slot's counter offsets. -/
theorem takeover_counter_clean {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (vault i : ι) (frame : MemStackOr s t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    {x : Ptr} (inside : L.inWindow i x)
    (outside : ¬ inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16 x) : t.mem x = s.mem x := by
  apply frame x
  rintro (stack | counter)
  · exact Nat.not_lt_of_ge (Nat.le_trans (L.above i) inside.1) stack
  · by_cases same : vault = i
    · exact outside (same ▸ counter)
    · exact L.window_disjoint same (takeover_counter_in_window L vault counter) inside

/-- Readback of a counter-only suffix preserves all ledger-observed fields in every original slot. -/
theorem takeover_counter_readback {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (vault i : ι) (key : Pubkey) (executable : Bool) (capacity : L.Capacity s)
    (frame : MemStackOr s t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16)) :
    TakeoverAccountEq (readChainAcctFromSlot s key (L.slotPtr i) executable)
      (readChainAcctFromSlot t key (L.slotPtr i) executable) := by
  have fits := L.fits i
  have dp := L.dataPtr_toNat i
  have op := L.ownerPtr_toNat i
  have lp := L.lengthPtr_toNat i
  have counterAddr : (L.dataPtr i + PvOff.totalTakeoverFees).toNat = (L.slotPtr i).toNat + 368 := by
    rw [u64_add_toNat_noWrap (by
      rw [dp]
      change (L.slotPtr i).toNat + 88 + 280 < 2 ^ 64
      omega), dp]
    rfl
  have header (x : Ptr) (low : (L.slotPtr i).toNat ≤ x.toNat)
      (high : x.toNat < (L.slotPtr i).toNat + 88) : t.mem x = s.mem x := by
    apply takeover_counter_clean vault i frame
    · unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
      omega
    · intro hit
      unfold inSpan at hit
      rw [counterAddr] at hit
      omega
  have len : t.readU64 (L.lamportsPtr i + 8) = s.readU64 (L.lamportsPtr i + 8) := by
    apply readU64_eq_of_memEqRange (by
      rw [lp]
      omega)
    intro x hit
    unfold inSpan at hit
    rw [lp] at hit
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit
    exact header x (by omega) (by omega)
  have lengthAddr : L.slotPtr i + ABI.accDataLenOffset = L.lamportsPtr i + 8 := by
    change _ = L.slotPtr i + ABI.accLamportsOffset + 8
    rw [u64_add_assoc]
    rfl
  have length : t.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
      s.readU64 (L.slotPtr i + ABI.accDataLenOffset) := by rw [lengthAddr, len]
  refine ⟨?_, ?_, ?_⟩
  · change readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i)
    apply readPubkey_eq_of_memEqRange (by
      rw [op]
      omega)
    intro x hit
    unfold inSpan at hit
    rw [op] at hit
    change _ ≤ _ ∧ _ < _ + (32 : Nat) at hit
    exact header x (by omega) (by omega)
  · simp only [readChainAcctFromSlot_size, length]
  · intro off fit outside
    simp only [readChainAcctFromSlot_size] at fit
    rw [readChainAcctFromSlot_byte _ _ _ _ _ (by
      rw [length]
      exact fit),
      readChainAcctFromSlot_byte _ _ _ _ _ fit]
    change t.mem (L.dataPtr i + UInt64.ofNat off) = s.mem (L.dataPtr i + UInt64.ofNat off)
    have cap := capacity i
    rw [← lengthAddr] at cap
    have addr : (L.dataPtr i + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [dp]
        unfold OriginalSlotLayout.capacity at cap
        omega), dp]
    apply takeover_counter_clean vault i frame
    · unfold OriginalSlotLayout.inWindow
      rw [addr]
      omega
    · intro hit
      unfold inSpan at hit
      rw [counterAddr, addr] at hit
      change _ ≤ _ ∧ _ < _ + (16 : Nat) at hit
      omega

/-- Stack intervals and accepted external original-slot calls, without ledger assumptions. -/
inductive TakeoverCalls {ι : Type} (L : OriginalSlotLayout ι) (progId : Pubkey) :
    SvmState → SvmState → Prop where
  | stack {s t} (frame : MemStackOr s t (fun _ => False)) : TakeoverCalls L progId s t
  | cpi {s t call} (env : CpiAgaveStrict progId s.cpiHandler)
      (step : OriginalSlotCall L call s t)
      (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem)) : TakeoverCalls L progId s t
  | seq {s u t} (first : TakeoverCalls L progId s u) (second : TakeoverCalls L progId u t) :
      TakeoverCalls L progId s t

namespace TakeoverCalls

theorem capacity {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (before : L.Capacity s) : L.Capacity t := by
  induction calls with
  | stack frame => exact originalSlot_capacity_of_stack_frame frame before
  | cpi env step reject =>
    exact (originalSlot_cpi_preserves step.ok step.direct step.bounded step.binding before).1
  | seq first second ih1 ih2 => exact ih2 (ih1 before)

theorem owned {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (before : L.Capacity s)
    (i : ι) (key : Pubkey) (executable : Bool) (owner : readPubkey s (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  induction calls with
  | stack frame => exact takeover_stack_readback i key executable before frame
  | cpi env step reject => exact takeover_one_cpi_owned_readback i key executable env step before owner
  | seq first second ih1 ih2 =>
    have ab := ih1 before owner
    have bc := ih2 (first.capacity before) (ab.1.trans owner)
    exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

theorem assigned_zero {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (capacity : L.Capacity s)
    (i : ι) (key : Pubkey) (executable : Bool)
    (before : readPubkey s (L.ownerPtr i) ≠ progId) (after : readPubkey t (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) executable).data 0 = 0 := by
  induction calls with
  | stack frame =>
    have same := (takeover_stack_readback i key executable capacity frame).1
    exact False.elim (before (same.symm.trans after))
  | cpi env step reject =>
    exact takeover_one_cpi_assigned_zero i key executable env step capacity reject before after
  | @seq s u t first second ih1 ih2 =>
    by_cases owner : readPubkey u (L.ownerPtr i) = progId
    · have zero := ih1 capacity before owner
      have keep := second.owned (first.capacity capacity) i key executable owner
      rw [keep.2]
      exact zero
    · exact ih2 (first.capacity capacity) owner after

end TakeoverCalls

/-- Committing the unchanged entry serialization preserves the exact receipt ledger. -/
theorem takeover_entry_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix progId hCpi)) := by
  have frame : AgaveAuto.AccountFrame c
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix progId hCpi)) (fun _ => False) := by
    apply AgaveAuto.accountFrame_of_avoid (pid := progId)
      (s := serializeTxWithCpi c metas signers ix progId hCpi)
      (t := serializeTxWithCpi c metas signers ix progId hCpi)
      bounds rfl (W := fun _ => False) (fun _ _ => rfl)
    intro j hj nd clean x inside
    exact id
  apply takeover_ledger_of_account_fields
  · intro k a old owner
    obtain ⟨b, post, bo, bd, _⟩ := frame.present k a (by simp) old
    exact ⟨b, post, TakeoverAccountEq.of_data bo bd⟩
  · intro k b post owner
    cases old : c.accts k with
    | none =>
      right
      have empty := ByteArray.size_eq_zero_iff.mp (frame.absent k (by simp) old b post).2
      rw [empty]
      rfl
    | some a =>
      obtain ⟨d, hd, ho, data, _⟩ := frame.present k a (by simp) old
      have same := Option.some.inj (post.symm.trans hd)
      subst d
      exact Or.inl ⟨a, rfl, ho ▸ owner, TakeoverAccountEq.of_data ho data⟩
  · exact inv

/-- Accepted original-slot CPIs and the counter suffix preserve the exact committed share ledger. -/
theorem takeover_cpi_counter_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {u t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (counterSlot : OriginalSlotIndex (txAccSpecs c metas signers))
    (calls : TakeoverCalls (txSlotLayout c metas signers ix progId hCpi bounds) progId
      (serializeTxWithCpi c metas signers ix progId hCpi) u)
    (counter : MemStackOr u t
      (inSpan ((txSlotLayout c metas signers ix progId hCpi bounds).dataPtr counterSlot +
        PvOff.totalTakeoverFees) 16))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  let pre := serializeTxWithCpi c metas signers ix progId hCpi
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix progId hCpi bounds
  have capU := calls.capacity cap
  have ownedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (owner : readPubkey pre (L.ownerPtr i) = progId) :
      TakeoverAccountEq (readChainAcctFromSlot pre key (L.slotPtr i) exec)
        (readChainAcctFromSlot t key (L.slotPtr i) exec) := by
    have keep := calls.owned cap i key exec owner
    exact (TakeoverAccountEq.of_data keep.1 keep.2).trans
      (takeover_counter_readback counterSlot i key exec capU counter)
  have assignedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (before : readPubkey pre (L.ownerPtr i) ≠ progId)
      (after : readPubkey t (L.ownerPtr i) = progId) :
      byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) exec).data 0 = 0 := by
    have eq := takeover_counter_readback counterSlot i key exec capU counter
    have owner : readPubkey u (L.ownerPtr i) = progId := eq.owner.symm.trans after
    exact eq.magic.trans (calls.assigned_zero cap i key exec before owner)
  apply takeover_ledger_of_account_fields (c := commitTx c metas signers pre)
  · intro key a old owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers pre writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot pre key (L.slotPtr i) (c.acctOrEmpty key).executable = a :=
        Option.some.inj (lookup.symm.trans old)
      have initial : readPubkey pre (L.ownerPtr i) = progId := by
        change (readChainAcctFromSlot pre key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
        rw [same, owner]
      have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
      rw [same] at eq
      exact ⟨_, commitTx_writable_at_slot c metas signers t writable hj keyEq nd, eq⟩
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers pre readonly] at old
      exact ⟨a, (commitTx_readOnly_eq c metas signers t readonly).trans old,
        TakeoverAccountEq.of_data rfl rfl⟩
  · intro key b post owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers t writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable = b :=
        Option.some.inj (lookup.symm.trans post)
      by_cases initial : readPubkey pre (L.ownerPtr i) = progId
      · left
        have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
        rw [same] at eq
        exact ⟨_, commitTx_writable_at_slot c metas signers pre writable hj keyEq nd, initial, eq⟩
      · right
        have final : readPubkey t (L.ownerPtr i) = progId := by
          change (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
          rw [same, owner]
        have zero := assignedSlot i key (c.acctOrEmpty key).executable initial final
        rwa [same] at zero
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers t readonly] at post
      exact Or.inl ⟨b, (commitTx_readOnly_eq c metas signers pre readonly).trans post, owner,
        TakeoverAccountEq.of_data rfl rfl⟩
  · exact takeover_entry_commit_preserves bounds inv

theorem takeover_cursor_stack {s v : SvmState} {cur next : Ptr}
    (frame : MemStackOr s v (fun _ => False)) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v := by
  have agree (x : Ptr) (above : STACK_MEM_HI.toNat ≤ x.toNat) : v.mem x = s.mem x := by
    apply frame x
    rintro (low | impossible)
    · omega
    · exact impossible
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

/-- Successful readonly-trail marshaling certifies nonduplicate original slots for every iteration. -/
theorem takeover_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf : Ptr} {i count : UInt64}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (prep : MemStackOr pre s (fun _ => False))
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (start remaining : Nat) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ 16) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + 184) (buf + 944)
      i count v = .ok () w) :
    ∀ j, ∀ (_ : start ≤ j) (_ : j < start + remaining), (specs[j]'(by omega)).isDup = false := by
  induction remaining generalizing start i v with
  | zero =>
    intro j low high
    omega
  | succ remaining ih =>
    have startFit : start < specs.length := by omega
    have ilt : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 16
      omega)
    have more : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have inc : (i + 1).toNat = i.toNat + 1 := u64_add_ofNat_toNat_noWrap (by
      change i.toNat + 1 < 2 ^ 64
      omega)
    rw [appendTrailReadonlyLoop] at run
    simp only [ilt, more, dite_true, ite_true] at run
    obtain ⟨_, z, req, run⟩ := (bind_ok_iff ..).mp run
    have marker : v.readU8 (accPtr ACC_MEM_LO specs start) = ABI.nonDupMarker := by
      unfold PercolatorVault.requireNonDup at req
      svm_symexec req
      assumption
    have unchanged : z = v := by
      unfold PercolatorVault.requireNonDup at req
      svm_symexec req
      assumption
    subst z
    have above : STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO specs start).toNat := by
      rw [valid.accPtr_toNat (Nat.le_of_lt startFit)]
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have atPre : pre.mem (accPtr ACC_MEM_LO specs start) = ABI.nonDupMarker := by
      have agree := sc.agreeAccMem bg.room.2 _ above
      have agreePre : s.mem (accPtr ACC_MEM_LO specs start) = pre.mem (accPtr ACC_MEM_LO specs start) := by
        apply prep _
        rintro (low | impossible)
        · omega
        · exact impossible
      exact agreePre.symm.trans (agree.symm.trans marker)
    have nd := nonDup_of_marker_on_validInput valid startFit atPre
    let L := originalSlotLayoutOfValid valid
    let idx : OriginalSlotIndex specs := ⟨⟨start, startFit⟩, nd⟩
    have window : AccWindow (accPtr ACC_MEM_LO specs start) := by
      refine ⟨L.above idx, ?_⟩
      have := L.fits idx
      dsimp only [L, idx, originalSlotLayoutOfValid] at this
      omega
    obtain ⟨_, z, rm, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, u, ri, run⟩ := (bind_ok_iff ..).mp run
    have mo : buf + 184 + i * 16 = buf + UInt64.ofNat (184 + i.toNat * 16) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.reduceOfNat]
      exact u64_add_assoc ..
    have io : buf + 944 + i * 56 = buf + UInt64.ofNat (944 + i.toNat * 56) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.reduceOfNat]
      exact u64_add_assoc ..
    have off (n : Nat) (hn : n < 1928) :
        (buf + UInt64.ofNat n).toNat = buf.toNat + n := by
      apply u64_add_ofNat_toNat_noWrap
      have bNat := bg.bNat
      have room := bg.room.1
      have hi := bg.room.2
      change buf.toNat = s.stackSp.toNat - 1928 at bNat
      change 1928 ≤ s.stackSp.toNat at room
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega
    have mf : (buf + 184 + i * 16).toNat = buf.toNat + 184 + i.toNat * 16 := by
      rw [mo, off _ (by omega)]
      omega
    have inf : (buf + 944 + i * 56).toNat = buf.toNat + 944 + i.toNat * 56 := by
      rw [io, off _ (by omega)]
      omega
    have spanM : buf.toNat ≤ (buf + 184 + i * 16).toNat ∧
        (buf + 184 + i * 16).toNat + 16 ≤ s.stackSp.toNat := by
      rw [mf]
      have bNat := bg.bNat
      have room := bg.room.1
      change buf.toNat = s.stackSp.toNat - 1928 at bNat
      change 1928 ≤ s.stackSp.toNat at room
      constructor
      · omega
      · omega
    have spanI : buf.toNat ≤ (buf + 944 + i * 56).toNat ∧
        (buf + 944 + i * 56).toNat + 56 ≤ s.stackSp.toNat := by
      rw [inf]
      have bNat := bg.bNat
      have room := bg.room.1
      change buf.toNat = s.stackSp.toNat - 1928 at bNat
      change 1928 ≤ s.stackSp.toNat at room
      constructor
      · omega
      · omega
    have rmList : writeMetasList (buf + 184 + i * 16)
        [(accPtr ACC_MEM_LO specs start, 0, 0)] v = .ok () z := bind_unit_ok rm rfl
    have riList : writeInfosList (buf + 944 + i * 56)
        [accPtr ACC_MEM_LO specs start] z = .ok () u := bind_unit_ok ri rfl
    have scZ := sc.step_writeMetasList spanM rmList
    have scU := scZ.step_writeInfosList spanI bg.room.2 (by
      intro a member
      simpa only [List.mem_singleton.mp member] using window) riList
    have frameU : MemStackOr s u (fun _ => False) := by
      intro x outside
      apply scU.agreeAccMem bg.room.2
      by_cases above : STACK_MEM_HI.toNat ≤ x.toNat
      · exact above
      · exact False.elim (outside (Or.inl (Nat.lt_of_not_ge above)))
    intro j low high
    by_cases same : j = start
    · subst j
      exact nd
    · have remainingPos : 0 < remaining := by
        omega
      have next : i + 1 < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
      simp only [next, ite_true] at run
      obtain ⟨cur, z, cursor, tail⟩ := (bind_ok_iff ..).mp run
      have cursorPre := valid.nextCursor_at startFit
      have cursorS := takeover_cursor_stack prep window cursorPre
      have cursorU := takeover_cursor_stack frameU window cursorS
      rw [cursorU] at cursor
      cases cursor
      exact ih (i := i + 1) scU (start + 1) (by omega) (by omega) tail j (by omega) (by omega)

private def takeoverBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s.readU64 (accs + k))

private def takeoverBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 1, 0), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0), (s.readU64 (accs + 56), 1, 0),
    (s.readU64 (accs + 64), 0, 1)]

/-- The compiled liquidation helper checks every trailing marker before its actual syscall. -/
theorem takeover_liquidate_trail_checked
    {specs : List SerializedAccSpec} {ixLen : UInt64} {pre : SvmState}
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (prep : MemStackOr pre s (fun _ => False))
    (start : Nat) (fit : start + count.toNat ≤ specs.length)
    (trailEq : 0 < count → trail = accPtr ACC_MEM_LO specs start)
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    count.toNat ≤ 16 ∧ ∀ j, ∀ (_ : start ≤ j) (_ : j < start + count.toNat),
      (specs[j]'(by omega)).isDup = false := by
  unfold cpiTakeoverLiquidateSigned at run
  obtain ⟨_, z, req, run⟩ := (bind_ok_iff ..).mp run
  have required := (require_ok_iff ..).mp req
  have bound : count.toNat ≤ 16 := by
    have bound : count ≤ 16 := of_decide_eq_true required.1
    exact UInt64.le_iff_toNat_le.mp bound
  have same : z = s := required.2
  subst z
  iterate 9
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
  obtain ⟨_, s18, w18, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s19, w19, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s20, w20, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s21, w21, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s22, w22, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  have allocSpec := SplTokenSpecs.stackAlloc_ok (by decide) (by
    change 1928 ≤ s.stackSp.toNat
    omega) alloc
  have bg : CpiScratchBudget s 1928 buf := by
    refine ⟨⟨?_, hi⟩, ?_, allocSpec.1⟩
    · change 1928 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 1928 < s.stackSp.toNat
        omega)
  have bn : buf.toNat + 1928 = s.stackSp.toNat := by
    have bNat := bg.bNat
    change buf.toNat = s.stackSp.toNat - 1928 at bNat
    omega
  have off (k : Ptr) (hk : k.toNat ≤ 1928) : (buf + k).toNat = buf.toNat + k.toNat :=
    bg.off_toNat hk
  have sc1 : CpiScratchFrame buf s.stackSp s s1 := CpiScratchFrame.of_alloc (by decide) alloc
  have sc2 := sc1.step_storeU8 (by
    rw [u64_add_0, off 1840 (by decide)]
    change buf.toNat ≤ buf.toNat + 1840 ∧ buf.toNat + 1840 + 1 ≤ s.stackSp.toNat
    omega) w2
  have sc3 := sc2.step_storeU8 (by
    rw [u64_add_assoc, show (1840 : Ptr) + 1 = 1841 from rfl, off 1841 (by decide)]
    change buf.toNat ≤ buf.toNat + 1841 ∧ buf.toNat + 1841 + 1 ≤ s.stackSp.toNat
    omega) w3
  have sc4 := sc3.step_storeU64 (by
    rw [u64_add_assoc, show (1840 : Ptr) + 2 = 1842 from rfl, off 1842 (by decide)]
    change buf.toNat ≤ buf.toNat + 1842 ∧ buf.toNat + 1842 + 8 ≤ s.stackSp.toNat
    omega) w4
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
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w18
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w19
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w20
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w21
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w22
  have metasRun : writeMetasList (buf + 40) (takeoverBaseEntries s accs) s4 = .ok () s13 := by
    simp only [takeoverBaseEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd,
      bind_ok_iff, pure_ok_iff]
    exact ⟨(), s5, w5, (), s6, w6, (), s7, w7, (), s8, w8, (), s9, w9, (), s10, w10, (), s11, w11, (), s12,
      w12, (), s13, w13, True.intro, rfl⟩
  have infosRun : writeInfosList (buf + 440) (takeoverBaseViews s accs) s13 = .ok () s22 := by
    simp only [takeoverBaseViews, List.map_cons, List.map_nil, writeInfosList,
      u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s14, w14, (), s15, w15, (), s16, w16, (), s17, w17, (), s18, w18, (), s19, w19, (), s20, w20,
      (), s21, w21, (), s22, w22, True.intro, rfl⟩
  have baseWindows : ∀ a ∈ takeoverBaseViews s accs, AccWindow a := by
    intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact windows k hk
  have mBound : (buf + 40).toNat + 16 * (takeoverBaseEntries s accs).length ≤ s.stackSp.toNat := by
    rw [off 40 (by decide)]
    change buf.toNat + 40 + 16 * 9 ≤ s.stackSp.toNat
    omega
  have iBound : (buf + 440).toNat + 56 * (takeoverBaseViews s accs).length ≤ s.stackSp.toNat := by
    rw [off 440 (by decide)]
    change buf.toNat + 440 + 56 * 9 ≤ s.stackSp.toNat
    omega
  have sc13 := sc4.step_writeMetasList ⟨by
    rw [off 40 (by decide)]
    change buf.toNat ≤ buf.toNat + 40
    omega, mBound⟩ metasRun
  have sc22 := sc13.step_writeInfosList ⟨by
    rw [off 440 (by decide)]
    change buf.toNat ≤ buf.toNat + 440
    omega, iBound⟩ hi baseWindows infosRun
  refine ⟨bound, ?_⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd, trailEq positive] at trailRun
    exact takeover_trail_nondup valid prep bg sc22 start count.toNat (by simp) bound fit trailRun
  · have zero : count.toNat = 0 := by
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change count.toNat ≤ 0 at bound
      omega
    intro j low high
    omega

/-- Successful syscalls retain callback, linked-program configuration and the caller stack pointer. -/
theorem takeover_call_config {call : CpiCallArgs} {s t : SvmState}
    (run : CpiStep call 0 s t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.stackSp = s.stackSp := by
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s t 0 run
  refine ⟨metadata.2.2.2.2.2.2.2.2, ?_, metadata.1⟩
  unfold CpiStep sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · split at run
          · cases run
          · split at run
            · cases run
            · split at run
              · cases run
              · cases run
                rfl

/-- Callback and linked-program configuration, independent of account-memory writes. -/
def TakeoverConfig {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

namespace TakeoverConfig

theorem pureM {α : Type} {m : SolanaM α} (pure : PureM m) : TakeoverConfig m := by
  intro s a t run
  rw [pure s a t run]
  exact ⟨rfl, rfl⟩

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (first : TakeoverConfig m) (second : ∀ a, TakeoverConfig (f a)) : TakeoverConfig (m >>= f) := by
  intro s b t run
  obtain ⟨a, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have ab := first s a u head
  have bc := second a u b t tail
  exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

theorem ite {α : Type} (p : Prop) [Decidable p] {m n : SolanaM α}
    (left : p → TakeoverConfig m) (right : ¬ p → TakeoverConfig n) :
    TakeoverConfig (if p then m else n) := by
  split
  · exact left ‹p›
  · exact right ‹¬ p›

theorem store8 (p off : Ptr) (value : UInt8) : TakeoverConfig (storeU8 p off value) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem store64 (p off value : Ptr) : TakeoverConfig (storeU64 p off value) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem alloc (size : Ptr) : TakeoverConfig (stackAlloc size) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem write_meta (p a : Ptr) (w sg : UInt8) : TakeoverConfig (writeMeta p a w sg) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem info (p a : Ptr) : TakeoverConfig (writeAccountInfo p a) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem instruction (p k m n d len : Ptr) : TakeoverConfig (writeInstruction p k m n d len) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem seeds (p k : Ptr) (bump : UInt8) : TakeoverConfig (writePvPdaSeeds p k bump) := by
  intro s a t run
  cases run
  exact ⟨rfl, rfl⟩

theorem syscall (p infos n seeds ns : Ptr) : TakeoverConfig (sysInvokeSignedC p infos n seeds ns) := by
  intro s rc t run
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s t rc run
  refine ⟨metadata.2.2.2.2.2.2.2.2, ?_⟩
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · split at run
          · cases run
          · split at run
            · cases run
            · split at run
              · cases run
              · cases run
                rfl

end TakeoverConfig

theorem TakeoverConfig.mulDiv (a b d : UInt64) : TakeoverConfig (Math.mulDiv64 a b d) := by
  intro s q t run
  rcases MathSpecs.mulDiv64_state_eq a b d q s t run with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem TakeoverConfig.mulDivCeil (a b d : UInt64) : TakeoverConfig (Math.mulDiv64Ceil a b d) := by
  unfold Math.mulDiv64Ceil
  repeat'
    first
    | exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
    | exact TakeoverConfig.mulDiv _ _ _
    | refine TakeoverConfig.bind ?_ (fun _ => ?_)
    | refine TakeoverConfig.ite _ (fun _ => ?_) (fun _ => ?_)

theorem TakeoverConfig.clock (p : Ptr) : TakeoverConfig (sysGetClock p) := by
  intro s a t run
  unfold sysGetClock at run
  split at run
  · cases run
    exact ⟨rfl, rfl⟩
  · split at run
    · cases run
    · cases run
      exact ⟨rfl, rfl⟩

private theorem takeover_scale_pure (a b : UInt64) : PureM (OracleAdapter.scaleU64ToE6 a b) := by
  unfold OracleAdapter.scaleU64ToE6
  exact SvmPeel.PureOp.pureM

private theorem takeover_scale_ceil_pure (a b : UInt64) :
    PureM (OracleAdapter.scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨takeover_scale_pure a b⟩
  unfold OracleAdapter.scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM

private theorem takeover_div_pure (a b c : UInt64) : PureM (OracleAdapter.divU128By64 a b c) := by
  unfold OracleAdapter.divU128By64
  exact SvmPeel.PureOp.pureM

private theorem takeover_div_ceil_pure (a b c : UInt64) : PureM (OracleAdapter.divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨takeover_div_pure a b c⟩
  unfold OracleAdapter.divU128By64Ceil
  exact SvmPeel.PureOp.pureM

private theorem takeover_scale128_pure (a b c : UInt64) : PureM (OracleAdapter.scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨takeover_scale_pure a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨takeover_div_pure a b c⟩
  unfold OracleAdapter.scaleU128ToE6
  exact SvmPeel.PureOp.pureM

private theorem takeover_parse_feed_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨takeover_scale_pure a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6Ceil a b) :=
    fun a b => ⟨takeover_scale_ceil_pure a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨takeover_div_pure a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64Ceil a b c) :=
    fun a b c => ⟨takeover_div_ceil_pure a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.scaleU128ToE6 a b c) :=
    fun a b c => ⟨takeover_scale128_pure a b c⟩
  unfold OracleAdapter.parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

/-- The live-spot prefix consumes stack scratch and leaves all account memory unchanged. -/
theorem takeover_spot_config {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (_room : 128 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨takeover_parse_feed_pure feed a b c ft p q m cs ct⟩
  have cfg : TakeoverConfig (pvTakeoverSpotGap ammData mData feed mid) := by
    unfold pvTakeoverSpotGap OracleAdapter.getClockSlotAndTs
    repeat'
      first
      | exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
      | exact TakeoverConfig.alloc _
      | exact TakeoverConfig.clock _
      | exact TakeoverConfig.mulDiv _ _ _
      | exact TakeoverConfig.mulDivCeil _ _ _
      | refine TakeoverConfig.bind ?_ (fun _ => ?_)
      | refine TakeoverConfig.ite _ (fun _ => ?_) (fun _ => ?_)
  exact cfg s gap t run

theorem takeover_handler_commit_phases {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim,
      count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧
      ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable vault) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 vault.dataPtr PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
          storeU64 vault.dataPtr PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  let entry : TakeoverEntry input s vault vaultPfl percProg vaultFeeTok victimPfl := {
    count := n
    slice := ix
    program := progId
    amm := ammCtx
    dex := dex
    market := mkt
    mint := mint
    dexVault := dexVault
    token := tokProg
    auth := vaultAuthPda
    feed := feedAcc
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
    cursor10 := hcursor_10
    cursor11 := hcursor_11
    markers := by
      intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    owner := hreq_14
    size := hreq_15
    magic := hreq_16 }
  obtain ⟨gap, g, gapRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨gapHandler, gapLinked⟩ := takeover_spot_config (by omega) hi gapRun
  have gapEffects := takeover_spot_stack (by omega) hi gapRun
  have gapFrame := gapEffects.1
  have gapStack := gapEffects.2
  svm_symexec +split run
  all_goals
    have prefixStack : MathSpecs.StackStep s g₁₀ 200 := by
      have low := gapStack.1
      have high := gapStack.2
      have low' := hstack.1
      have high' := hstack.2
      constructor
      · omega
      · omega
    first
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok trailStart g₁₀) ∨
          (¬ 0 < n - 13 ∧ trailStart = 0)) := Or.inl ⟨hc, hcursor_12⟩
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok 0 g₁₀) ∨
          (¬ 0 < n - 13 ∧ (0 : Ptr) = 0)) := Or.inr ⟨hc, rfl⟩
    have pointers : ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map
        (fun k => g₁₀.readU64 (accs9 + k)) =
        [dex, mkt, victimPfl, vaultFeeTok, mint, dexVault, tokProg, vaultPfl, vaultAuthPda] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals svm_pres_close
    obtain ⟨_, s1, liquidate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨postFee, s2, feeRun, run⟩ := (bind_ok_iff ..).mp run
    split at run
    · rename_i gained
      obtain ⟨accs7, w, alloc, run⟩ := (bind_ok_iff ..).mp run
      try dsimp only at run
      obtain ⟨_, w1, p1, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w2, p2, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w3, p3, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w4, p4, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w5, p5, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w6, p6, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w7, p7, run⟩ := (bind_ok_iff ..).mp run
      have prep : takeoverSweepAccounts dex vaultPfl vaultAuthPda vaultFeeTok mint dexVault tokProg s2 =
          .ok accs7 w7 := by
        simp only [takeoverSweepAccounts, bind_ok_iff, pure_ok_iff]
        exact ⟨accs7, w, alloc, (), w1, p1, (), w2, p2, (), w3, p3, (), w4, p4,
          (), w5, p5, (), w6, p6, (), w7, p7, rfl, rfl⟩
      obtain ⟨_, s3, sweep, finish⟩ := (bind_ok_iff ..).mp run
      refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, _, _, gap, _, _, _,
        postFee, _, s1, s2, s3, entry, rfl, prefixStack, trailing, pointers,
        ?_, ?_, ?_, ?_, liquidate, feeRun, ?_, ?_⟩
      · svm_frame_close
      · simp only [*]
        exact gapHandler
      · simp only [*]
        exact gapLinked
      · assumption
      · exact Or.inl ⟨gained, accs7, _, prep, sweep⟩
      · simp only [gained, ite_true]
        exact finish
    · rename_i noGain
      refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, _, _, gap, _, _, _,
        postFee, _, s1, s2, s2, entry, rfl, prefixStack, trailing, pointers,
        ?_, ?_, ?_, ?_, liquidate, feeRun, ?_, ?_⟩
      · svm_frame_close
      · simp only [*]
        exact gapHandler
      · simp only [*]
        exact gapLinked
      · assumption
      · exact Or.inr ⟨noGain, rfl⟩
      · simp only [noGain, ite_false]
        exact run

/-- Parsing and all twelve fixed cursors identify the thirteen nonduplicate entry slots. -/
theorem takeover_entry_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {vault pfl perc fee victim : AccountView}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : TakeoverEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)
      vault pfl perc fee victim) :
    ∃ b : TxSlotBundle c metas signers ix progId 13,
      (∀ i, b.nonDup i = true) ∧
      [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
        entry.token, pfl, entry.auth, perc, entry.feed] = (List.range 13).map b.slotPtr ∧
      entry.count.toNat = metas.length := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have fields := (SvmStep.ok.inj (entry.parsed.symm.trans valid.parseIxOnly_valid)).1
  have countEq := congrArg Prod.fst fields
  have vaultEq := congrArg (fun p => p.2.1) fields
  dsimp only at countEq vaultEq
  have count : entry.count.toNat = metas.length := by
    rw [countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length]
  have enough : 13 ≤ (txAccSpecs c metas signers).length := by
    have le := UInt64.le_iff_toNat_le.mp entry.enough.1
    change 13 ≤ entry.count.toNat at le
    rw [count, ← txAccSpecs_length] at le
    exact le
  have e0 : vault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := vaultEq
  have c1 := entry.cursor0
  conv at c1 =>
    lhs
    rw [e0]
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at c1
  have e1 : entry.amm = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 :=
    (SvmStep.ok.inj c1).1.symm
  have c2 := entry.cursor1
  conv at c2 =>
    lhs
    rw [e1]
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)] at c2
  have e2 : entry.dex = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 :=
    (SvmStep.ok.inj c2).1.symm
  have c3 := entry.cursor2
  conv at c3 =>
    lhs
    rw [e2]
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)] at c3
  have e3 : entry.market = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 :=
    (SvmStep.ok.inj c3).1.symm
  have c4 := entry.cursor3
  conv at c4 =>
    lhs
    rw [e3]
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)] at c4
  have e4 : victim = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 :=
    (SvmStep.ok.inj c4).1.symm
  have c5 := entry.cursor4
  conv at c5 =>
    lhs
    rw [e4]
  rw [valid.nextCursor_at (by omega : 4 < (txAccSpecs c metas signers).length)] at c5
  have e5 : fee = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 :=
    (SvmStep.ok.inj c5).1.symm
  have c6 := entry.cursor5
  conv at c6 =>
    lhs
    rw [e5]
  rw [valid.nextCursor_at (by omega : 5 < (txAccSpecs c metas signers).length)] at c6
  have e6 : entry.mint = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 :=
    (SvmStep.ok.inj c6).1.symm
  have c7 := entry.cursor6
  conv at c7 =>
    lhs
    rw [e6]
  rw [valid.nextCursor_at (by omega : 6 < (txAccSpecs c metas signers).length)] at c7
  have e7 : entry.dexVault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 :=
    (SvmStep.ok.inj c7).1.symm
  have c8 := entry.cursor7
  conv at c8 =>
    lhs
    rw [e7]
  rw [valid.nextCursor_at (by omega : 7 < (txAccSpecs c metas signers).length)] at c8
  have e8 : entry.token = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8 :=
    (SvmStep.ok.inj c8).1.symm
  have c9 := entry.cursor8
  conv at c9 =>
    lhs
    rw [e8]
  rw [valid.nextCursor_at (by omega : 8 < (txAccSpecs c metas signers).length)] at c9
  have e9 : pfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 9 :=
    (SvmStep.ok.inj c9).1.symm
  have c10 := entry.cursor9
  conv at c10 =>
    lhs
    rw [e9]
  rw [valid.nextCursor_at (by omega : 9 < (txAccSpecs c metas signers).length)] at c10
  have e10 : entry.auth = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 10 :=
    (SvmStep.ok.inj c10).1.symm
  have c11 := entry.cursor10
  conv at c11 =>
    lhs
    rw [e10]
  rw [valid.nextCursor_at (by omega : 10 < (txAccSpecs c metas signers).length)] at c11
  have e11 : perc = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 11 :=
    (SvmStep.ok.inj c11).1.symm
  have c12 := entry.cursor11
  conv at c12 =>
    lhs
    rw [e11]
  rw [valid.nextCursor_at (by omega : 11 < (txAccSpecs c metas signers).length)] at c12
  have e12 : entry.feed = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 12 :=
    (SvmStep.ok.inj c12).1.symm
  have markers := entry.markers
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at markers
  let b : TxSlotBundle c metas signers ix progId 13 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using enough
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
          i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by
        omega
      rcases cases with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
      all_goals simp [eq] }
  refine ⟨b, fun _ => rfl, ?_, count⟩
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  rfl

/-- Stack intervals transport the canonical readonly cursor path unchanged. -/
theorem takeover_trail_path_stack {s t : SvmState} {cur : AccountView} {trail : List AccountView}
    (frame : MemStackOr s t (fun _ => False)) (path : TakeoverTrailPath s cur trail) :
    TakeoverTrailPath t cur trail := by
  induction path with
  | nil cur => exact .nil cur
  | last cur window => exact .last cur window
  | step window cursor tail ih => exact .step window (takeover_cursor_stack frame window cursor) ih

/-- Readonly trail marshaling retains callback and linked-program configuration. -/
theorem takeover_trail_config (cur : AccountView) (metas infos : Ptr) (i count : UInt64) :
    TakeoverConfig (appendTrailReadonlyLoop cur metas infos i count) := by
  induction cur, i using appendTrailReadonlyLoop.induct count with
  | case1 cur i small more ih =>
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_left more]
    refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
    apply TakeoverConfig.ite
    · intro _
      exact TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) ih
    · intro _
      exact TakeoverConfig.pureM (PureM.pure ())
  | case2 cur i small done =>
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_right done]
    exact TakeoverConfig.pureM (PureM.pure ())
  | case3 cur i done =>
    rw [appendTrailReadonlyLoop, dite_eq_right done]
    exact TakeoverConfig.pureM (PureM.pure ())

/-- The actual liquidation helper retains callback and linked-program configuration. -/
theorem takeover_liquidate_config (perc trail : AccountView) (accs qty vk count : Ptr) (bump : UInt8) :
    TakeoverConfig (cpiTakeoverLiquidateSigned perc accs qty vk bump trail count) := by
  unfold cpiTakeoverLiquidateSigned
  iterate 10
    refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 9
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 9
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  apply TakeoverConfig.ite (0 < count)
  · intro _
    refine TakeoverConfig.bind (takeover_trail_config _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
  · intro _
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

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

theorem takeover_append_trail_payload {s v z w : SvmState} {buf : Ptr} {trail : AccountView}
    {entries : List MetaEntry} {views : List AccountView} {n : Nat}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = n) (nv : views.length = n) (bound : n < 25) (window : AccWindow trail)
    (rM : writeMeta (buf + UInt64.ofNat (40 + 16 * n)) trail 0 0 v = .ok () z)
    (rI : writeAccountInfo (buf + UInt64.ofNat (440 + 56 * n)) trail z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ [(trail, 0, 0)]) ∧
    InfosReady s w (buf + 440) (views ++ [trail]) ∧ CpiScratchFrame buf s.stackSp s w ∧
      w.mem (buf + 1840) = v.mem (buf + 1840) := by
  have off (k : Ptr) (hk : k.toNat ≤ 1928) : (buf + k).toNat = buf.toNat + k.toNat :=
    bg.off_toNat hk
  have bn : buf.toNat + 1928 = s.stackSp.toNat := by
    have bNat := bg.bNat
    have room := bg.room.1
    change buf.toNat = s.stackSp.toNat - 1928 at bNat
    change 1928 ≤ s.stackSp.toNat at room
    omega
  have b40 : (buf + 40).toNat = buf.toNat + 40 := off 40 (by decide)
  have b184 : (buf + UInt64.ofNat (40 + 16 * n)).toNat = buf.toNat + (40 + 16 * n) := by
    apply u64_add_ofNat_toNat_noWrap
    have := s.stackSp.toNat_lt
    omega
  have b440 : (buf + 440).toNat = buf.toNat + 440 := off 440 (by decide)
  have b944 : (buf + UInt64.ofNat (440 + 56 * n)).toNat = buf.toNat + (440 + 56 * n) := by
    apply u64_add_ofNat_toNat_noWrap
    have := s.stackSp.toNat_lt
    omega
  have hi := bg.room.2
  have mRun : writeMetasList (buf + UInt64.ofNat (40 + 16 * n)) [(trail, 0, 0)] v = .ok () z := by
    exact bind_unit_ok rM rfl
  have iRun : writeInfosList (buf + UInt64.ofNat (440 + 56 * n)) [trail] z = .ok () w := by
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
  have b1840 : (buf + 1840).toNat = buf.toNat + 1840 := off 1840 (by decide)
  have byteM : z.mem (buf + 1840) = v.mem (buf + 1840) := by
    apply ms.2.2.2.2.2.2
    intro hit
    unfold inSpanNat at hit
    rw [b184, b1840] at hit
    simp only [List.length_cons, List.length_nil] at hit
    omega
  have byteI : w.mem (buf + 1840) = z.mem (buf + 1840) := by
    apply ispec.2.2.2.2.2.2.2
    intro hit
    unfold inSpanNat at hit
    rw [b944, b1840] at hit
    simp only [List.length_cons, List.length_nil] at hit
    omega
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
  have extraI : InfosReady s w (buf + UInt64.ofNat (440 + 56 * n)) [trail] := ⟨by
    simp only [List.length_cons, List.length_nil]
    rw [b944]
    omega, ispec.2.2.2.2.2.2.1⟩
  refine ⟨metasW, ?_, scW, byteI.trans byteM⟩
  apply infos_ready_append (by
    simp only [List.length_append, List.length_cons, List.length_nil, nv]
    rw [b440]
    omega) infosW
  rw [nv, cpiAdvance_offset]
  simpa only [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_mul,
      UInt64.reduceOfNat, UInt64.mul_comm] using extraI

private theorem takeover_cursor_scratch {s v : SvmState} {buf cur next : Ptr}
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

theorem takeover_liquidate_trail_loop_payload
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = 9 + i.toNat) (nv : views.length = 9 + i.toNat)
    (countBound : count.toNat ≤ 16) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + 184) (buf + 944) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + 440) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      w.mem (buf + 1840) = v.mem (buf + 1840) := by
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
      simp only [List.map_nil, List.append_nil]
      exact ⟨metas, infos, sc, True.intro⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      simp only [List.map_nil, List.append_nil]
      exact ⟨metas, infos, sc, True.intro⟩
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
    have mp : buf + 184 + i * 16 = buf + UInt64.ofNat (40 + 16 * (9 + i.toNat)) := by
      simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
        UInt64.reduceOfNat, UInt64.reduceMul]
      rw [UInt64.mul_comm, u64_add_assoc, ← u64_add_assoc (40 : Ptr)]
      rfl
    have ip : buf + 944 + i * 56 = buf + UInt64.ofNat (440 + 56 * (9 + i.toNat)) := by
      simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
        UInt64.reduceOfNat, UInt64.reduceMul]
      rw [UInt64.mul_comm, u64_add_assoc, ← u64_add_assoc (440 : Ptr)]
      rfl
    rw [mp] at rm
    rw [ip] at ri
    exact takeover_append_trail_payload bg sc metas infos ne nv (by omega) window rm ri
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
    have mp : buf + 184 + i * 16 = buf + UInt64.ofNat (40 + 16 * (9 + i.toNat)) := by
      simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
        UInt64.reduceOfNat, UInt64.reduceMul]
      rw [UInt64.mul_comm, u64_add_assoc, ← u64_add_assoc (40 : Ptr)]
      rfl
    have ip : buf + 944 + i * 56 = buf + UInt64.ofNat (440 + 56 * (9 + i.toNat)) := by
      simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
        UInt64.reduceOfNat, UInt64.reduceMul]
      rw [UInt64.mul_comm, u64_add_assoc, ← u64_add_assoc (440 : Ptr)]
      rfl
    rw [mp] at rm
    rw [ip] at ri
    obtain ⟨mz, iz, scz, payloadZ⟩ := takeover_append_trail_payload bg sc metas infos ne nv (by omega) window rm ri
    rw [bind_ok_iff] at run
    obtain ⟨next0, z2, nc, run⟩ := run
    rw [takeover_cursor_scratch bg.room.2 scz window cursor] at nc
    cases nc
    have result := ih scz mz iz (by
      simp only [List.length_append, List.length_singleton, ne]
      omega) (by
      simp only [List.length_append, List.length_singleton, nv]
      omega) (by
      simp only [List.length_cons]
      omega) run
    simp only [List.map_cons, List.append_assoc, List.singleton_append] at result
    exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.trans payloadZ⟩

theorem takeover_liquidate_finish_payload
    {s v w u t : SvmState} {buf seed vk count : Ptr} {perc : AccountView} {bump : UInt8}
    {entries : List MetaEntry} {views : List AccountView}
    (bg : CpiScratchBudget s 1928 buf)
    (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries)
    (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length ≤ 25) (nv : views.length ≤ 25)
    (ec : UInt64.ofNat entries.length = 9 + count)
    (vc : UInt64.ofNat views.length = 9 + count)
    (hdrRun : writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10 v = .ok () w)
    (seeds : writePvPdaSeeds (buf + 1856) vk bump w = .ok seed u)
    (payload : v.mem (buf + 1840) = IxOp.liquidate)
    (tail : (do
      let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t) :
    CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
      entries views ∧
    SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
    CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate := by
  have bn : buf.toNat + 1928 = s.stackSp.toNat := by
    have bNat := bg.bNat
    have room := bg.room.1
    change 1928 ≤ s.stackSp.toNat at room
    change buf.toNat = s.stackSp.toNat - 1928 at bNat
    omega
  have b40 := bg.off_toNat (k := 40) (by decide)
  have b440 := bg.off_toNat (k := 440) (by decide)
  have b1856 := bg.off_toNat (k := 1856) (by decide)
  simp only [UInt64.reduceToNat] at b40 b440 b1856
  have hdrBound : buf.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := bg.room.2
    omega
  have hdr := IxHdrReady.of_write hdrBound hdrRun
  have hs := writeInstruction_ok_spec buf perc.keyPtr (buf + 40) (9 + count)
    (buf + 1840) 10 v w (Nat.le_trans hdrBound (by decide)) hdrRun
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
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 1856) TAG_PV_AUTH vk bump w u seed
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
  have scU := scW.stepSpan (p := buf + 1856) (w := 72) (by
    rw [b1856]
    omega)
    spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {n : Nat} (bound : p.toNat + n ≤ (buf + 1856).toNat) :
      ∀ x, inSpanNat p n x → ¬ inSpanNat (buf + 1856) 72 x := by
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
  let layout : CpiBufLayout := ⟨buf, buf + 40, buf + 440, entries, views, buf + 1856 + 56, 1⟩
  have hdrFinal : IxHdrReady u buf perc.keyPtr (buf + 40)
      (UInt64.ofNat entries.length) (buf + 1840) 10 := by
    rw [ec]
    exact hdrU
  have wire := CpiInvokeSpec.of_slices (L := layout) (program := perc)
    (ix := ⟨buf + 1840, 10⟩) scU metasU infosU hdrFinal
  have b1840 := bg.off_toNat (k := 1840) (by decide)
  have byteW : w.mem (buf + 1840) = v.mem (buf + 1840) := by
    apply hs.2.2.2.2.2.2.2.2.2
    intro hit
    unfold inSpanNat at hit
    simp only [UInt64.reduceToNat] at b1840
    rw [b1840] at hit
    omega
  have byteU : u.mem (buf + 1840) = w.mem (buf + 1840) := by
    apply outside
    intro hit
    unfold inSpanNat at hit
    simp only [UInt64.reduceToNat] at b1840
    rw [b1840, b1856] at hit
    omega
  refine ⟨?_, signedCall_of_checked tail, scU, byteU.trans (byteW.trans payload)⟩
  simpa only [layout, CpiBufLayout.call, vc] using wire

theorem takeover_liquidate_payload_wire
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate ∧ buf.toNat + 1928 = s.stackSp.toNat := by
  unfold cpiTakeoverLiquidateSigned at run
  have hreq : ∀ f : Unit → SolanaM Unit,
      (SolanaM.require (count <= 16) PErr.invalidParams >>= f) s = f () s := by
    intro f
    have bound : count ≤ 16 := UInt64.le_iff_toNat_le.mpr trailing
    simp only [SolanaM.require, bound, decide_true, ite_true]
    rfl
  rw [hreq] at run
  iterate 9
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
  obtain ⟨_, s18, w18, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s19, w19, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s20, w20, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s21, w21, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s22, w22, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  have allocSpec := SplTokenSpecs.stackAlloc_ok (by decide) (by
    change 1928 ≤ s.stackSp.toNat
    omega) alloc
  have bg : CpiScratchBudget s 1928 buf := by
    refine ⟨⟨?_, hi⟩, ?_, allocSpec.1⟩
    · change 1928 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 1928 < s.stackSp.toNat
        omega)
  have bn : buf.toNat + 1928 = s.stackSp.toNat := by
    have bNat := bg.bNat
    change buf.toNat = s.stackSp.toNat - 1928 at bNat
    omega
  have off (k : Ptr) (hk : k.toNat ≤ 1928) : (buf + k).toNat = buf.toNat + k.toNat :=
    bg.off_toNat hk
  have sc1 : CpiScratchFrame buf s.stackSp s s1 := CpiScratchFrame.of_alloc (by decide) alloc
  have sc2 := sc1.step_storeU8 (by
    rw [u64_add_0, off 1840 (by decide)]
    change buf.toNat ≤ buf.toNat + 1840 ∧ buf.toNat + 1840 + 1 ≤ s.stackSp.toNat
    omega) w2
  have sc3 := sc2.step_storeU8 (by
    rw [u64_add_assoc, show (1840 : Ptr) + 1 = 1841 from rfl, off 1841 (by decide)]
    change buf.toNat ≤ buf.toNat + 1841 ∧ buf.toNat + 1841 + 1 ≤ s.stackSp.toNat
    omega) w3
  have sc4 := sc3.step_storeU64 (by
    rw [u64_add_assoc, show (1840 : Ptr) + 2 = 1842 from rfl, off 1842 (by decide)]
    change buf.toNat ≤ buf.toNat + 1842 ∧ buf.toNat + 1842 + 8 ≤ s.stackSp.toNat
    omega) w4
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
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w18
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w19
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w20
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w21
  try simp only [u64_add_assoc, UInt64.reduceAdd] at w22
  have metasRun : writeMetasList (buf + 40) (takeoverBaseEntries s accs) s4 = .ok () s13 := by
    simp only [takeoverBaseEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd,
      bind_ok_iff, pure_ok_iff]
    exact ⟨(), s5, w5, (), s6, w6, (), s7, w7, (), s8, w8, (), s9, w9, (), s10, w10, (), s11, w11, (), s12,
      w12, (), s13, w13, True.intro, rfl⟩
  have infosRun : writeInfosList (buf + 440) (takeoverBaseViews s accs) s13 = .ok () s22 := by
    simp only [takeoverBaseViews, List.map_cons, List.map_nil, writeInfosList,
      u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s14, w14, (), s15, w15, (), s16, w16, (), s17, w17, (), s18, w18, (), s19, w19, (), s20, w20,
      (), s21, w21, (), s22, w22, True.intro, rfl⟩
  have baseWindows : ∀ a ∈ takeoverBaseViews s accs, AccWindow a := by
    intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact windows k hk
  have mBound : (buf + 40).toNat + 16 * (takeoverBaseEntries s accs).length ≤ s.stackSp.toNat := by
    rw [off 40 (by decide)]
    change buf.toNat + 40 + 16 * 9 ≤ s.stackSp.toNat
    omega
  have iBound : (buf + 440).toNat + 56 * (takeoverBaseViews s accs).length ≤ s.stackSp.toNat := by
    rw [off 440 (by decide)]
    change buf.toNat + 440 + 56 * 9 ≤ s.stackSp.toNat
    omega
  have sc13 := sc4.step_writeMetasList ⟨by
    rw [off 40 (by decide)]
    change buf.toNat ≤ buf.toNat + 40
    omega, mBound⟩ metasRun
  have sc22 := sc13.step_writeInfosList ⟨by
    rw [off 440 (by decide)]
    change buf.toNat ≤ buf.toNat + 440
    omega, iBound⟩ hi baseWindows infosRun
  have b1840 := off 1840 (by decide)
  simp only [UInt64.reduceToNat] at b1840
  have payload4 : s4.mem (buf + 1840) = IxOp.liquidate := by
    cases w2
    cases w3
    cases w4
    simp only [u64_add_0, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, u64_add_assoc, UInt64.reduceAdd]
    have ne (i : UInt64) (h : i ≠ 1840) : ((buf + 1840) == buf + i) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have eq := beq_iff_eq.mp yes
      exact h ((UInt64.add_right_inj buf).mp eq).symm
    simp only [ne 1841 (by decide), ne 1842 (by decide), ne 1843 (by decide), ne 1844 (by decide),
      ne 1845 (by decide), ne 1846 (by decide), ne 1847 (by decide), ne 1848 (by decide),
      ne 1849 (by decide), Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  have byteM : s13.mem (buf + 1840) = s4.mem (buf + 1840) := by
    apply (writeMetasList_ok_spec _ _ _ _ (Nat.lt_of_le_of_lt (Nat.le_trans mBound hi) (by decide))
      metasRun).2.2.2.2.2.2
    intro hit
    unfold inSpanNat at hit
    rw [off 40 (by decide), b1840] at hit
    simp only [UInt64.reduceToNat] at hit
    change _ ≤ _ ∧ _ < _ + 16 * 9 at hit
    omega
  have byteI : s22.mem (buf + 1840) = s13.mem (buf + 1840) := by
    apply (writeInfosList_accMem_spec (Nat.le_trans iBound hi)
      baseWindows (sc13.agreeAccMem hi) infosRun).2.2.2.2.2.2.2
    intro hit
    unfold inSpanNat at hit
    rw [off 440 (by decide), b1840] at hit
    simp only [UInt64.reduceToNat] at hit
    change _ ≤ _ ∧ _ < _ + 56 * 9 at hit
    omega
  have payload22 := byteI.trans (byteM.trans payload4)
  have mReady := MetasReady.of_write (Nat.le_trans mBound hi) metasRun
  have iSpec := writeInfosList_accMem_spec (Nat.le_trans iBound hi)
    baseWindows (sc13.agreeAccMem hi) infosRun
  have iReady : InfosReady s s22 (buf + 440) (takeoverBaseViews s accs) :=
    ⟨Nat.le_trans iBound hi, iSpec.2.2.2.2.2.2.1⟩
  have mReady22 := mReady.preserve iSpec.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [off 40 (by decide)] at hx
    rw [off 440 (by decide)] at hy
    change buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 40 + 16 * 9 at hx
    change buf.toNat + 440 ≤ x.toNat ∧ x.toNat < buf.toNat + 440 + 56 * 9 at hy
    omega)
  have lengthE : (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))).length =
      9 + count.toNat := by
    simp only [List.length_append, List.length_map, takeoverBaseEntries, List.length_cons,
      List.length_nil, trailLength]
  have lengthV : (takeoverBaseViews s accs ++ trails).length = 9 + count.toNat := by
    simp only [List.length_append, takeoverBaseViews, List.length_map, List.length_cons,
      List.length_nil, trailLength]
  have castLength : UInt64.ofNat (9 + count.toNat) = 9 + count := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  have finish {v : SvmState} (scV : CpiScratchFrame buf s.stackSp s v)
      (mf : MetasReady v (buf + 40)
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))))
      (ifinal : InfosReady s v (buf + 440) (takeoverBaseViews s accs ++ trails))
      (payloadV : v.mem (buf + 1840) = IxOp.liquidate)
      (run : (do
        writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10
        let seed ← writePvPdaSeeds (buf + 1856) vk bump
        let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
        SolanaM.require (rc == 0) rc) v = .ok () t) :
      ∃ u, CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩
        perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
        SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
        CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate := by
    obtain ⟨_, w, hdrRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
    refine ⟨u, takeover_liquidate_finish_payload bg scV mf ifinal
      (by omega) (by omega) ?_ ?_ hdrRun seeds payloadV tail⟩
    · rw [lengthE, castLength]
    · rw [lengthV, castLength]
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd] at trailRun
    obtain ⟨mf, ifinal, scV, byteV⟩ := takeover_liquidate_trail_loop_payload bg sc22 mReady22 iReady
      (by simp [takeoverBaseEntries]) (by simp [takeoverBaseViews]) trailing
      (by simpa only [UInt64.reduceToNat, Nat.zero_add] using trailLength) trailPath trailRun
    obtain ⟨u, wire⟩ := finish scV mf ifinal (byteV.trans payload22) run
    exact ⟨buf, u, wire.1, wire.2.1, wire.2.2.1, wire.2.2.2, bn⟩
  · simp only [positive, ite_false] at run
    have zero : count.toNat = 0 := by
      have := UInt64.not_lt.mp positive
      have bound : count.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp this
      omega
    have empty : trails = [] := List.eq_nil_of_length_eq_zero (trailLength.trans zero)
    obtain ⟨u, wire⟩ := finish sc22 (by simpa only [empty, List.map_nil, List.append_nil] using mReady22)
      (by simpa only [empty, List.append_nil] using iReady) payload22 run
    exact ⟨buf, u, wire.1, wire.2.1, wire.2.2.1, wire.2.2.2, bn⟩

theorem takeover_deposit_tail_payload_wire
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat := by
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail at run
  obtain ⟨buf, s₁, alloc, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₂, opRun, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₃, amtRun, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₄, hwriteMeta, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₅, hwriteMeta_1, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₆, hwriteMeta_2, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₇, hwriteMeta_3, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₈, hwriteMeta_4, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₉, hwriteMeta_5, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₀, hwriteMeta_6, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₁, hwriteAccountInfo, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₂, hwriteAccountInfo_1, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₃, hwriteAccountInfo_2, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₄, hwriteAccountInfo_3, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₅, hwriteAccountInfo_4, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₆, hwriteAccountInfo_5, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₇, hwriteAccountInfo_6, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₈, hwriteInstruction, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  have allocSpec := SplTokenSpecs.stackAlloc_ok (by decide) (by
    change 1208 ≤ s.stackSp.toNat
    omega) alloc
  have hbuf := allocSpec.1
  have n1208 : (1208 : UInt64).toNat = 1208 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n280 : (280 : UInt64).toNat = 280 := rfl
  have n1136 : (1136 : UInt64).toNat = 1136 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl

  have bg : CpiScratchBudget s 1208 buf := by
    refine ⟨⟨?_, hi⟩, ?_, hbuf⟩
    · change 1208 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 1208 < s.stackSp.toNat
        omega)
  let L := Percolator.Verify.TypedVaultWithdrawCpi.vtLayout buf dex pfl auth fee mint dv tok
  have fit : L.Fits buf s.stackSp := Percolator.Verify.TypedVaultWithdrawCpi.vt_fits bg ..
  have start : CpiScratchFrame buf s.stackSp s s₁ := by
    rw [allocSpec.2.2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have sc2 := start.step_storeU8 (by
    rw [u64_add_0, bg.off_toNat (k := 1120) (by decide)]
    constructor
    · omega
    · change buf.toNat + 1120 + 1 ≤ s.stackSp.toNat
      omega) opRun
  have sc3 := sc2.step_storeU64 (by
    rw [u64_add_assoc, show (1120 : UInt64) + 1 = 1121 from rfl,
      bg.off_toNat (k := 1121) (by decide)]
    constructor
    · omega
    · change buf.toNat + 1121 + 8 ≤ s.stackSp.toNat
      omega) amtRun
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_1
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_2
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_3
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_4
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_5
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_6
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_1
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_2
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_3
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_4
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_5
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_6
  have metas : writeMetasList (buf + 40) L.entries s₃ = .ok () s₁₀ := by
    simp only [L, Percolator.Verify.TypedVaultWithdrawCpi.vtLayout,
      Percolator.Verify.TypedVaultWithdrawCpi.vtEntries, writeMetasList,
      u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₄, hwriteMeta, (), s₅, hwriteMeta_1, (), s₆, hwriteMeta_2,
      (), s₇, hwriteMeta_3, (), s₈, hwriteMeta_4, (), s₉, hwriteMeta_5,
      (), s₁₀, hwriteMeta_6, True.intro, rfl⟩
  have infos : writeInfosList (buf + 280) L.views s₁₀ = .ok () s₁₇ := by
    simp only [L, Percolator.Verify.TypedVaultWithdrawCpi.vtLayout,
      writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₁₁, hwriteAccountInfo, (), s₁₂, hwriteAccountInfo_1, (), s₁₃, hwriteAccountInfo_2,
      (), s₁₄, hwriteAccountInfo_3, (), s₁₅, hwriteAccountInfo_4, (), s₁₆, hwriteAccountInfo_5,
      (), s₁₇, hwriteAccountInfo_6, True.intro, rfl⟩
  obtain ⟨wire, _, sc18, outside18⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 1120)
    (kM := 40) (kI := 280) perc ⟨buf + 1120, 9⟩ fit sc3 windows rfl rfl rfl rfl rfl
    (by decide) (by decide) (by exact (by decide : 40 + 16 * 7 ≤ 1120))
    (by exact (by decide : 280 + 56 * 7 ≤ 1120)) metas infos hwriteInstruction
  have sb : (buf + 1136).toNat = buf.toNat + 1136 := bg.off_toNat (by decide)
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 1136) TAG_PV_AUTH vk bump s₁₈ u seed
      (by rw [sb]
          have := s.stackSp.toNat_lt
          omega) seeds
  subst seed
  have traceEq : u.cpiTrace = s₁₈.cpiTrace := by
    cases seeds
    rfl
  have privEq : u.callerSlotPrivileges = s₁₈.callerSlotPrivileges := by
    cases seeds
    rfl
  have scU : CpiScratchFrame buf s.stackSp s u := by
    apply sc18.stepSpan (p := buf + 1136) (w := 72) (by
      rw [sb]
      omega)
      spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {w : Nat} (endBound : p.toNat + w ≤ (buf + 1136).toNat) :
      ∀ x, inSpanNat p w x → ¬ inSpanNat (buf + 1136) 72 x := by
    intro x hx hy
    exact Nat.not_lt_of_ge (Nat.le_trans endBound hy.1) hx.2
  have hdr : IxHdrReady s₁₈ buf perc.keyPtr (buf + 40) 7 (buf + 1120) 9 :=
    IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
  have metas18 : MetasReady s₁₈ L.metasPtr L.entries := by
    refine ⟨Nat.le_trans fit.metasBounds.2 hi, ?_⟩
    have eq := wire.metas
    change decodeCpiMetas s₁₈.mem (s₁₈.readU64 (buf + 8)) (s₁₈.readU64 (buf + 16)).toNat = _ at eq
    rw [hdr.2.2.1, hdr.2.2.2.1] at eq
    exact eq
  have infos18 : InfosReady s s₁₈ L.infosPtr L.views := ⟨wire.infosEnd, wire.infos⟩
  have metasU := metas18.preserve outside (safe (by
    change (buf + 40).toNat + 16 * 7 ≤ (buf + 1136).toNat
    rw [bg.off_toNat (k := 40) (by decide), sb]
    omega))
  have infosU := infos18.preserve outside (safe (by
    change (buf + 280).toNat + 56 * 7 ≤ (buf + 1136).toNat
    rw [bg.off_toNat (k := 280) (by decide), sb]
    omega))
  have hdrU := hdr.preserve outside (safe (by
    change buf.toNat + 40 ≤ (buf + 1136).toNat
    rw [sb]
    omega))
  have b1120 := bg.off_toNat (k := 1120) (by decide)
  simp only [UInt64.reduceToNat] at b1120
  have payload3 : s₃.mem (buf + 1120) = IxOp.depositCollateral := by
    cases opRun
    cases amtRun
    simp only [u64_add_0, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, u64_add_assoc, UInt64.reduceAdd]
    have ne (i : UInt64) (h : i ≠ 1120) : ((buf + 1120) == buf + i) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have eq := beq_iff_eq.mp yes
      exact h ((UInt64.add_right_inj buf).mp eq).symm
    simp only [ne 1121 (by decide), ne 1122 (by decide), ne 1123 (by decide), ne 1124 (by decide),
      ne 1125 (by decide), ne 1126 (by decide), ne 1127 (by decide), ne 1128 (by decide),
      Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  have byte18 : s₁₈.mem (buf + 1120) = s₃.mem (buf + 1120) := by
    apply outside18
    intro hit
    unfold inSpanNat at hit
    simp only [u64_add_0] at hit
    rw [b1120] at hit
    change _ ≤ _ ∧ _ < _ + 1120 at hit
    omega
  have byteU : u.mem (buf + 1120) = s₁₈.mem (buf + 1120) := by
    apply outside
    intro hit
    unfold inSpanNat at hit
    rw [b1120, sb] at hit
    omega
  exact ⟨buf, u, CpiInvokeSpec.of_slices (L := L) scU metasU infosU hdrU,
    signedCall_of_checked tail, scU, byteU.trans (byte18.trans payload3), by omega⟩

/-- The compiled fee-sweep helper has the same concrete seven-account wire. -/
theorem takeover_deposit_payload_wire {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (Percolator.Verify.TypedVaultWithdrawCpi.vtEntries
          (s.readU64 (accs + 0)) (s.readU64 (accs + 8)) (s.readU64 (accs + 16))
          (s.readU64 (accs + 24)) (s.readU64 (accs + 32))
          (s.readU64 (accs + 40)) (s.readU64 (accs + 48)))
        ([0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat := by
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at run
  apply takeover_deposit_tail_payload_wire room hi _ run
  intro a member
  have mapped : a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)) := member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mapped
  exact windows k hk

/-- The compiled liquidation wire instantiates the accepted-call relation and its stack budget. -/
theorem takeover_liquidate_calls {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8}
    {s t : SvmState} {trails : List AccountView}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (marketLen : s.readU64 (s.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t 1928 ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ := takeover_liquidate_payload_wire room hi
    windows trailing trailLength trailPath run
  let call : CpiCallArgs := ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩
  have cfg := takeover_liquidate_config perc trail accs qty vk count bump s () t run
  have cfgCall := takeover_call_config ok.run
  have noLinked : u.linkedCalleeProgs = [] := cfgCall.2.1.symm.trans (cfg.2.trans unlinked)
  have direct : cpiModeOf u (call.inv u) = .direct := by
    simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have binding : ∀ a ∈ takeoverBaseViews s accs ++ trails, ∃ i, a = L.slotPtr i := by
    intro a member
    rcases List.mem_append.mp member with base | extra
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
      exact slots k hk
    · exact trailSlots a extra
  have step : OriginalSlotCall L call u t :=
    originalSlot_call_of_wire wire binding ok direct (sc.handler ▸ env.2)
  have infos : (call.inv u).infos =
      expectedCpiInfo s (buf + 440) (s.readU64 (accs + 0)) ::
      expectedCpiInfo s (buf + 496) (s.readU64 (accs + 8)) ::
      expectedCpiInfosList s (buf + 552)
        ([s.readU64 (accs + 16), s.readU64 (accs + 24), s.readU64 (accs + 32),
          s.readU64 (accs + 40), s.readU64 (accs + 48), s.readU64 (accs + 56),
          s.readU64 (accs + 64)] ++ trails) := by
    rw [wire.infos]
    simp only [takeoverBaseViews, List.map_cons, List.map_nil, List.cons_append,
      expectedCpiInfosList, u64_add_assoc, UInt64.reduceAdd]
  have reject : defaultCpiHandler u.mem (call.inv u) = (1, u.mem) := by
    apply vault_takeover_cpi_default_rejects wire.dataLen _ infos
    · change s.readU64 (s.readU64 (accs + 8) + ABI.accDataLenOffset) ≠ 82
      rw [marketLen]
      decide
    · rw [wire.dataPtr]
      exact opcode
  have scratch : MemStackOr s u (fun _ => False) := by
    intro x outside
    apply sc.agreeAccMem hi
    by_cases high : STACK_MEM_HI.toNat ≤ x.toNat
    · exact high
    · exact False.elim (outside (Or.inl (Nat.lt_of_not_ge high)))
  have stack : MathSpecs.StackStep s t 1928 := by
    unfold MathSpecs.StackStep
    rw [cfgCall.2.2, sc.sp]
    constructor
    · omega
    · omega
  exact ⟨.seq (.stack scratch) (.cpi (sc.handler ▸ env.1) step reject), stack, cfg⟩

/-- Fee checks preserve callback and linked-program configuration. -/
theorem takeover_fee_config (fee : AccountView) (victim mid gap preFee preRaw : Ptr) :
    TakeoverConfig (pvCheckTakeoverFee fee victim mid gap preFee preRaw) := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold pvCheckTakeoverFee pvTakeoverFeeCovers
  repeat'
    first
    | exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
    | exact TakeoverConfig.mulDivCeil _ _ _
    | refine TakeoverConfig.bind ?_ (fun _ => ?_)
    | refine TakeoverConfig.ite _ (fun _ => ?_) (fun _ => ?_)

/-- Allocating the sweep pointer array preserves runtime configuration. -/
theorem takeover_sweep_config (dex pfl auth fee mint dv tok : AccountView) :
    TakeoverConfig (takeoverSweepAccounts dex pfl auth fee mint dv tok) := by
  unfold takeoverSweepAccounts
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

/-- The seven-account sweep tail preserves callback and linked-program configuration. -/
theorem takeover_deposit_tail_config (perc dex pfl auth fee mint dv tok : AccountView)
    (amount vk : Ptr) (bump : UInt8) :
    TakeoverConfig (Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump) := by
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

/-- The optional compiled sweep instantiates the same original-slot accepted-call relation. -/
theorem takeover_deposit_calls {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {perc : AccountView} {accs amount vk : Ptr} {bump : UInt8} {s t : SvmState}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t 1208 ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ := takeover_deposit_payload_wire room hi windows run
  let call : CpiCallArgs := ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩
  have tail := run
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at tail
  have cfg := takeover_deposit_tail_config _ _ _ _ _ _ _ _ _ _ _ s () t tail
  have cfgCall := takeover_call_config ok.run
  have noLinked : u.linkedCalleeProgs = [] := cfgCall.2.1.symm.trans (cfg.2.trans unlinked)
  have direct : cpiModeOf u (call.inv u) = .direct := by
    simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have binding : ∀ a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)), ∃ i, a = L.slotPtr i := by
    intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact slots k hk
  have step : OriginalSlotCall L call u t :=
    originalSlot_call_of_wire wire binding ok direct (sc.handler ▸ env.2)
  have reject : defaultCpiHandler u.mem (call.inv u) = (1, u.mem) := by
    apply vault_deposit_cpi_default_rejects wire.dataLen
    rw [wire.dataPtr]
    exact opcode
  have scratch : MemStackOr s u (fun _ => False) := by
    intro x outside
    apply sc.agreeAccMem hi
    by_cases high : STACK_MEM_HI.toNat ≤ x.toNat
    · exact high
    · exact False.elim (outside (Or.inl (Nat.lt_of_not_ge high)))
  have stack : MathSpecs.StackStep s t 1208 := by
    unfold MathSpecs.StackStep
    rw [cfgCall.2.2, sc.sp]
    constructor
    · omega
    · omega
  exact ⟨.seq (.stack scratch) (.cpi (sc.handler ▸ env.1) step reject), stack, cfg⟩

/-- The successful compiled handler refines to original-slot calls followed by its counter-only suffix. -/
theorem takeover_handler_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (run : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let pre := serializeTxWithCpi c metas signers ix progId hCpi
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
  have initSp : pre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  obtain ⟨v, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, countEq, prefixStack, trailing, pointers, prep,
    handler0, linked0, marketSize, liquidate, feeRun, sweep, finish⟩ :=
    takeover_handler_commit_phases (by
      change 256 ≤ pre.stackSp.toNat
      omega) (by exact Nat.le_of_eq initSp) run
  obtain ⟨b, nd, fixed, countLength⟩ := takeover_entry_bundle bounds entry
  change [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] =
    [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
      b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10, b.slotPtr 11, b.slotPtr 12] at fixed
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨vEq, ammEq, dexEq, marketEq, victimEq, feeEq, mintEq, dvEq, tokenEq, pflEq, authEq,
    percEq, feedEq⟩ := fixed
  let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have slot (j : Fin 13) : b.slotPtr j.val = L.slotPtr (idx j) := rfl
  have window (j : Fin 13) : AccWindow (b.slotPtr j.val) := by
    rw [slot]
    refine ⟨L.above _, ?_⟩
    have := L.fits (idx j)
    omega
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix progId hCpi bounds
  have low0 := prefixStack.1
  have high0 := prefixStack.2
  change pre.stackSp.toNat - 200 ≤ s0.stackSp.toNat at low0
  change s0.stackSp.toNat ≤ pre.stackSp.toNat at high0
  have minimum := b.hLen
  have room0 : 1929 ≤ s0.stackSp.toNat := by omega
  have hi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s0.readU64 (accs + k) = L.slotPtr i := by
    intro k member
    have hit : s0.readU64 (accs + k) ∈
        ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map
          (fun off => s0.readU64 (accs + off)) := List.mem_map.mpr ⟨k, member, rfl⟩
    rw [pointers] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq | eq | eq | eq | eq | eq
    · exact ⟨idx 2, eq.trans dexEq⟩
    · exact ⟨idx 3, eq.trans marketEq⟩
    · exact ⟨idx 4, eq.trans victimEq⟩
    · exact ⟨idx 5, eq.trans feeEq⟩
    · exact ⟨idx 6, eq.trans mintEq⟩
    · exact ⟨idx 7, eq.trans dvEq⟩
    · exact ⟨idx 8, eq.trans tokenEq⟩
    · exact ⟨idx 9, eq.trans pflEq⟩
    · exact ⟨idx 10, eq.trans authEq⟩
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s0.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  have countNat : count.toNat = metas.length - 13 := by
    rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1)]
    simpa only [UInt64.reduceToNat] using congrArg (fun n => n - 13) countLength
  have countFit : 13 + count.toNat ≤ (txAccSpecs c metas signers).length := by
    rw [countNat, txAccSpecs_length]
    omega
  have trailEq : 0 < count → trail = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 13 := by
    intro positive
    rcases trailing with ⟨_, cursor⟩ | ⟨zero, _⟩
    · have original := b.nextCursor_at_cpi hCpi (i := 12) (by omega)
      have current := takeover_cursor_stack prep (window 12) original
      change AccountView.nextCursor (b.slotPtr 12) s0 = .ok (b.slotPtr 13) s0 at current
      rw [feedEq, current] at cursor
      exact (SvmStep.ok.inj cursor).1.symm
    · exact False.elim (zero positive)
  have checked := takeover_liquidate_trail_checked
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds)
    prep 13 countFit trailEq room0 hi0 windows liquidate
  let full := mkCanonBundle (progId := progId) bounds (Nat.le_refl metas.length)
  have trailNd (j : Fin metas.length) (low : 13 ≤ j.val) (high : j.val < 13 + count.toNat) :
      full.nonDup j = true := by
    have nondup := checked.2 j.val low high
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact nondup
  let trails := (List.range' 13 count.toNat).map full.slotPtr
  have trailLength : trails.length = count.toNat := by simp only [trails, List.length_map, List.length_range']
  have trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i :=
    takeover_bundle_trail_slots full hCpi 13 count.toNat (by simpa only [txAccSpecs_length] using countFit) trailNd
  have path : TakeoverTrailPath s0 trail trails := by
    by_cases positive : 0 < count
    · rw [trailEq positive]
      exact takeover_trail_path_stack prep
        (takeover_bundle_trail_path full hCpi 13 count.toNat
          (by simpa only [txAccSpecs_length] using countFit) trailNd)
    · have zero : count.toNat = 0 := by
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change count.toNat ≤ 0 at le
        omega
      simp only [trails, zero, List.range'_zero, List.map_nil]
      exact .nil _
  have fields := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields
  have marketPtr := fields.2.1
  have readback := takeover_stack_readback (idx 3) Pubkey.zero false cap prep
  have lengthEq := congrArg ByteArray.size readback.2
  simp only [readChainAcctFromSlot_size] at lengthEq
  have lengthWord := UInt64.toNat_inj.mp lengthEq
  change s0.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) =
    pre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) at lengthWord
  have marketLen : s0.readU64 (s0.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size := by
    rw [marketPtr, marketEq, lengthWord]
    simpa only [marketEq] using marketSize
  have env0 : CpiAgaveTxStrict progId L s0.cpiHandler := handler0 ▸ env
  have unlinked0 : s0.linkedCalleeProgs = [] := linked0.trans rfl
  obtain ⟨calls1, stack1, handler1, linked1⟩ := takeover_liquidate_calls env0 unlinked0 room0 hi0
    slots checked.1 trailLength path trailSlots marketLen liquidate
  have low1 := stack1.1
  have high1 := stack1.2
  obtain ⟨feeFrame, feeStack⟩ := takeover_fee_check_stack (by omega) (by omega) feeRun
  have feeCfg := takeover_fee_config fee victim.dataPtr mid gap preFee preRaw s1 postFee s2 feeRun
  have low2 := feeStack.1
  have high2 := feeStack.2
  have vaultSpan : SpanValid v.dataPtr PvOff.size := by
    rw [vEq]
    apply b.slot_dataSpanValid_of_eq (nd 0)
    have len : (b.sPreCpi hCpi).readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
      simpa only [TxSlotBundle.sPreCpi, vEq] using entry.size
    have same := b.sPreCpi_readU64 hCpi (b.slotPtr 0 + ABI.accDataLenOffset)
    simpa using same.symm.trans len
  have vaultData : v.dataPtr = L.dataPtr (idx 0) := by
    rw [vEq]
    simpa only [OriginalSlotLayout.dataPtr, Fin.val_zero] using congrArg AccountView.dataPtr (slot 0)
  rcases sweep with ⟨gained, accs7, u, sweepPrep, deposit⟩ | ⟨noGain, same⟩
  · obtain ⟨sweepFrame, sweepStack, sweepPointers⟩ :=
      takeover_sweep_accounts_stack (by omega) (by omega) sweepPrep
    have sweepCfg := takeover_sweep_config entry.dex pfl entry.auth fee entry.mint entry.dexVault
      entry.token s2 accs7 u sweepPrep
    have lowU := sweepStack.1
    have highU := sweepStack.2
    have envU : CpiAgaveTxStrict progId L u.cpiHandler := by
      rw [sweepCfg.1, feeCfg.1, handler1]
      exact env0
    have unlinkedU : u.linkedCalleeProgs = [] := by
      rw [sweepCfg.2, feeCfg.2, linked1]
      exact unlinked0
    have sweepSlots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
        ∃ i, u.readU64 (accs7 + k) = L.slotPtr i := by
      intro k member
      have hit : u.readU64 (accs7 + k) ∈
          ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun off => u.readU64 (accs7 + off)) :=
        List.mem_map.mpr ⟨k, member, rfl⟩
      rw [sweepPointers] at hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with eq | eq | eq | eq | eq | eq | eq
      · exact ⟨idx 2, eq.trans dexEq⟩
      · exact ⟨idx 9, eq.trans pflEq⟩
      · exact ⟨idx 10, eq.trans authEq⟩
      · exact ⟨idx 5, eq.trans feeEq⟩
      · exact ⟨idx 6, eq.trans mintEq⟩
      · exact ⟨idx 7, eq.trans dvEq⟩
      · exact ⟨idx 8, eq.trans tokenEq⟩
    obtain ⟨calls2, stack2, _, _⟩ := takeover_deposit_calls envU unlinkedU (by omega) (by omega)
      sweepSlots deposit
    have high3 := stack2.2
    have counter := takeover_finish_frame vaultSpan (by omega) finish
    have counterFrame : MemStackOr s3 t (inSpan (L.dataPtr (idx 0) + PvOff.totalTakeoverFees) 16) := by
      simpa only [vaultData] using counter
    exact takeover_cpi_counter_commit_preserves bounds (idx 0)
      (.seq (.stack prep) (.seq calls1 (.seq (.stack feeFrame) (.seq (.stack sweepFrame) calls2))))
      counterFrame inv
  · subst s3
    have counter := takeover_finish_frame vaultSpan (by omega) finish
    have counterFrame : MemStackOr s2 t (inSpan (L.dataPtr (idx 0) + PvOff.totalTakeoverFees) 16) := by
      simpa only [vaultData] using counter
    exact takeover_cpi_counter_commit_preserves bounds (idx 0)
      (.seq (.stack prep) (.seq calls1 (.stack feeFrame))) counterFrame inv

/-- Opcode four preserves the exact receipt enumeration and dead shares, including CPI rollback. -/
theorem vault_compiled_takeover_liq_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 4)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    exact takeover_handler_commit_preserves bounds env (vault_dispatch_takeover_run parsed read run) inv

/-- Every vault opcode other than deposit and withdrawal preserves the exact committed share ledger. -/
theorem vault_compiled_nonliquidity_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (opcode : byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  exact vault_compiled_nonliquidity_preserves_of_takeover bounds env.1
    (fun _ run => takeover_handler_commit_preserves bounds env run inv) opcode inv

/-- Two per-call growth allowances can exceed the portfolio's original slot capacity. -/
theorem takeover_portfolio_repeated_growth_exceeds_original_capacity :
    cpiWritebackDataLen PflOff.size (PflOff.size + MAX_PERMITTED_DATA_INCREASE) =
      PflOff.size + MAX_PERMITTED_DATA_INCREASE ∧
    cpiWritebackDataLen (PflOff.size + MAX_PERMITTED_DATA_INCREASE)
      (PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE) =
      PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE ∧
    PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat <
      (PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE).toNat := by
  decide

end Percolator.Verify.TypedShareLedgerVaultTakeoverCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultTakeoverCommit."
