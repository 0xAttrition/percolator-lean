import Percolator.Verify.TypedShareLedgerVault

/-!
Original-slot CPI capacities and counter frames for vault takeover liquidation.

Entry serialization fixes slot geometry independently of subsequent data lengths.
The original-capacity contract is inhabited by the builtin callbacks. Direct CPI
writeback preserves this capacity invariant, frames read-only slots, and protects
caller-owned slots except for creditable lamports. Sequential calls and the final
counter frame reuse the original geometry without reparsing a changed layout.

The compiled takeover handler-to-commit refinement and unified non-liquidity
preservation theorem remain outstanding.
-/

namespace Percolator.Verify.TypedShareLedgerVaultOps

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault

/-- Immutable transaction slot geometry. Current lengths do not determine slot addresses. -/
structure OriginalSlotLayout (ι : Type) where
  slotPtr : ι → Ptr
  origLen : ι → Nat
  above : ∀ i, STACK_MEM_HI.toNat ≤ (slotPtr i).toNat
  fits : ∀ i, (slotPtr i).toNat + 88 + origLen i + 10240 < 2 ^ 64
  disjoint : ∀ i j, i ≠ j →
    (slotPtr i).toNat + 88 + origLen i + 10240 ≤ (slotPtr j).toNat ∨
    (slotPtr j).toNat + 88 + origLen j + 10240 ≤ (slotPtr i).toNat

namespace OriginalSlotLayout

variable {ι : Type} (L : OriginalSlotLayout ι)

def keyPtr (i : ι) : Ptr := AccountView.keyPtr (L.slotPtr i)
def ownerPtr (i : ι) : Ptr := AccountView.ownerPtr (L.slotPtr i)
def lamportsPtr (i : ι) : Ptr := L.slotPtr i + ABI.accLamportsOffset
def dataPtr (i : ι) : Ptr := AccountView.dataPtr (L.slotPtr i)
def capacity (i : ι) : Nat := L.origLen i + 10240

def inWindow (i : ι) (x : Ptr) : Prop :=
  (L.slotPtr i).toNat ≤ x.toNat ∧ x.toNat < (L.slotPtr i).toNat + 88 + L.capacity i

/-- The changing part of the original-slot invariant permits both shrink and growth. -/
def Capacity (s : SvmState) : Prop :=
  ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat ≤ L.capacity i

/-- CPI account pointers refer to an original slot, with the info header on the stack. -/
def Binds (info : CpiAccountInfo) (i : ι) : Prop :=
  info.keyPtr = L.keyPtr i ∧ info.ownerPtr = L.ownerPtr i ∧
  info.lamportsPtr = L.lamportsPtr i ∧ info.dataPtr = L.dataPtr i ∧
  (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat

theorem dataPtr_toNat (i : ι) : (L.dataPtr i).toNat = (L.slotPtr i).toNat + 88 :=
  dataPtr_toNat_of_lt (by
    have := L.fits i
    omega)

theorem ownerPtr_toNat (i : ι) : (L.ownerPtr i).toNat = (L.slotPtr i).toNat + 40 :=
  u64_add_toNat_noWrap (by
    have := L.fits i
    change (L.slotPtr i).toNat + 40 < 2 ^ 64
    omega)

theorem lamportsPtr_toNat (i : ι) : (L.lamportsPtr i).toNat = (L.slotPtr i).toNat + 72 :=
  u64_add_toNat_noWrap (by
    have := L.fits i
    change (L.slotPtr i).toNat + 72 < 2 ^ 64
    omega)

theorem lengthPtr_toNat (i : ι) : (L.lamportsPtr i + 8).toNat = (L.slotPtr i).toNat + 80 := by
  rw [u64_add_toNat_noWrap (by
    rw [L.lamportsPtr_toNat]
    have := L.fits i
    change (L.slotPtr i).toNat + 72 + 8 < 2 ^ 64
    omega)]
  rw [L.lamportsPtr_toNat]
  rfl

theorem window_disjoint {i j : ι} (different : i ≠ j) {x : Ptr}
    (hi : L.inWindow i x) : ¬ L.inWindow j x := by
  have := L.disjoint i j different
  unfold inWindow capacity at hi ⊢
  omega

end OriginalSlotLayout

/-- Only canonical, nonduplicate serialized slots have independent reserved windows. -/
def OriginalSlotIndex (accs : List SerializedAccSpec) :=
  {i : Fin accs.length // accs[i.val].isDup = false}

private theorem serialized_original_slot_facts {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s input accs ixLen) (i : OriginalSlotIndex accs) :
    STACK_MEM_HI.toNat ≤ (accPtr input accs i.val.val).toNat ∧
    (accPtr input accs i.val.val).toNat + 88 + accs[i.val.val].dataLen.toNat + 10240 < 2 ^ 64 ∧
    88 + accs[i.val.val].dataLen.toNat + 10240 ≤ accs[i.val.val].stride.toNat ∧
    s.readU64 (accPtr input accs i.val.val + ABI.accDataLenOffset) = accs[i.val.val].dataLen := by
  have slot := valid.slotsValid i.val.val i.val.isLt
  simp only [ValidAccSlot, i.property, Bool.false_eq_true, ite_false] at slot
  have stride := accStride_bounds accs[i.val.val].dataLen slot.2.2.2.2.2.2.2.2
  have strideEq : accs[i.val.val].stride =
      (accs[i.val.val].dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp only [SerializedAccSpec.stride, i.property, Bool.false_eq_true, ite_false]
  rw [← strideEq] at stride
  have ptr := valid.accPtr_toNat (Nat.le_of_lt i.val.isLt)
  have total := accOffsetNat_add_stride_le_total i.val.isLt
  have nowrap := valid.noWrap
  have above := valid.aboveAccLo
  have separate : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have growth : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [growth] at stride
  exact ⟨by omega, by omega, by omega, slot.2.2.2.2.2.2.2.1⟩

/-- Entry serialization fixes slot addresses and capacities once, before either CPI. -/
def originalSlotLayoutOfValid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (valid : ValidSerializedInput s input accs ixLen) :
    OriginalSlotLayout (OriginalSlotIndex accs) where
  slotPtr i := accPtr input accs i.val.val
  origLen i := accs[i.val.val].dataLen.toNat
  above i := (serialized_original_slot_facts valid i).1
  fits i := (serialized_original_slot_facts valid i).2.1
  disjoint i j different := by
    have ne : i.val.val ≠ j.val.val := by
      intro same
      apply different
      exact Subtype.ext (Fin.ext same)
    have apart := valid.slots_disjoint i.val.isLt j.val.isLt ne
    have si := (serialized_original_slot_facts valid i).2.2.1
    have sj := (serialized_original_slot_facts valid j).2.2.1
    unfold spansDisjoint at apart
    omega

theorem originalSlotLayoutOfValid_capacity {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s input accs ixLen) : (originalSlotLayoutOfValid valid).Capacity s := by
  intro i
  have length := (serialized_original_slot_facts valid i).2.2.2
  change (s.readU64 (accPtr input accs i.val.val + ABI.accLamportsOffset + 8)).toNat ≤ _
  have addr : accPtr input accs i.val.val + ABI.accLamportsOffset + 8 =
      accPtr input accs i.val.val + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  rw [addr, length]
  exact Nat.le_add_right _ _

/-- Stack-only preparation between CPIs leaves every original capacity available. -/
theorem originalSlot_capacity_of_stack_frame {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (frame : MemStackOr s t (fun _ => False)) (before : L.Capacity s) : L.Capacity t := by
  intro i
  have same : t.readU64 (L.lamportsPtr i + 8) = s.readU64 (L.lamportsPtr i + 8) := by
    apply readU64_eq_of_memEqRange (by
      rw [L.lengthPtr_toNat]
      have := L.fits i
      omega)
    intro x hx
    apply frame x
    intro hit
    rcases hit with stack | impossible
    · have above := L.above i
      unfold inSpan at hx
      rw [L.lengthPtr_toNat] at hx
      omega
    · exact impossible
  rw [same]
  exact before i

/-- Non-overlap and pointer geometry required of the actual CPI invocation. -/
def CpiAccountLayout (inv : CpiInvocation) : Prop :=
  ∃ (ι : Type) (L : OriginalSlotLayout ι), ∀ info ∈ inv.infos, ∃ i, L.Binds info i

/-- Accepted proposals respect original capacities whenever their infos bind to this layout. -/
def CpiTxReallocBounded {ι : Type} (L : OriginalSlotLayout ι) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ mem inv post, hCpi mem inv = (0, post) →
    (∀ info ∈ inv.infos, ∃ i, L.Binds info i) →
    (∀ i, (memReadU64 mem (L.lamportsPtr i + 8)).toNat ≤ L.capacity i) →
    ∀ info ∈ inv.infos, ∀ i, L.Binds info i →
      (memReadU64 post (L.lamportsPtr i + 8)).toNat ≤ L.capacity i

/-- The writeback clamp is bounded by any capacity containing both endpoint lengths. -/
theorem cpiWritebackDataLen_le_capacity {old proposed : UInt64} {capacity : Nat}
    (before : old.toNat ≤ capacity) (after : proposed.toNat ≤ capacity) :
    (cpiWritebackDataLen old proposed).toNat ≤ capacity := by
  have capped : (cpiCappedDataLen old proposed).toNat ≤ capacity := by
    unfold cpiCappedDataLen
    split
    · split
      · exact after
      · rename_i grows tooLarge
        have less := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp tooLarge)
        omega
    · exact before
  unfold cpiWritebackDataLen
  split
  · exact capped
  · rename_i tooLarge
    have less := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp tooLarge)
    omega

private theorem cpi_sub_lt_span {x base width : Ptr}
    (fit : base.toNat + width.toNat ≤ 2 ^ 64) (hit : x - base < width) : inSpan base width x := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at hit
  have := x.toNat_lt
  unfold inSpan
  omega

/-- A successful owned writeback uses at most the original transaction capacity. -/
theorem originalSlot_cpi_data_bound {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo} {i : ι}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (before : L.Capacity s)
    (binds : L.Binds info i) (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (after : (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat ≤ L.capacity i) :
    (cpiWritebackDataLen info.dataLen
      (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity i := by
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  apply cpiWritebackDataLen_le_capacity
  · rw [lengths.1.1.1.1, binds.2.2.1]
    exact before i
  · rw [lengths.1.1.2]
    exact after

/-- Exact field containment, retaining the distinction between lamports and owned fields. -/
theorem originalSlot_cpi_write_fields {ι : Type} {L : OriginalSlotLayout ι}
    {info : CpiAccountInfo} {i : ι} {mem proposed : Ptr → UInt8} {inv : CpiInvocation} {x : Ptr}
    (binds : L.Binds info i)
    (bound : memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      (cpiWritebackDataLen info.dataLen (memReadU64 proposed (info.infoPtr + 16))).toNat ≤ L.capacity i)
    (hit : cpiAccountWritable mem proposed inv info x = true) :
    cpiMetaAllowsWrite mem inv info = true ∧
      (inSpan (L.lamportsPtr i) 8 x ∨
        memEq32 mem info.ownerPtr inv.progKeyPtr = true ∧
          (inSpan (L.ownerPtr i) 32 x ∨ inSpan (info.infoPtr + 16) 8 x ∨
            inSpan (L.lamportsPtr i + 8) 8 x ∨ inSpanNat (L.dataPtr i) (L.capacity i) x)) := by
  have fit := L.fits i
  have lp := L.lamportsPtr_toNat i
  have op := L.ownerPtr_toNat i
  have dp := L.dataPtr_toNat i
  have len := L.lengthPtr_toNat i
  have stack : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have direct : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
  unfold cpiAccountWritable cpiWriteWindowOf at hit
  cases writable : cpiMetaAllowsWrite mem inv info
  · simp only [writable, Bool.not_false, ite_true, Bool.false_eq_true] at hit
  · refine ⟨rfl, ?_⟩
    simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false, CpiWriteWindow.contains, direct,
      Bool.false_or, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with ⟨_, lamports⟩ | ⟨owned, fields⟩
    · left
      rw [binds.2.2.1] at lamports
      exact cpi_sub_lt_span (by
        rw [lp]
        change (L.slotPtr i).toNat + 72 + 8 ≤ 2 ^ 64
        omega) lamports
    · right
      refine ⟨owned, ?_⟩
      simp only [owned, ite_true] at fields
      rcases fields with ((owner | scratch) | length) | data
      · left
        rw [binds.2.1] at owner
        exact cpi_sub_lt_span (by
          rw [op]
          change (L.slotPtr i).toNat + 40 + 32 ≤ 2 ^ 64
          omega) owner
      · right
        left
        exact cpi_sub_lt_span (by
          have := binds.2.2.2.2
          change _ + 8 ≤ 2 ^ 64
          omega) scratch
      · right
        right
        left
        rw [binds.2.2.1] at length
        exact cpi_sub_lt_span (by
          rw [len]
          change (L.slotPtr i).toNat + 80 + 8 ≤ 2 ^ 64
          omega) length
      · right
        right
        right
        have capacity := bound owned
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, binds.2.2.2.1] at data
        unfold inSpanNat
        rw [dp] at data ⊢
        unfold OriginalSlotLayout.capacity at capacity ⊢
        have := x.toNat_lt
        omega

/-- Every account-memory write belongs to its writable account's original slot. -/
theorem originalSlot_cpi_write_in_window {ι : Type} {L : OriginalSlotLayout ι}
    {info : CpiAccountInfo} {i : ι} {mem proposed : Ptr → UInt8} {inv : CpiInvocation} {x : Ptr}
    (binds : L.Binds info i) (high : STACK_MEM_HI.toNat ≤ x.toNat)
    (bound : memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      (cpiWritebackDataLen info.dataLen (memReadU64 proposed (info.infoPtr + 16))).toNat ≤ L.capacity i)
    (hit : cpiAccountWritable mem proposed inv info x = true) : L.inWindow i x := by
  obtain ⟨_, fields⟩ := originalSlot_cpi_write_fields binds bound hit
  have lp := L.lamportsPtr_toNat i
  have op := L.ownerPtr_toNat i
  have dp := L.dataPtr_toNat i
  have len := L.lengthPtr_toNat i
  have scratch := binds.2.2.2.2
  unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
  rcases fields with lamports | ⟨_, owner | small | length | data⟩
  · unfold inSpan at lamports
    rw [lp] at lamports
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at lamports
    omega
  · unfold inSpan at owner
    rw [op] at owner
    change _ ≤ _ ∧ _ < _ + (32 : Nat) at owner
    omega
  · unfold inSpan at small
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at small
    omega
  · unfold inSpan at length
    rw [len] at length
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at length
    omega
  · unfold inSpanNat OriginalSlotLayout.capacity at data
    rw [dp] at data
    omega

/-- One CPI preserves the original capacities and frames all other original slots. -/
theorem originalSlot_cpi_preserves {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s t : SvmState}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ i, L.Binds info i)
    (before : L.Capacity s) :
    L.Capacity t ∧ MemStackOr s t (fun x => ∃ info ∈ (call.inv s).infos,
      ∃ i, L.Binds info i ∧ cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧ L.inWindow i x) := by
  have after := bounded s.mem (call.inv s) (CpiInvokeAuto.proposal call s) ok.success binding before
  have dataBound (info : CpiAccountInfo) (member : info ∈ (call.inv s).infos) (i : ι)
      (binds : L.Binds info i) (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
      (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) :
      (cpiWritebackDataLen info.dataLen
        (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity i := by
    apply originalSlot_cpi_data_bound ok before binds member writable owned
    rw [binds.2.2.1]
    exact after info member i binds
  have fields (info : CpiAccountInfo) (member : info ∈ (call.inv s).infos) (i : ι)
      (binds : L.Binds info i) (x : Ptr)
      (hit : cpiAccountWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s) info x = true) := by
    have writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true := by
      cases off : cpiMetaAllowsWrite s.mem (call.inv s) info
      · simp only [cpiAccountWritable, cpiWriteWindowOf, off, Bool.not_false, ite_true] at hit
        cases hit
      · rfl
    exact originalSlot_cpi_write_fields binds (dataBound info member i binds writable) hit
  constructor
  · intro i
    by_cases owned : ∃ info ∈ (call.inv s).infos, L.Binds info i ∧
        cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧
        memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true
    · obtain ⟨info, member, binds, writable, owner⟩ := owned
      have fit := L.fits i
      have header := vault_cpi_owned_header ok member writable owner
        (by
          rw [binds.2.1, L.ownerPtr_toNat]
          change _ + 40 + 32 ≤ 2 ^ 64
          omega)
        (by
          rw [binds.2.2.1, L.lengthPtr_toNat]
          change _ + 80 + 8 ≤ 2 ^ 64
          omega)
      rw [binds.2.2.1] at header
      rw [header.2]
      exact after info member i binds
    · have same : t.readU64 (L.lamportsPtr i + 8) = s.readU64 (L.lamportsPtr i + 8) := by
        apply readU64_eq_of_memEqRange (by
          rw [L.lengthPtr_toNat]
          have := L.fits i
          omega)
        intro x hx
        rw [ok.writeback x, direct]
        split
        · rename_i hit
          obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
          obtain ⟨j, binds⟩ := binding info member
          obtain ⟨write, regions⟩ := fields info member j binds x writable
          have high : STACK_MEM_HI.toNat ≤ x.toNat := by
            have := L.above i
            unfold inSpan at hx
            rw [show (L.lamportsPtr i + 8).toNat = (L.slotPtr i).toNat + 80 from L.lengthPtr_toNat i] at hx
            exact Nat.le_trans (by omega) hx.1
          by_cases eq : j = i
          · subst j
            rcases regions with lamports | ⟨owner, _⟩
            · have lp := L.lamportsPtr_toNat i
              have len := L.lengthPtr_toNat i
              unfold inSpan at lamports hx
              rw [lp] at lamports
              rw [len] at hx
              change _ ≤ _ ∧ _ < _ + (8 : Nat) at lamports
              omega
            · exact False.elim (owned ⟨info, member, binds, write, owner⟩)
          · have inI : L.inWindow i x := by
              have len := L.lengthPtr_toNat i
              unfold inSpan at hx
              rw [len] at hx
              change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
              unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
              omega
            have inJ := originalSlot_cpi_write_in_window binds high
              (dataBound info member j binds write) writable
            exact False.elim (L.window_disjoint eq inJ inI)
        · rfl
      rw [same]
      exact before i
  · intro x outside
    rw [ok.writeback x, direct]
    split
    · rename_i hit
      obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
      obtain ⟨i, binds⟩ := binding info member
      have write := (fields info member i binds x writable).1
      have high : STACK_MEM_HI.toNat ≤ x.toNat := by
        by_cases low : x.toNat < STACK_MEM_HI.toNat
        · exact False.elim (outside (Or.inl low))
        · omega
      have inside := originalSlot_cpi_write_in_window binds high
        (dataBound info member i binds write) writable
      exact False.elim (outside (Or.inr ⟨info, member, i, binds, write, inside⟩))
    · rfl

/-- Sequential calls reuse the original layout even when their current lengths differ. -/
theorem originalSlot_two_cpis_preserve_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (call1 : CpiInvokeAuto.SignedCpiCallSpec first s0 s1)
    (call2 : CpiInvokeAuto.SignedCpiCallSpec second s2 s3)
    (direct1 : cpiModeOf s0 (first.inv s0) = .direct)
    (direct2 : cpiModeOf s2 (second.inv s2) = .direct)
    (bound1 : CpiTxReallocBounded L s0.cpiHandler)
    (bound2 : CpiTxReallocBounded L s2.cpiHandler)
    (bind1 : ∀ info ∈ (first.inv s0).infos, ∃ i, L.Binds info i)
    (bind2 : ∀ info ∈ (second.inv s2).infos, ∃ i, L.Binds info i)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0) : L.Capacity s3 := by
  have firstCapacity := (originalSlot_cpi_preserves call1 direct1 bound1 bind1 before).1
  have secondCapacity := originalSlot_capacity_of_stack_frame scratch firstCapacity
  exact (originalSlot_cpi_preserves call2 direct2 bound2 bind2 secondCapacity).1

/-- A slot omitted from all writable infos remains byte-for-byte unchanged. -/
theorem originalSlot_cpi_readonly_frame {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s t : SvmState} {i : ι}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j)
    (before : L.Capacity s)
    (readonly : ∀ info ∈ (call.inv s).infos, L.Binds info i →
      cpiMetaAllowsWrite s.mem (call.inv s) info ≠ true) :
    ∀ x, L.inWindow i x → t.mem x = s.mem x := by
  have frame := (originalSlot_cpi_preserves ok direct bounded binding before).2
  intro x inside
  apply frame x
  intro dirty
  rcases dirty with stack | ⟨info, member, j, binds, writable, hit⟩
  · have above := L.above i
    unfold OriginalSlotLayout.inWindow at inside
    omega
  · by_cases same : j = i
    · subst j
      exact readonly info member binds writable
    · exact L.window_disjoint same hit inside

/-- A caller-owned slot retains all bytes except its independently creditable lamports. -/
theorem originalSlot_cpi_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} {i : ι}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j)
    (before : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x := by
  have after := bounded s.mem (call.inv s) (CpiInvokeAuto.proposal call s) ok.success binding before
  have external := env.noSelf _ _ _ ok.success
  change readPubkey s (call.inv s).progKeyPtr ≠ progId at external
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
      · have eq := (memEq32_iff_readPubkey s _ _).mp owned
        rw [binds.2.1, owner] at eq
        exact False.elim (external eq.symm)
    · have hitJ := originalSlot_cpi_write_in_window binds high bound writable
      exact False.elim (L.window_disjoint same hitJ inside)
  · rfl

namespace OriginalSlotLayout

variable {ι : Type} {L : OriginalSlotLayout ι}

/-- A byte region that cannot overwrite any original slot's serialized length word. -/
def HeaderSafe (L : OriginalSlotLayout ι) (p : Ptr) (width : Nat) : Prop :=
  p.toNat + width ≤ 2 ^ 64 ∧ ∀ i x, inSpanNat p width x → ¬ inSpan (L.lamportsPtr i + 8) 8 x

theorem headerSafe_field (i : ι) {off : Ptr} {width : Nat}
    (fit : off.toNat + width ≤ 88 + L.capacity i)
    (apart : off.toNat + width ≤ 80 ∨ 88 ≤ off.toNat) : HeaderSafe L (L.slotPtr i + off) width := by
  have cap := L.fits i
  have add : (L.slotPtr i + off).toNat = (L.slotPtr i).toNat + off.toNat :=
    u64_add_toNat_noWrap (by
      unfold capacity at fit
      omega)
  refine ⟨?_, ?_⟩
  · rw [add]
    unfold capacity at fit
    omega
  · intro j x hx hit
    unfold inSpanNat at hx
    rw [add] at hx
    unfold inSpan at hit
    rw [L.lengthPtr_toNat] at hit
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit
    by_cases same : i = j
    · subst j
      omega
    · have windows := L.disjoint i j same
      unfold capacity at fit
      omega

theorem headerSafe_stack {p : Ptr} {width : Nat}
    (fit : p.toNat + width ≤ STACK_MEM_HI.toNat) : HeaderSafe L p width := by
  have stack : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  refine ⟨by omega, ?_⟩
  intro i x hx hit
  have above := L.above i
  unfold inSpanNat at hx
  unfold inSpan at hit
  rw [L.lengthPtr_toNat] at hit
  omega

theorem HeaderSafe.sub {p off : Ptr} {width subwidth : Nat}
    (safe : HeaderSafe L p width) (fit : off.toNat + subwidth ≤ width) (positive : 0 < subwidth) :
    HeaderSafe L (p + off) subwidth := by
  have add : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by
    have := p.toNat_lt
    have := safe.1
    omega)
  refine ⟨?_, ?_⟩
  · rw [add]
    have := safe.1
    omega
  · intro i x hx
    apply safe.2 i x
    unfold inSpanNat at hx ⊢
    rw [add] at hx
    omega

private theorem capacity_of_header_agreement {mem post : Ptr → UInt8}
    (before : L.Capacity { mem := mem })
    (agree : ∀ i x, inSpan (L.lamportsPtr i + 8) 8 x → post x = mem x) :
    L.Capacity { mem := post } := by
  intro i
  have same := readU64_eq_of_memEqRange (s1 := { mem := post }) (s2 := { mem := mem })
    (a := L.lamportsPtr i + 8) (by
      rw [L.lengthPtr_toNat]
      have := L.fits i
      omega) (agree i)
  change (({ mem := post } : SvmState).readU64 _).toNat ≤ _
  rw [same]
  exact before i

theorem capacity_write64 {mem : Ptr → UInt8} {p value : Ptr}
    (safe : HeaderSafe L p 8) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memWriteU64 mem p value } := by
  apply capacity_of_header_agreement before
  intro i x hx
  exact memWriteU64_outside mem p x value safe.1 (fun hit => safe.2 i x hit hx)

theorem capacity_write32 {mem : Ptr → UInt8} {p : Ptr} {value : UInt32}
    (safe : HeaderSafe L p 4) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memWriteU32 mem p value } := by
  apply capacity_of_header_agreement before
  intro i x hx
  exact memWriteU32_outside mem p x value safe.1 (fun hit => safe.2 i x hit hx)

theorem capacity_write8 {mem : Ptr → UInt8} {p : Ptr} {value : UInt8}
    (safe : HeaderSafe L p 1) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memWriteU8 mem p value } := by
  apply capacity_of_header_agreement before
  intro i x hx
  have ne : x ≠ p := by
    intro eq
    subst x
    exact safe.2 i p (by
      unfold inSpanNat
      omega) hx
  simp only [memWriteU8, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ite_false]

theorem capacity_copy {mem : Ptr → UInt8} {dst src : Ptr} {width : Nat}
    (safe : HeaderSafe L dst width) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memCopyBytes mem dst src width } := by
  apply capacity_of_header_agreement before
  intro i x hx
  exact memCopyBytes_outside mem dst src x width safe.1 (fun hit => safe.2 i x hit hx)

theorem capacity_zero {mem : Ptr → UInt8} {dst : Ptr} {width : Nat}
    (safe : HeaderSafe L dst width) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memZeroBytes mem dst width } := by
  apply capacity_of_header_agreement before
  intro i x hx
  exact memZeroBytes_outside mem dst x width safe.1 (fun hit => safe.2 i x hit hx)

/-- Allocate writes at most one growth allowance into its original length cell. -/
theorem capacity_length64 {mem : Ptr → UInt8} {i : ι} {value : Ptr}
    (valueFit : value.toNat ≤ 10240) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memWriteU64 mem (L.lamportsPtr i + 8) value } := by
  intro j
  rw [← memReadU64_eq_readU64]
  by_cases same : i = j
  · subst j
    rw [memReadU64_writeU64_same]
    unfold capacity
    omega
  · have apart := L.disjoint i j same
    have fitI := L.fits i
    have fitJ := L.fits j
    have li := L.lengthPtr_toNat i
    have lj := L.lengthPtr_toNat j
    have ni : (L.lamportsPtr i + 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [li]
      omega
    have nj : (L.lamportsPtr j + 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [lj]
      omega
    have separate : spansDisjoint (L.lamportsPtr i + 8) 8 (L.lamportsPtr j + 8) 8 := by
      unfold spansDisjoint
      rw [li, lj]
      change _ + 8 ≤ _ ∨ _ + 8 ≤ _
      omega
    rw [memReadU64_writeU64_disjoint mem _ _ value ni nj separate]
    exact before j

/-- Geometry alone isolates builtin data, owner, lamport, and scratch writes from length cells. -/
theorem builtin_header_safe {inv : CpiInvocation}
    (binding : ∀ info ∈ inv.infos, ∃ i, L.Binds info i) :
    ∀ info ∈ inv.infos, HeaderSafe L info.dataPtr 10240 ∧ HeaderSafe L info.ownerPtr 32 ∧
      HeaderSafe L info.lamportsPtr 8 ∧ HeaderSafe L (info.infoPtr + 16) 8 := by
  intro info member
  obtain ⟨i, binds⟩ := binding info member
  refine ⟨?_, ?_, ?_, headerSafe_stack binds.2.2.2.2⟩
  · rw [binds.2.2.2.1]
    exact headerSafe_field i (off := ABI.accDataOffset) (by
      unfold capacity
      change 88 + 10240 ≤ _
      omega)
      (Or.inr (by decide))
  · rw [binds.2.1]
    exact headerSafe_field i (off := ABI.accOwnerOffset) (by
      unfold capacity
      change 40 + 32 ≤ _
      omega)
      (Or.inl (by decide))
  · rw [binds.2.2.1]
    exact headerSafe_field i (off := ABI.accLamportsOffset) (by
      unfold capacity
      change 72 + 8 ≤ _
      omega)
      (Or.inl (by decide))

end OriginalSlotLayout

open Lean Elab Tactic Meta in
elab "vault_capacity_step" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.isAppOf ``OriginalSlotLayout.Capacity then
    let state ← withReducible <| whnf target.getAppArgs.back!
    let mem := state.getAppArgs[0]!
    if mem.isAppOf ``memWriteU64 then
      evalTactic (← `(tactic| first
        | with_reducible apply $(mkIdent `allocateSafe):ident
        | with_reducible apply OriginalSlotLayout.capacity_write64))
    else if mem.isAppOf ``memWriteU32 then
      evalTactic (← `(tactic| with_reducible apply OriginalSlotLayout.capacity_write32))
    else if mem.isAppOf ``memWriteU8 then
      evalTactic (← `(tactic| with_reducible apply OriginalSlotLayout.capacity_write8))
    else if mem.isAppOf ``memCopyBytes then
      evalTactic (← `(tactic| with_reducible apply OriginalSlotLayout.capacity_copy))
    else if mem.isAppOf ``memZeroBytes then
      evalTactic (← `(tactic| with_reducible apply OriginalSlotLayout.capacity_zero))
    else
      evalTactic (← `(tactic| with_reducible assumption))
  else if target.isAppOf ``OriginalSlotLayout.HeaderSafe then
    evalTactic (← `(tactic| try simp only [u64_add_assoc]))
    evalTactic (← `(tactic| first
      | with_reducible apply $(mkIdent `safeLam):ident
      | with_reducible apply $(mkIdent `safeCopy):ident
      | with_reducible apply $(mkIdent `safeInfo):ident
      | with_reducible apply $(mkIdent `dataSafe):ident
      | with_reducible apply $(mkIdent `dataHead):ident))
  else
    evalTactic (← `(tactic| first
      | with_reducible assumption
      | decide
      | omega
      | simp_all only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
      | (simp_all [UInt64.le_iff_toNat_le, MAX_PERMITTED_DATA_INCREASE]
         try omega)))

private def builtinSplTransfer (mem : Ptr → UInt8) (inv : CpiInvocation)
    (src dst auth : CpiAccountInfo) (srcIdx dstIdx authIdx : Nat)
    (amt : UInt64) : UInt64 × (UInt64 → UInt8) :=
  let validAccs :=
    cpiCalleeIsWritable mem inv srcIdx src &&
    cpiCalleeIsWritable mem inv dstIdx dst &&
    cpiCalleeIsSigner mem inv authIdx auth &&
    memEq32 mem src.ownerPtr inv.progKeyPtr &&
    memEq32 mem dst.ownerPtr inv.progKeyPtr &&
    (src.dataLen == 165) &&
    (dst.dataLen == 165) &&
    mem (src.dataPtr + 108) == 1 &&
    mem (dst.dataPtr + 108) == 1 &&
    memEq32 mem src.dataPtr dst.dataPtr
  if !validAccs then (1, mem)
  else
    let srcIsNative := memReadU32 mem (src.dataPtr + 109) != 0
    let dstIsNative := memReadU32 mem (dst.dataPtr + 109) != 0
    if srcIsNative != dstIsNative then (1, mem)
    else
      let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
      let delOpt := memReadU32 mem (src.dataPtr + 72)
      let delAmt := memReadU64 mem (src.dataPtr + 121)
      let isDelegate := delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && delAmt ≥ amt
      if !(if delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr then
        decide (delAmt ≥ amt) else isOwner) then (1, mem)
      else
        let srcAmt := memReadU64 mem (src.dataPtr + 64)
        if srcAmt < amt then (1, mem)
        else if memEq32 mem src.keyPtr dst.keyPtr then
          -- Self-transfer: validate privileges/frozen/balance and return Ok WITHOUT decrementing delegate!
          (0, mem)
        else
          let m0 :=
            if isDelegate then
              let newDel := delAmt - amt
              let md := memWriteU64 mem (src.dataPtr + 121) newDel
              -- When delegate allowance hits 0, clear delegate_option (+72..76) only per pack_coption_key
              if newDel == 0 then memWriteU32 md (src.dataPtr + 72) 0 else md
            else mem
          let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
          let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
          if dstAmt + amt < dstAmt then (1, mem)
          else
            let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
            if srcIsNative then
              -- Native wSOL transfer: also move `amt` lamports from `src` to `dst`
              let srcLam := memReadU64 m2 src.lamportsPtr
              let dstLam := memReadU64 m2 dst.lamportsPtr
              if srcLam < amt || dstLam + amt < dstLam then (1, mem)
              else
                let m3 := memWriteU64 m2 src.lamportsPtr (srcLam - amt)
                (0, memWriteU64 m3 dst.lamportsPtr (dstLam + amt))
            else
              (0, m2)

set_option backward.split false in
private theorem builtin_transfer_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {mem : Ptr → UInt8} {inv : CpiInvocation}
    (safeLam : ∀ info ∈ inv.infos, L.HeaderSafe info.lamportsPtr 8)
    (dataSafe : ∀ info ∈ inv.infos, ∀ (off : Ptr) (width : Nat),
      off.toNat + width ≤ 10240 → 0 < width → L.HeaderSafe (info.dataPtr + off) width)
    (cap : L.Capacity { mem := mem })
    (src dst auth : CpiAccountInfo) (si di ai : Nat) (amt : UInt64) (out : Ptr → UInt8)
    (srcMem : src ∈ inv.infos) (dstMem : dst ∈ inv.infos)
    (success : builtinSplTransfer mem inv src dst auth si di ai amt = (0, out)) :
    L.Capacity { mem := out } := by
  dsimp only [builtinSplTransfer] at success
  repeat' with_reducible split at success
  all_goals try cases success
  all_goals try with_reducible exact cap
  all_goals repeat' vault_capacity_step
  all_goals vault_capacity_step

set_option backward.split false in
/-- Builtin callbacks preserve capacities under the original non-overlapping slot layout. -/
theorem defaultCpiHandler_txReallocBounded {ι : Type} (L : OriginalSlotLayout ι) :
    CpiTxReallocBounded L defaultCpiHandler := by
  intro mem inv post run binding before
  have safe := OriginalSlotLayout.builtin_header_safe binding
  have dataSafe (info : CpiAccountInfo) (member : info ∈ inv.infos) (off : Ptr) (width : Nat)
      (fit : off.toNat + width ≤ 10240) (positive : 0 < width) :
      L.HeaderSafe (info.dataPtr + off) width := (safe info member).1.sub fit positive
  have dataHead (info : CpiAccountInfo) (member : info ∈ inv.infos) (width : Nat)
      (fit : width ≤ 10240) : L.HeaderSafe info.dataPtr width := by
    obtain ⟨nowrap, apart⟩ := (safe info member).1
    refine ⟨by omega, ?_⟩
    intro i x hx
    apply apart i x
    unfold inSpanNat at hx ⊢
    omega
  have allocateSafe (info : CpiAccountInfo) (member : info ∈ inv.infos) (value : Ptr)
      (fit : value.toNat ≤ 10240) (m : Ptr → UInt8) (cap : L.Capacity { mem := m }) :
      L.Capacity { mem := memWriteU64 m (info.lamportsPtr + 8) value } := by
    obtain ⟨i, binds⟩ := binding info member
    rw [binds.2.2.1]
    exact OriginalSlotLayout.capacity_length64 fit cap
  have safeCopy (info : CpiAccountInfo) (member : info ∈ inv.infos) : L.HeaderSafe info.ownerPtr 32 :=
    (safe info member).2.1
  have safeLam (info : CpiAccountInfo) (member : info ∈ inv.infos) : L.HeaderSafe info.lamportsPtr 8 :=
    (safe info member).2.2.1
  have safeInfo (info : CpiAccountInfo) (member : info ∈ inv.infos) : L.HeaderSafe (info.infoPtr + 16) 8 :=
    (safe info member).2.2.2
  have cap : L.Capacity { mem := mem } := before
  suffices all : L.Capacity { mem := post } by
    intro info member i binds
    exact all i
  unfold defaultCpiHandler at run
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
    opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk at run
  have transfer (src dst auth : CpiAccountInfo) (si di ai : Nat) (amt : UInt64) (out : Ptr → UInt8)
      (srcMem : src ∈ inv.infos) (dstMem : dst ∈ inv.infos)
      (success : execSplTransfer src dst auth si di ai amt = (0, out)) : L.Capacity { mem := out } :=
    builtin_transfer_capacity safeLam dataSafe cap src dst auth si di ai amt out srcMem dstMem success
  clear_value execSplTransfer
  repeat' first
  | dsimp only at run
  | with_reducible split at run
  all_goals
    first
    | exact transfer _ _ _ _ _ _ _ _ (by simp_all)
        (by simp_all) run
    | skip
  all_goals try cases run
  all_goals try with_reducible exact cap
  all_goals repeat' vault_capacity_step

/-- Rejecting self invocation retains a callback's capacity-preservation property. -/
theorem rejectSelfCpi_txReallocBounded {ι : Type} {L : OriginalSlotLayout ι} {h : VerifyCpiHandler}
    (progId : Pubkey) (bound : CpiTxReallocBounded L h) :
    CpiTxReallocBounded L (rejectSelfCpi progId h) := by
  intro mem inv post run layout before
  unfold rejectSelfCpi at run
  split at run
  · exact False.elim ((by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1)
  · exact bound mem inv post run layout before

/-- External identity calls preserve capacities whenever the canonical callback does. -/
theorem externalIdentityCpi_txReallocBounded {ι : Type} (L : OriginalSlotLayout ι) :
    CpiTxReallocBounded L externalIdentityCpi := by
  intro mem inv post run layout before
  unfold externalIdentityCpi at run
  split at run
  · exact defaultCpiHandler_txReallocBounded L mem inv post run layout before
  · have same := (Prod.mk.inj run).2
    subst post
    intro info member i binds
    exact before i

/-- The nine-byte collateral-deposit payload is rejected by both built-in programs. -/
theorem vault_deposit_cpi_default_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = IxOp.depositCollateral) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
    opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ite_false]
    cases isSplTokenV1
    · rfl
    · simp -zeta [opSpl, opcode, IxOp.depositCollateral, length]
      cases inv.infos with
      | nil => rfl
      | cons tgt rest =>
        cases rest with
        | nil => rfl
        | cons auth tail => simp -zeta [lenOk, length]
  · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
    repeat' split
    all_goals rfl

/-- Core liquidation cannot be SPL TransferChecked because its second account is a market. -/
theorem vault_takeover_cpi_default_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    {dex market : CpiAccountInfo} {rest : List CpiAccountInfo}
    (length : inv.dataLen = 10) (opcode : mem inv.dataPtr = IxOp.liquidate)
    (infos : inv.infos = dex :: market :: rest) (marketSize : market.dataLen ≠ 82) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
    opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ite_false]
    cases isSplTokenV1
    · rfl
    · simp -zeta [opSpl, opcode, IxOp.liquidate, length, infos]
      cases rest with
      | nil => rfl
      | cons dst tail =>
        cases tail with
        | nil => rfl
        | cons auth tail => simp -zeta [validMintSize, marketSize]
  · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
    repeat' split
    all_goals rfl

/-- Successful callbacks whose payload the built-ins reject use the external policy. -/
theorem vault_rejected_cpi_external {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {mem proposed : Ptr → UInt8} {inv : CpiInvocation}
    (env : CpiAgaveStrict progId hCpi)
    (reject : defaultCpiHandler mem inv = (1, mem))
    (run : hCpi mem inv = (0, proposed)) :
    ¬ isSystemProgInv mem inv ∧ ¬ isSplTokenV1Inv mem inv := by
  have impossible (canonical : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) : False := by
    rw [env.policy.1 mem inv canonical, reject] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  exact ⟨fun system => impossible (Or.inr system), fun token => impossible (Or.inl token)⟩

/-- External owner assignment retains zero magic after syscall writeback and length capping. -/
theorem vault_external_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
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

/-- The two counter words occupy a span disjoint from the ledger and cooldown fields. -/
theorem vault_takeover_counter_disjoint {data off width : Ptr}
    (span : SpanValid data PvOff.size)
    (fit : off.toNat + width.toNat ≤ PvOff.size.toNat)
    (outside : off.toNat + width.toNat ≤ PvOff.totalTakeoverFees.toNat ∨
      PvOff.totalTakeoverFees.toNat + 16 ≤ off.toNat) :
    spansDisjoint (data + off) width (data + PvOff.totalTakeoverFees) 16 :=
  FrameAuto.fields_disjoint span fit (by decide) outside

/-- Counter-only writes retain magic, supply, cooldown and the pending-share aggregate. -/
theorem vault_takeover_counter_reads {data : Ptr} {s t : SvmState}
    (span : SpanValid data PvOff.size)
    (frame : MemStackOr s t (fun x => inSpan (data + PvOff.totalTakeoverFees) 16 x)) :
    t.readU32 (data + PvOff.magic) = s.readU32 (data + PvOff.magic) ∧
    t.readU64 (data + PvOff.totalShares) = s.readU64 (data + PvOff.totalShares) ∧
    t.readU64 (data + PvOff.withdrawDelaySlots) = s.readU64 (data + PvOff.withdrawDelaySlots) ∧
    t.readU64 (data + PvOff.totalPendingShares) = s.readU64 (data + PvOff.totalPendingShares) := by
  have clean {off width : Ptr} (fit : off.toNat + width.toNat ≤ PvOff.size.toNat)
      (apart : off.toNat + width.toNat ≤ PvOff.totalTakeoverFees.toNat ∨
        PvOff.totalTakeoverFees.toNat + 16 ≤ off.toNat) :
      ∀ x, inSpan (data + off) width x → ¬ inSpan (data + PvOff.totalTakeoverFees) 16 x := by
    intro x hit
    exact not_inSpan_of_spansDisjoint
      (vault_takeover_counter_disjoint (off := off) (width := width) span fit apart).symm hit
  exact ⟨frame.readU32_outside span (by decide) (clean (by decide) (by decide)),
    frame.readU64_outside span (by decide) (clean (by decide) (by decide)),
    frame.readU64_outside span (by decide) (clean (by decide) (by decide)),
    frame.readU64_outside span (by decide) (clean (by decide) (by decide))⟩

/-- The final takeover counter write also preserves all original serialized length cells. -/
theorem originalSlot_capacity_of_takeover_counter_frame {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι)
    (frame : MemStackOr s t (inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16))
    (before : L.Capacity s) : L.Capacity t := by
  have safe : L.HeaderSafe (L.dataPtr i + PvOff.totalTakeoverFees) 16 := by
    change L.HeaderSafe (L.slotPtr i + ABI.accDataOffset + PvOff.totalTakeoverFees) 16
    rw [u64_add_assoc]
    apply L.headerSafe_field i
    · change 368 + 16 ≤ 88 + (L.origLen i + 10240)
      omega
    · exact Or.inr (by decide)
  intro j
  have same : t.readU64 (L.lamportsPtr j + 8) = s.readU64 (L.lamportsPtr j + 8) := by
    apply readU64_eq_of_memEqRange (by
      rw [L.lengthPtr_toNat]
      have := L.fits j
      omega)
    intro x hx
    apply frame x
    intro hit
    rcases hit with stack | counter
    · have above := L.above j
      unfold inSpan at hx
      rw [L.lengthPtr_toNat] at hx
      omega
    · exact safe.2 j x counter hx
  rw [same]
  exact before j

/-- Per-call writeback caps do not imply the original serialized-slot capacity bound. -/
theorem vault_repeated_cpi_growth_bound_gap :
    cpiWritebackDataLen 0 MAX_PERMITTED_DATA_INCREASE = MAX_PERMITTED_DATA_INCREASE ∧
    cpiWritebackDataLen MAX_PERMITTED_DATA_INCREASE (2 * MAX_PERMITTED_DATA_INCREASE) =
      2 * MAX_PERMITTED_DATA_INCREASE ∧
    ABI.maxPermittedDataIncrease < 2 * MAX_PERMITTED_DATA_INCREASE := by
  decide

end Percolator.Verify.TypedShareLedgerVaultOps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultOps."
