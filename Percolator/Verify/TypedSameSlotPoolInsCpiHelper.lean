import Percolator.Verify.TypedSameSlotPoolInsNonLiq

/-!
Helper CPI readback lemmas for `InsuranceModule` liquidity handlers (non-callee-owned
and read-only CPI slots) used by `TypedSameSlotPoolInsCpi`.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsCpiHelper

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns

private theorem noncallee_span {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (nd : b.nonDup j = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (valid : SpanValid p len)
    (inside : ∀ x, inSpan p len x → inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
    AccMemUnchanged s t p len := by
  have slotJ := b.slot_info nd
  have mems (a : AccountView) (ha : a ∈ views) : WireAuto.CpiBufAuto.inAccMem a 88 := by
    obtain ⟨i, ndi, rfl⟩ := mapped a ha
    exact (WireAuto.CpiBufAuto.inAccMem_slot ndi).mono (by
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  apply wire.preserve_window frame hi (Nat.le_trans hi valid.1) valid.1
    (fun a ha => AccWindow.of_inAccMem (mems a ha))
  intro a ha x hx
  obtain ⟨i, ndi, rfl⟩ := mapped a ha
  have slotI := b.slot_info ndi
  have hdrI := b.slot_hdr_info_of_unchanged ndi (headers i ndi)
  have mi := mems (b.slotPtr i.val) ha
  have ai := AccWindow.field_addrs mi
  have point := inside x hx
  have j40 : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j.val).toNat + 40 < 2 ^ 64
      have := slotJ.2.1
      omega)
  have j80 : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j.val).toNat + 80 < 2 ^ 64
      have := slotJ.2.1
      omega)
  have jData : (AccountView.dataPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by
      have := slotJ.2.1
      omega)
  have loc : (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size := by
    simp only [inSlotHeaderOrData, inSpanNat, j40, j80, jData] at point
    rcases point with h | h | h
    all_goals omega
  have dataBound : (AccountView.dataPtr (b.slotPtr i.val)).toNat +
      (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [hdrI.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := slotI.2.1
      omega), ai.2.2.2]
    exact slotI.2.1
  right
  by_cases eq : i = j
  · subst i
    have notOwn := wire.not_owned_of_accOwner hi (AccWindow.of_inAccMem mi) programWindow notOwned
    refine ⟨?_, Or.inl ⟨notOwn, direct⟩⟩
    rw [ai.1]
    simp only [inSlotHeaderOrData, inSpanNat, j40, j80, jData] at point
    rcases point with h | h | h
    all_goals omega
  · have separate := TxCommitFrame.slotDisjoint (b := b) eq ndi nd
    rcases separate with before | after
    · exact AccWindow.disjoint_above mi dataBound (by
        rw [ai.2.2.2]
        change (b.slotPtr i.val).toNat + 88 +
          (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat
        rw [hdrI.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          have := slotI.2.1
          omega)]
        exact Nat.le_trans before loc.1) (cpiModeOf u (call.inv u))
    · exact AccWindow.disjoint_below mi (by
        change x.toNat < (b.slotPtr i.val).toNat
        have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega) dataBound (cpiModeOf u (call.inv u))

theorem ins_noncallee_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  have nd := writable.1
  have slot := b.slot_info nd
  have hdr := b.slot_hdr_info_of_unchanged nd (headers j nd)
  have mem : WireAuto.CpiBufAuto.inAccMem (b.slotPtr j.val) 88 :=
    (WireAuto.CpiBufAuto.inAccMem_slot nd).mono (by omega)
  have addrs := AccWindow.field_addrs mem
  have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct j).data.size < 2 ^ 64
      have := slot.2.1
      omega)
  have ownedFrame {p len : Ptr} (valid : SpanValid p len)
      (inside : ∀ x, inSpan p len x → inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
      AccMemUnchanged s t p len := noncallee_span b j wire frame hi nd headers mapped
    programWindow notOwned direct valid inside
  have ownerNat : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 := addrs.2.1
  have ownerSpan : SpanValid (b.slotPtr j.val + 40) 32 := by
    unfold SpanValid
    rw [ownerNat]
    exact ⟨Nat.le_trans mem.1 (Nat.le_add_right _ _), by
      change (b.slotPtr j.val).toNat + 40 + 32 < 2 ^ 64
      have := slot.2.1
      omega⟩
  have lengthNat : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 := by
    simpa only [u64_add_assoc, show ABI.accLamportsOffset + 8 = 80 from rfl] using addrs.2.2.1
  have lengthSpan : SpanValid (b.slotPtr j.val + 80) 8 := by
    unfold SpanValid
    rw [lengthNat]
    exact ⟨Nat.le_trans mem.1 (Nat.le_add_right _ _), by
      change (b.slotPtr j.val).toNat + 80 + 8 < 2 ^ 64
      have := slot.2.1
      omega⟩
  have ownerFrame := ownedFrame ownerSpan (fun _ hx => Or.inl hx)
  have lengthFrame := ownedFrame lengthSpan (fun _ hx => Or.inr (Or.inl hx))
  have dataFrame := ownedFrame (b.slot_spanValid nd).1 (by
    intro x hx
    right
    right
    change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr j.val).toNat + (b.acct j).data.size
    simpa only [inSpan, sizeNat] using hx)
  refine ⟨TxCommitFrame.readback_of_fields writable ?_ ?_, dataFrame⟩
  · have eq := (ownerFrame.readPubkey ownerSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at eq
    exact eq.trans hdr.2.1
  · have length := (lengthFrame.readU64 lengthSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at length
    change t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
      s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) at length
    rw [length, hdr.2.2.1, sizeNat]

private theorem info_member (s : SvmState) (p : Ptr) (views : List AccountView)
    {a : AccountView} (member : a ∈ views) :
    ∃ q, expectedCpiInfo s q a ∈ expectedCpiInfosList s p views := by
  induction views generalizing p with
  | nil => exact (List.not_mem_nil member).elim
  | cons v vs ih =>
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨p, List.mem_cons_self⟩
      · obtain ⟨q, found⟩ := ih (p + 56) tail
        exact ⟨q, List.mem_cons_of_mem _ found⟩

theorem ins_readonly_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (j : Fin 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program data entries views)
    (signed : SignedCpiCallSpec call u t) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (readonly : ∀ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) ≠ true) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  let dirty := ((List.finRange 10).filter (fun i => decide (i ≠ j))).map Fin.val
  have frame := wire.frameSlots signed b (dirty := dirty) hi (by
    intro a ha p wr
    obtain ⟨i, nd, eq⟩ := mapped a ha
    have ne : i ≠ j := by
      intro same
      subst i
      obtain ⟨q, found⟩ := info_member s call.infosPtr views ha
      rw [← wire.infos] at found
      rw [eq] at found wr
      exact readonly q found wr
    refine ⟨i, ?_, nd, eq, ?_⟩
    · exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ne⟩, rfl⟩
    · rw [eq]
      exact (b.slot_hdr_info_of_unchanged nd (headers i nd)).2.2.1)
  have clean : j.val ∉ dirty := by
    intro member
    obtain ⟨i, member, eq⟩ := List.mem_map.mp member
    exact (of_decide_eq_true (List.mem_filter.mp member).2) (Fin.ext eq)
  obtain ⟨full, bytes⟩ := b.slot_unchanged_of_memStackOr frame writable.1 clean
  have slot := b.slot_info writable.1
  have len : (UInt64.ofNat (88 + (b.acct j).data.size)).toNat = 88 + (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change 88 + (b.acct j).data.size < 2 ^ 64
      have := slot.2.1
      omega)
  have header : AccMemUnchanged b.sPre t (b.slotPtr j.val) 88 := by
    apply (headers j writable.1).trans
    intro x hit
    apply full x
    simp only [inSpan, len]
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (by
      change (b.slotPtr j.val).toNat + 88 ≤ (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size)
      omega)⟩
  exact ⟨(TxCommitFrame.readback_of_header writable header).1, bytes⟩

end Percolator.Verify.TypedSameSlotPoolInsCpiHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsCpiHelper."

#print axioms Percolator.Verify.TypedSameSlotPoolInsCpiHelper.ins_noncallee_readback
#print axioms Percolator.Verify.TypedSameSlotPoolInsCpiHelper.ins_readonly_readback
