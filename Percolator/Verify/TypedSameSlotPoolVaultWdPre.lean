import Percolator.Verify.TypedSameSlotPoolVaultWdSteps
import Percolator.Verify.TypedShareLedgerVaultTrace

/-!
Admission bundle and pre-CPI memory-preservation helpers for `PercolatorVault`
Op 3 (`WithdrawVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultWdPre

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg

structure WdPreBundle {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (a : Percolator.Verify.TypedVaultWithdrawExists.Accs) (cnt : UInt64)
    (slice : LeanSVM.ByteSlice) (b : TxSlotBundle c metas signers ix progId 11) : Prop where
  nd : ∀ i, b.nonDup i = true
  ev : a.vault = b.slotPtr 0
  er : a.receipt = b.slotPtr 1
  eo : a.owner = b.slotPtr 2
  ed : a.destTok = b.slotPtr 3
  edx : a.dex = b.slotPtr 4
  epfl : a.vaultPfl = b.slotPtr 5
  eauth : a.vaultAuthPda = b.slotPtr 6
  emt : a.mint = b.slotPtr 7
  edv : a.dexVault = b.slotPtr 8
  etp : a.tokProg = b.slotPtr 9
  epr : a.percProg = b.slotPtr 10
  cntNat : cnt.toNat = metas.length
  ixEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8, UInt64.ofNat ix.size⟩
  ixLen : 9 ≤ ix.size
  poolWr : TxCommitFrame.WritableSlot b 0
  recWr : TxCommitFrame.WritableSlot b 1
  poolOwn : (b.acct 0).owner = progId
  recOwn : (b.acct 1).owner = progId
  poolSz : (b.acct 0).data.size = PvOff.size.toNat
  recSz : (b.acct 1).data.size = PvRecOff.size.toNat
  oldMag : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC
  oldVault : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0
  oldOwner : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.owner) = b.key 2
  sp0 : FrameAuto.WithinSlot b 0 (b.dataPtr 0) PvOff.size
  sp1 : FrameAuto.WithinSlot b 1 (b.dataPtr 1) PvRecOff.size
  sp1F : FrameAuto.WithinSlot b 1 (b.slotPtr 1) 240
  sp2H : FrameAuto.WithinSlot b 2 (b.slotPtr 2) 88
  vspan : SpanValid a.vault.dataPtr PvOff.size
  rspan : SpanValid a.receipt.dataPtr PvRecOff.size
  rFull : SpanValid a.receipt 240
  oSpan : SpanValid a.owner 88
  disjVR : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size
  disjRO : spansDisjoint a.receipt 240 a.owner 88

theorem wd_pre_bundle {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : WithdrawEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) a)
    (hRecOwn : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (a.receipt.dataPtr + PvRecOff.owner) =
      accKey (serializeTxWithCpi c metas signers ix progId hCpi) a.owner) :
    ∃ b : TxSlotBundle c metas signers ix progId 11,
      WdPreBundle a entry.count entry.slice b := by
  obtain ⟨b0, ev, er, eo, ed, edx, epfl, eauth, emt, edv, etp, epr⟩ :=
    withdraw_entry_bundle bounds entry
  have hvalid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  let b : TxSlotBundle c metas signers ix progId 11 := {
    hB := bounds
    hLen := b0.hLen
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput hvalid (by rw [txAccSpecs_length]
                                                      have := b0.hLen
                                                      omega)
      have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
          i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
      rcases hc with h | h | h | h | h | h | h | h | h | h | h
      all_goals
        apply entry.markers
        simp only [h, ev, er, eo, ed, edx, epfl, eauth, emt, edv, etp, epr, TxSlotBundle.slotPtr,
          TxSlotBundle.specs, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true] }
  have nd : ∀ i : Fin 11, b.nonDup i = true := fun _ => rfl
  have hinfo (i : Fin 11) := b.slot_info (nd i)
  have hpeq := (SvmStep.ok.inj (hvalid.parseIxOnly_valid.symm.trans entry.parsed)).1
  have hcntNat : entry.count.toNat = metas.length := by
    have h0 : entry.count = UInt64.ofNat (txAccSpecs c metas signers).length :=
      (congrArg Prod.fst hpeq).symm
    rw [h0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hvalid.lenLt64, txAccSpecs_length]
  have hixEq : entry.slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
      UInt64.ofNat ix.size⟩ := (congrArg (fun x => x.2.2.1) hpeq).symm
  have hpidEq : entry.program = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 +
      UInt64.ofNat ix.size := (congrArg (fun x => x.2.2.2) hpeq).symm
  have hIxLen : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp entry.enough.2
    have hlt : ix.size < 2 ^ 64 := by
      have := bounds.2.2
      omega
    rw [hixEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at h9
    exact h9
  have hlen0 : (b.acct 0).data.size = PvOff.size.toNat := by
    have hv := entry.vaultSize
    rw [ev, serializeTxWithCpi_readU64] at hv
    have hl : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 0).data.size := (hinfo 0).2.2.2.2.2.2.1
    have hv' : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := hv
    rw [hv'] at hl
    have hn := congrArg UInt64.toNat hl.symm
    have hlt : (b.acct 0).data.size < 2 ^ 64 := by
      have := (hinfo 0).2.1
      omega
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hn
  have hlen1 : (b.acct 1).data.size = PvRecOff.size.toNat := by
    have hr := entry.receiptSize
    rw [er, serializeTxWithCpi_readU64] at hr
    have hl : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 1).data.size := (hinfo 1).2.2.2.2.2.2.1
    have hr' : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size := hr
    rw [hr'] at hl
    have hn := congrArg UInt64.toNat hl.symm
    have hlt : (b.acct 1).data.size < 2 ^ 64 := by
      have := (hinfo 1).2.1
      omega
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hn
  have hown0 : (b.acct 0).owner = progId := by
    have h := entry.vaultOwner
    rw [ev, hpidEq, accOwner, serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at h
    have h' : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 0)) =
        readPubkey b.sPre b.progIdPtr := h
    have hl : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 0)) = (b.acct 0).owner :=
      (hinfo 0).2.2.2.2.1
    exact hl.symm.trans (h'.trans (serializeTx_progId_eq c metas signers ix progId bounds))
  have hown1 : (b.acct 1).owner = progId := by
    have h := entry.receiptOwner
    rw [er, hpidEq, accOwner, serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at h
    have h' : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) =
        readPubkey b.sPre b.progIdPtr := h
    have hl : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) = (b.acct 1).owner :=
      (hinfo 1).2.2.2.2.1
    exact hl.symm.trans (h'.trans (serializeTx_progId_eq c metas signers ix progId bounds))
  have hwr0 : TxCommitFrame.WritableSlot b 0 := by
    have h := entry.vaultWritable
    rw [ev, serializeTxWithCpi_readU8] at h
    exact ⟨nd 0, (hinfo 0).2.2.2.2.2.2.2.2.1.mp h⟩
  have hwr1 : TxCommitFrame.WritableSlot b 1 := by
    have h := entry.receiptWritable
    rw [er, serializeTxWithCpi_readU8] at h
    exact ⟨nd 1, (hinfo 1).2.2.2.2.2.2.2.2.1.mp h⟩
  have hOldMag : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC := by
    have h := entry.receiptMagic
    rw [er, serializeTxWithCpi_readU32] at h
    exact h
  have hOldVault : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0 := by
    have h := entry.receiptVault
    rw [er, ev, accKey, serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at h
    have h' : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) := h
    exact h'.trans (hinfo 0).2.2.2.1
  have hOldOwner : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.owner) = b.key 2 := by
    have h := hRecOwn
    rw [er, eo, accKey, serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at h
    have h' : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.owner) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) := h
    exact h'.trans (hinfo 2).2.2.2.1
  have sp0 : FrameAuto.WithinSlot b 0 (b.dataPtr 0) PvOff.size :=
    FrameAuto.slot_data_span (nd 0) (by omega)
  have sp1 : FrameAuto.WithinSlot b 1 (b.dataPtr 1) PvRecOff.size :=
    FrameAuto.slot_data_span (nd 1) (by omega)
  have sp1F : FrameAuto.WithinSlot b 1 (b.slotPtr 1) 240 := by
    simpa only [UInt64.add_zero, show ((1 : Fin 11) : Nat) = 1 from rfl] using
      FrameAuto.slot_subspan (b := b) (i := 1) (off := 0) (w := 240) (nd 1) (by
        simp only [FrameAuto.slotSize, UInt64.toNat_zero, Nat.zero_add]
        have : (240 : UInt64).toNat = 240 := rfl
        have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega)
  have sp2H : FrameAuto.WithinSlot b 2 (b.slotPtr 2) 88 := by
    simpa only [UInt64.add_zero, show ((2 : Fin 11) : Nat) = 2 from rfl] using
      FrameAuto.slot_subspan (b := b) (i := 2) (off := 0) (w := 88) (nd 2) (by
        simp only [FrameAuto.slotSize, UInt64.toNat_zero, Nat.zero_add]
        have : (88 : UInt64).toNat = 88 := rfl
        have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega)
  exact ⟨b, nd, ev, er, eo, ed, edx, epfl, eauth, emt, edv, etp, epr, hcntNat, hixEq, hIxLen,
    hwr0, hwr1, hown0, hown1, hlen0, hlen1, hOldMag, hOldVault, hOldOwner, sp0, sp1, sp1F, sp2H,
    ev ▸ FrameAuto.slot_spanValid sp0 (nd 0), er ▸ FrameAuto.slot_spanValid sp1 (nd 1),
    er ▸ FrameAuto.slot_spanValid sp1F (nd 1), eo ▸ FrameAuto.slot_spanValid sp2H (nd 2),
    by rw [ev, er]
       exact FrameAuto.slots_disjoint sp0 sp1 (by decide) (nd 0) (nd 1),
    by rw [er, eo]
       exact FrameAuto.slots_disjoint sp1F sp2H (by decide) (nd 1) (nd 2)⟩

theorem wd_dirty_mem {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true) {i : Fin 11} (hi : i ∈ ([0, 1] : List (Fin 11)))
    {off len : UInt64} (hfit : off.toNat + len.toNat ≤ (b.acct i).data.size) {x : Ptr}
    (hx : inSpan (b.dataPtr i.val + off) len x) : withdrawFootprint b x :=
  Or.inl (TxCommitFrame.in_dirtyData hi (nd i) hfit hx)

theorem wd_rec_prefix_mem {p0 p1 : Ptr} {s0 sC sQ sV sA sB : SvmState}
    (vspan : SpanValid p0 PvOff.size) (rspan : SpanValid p1 PvRecOff.size)
    (disj : spansDisjoint p0 PvOff.size p1 PvRecOff.size)
    (hC : MemStackOr s0 sC (fun _ => False))
    (hQ : MemStackOr sC sQ (inSpan (p0 + PvOff.totalPendingShares) 8))
    (hV : SymExec.SymFrame (fun _ => False) sQ sV) (hQHi : sQ.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA : SymExec.SymFrame (fun _ => False) sV sA) (hVHi : sV.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hB : MemStackOr sA sB (fun x => inSpan (p0 + PvOff.totalShares) 8 x ∨
      inSpan (p1 + PvRecOff.cumShareSlots) 16 x)) :
    AccMemUnchanged s0 sA p1 PvRecOff.size ∧ AccMemUnchanged s0 sB p1 PvRecOff.cumShareSlots := by
  have h1 : AccMemUnchanged s0 sC p1 PvRecOff.size := hC.accMemUnchanged rspan (fun _ _ h => h)
  have h2 : AccMemUnchanged sC sQ p1 PvRecOff.size := hQ.accMemUnchanged rspan (fun x hx hw =>
    not_inSpan_of_spansDisjoint disj hx (vspan.inSpan_sub (by decide) hw))
  have h3 : AccMemUnchanged sQ sV p1 PvRecOff.size :=
    hV.accMemUnchanged (Nat.le_trans hQHi rspan.1) (fun _ _ h => h)
  have h4 : AccMemUnchanged sV sA p1 PvRecOff.size :=
    hA.accMemUnchanged (Nat.le_trans hVHi rspan.1) (fun _ _ h => h)
  have hAl : AccMemUnchanged s0 sA p1 PvRecOff.size := ((h1.trans h2).trans h3).trans h4
  have rPref : SpanValid p1 PvRecOff.cumShareSlots := ⟨rspan.1, by
    have := rspan.2
    change p1.toNat + 152 < 2 ^ 64 at this
    change p1.toNat + 136 < 2 ^ 64
    omega⟩
  have h5 : AccMemUnchanged sA sB p1 PvRecOff.cumShareSlots :=
    hB.accMemUnchanged rPref
      (fun x hx hw => by
        rcases hw with hw0 | hw1
        · have hx2 := hx.2
          change x.toNat < p1.toNat + 136 at hx2
          exact not_inSpan_of_spansDisjoint disj
            (⟨hx.1, by change x.toNat < p1.toNat + 152
                       omega⟩)
            (vspan.inSpan_sub (by decide) hw0)
        · have hno := rspan.field_noWrap (by decide : PvRecOff.cumShareSlots.toNat + 16 ≤ 152)
          unfold inSpan at hx hw1
          rw [hno.1] at hw1
          change _ ∧ x.toNat < p1.toNat + 136 at hx
          change p1.toNat + 136 ≤ x.toNat ∧ _ at hw1
          omega)
  refine ⟨hAl, fun x hx => (hAl x ⟨hx.1, by
    have hx2 := hx.2
    change x.toNat < p1.toNat + 136 at hx2
    change x.toNat < p1.toNat + 152
    omega⟩).trans (h5 x hx)⟩

end Percolator.Verify.TypedSameSlotPoolVaultWdPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultWdPre."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdPre.wd_pre_bundle
#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdPre.wd_rec_prefix_mem
