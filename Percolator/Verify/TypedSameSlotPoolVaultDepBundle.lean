import Percolator.Verify.TypedSameSlotPoolVaultDepHelper

/-!
Bundle construction and admission-derived account/span metadata for
`PercolatorVault` Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultDepBundle

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultDeposit Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg

theorem dep_pricing_linked {vData : Ptr} {amount total nav minted newTotal : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (run : depositPricing vData amount total nav s = .ok (minted, newTotal) t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨lo, hi⟩ := room
  unfold depositPricing at run
  svm_symexec +split run
  · subst t
    rfl
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals rfl

structure DepPreBundle {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (a : DepositAccounts)
    (b : TxSlotBundle c metas signers ix progId 10) : Prop where
  nd : ∀ i, b.nonDup i = true
  epool : a.vault = b.slotPtr 0
  erec : a.receipt = b.slotPtr 1
  eowner : a.depositor = b.slotPtr 2
  etoken : a.depositorTok = b.slotPtr 3
  edex : a.dex = b.slotPtr 4
  epfl : a.vaultPfl = b.slotPtr 5
  emint : a.mint = b.slotPtr 6
  evault : a.dexVault = b.slotPtr 7
  etokProg : a.tokProg = b.slotPtr 8
  ecore : a.percProg = b.slotPtr 9
  eprog : a.progId = b.progIdPtr
  nNat : a.n.toNat = (txAccSpecs c metas signers).length
  poolOwned : (b.acct 0).owner = progId
  recOwned : (b.acct 1).owner = progId
  poolSize : (b.acct 0).data.size = PvOff.size.toNat
  recSize : (b.acct 1).data.size = PvRecOff.size.toNat
  wrPool : TxCommitFrame.WritableSlot b 0
  wrRec : TxCommitFrame.WritableSlot b 1
  poolSpan : SpanValid a.vault.dataPtr PvOff.size
  recSpan : SpanValid a.receipt.dataPtr PvRecOff.size
  sep : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size
  pKey : SpanValid a.vault.keyPtr 32
  oKey : SpanValid a.depositor.keyPtr 32
  pkSep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32
  okSep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32

private theorem next_slot_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {v w : AccountView} {k : Nat}
    (valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size))
    (hk : k < (txAccSpecs c metas signers).length)
    (hv : v = accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)
    (hn : v.nextCursor (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok w (serializeTxWithCpi c metas signers ix progId hCpi)) :
    w = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (k + 1) := by
  rw [hv, valid.nextCursor_at hk] at hn
  exact (SvmStep.ok.inj hn).1.symm

theorem dep_pre_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} (bounds : AgaveTxBounds c metas signers ix)
    (adm : DepositAdmission a ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, DepPreBundle a b := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have hpeq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans adm.parsed)).1
  have hn : a.n = UInt64.ofNat (txAccSpecs c metas signers).length :=
    (congrArg Prod.fst hpeq).symm
  have h0 : a.vault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 :=
    (congrArg (fun x => x.2.1) hpeq).symm
  have hpid : a.progId = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 +
      UInt64.ofNat ix.size := (congrArg (fun x => x.2.2.2) hpeq).symm
  have hlen : 10 ≤ (txAccSpecs c metas signers).length := by
    have hcnt := adm.count
    rw [hn, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at hcnt
    exact hcnt
  have h1 := next_slot_eq valid (by omega) h0 adm.next0
  have h2 := next_slot_eq valid (by omega) h1 adm.next1
  have h3 := next_slot_eq valid (by omega) h2 adm.next2
  have h4 := next_slot_eq valid (by omega) h3 adm.next3
  have h5 := next_slot_eq valid (by omega) h4 adm.next4
  have h6 := next_slot_eq valid (by omega) h5 adm.next5
  have h7 := next_slot_eq valid (by omega) h6 adm.next6
  have h8 := next_slot_eq valid (by omega) h7 adm.next7
  have h9 := next_slot_eq valid (by omega) h8 adm.next8
  let b : TxSlotBundle c metas signers ix progId 10 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using hlen
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply adm.canonical
      have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
          i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
      rcases hc with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
      all_goals
        simp only [eq, List.mem_cons, List.not_mem_nil, or_false]
        first
        | exact Or.inl h0.symm
        | exact Or.inr (Or.inl h1.symm)
        | exact Or.inr (Or.inr (Or.inl h2.symm))
        | exact Or.inr (Or.inr (Or.inr (Or.inl h3.symm)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4.symm))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5.symm)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6.symm))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7.symm)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8.symm))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h9.symm)))))))) }
  have nd : ∀ i : Fin 10, b.nonDup i = true := fun _ => rfl
  have hinfo (i : Fin 10) := b.slot_info (nd i)
  have hlen0 : (b.acct 0).data.size = PvOff.size.toNat := by
    have hp := adm.poolLength
    rw [h0, serializeTxWithCpi_readU64] at hp
    have hl : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 0).data.size := (hinfo 0).2.2.2.2.2.2.1
    have hp' : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := hp
    rw [hp'] at hl
    have hnat := congrArg UInt64.toNat hl.symm
    have hlt : (b.acct 0).data.size < 2 ^ 64 := by
      have := (hinfo 0).2.1
      omega
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hnat
  have hlen1 : (b.acct 1).data.size = PvRecOff.size.toNat := by
    have hr := adm.recLength
    rw [h1, serializeTxWithCpi_readU64] at hr
    have hl : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 1).data.size := (hinfo 1).2.2.2.2.2.2.1
    have hr' : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size := hr
    rw [hr'] at hl
    have hnat := congrArg UInt64.toNat hl.symm
    have hlt : (b.acct 1).data.size < 2 ^ 64 := by
      have := (hinfo 1).2.1
      omega
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hnat
  have hown0 : (b.acct 0).owner = progId := by
    have hp := adm.poolOwned
    rw [h0, hpid, accOwner, serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at hp
    have hp' : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 0)) =
        readPubkey b.sPre b.progIdPtr := hp
    have hl : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 0)) = (b.acct 0).owner :=
      (hinfo 0).2.2.2.2.1
    exact hl.symm.trans (hp'.trans (serializeTx_progId_eq c metas signers ix progId bounds))
  have hown1 : (b.acct 1).owner = progId := by
    have hr := adm.recOwned
    rw [h1, hpid, accOwner, serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at hr
    have hr' : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) =
        readPubkey b.sPre b.progIdPtr := hr
    have hl : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) = (b.acct 1).owner :=
      (hinfo 1).2.2.2.2.1
    exact hl.symm.trans (hr'.trans (serializeTx_progId_eq c metas signers ix progId bounds))
  have hwr0 : TxCommitFrame.WritableSlot b 0 := by
    have hp := adm.wp
    rw [h0, serializeTxWithCpi_readU8] at hp
    exact ⟨nd 0, (hinfo 0).2.2.2.2.2.2.2.2.1.mp hp⟩
  have hwr1 : TxCommitFrame.WritableSlot b 1 := by
    have hr := adm.wr
    rw [h1, serializeTxWithCpi_readU8] at hr
    exact ⟨nd 1, (hinfo 1).2.2.2.2.2.2.2.2.1.mp hr⟩
  have sp0 : FrameAuto.WithinSlot b 0 (b.dataPtr 0) PvOff.size :=
    FrameAuto.slot_data_span (nd 0) (by omega)
  have sp1 : FrameAuto.WithinSlot b 1 (b.dataPtr 1) PvRecOff.size :=
    FrameAuto.slot_data_span (nd 1) (by omega)
  have sk (i : Fin 10) : FrameAuto.WithinSlot b i (AccountView.keyPtr (b.slotPtr i.val)) 32 :=
    FrameAuto.slot_subspan (off := ABI.accKeyOffset) (nd i) (by
      change 8 + 32 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  refine ⟨b, nd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hpid,
    by rw [hn, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64],
    hown0, hown1, hlen0, hlen1, hwr0, hwr1,
    h0 ▸ FrameAuto.slot_spanValid sp0 (nd 0),
    h1 ▸ FrameAuto.slot_spanValid sp1 (nd 1),
    by rw [h0, h1]
       exact FrameAuto.slots_disjoint sp0 sp1 (by decide) (nd 0) (nd 1),
    h0 ▸ FrameAuto.slot_spanValid (sk 0) (nd 0),
    h2 ▸ FrameAuto.slot_spanValid (sk 2) (nd 2),
    by rw [h1, h0]
       exact FrameAuto.slots_disjoint sp1 (sk 0) (by decide) (nd 1) (nd 0),
    by rw [h1, h2]
       exact FrameAuto.slots_disjoint sp1 (sk 2) (by decide) (nd 1) (nd 2)⟩

theorem dep_frame_dirty {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {staged : SvmState}
    {b : TxSlotBundle c metas signers ix progId 10} (nd : ∀ i, b.nonDup i = true)
    (ps : (b.acct 0).data.size = PvOff.size.toNat) (rs : (b.acct 1).data.size = PvRecOff.size.toNat)
    (fr : MemStackOr b.sPre staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x)) :
    MemStackOr b.sPre staged (b.inDirtyDataSlots [0, 1]) := by
  intro x hx
  apply fr x
  intro hd
  rcases hd with hstk | h0 | h1
  · exact hx (Or.inl hstk)
  · exact hx (Or.inr ⟨0, by decide, nd 0, h0.1, by
      have := h0.2
      change x.toNat < (b.dataPtr 0).toNat + ((b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat)
      rw [ps]
      omega⟩)
  · exact hx (Or.inr ⟨1, by decide, nd 1, h1.1, by
      have := h1.2
      change x.toNat < (b.dataPtr 1).toNat + ((b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat)
      rw [rs]
      omega⟩)

end Percolator.Verify.TypedSameSlotPoolVaultDepBundle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultDepBundle."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepBundle.dep_pricing_linked
#print axioms Percolator.Verify.TypedSameSlotPoolVaultDepBundle.dep_pre_bundle
