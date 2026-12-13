import Percolator.Verify.TypedRewardDbLocal

/-!
Shared `serializeTx` slot-projection and `getSlot` helpers used across execution inversions
(`op1`, `op2`, `op3`, `op4`).
-/
namespace Percolator.Verify.TypedRewardDbSlotHelpers

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal

private theorem ser_eq (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn) :
    t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
  serializeTxWithCpi_default c t.metas t.signers t.ix L.progId

/-- Cursor step at slot `j` in `t.serialize L c` lands on `V t c (j + 1)`. -/
theorem slot_nextCursor {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length) :
    AccountView.nextCursor (V t c j) (t.serialize L c) = .ok (V t c (j + 1)) (t.serialize L c) :=
  (serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler
    hb.bounds).nextCursor_at (txAccSpecs_length c t.metas t.signers ▸ hj)

/-- Account count read by `parseIxOnly` equals `UInt64.ofNat t.metas.length`, hence `k ≤ t.metas.length`. -/
theorem slot_len_ge {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {k : Nat}
    {m : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hb : t.Bound L c)
    (hp : parseIxOnly ACC_MEM_LO (t.serialize L c) = .ok (m, cfg, ix, pid) (t.serialize L c))
    (hklt : k < 2 ^ 64) (hge : UInt64.ofNat k ≤ m) : k ≤ t.metas.length := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hm : m = UInt64.ofNat (txAccSpecs c t.metas t.signers).length :=
    (congrArg (fun x => x.1) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans hp)).1).symm
  rw [txAccSpecs_length] at hm
  have hlt : t.metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt hb.bounds.1 (by decide)
  have hle := UInt64.le_iff_toNat_le.mp hge
  rw [hm, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hklt, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hlt] at hle
  exact hle

/-- Program ID pointer returned by `parseIxOnly` reads `L.progId`. -/
theorem slot_progId {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {m : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hb : t.Bound L c)
    (hp : parseIxOnly ACC_MEM_LO (t.serialize L c) = .ok (m, cfg, ix, pid) (t.serialize L c)) :
    readPubkey (t.serialize L c) pid = L.progId := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hpid : pid = afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) + 8 +
      UInt64.ofNat t.ix.size :=
    (congrArg (fun x => x.2.2.2) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans hp)).1).symm
  rw [hpid, ser_eq]
  exact serializeTx_progId_eq c t.metas t.signers t.ix L.progId hb.bounds

/-- Non-dup slot `j` reads key `(t.metas[j]'hj).key`. -/
theorem slot_key {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false) :
    readPubkey (t.serialize L c) (V t c j).keyPtr = (t.metas[j]'hj).key := by
  rw [ser_eq]
  exact (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd).2.2.2.1

/-- Non-dup slot `j` reads owner `dbOwner c (t.metas[j]'hj).key`. -/
theorem slot_owner {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false) :
    readPubkey (t.serialize L c) (V t c j).ownerPtr = dbOwner c (t.metas[j]'hj).key := by
  rw [ser_eq]
  exact (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd).2.2.2.2.1

/-- Non-dup slot `j` with `dataLen == n` has `(dbData c k).size = n.toNat`. -/
theorem slot_size_eq {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} {n : UInt64}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (heq : (t.serialize L c).readU64 (V t c j + 80) = n) :
    (dbData c (t.metas[j]'hj).key).size = n.toNat := by
  have info := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd
  have hlen : (t.serialize L c).readU64 (V t c j + 80) =
      UInt64.ofNat (dbData c (t.metas[j]'hj).key).size := by
    rw [ser_eq]
    exact info.2.2.2.2.2.2.1
  have hlt : (dbData c (t.metas[j]'hj).key).size < 2 ^ 64 := by
    have h1 := info.2.1
    change _ + 88 + (dbData c (t.metas[j]'hj).key).size + _ < _ at h1
    omega
  have hNat := congrArg UInt64.toNat (hlen.symm.trans heq)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hNat
  exact hNat

/-- Non-dup slot `j` signer flag implies key membership in `t.signers`. -/
theorem slot_isSigner {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (hs : (t.serialize L c).mem (V t c j + ABI.accIsSignerOffset) ≠ 0) :
    (t.metas[j]'hj).key ∈ t.signers := by
  have info := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd
  rw [ser_eq] at hs
  exact info.2.2.2.2.2.2.2.1.mp hs

/-- Non-dup slot `j` reads `UInt64` word at offset `off` equal to `dbWord c k off`. -/
theorem slot_readU64 {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (hfit : off.toNat + 8 ≤ (dbData c (t.metas[j]'hj).key).size) :
    (t.serialize L c).readU64 ((V t c j).dataPtr + off) = dbWord c (t.metas[j]'hj).key off := by
  rw [ser_eq]
  have h := serializeTx_slot_readU64 c t.metas t.signers t.ix L.progId hb.bounds hj nd off.toNat hfit
  rw [UInt64.ofNat_toNat] at h
  exact h

/-- Non-dup slot `j` reads `UInt32` at offset `off` equal to `byteArrayReadU32 (dbData c k) off.toNat`. -/
theorem slot_readU32 {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (hfit : off.toNat + 4 ≤ (dbData c (t.metas[j]'hj).key).size) :
    (t.serialize L c).readU32 ((V t c j).dataPtr + off) =
      byteArrayReadU32 (dbData c (t.metas[j]'hj).key) off.toNat := by
  rw [ser_eq]
  have h := serializeTx_slot_readU32 c t.metas t.signers t.ix L.progId hb.bounds hj nd off.toNat hfit
  rw [UInt64.ofNat_toNat] at h
  exact h

/-- Non-dup slot `j` reads `Pubkey` at offset `off` equal to `dbPubkey c k off`. -/
theorem slot_readPubkey {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (hfit : off.toNat + 32 ≤ (dbData c (t.metas[j]'hj).key).size)
    (hnw : off.toNat + 32 < 2 ^ 64) :
    readPubkey (t.serialize L c) ((V t c j).dataPtr + off) = dbPubkey c (t.metas[j]'hj).key off := by
  have hW (d0 : UInt64) (k0 : Nat) (hd0 : d0.toNat = k0) (hlim : k0 + 8 ≤ 32) :
      (t.serialize L c).readU64 (((V t c j).dataPtr + off) + d0) =
        dbWord c (t.metas[j]'hj).key (off + d0) := by
    have hadd : (off + d0).toNat = off.toNat + k0 := by
      rw [u64_add_toNat_noWrap (by omega), hd0]
    rw [u64_add_assoc]
    exact slot_readU64 hb hj nd (by omega)
  unfold readPubkey dbPubkey
  rw [slot_readU64 hb hj nd (by omega), hW 8 8 rfl (by decide),
    hW 16 16 rfl (by decide), hW 24 24 rfl (by decide)]

/-- Magic value read from byte 0 of non-dup slot `j` matches `magic c k`. -/
theorem slot_magic_eq {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (hfit : 4 ≤ (dbData c (t.metas[j]'hj).key).size) :
    (t.serialize L c).readU32 (V t c j).dataPtr = magic c (t.metas[j]'hj).key := by
  have hrd := slot_readU32 (off := 0) hb hj nd hfit
  rw [UInt64.add_zero] at hrd
  unfold magic dbWord byteArrayReadU64
  have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
    apply UInt32.toBitVec_inj.mp
    simp [UInt64.toBitVec_toUInt32]
  rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, shift, UInt32.or_zero]
  exact hrd

/-- `getSlot` preserves `cpiHandler`, `callerProgramId`, `callerSlotPrivileges`, account memory
(`ACC_MEM_LO ≤ x`), and spends 40 stack bytes. -/
theorem getSlot_props {s z : SvmState} {v : UInt64}
    (room : StackRoom s 41) (run : getSlot s = .ok v z) :
    (z.cpiHandler = s.cpiHandler ∧ z.callerProgramId = s.callerProgramId ∧
      z.callerSlotPrivileges = s.callerSlotPrivileges) ∧
    StackStep s z 40 ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = s.mem x) := by
  obtain ⟨hfr, hst⟩ := getSlot_frame room run
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = s.mem x := by
    intro x hx
    apply hfr.mem x
    rintro (h1 | h2)
    · have := room.2
      omega
    · exact False.elim h2
  have hMeta : z.cpiHandler = s.cpiHandler ∧ z.callerProgramId = s.callerProgramId ∧
      z.callerSlotPrivileges = s.callerSlotPrivileges := by
    unfold getSlot at run
    obtain ⟨buf, s1, h1, run⟩ := SymExec.step_bind run
    obtain ⟨rc, s2, h2, run⟩ := SymExec.step_bind run
    obtain ⟨_, s3, h3, h4⟩ := SymExec.step_bind run
    have e1 : s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧
        s1.callerSlotPrivileges = s.callerSlotPrivileges := by
      cases h1
      exact ⟨rfl, rfl, rfl⟩
    have e2 : s2.cpiHandler = s1.cpiHandler ∧ s2.callerProgramId = s1.callerProgramId ∧
        s2.callerSlotPrivileges = s1.callerSlotPrivileges := by
      unfold sysGetClock at h2
      split at h2
      · cases h2
        exact ⟨rfl, rfl, rfl⟩
      · split at h2
        · cases h2
        · cases h2
          exact ⟨rfl, rfl, rfl⟩
    have e3 : s3.cpiHandler = s2.cpiHandler ∧ s3.callerProgramId = s2.callerProgramId ∧
        s3.callerSlotPrivileges = s2.callerSlotPrivileges := by
      unfold SolanaM.require at h3
      split at h3
      · cases h3
        exact ⟨rfl, rfl, rfl⟩
      · cases h3
    have e4 : z.cpiHandler = s3.cpiHandler ∧ z.callerProgramId = s3.callerProgramId ∧
        z.callerSlotPrivileges = s3.callerSlotPrivileges := by
      cases h4
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨e4.1.trans (e3.1.trans (e2.1.trans e1.1)),
      e4.2.1.trans (e3.2.1.trans (e2.2.1.trans e1.2.1)),
      e4.2.2.trans (e3.2.2.trans (e2.2.2.trans e1.2.2))⟩
  exact ⟨hMeta, hst, hMem⟩

/-- Unfolded pointer bounds for non-dup slot `j`. -/
theorem slot_bounds {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false) :
    ACC_MEM_LO.toNat ≤ (V t c j).toNat ∧
    (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size + 10240 < 2 ^ 64 := by
  have info := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd
  exact ⟨info.1, info.2.1⟩

/-- If `z` agrees with `t.serialize L c` on account memory, reading key of slot `j` in `z` gives
`(t.metas[j]'hj).key`. -/
theorem z_slot_key {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (hZ : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = (t.serialize L c).mem x) :
    readPubkey z (V t c j).keyPtr = (t.metas[j]'hj).key := by
  obtain ⟨hLo, hHi⟩ := slot_bounds hb hj nd
  have h8 : ((V t c j).keyPtr).toNat = (V t c j).toNat + 8 := by
    have : (8 : UInt64).toNat = 8 := rfl
    change (V t c j + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), this]
  exact (readPubkey_eq_of_mem_agree (by omega) fun x hx => hZ x (by
    unfold inSpanNat at hx
    omega)).trans (slot_key hb hj nd)

/-- If `z` agrees with `t.serialize L c` on account memory, reading a pubkey at `dataPtr + off`
in `z` gives `dbPubkey c k off`. -/
theorem z_slot_pk {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (hfit : off.toNat + 32 ≤ (dbData c (t.metas[j]'hj).key).size)
    (hnw : off.toNat + 32 < 2 ^ 64)
    (hZ : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = (t.serialize L c).mem x) :
    readPubkey z ((V t c j).dataPtr + off) = dbPubkey c (t.metas[j]'hj).key off := by
  obtain ⟨hLo, hHi⟩ := slot_bounds hb hj nd
  have hD : ((V t c j).dataPtr).toNat = (V t c j).toNat + 88 := by
    change (V t c j + 88).toNat = _
    rw [u64_add_toNat_noWrap (show (V t c j).toNat + 88 < 2 ^ 64 from by omega)]
    rfl
  have hO : ((V t c j).dataPtr + off).toNat = (V t c j).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hD]
  exact (readPubkey_eq_of_mem_agree (by omega) fun x hx => hZ x (by
    unfold inSpanNat at hx
    omega)).trans (slot_readPubkey hb hj nd hfit hnw)

/-- If `z` agrees with `t.serialize L c` on account memory, reading a `UInt64` at `dataPtr + off`
in `z` gives `dbWord c k off`. -/
theorem z_slot_u64 {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (hfit : off.toNat + 8 ≤ (dbData c (t.metas[j]'hj).key).size)
    (hZ : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = (t.serialize L c).mem x) :
    z.readU64 ((V t c j).dataPtr + off) = dbWord c (t.metas[j]'hj).key off := by
  obtain ⟨hLo, hHi⟩ := slot_bounds hb hj nd
  have hD : ((V t c j).dataPtr).toNat = (V t c j).toNat + 88 := by
    change (V t c j + 88).toNat = _
    rw [u64_add_toNat_noWrap (show (V t c j).toNat + 88 < 2 ^ 64 from by omega)]
    rfl
  have hO : ((V t c j).dataPtr + off).toNat = (V t c j).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hD]
  exact (readU64_eq_of_mem_agree (by omega) fun x hx => hZ x (by
    unfold inSpanNat at hx
    omega)).trans (slot_readU64 hb hj nd hfit)

end Percolator.Verify.TypedRewardDbSlotHelpers

#print axioms Percolator.Verify.TypedRewardDbSlotHelpers.slot_size_eq
#print axioms Percolator.Verify.TypedRewardDbSlotHelpers.slot_magic_eq
#print axioms Percolator.Verify.TypedRewardDbSlotHelpers.getSlot_props
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbSlotHelpers."
