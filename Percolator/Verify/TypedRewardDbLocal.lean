import Percolator.Verify.TypedRewardDbStartSkip

/-!
Generic `serializeTx` slot-disjointness to `Local` lifting and `commitTx` field readback lemmas,
shared across op1 (`startEpoch`), op2 (`submitBid`), op3 (`settleEpoch`), and op4 (`claimQuote`).
-/
namespace Percolator.Verify.TypedRewardDbLocal

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbEntry

/-- A byte address `x` lies in a permitted write region for mask `W`: either below `ACC_MEM_LO`
(stack), in the lamports word of some non-dup slot, or at a `W`-permitted data byte of some
non-dup slot. -/
def AllowedByte (t : RewardDbTxn) (c : AccountDb) (W : Mask) (x : Ptr) : Prop :=
  x.toNat < ACC_MEM_LO.toNat ∨
  ∃ (j : Nat) (hj : j < t.metas.length),
    ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false ∧
    let p := V t c j
    let k := (t.metas[j]'hj).key
    (p.toNat + 72 ≤ x.toNat ∧ x.toNat < p.toNat + 80) ∨
    (∃ i : Nat, i < (dbData c k).size ∧ W k i ∧ x.toNat = p.toNat + 88 + i)

/-- Every execution whose modified bytes satisfy `AllowedByte` yields `Local t c u W`. -/
theorem local_of_allowed {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState}
    {W : Mask} (hb : t.Bound L c)
    (hMem : ∀ x : Ptr, ¬ AllowedByte t c W x → u.mem x = (t.serialize L c).mem x) :
    Local t c u W := by
  intro k p ⟨j, hj, hkj, hnd, hp⟩ _hWrt
  subst hp
  have info := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj hnd
  have hSer : t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
    serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
  have hLo : ACC_MEM_LO.toNat ≤ (V t c j).toNat := info.1
  have hHi : (V t c j).toNat + 88 + (dbData c k).size + ABI.maxPermittedDataIncrease.toNat <
      2 ^ 64 := by
    have h1 := info.2.1
    rw [hkj] at h1
    exact h1
  have hSzLt : (dbData c k).size < 2 ^ 64 := by omega
  have hNoOther : ∀ (j' : Nat) (hj' : j' < t.metas.length)
      (hnd' : ((txAccSpecs c t.metas t.signers)[j']'
        (txAccSpecs_length c t.metas t.signers ▸ hj')).isDup = false)
      (x : Ptr),
      (V t c j).toNat ≤ x.toNat → x.toNat < (V t c j).toNat + 88 + (dbData c k).size →
      j' ≠ j →
      ¬ ((V t c j').toNat + 72 ≤ x.toNat ∧ x.toNat < (V t c j').toNat + 80) ∧
      ¬ (∃ i, i < (dbData c (t.metas[j']'hj').key).size ∧
          W (t.metas[j']'hj').key i ∧ x.toNat = (V t c j').toNat + 88 + i) := by
    intro j' hj' hnd' x hx1 hx2 hne
    have disj := serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds
      hj hj' hne.symm hnd hnd'
    rw [hkj] at disj
    change (V t c j).toNat + 88 + (dbData c k).size + ABI.maxPermittedDataIncrease.toNat ≤
        (V t c j').toNat ∨
      (V t c j').toNat + 88 + (dbData c (t.metas[j']'hj').key).size +
        ABI.maxPermittedDataIncrease.toNat ≤ (V t c j).toNat at disj
    constructor
    · rintro ⟨a1, a2⟩
      omega
    · rintro ⟨i, hi, _, hxeq⟩
      omega
  have hAgreeSpan : ∀ (off w : Nat), (off + w ≤ 72 ∨ (80 ≤ off ∧ off + w ≤ 88)) →
      ∀ x : Ptr, (V t c j).toNat + off ≤ x.toNat → x.toNat < (V t c j).toNat + off + w →
        u.mem x = (t.serialize L c).mem x := by
    intro off w hrange x hx1 hx2
    apply hMem x
    rintro (hlt | ⟨j', hj', hnd', hcase⟩)
    · omega
    · by_cases hEq : j' = j
      · subst hEq
        rcases hcase with ⟨a1, a2⟩ | ⟨i, _, _, hxeq⟩
        · omega
        · omega
      · have hXlt : x.toNat < (V t c j).toNat + 88 + (dbData c k).size := by
          rcases hrange with hr | hr
          · omega
          · omega
        obtain ⟨hL, hD⟩ := hNoOther j' hj' hnd' x (by omega) hXlt hEq
        rcases hcase with h1 | h2
        · exact hL h1
        · exact hD h2
  have hOwner : accOwner u (V t c j) = dbOwner c k := by
    have h40 : (V t c j + 40).toNat = (V t c j).toNat + 40 := by
      have : (40 : UInt64).toNat = 40 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    have hEq : readPubkey u (V t c j).ownerPtr =
        readPubkey (t.serialize L c) (V t c j).ownerPtr := by
      apply readPubkey_eq_of_mem_agree (by
        change (V t c j + 40).toNat + 32 ≤ 2 ^ 64
        omega)
      intro x hx
      unfold inSpanNat at hx
      change (V t c j + 40).toNat ≤ x.toNat ∧ x.toNat < (V t c j + 40).toNat + 32 at hx
      exact hAgreeSpan 40 32 (Or.inl (by decide)) x (by omega) (by omega)
    have hPre : readPubkey (t.serialize L c) (V t c j).ownerPtr = dbOwner c k := by
      rw [hSer]
      have h1 := info.2.2.2.2.1
      rw [hkj] at h1
      exact h1
    exact hEq.trans hPre
  have hLen : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size := by
    have h80 : (V t c j + 80).toNat = (V t c j).toNat + 80 := by
      have : (80 : UInt64).toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    have hEq : u.readU64 (V t c j + 80) = (t.serialize L c).readU64 (V t c j + 80) := by
      apply readU64_eq_of_mem_agree (by omega)
      intro x hx
      unfold inSpanNat at hx
      exact hAgreeSpan 80 8 (Or.inr ⟨by decide, by decide⟩) x (by omega) (by omega)
    have hPre : (t.serialize L c).readU64 (V t c j + 80) = UInt64.ofNat (dbData c k).size := by
      rw [hSer]
      have h1 := info.2.2.2.2.2.2.1
      rw [hkj] at h1
      exact h1
    rw [hEq, hPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
  refine ⟨hOwner, hLen, ?_⟩
  intro i hi hNotW
  have h88 : (V t c j + 88).toNat = (V t c j).toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hI : (UInt64.ofNat i).toNat = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hXNat : ((V t c j).dataPtr + UInt64.ofNat i).toNat = (V t c j).toNat + 88 + i := by
    change ((V t c j + 88) + UInt64.ofNat i).toNat = _
    rw [u64_add_toNat_noWrap (by omega), h88, hI]
  have hEq : u.mem ((V t c j).dataPtr + UInt64.ofNat i) =
      (t.serialize L c).mem ((V t c j).dataPtr + UInt64.ofNat i) := by
    apply hMem _
    rintro (hlt | ⟨j', hj', hnd', hcase⟩)
    · omega
    · by_cases hEqJ : j' = j
      · subst hEqJ
        rcases hcase with ⟨a1, a2⟩ | ⟨i', _, hWi', hxeq⟩
        · omega
        · have : i' = i := by omega
          subst this
          rw [hkj] at hWi'
          exact hNotW hWi'
      · obtain ⟨hL, hD⟩ := hNoOther j' hj' hnd' ((V t c j).dataPtr + UInt64.ofNat i)
          (by omega) (by omega) hEqJ
        rcases hcase with h1 | h2
        · exact hL h1
        · exact hD h2
  have hPre : (t.serialize L c).mem ((V t c j).dataPtr + UInt64.ofNat i) =
      byteArrayRead (dbData c k) i := by
    rw [hSer]
    have hhi : i < (c.acctOrEmpty (t.metas[j]'hj).key).data.size := by
      rw [hkj]
      exact hi
    have hB := info.2.2.2.2.2.2.2.2.2 i hhi
    rw [hkj] at hB
    exact hB
  exact hEq.trans hPre

/-- Extract `isDup = false` from a successful `RewardModule.requireNonDup` check on slot `j`. -/
theorem slot_nonDup {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : RewardModule.requireNonDup (V t c j) (t.serialize L c) = .ok () (t.serialize L c)) :
    ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hm : (t.serialize L c).mem (V t c j) = ABI.nonDupMarker :=
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp nd).1
  exact nonDup_of_marker_on_validInput hv (k := j) (txAccSpecs_length c t.metas t.signers ▸ hj) hm

/-- Extract `metaIsWritable t.metas k = true` from `AccountView.isWritable` on non-dup slot `j`. -/
theorem slot_writable {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (hnd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
      = false)
    (hw : (t.serialize L c).mem (V t c j + ABI.accIsWritableOffset) ≠ 0) :
    metaIsWritable t.metas (t.metas[j]'hj).key = true :=
  metaIsWritable_of_slot_writable c t.metas t.signers t.ix L.progId hb.bounds hj hnd hw

/-- Read back a `UInt64` word from `d = commitTx c t.metas t.signers u` at writable non-dup slot
`j` whose data size was preserved. -/
theorem commit_dbWord {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState}
    {k : Pubkey} {j : Nat} {off : UInt64} (hb : t.Bound L c)
    (hj : j < t.metas.length) (hkj : (t.metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
      = false)
    (hw : metaIsWritable t.metas k = true)
    (hsz : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size)
    (hfit : off.toNat + 8 ≤ (dbData c k).size) :
    dbWord (commitTx c t.metas t.signers u) k off = u.readU64 ((V t c j).dataPtr + off) := by
  have info := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj hnd
  have hHi := info.2.1
  rw [hkj] at hHi
  change (V t c j).toNat + 88 + (dbData c k).size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi
  have h88 : ((V t c j).dataPtr).toNat = (V t c j).toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    change (V t c j + 88).toNat = _
    rw [u64_add_toNat_noWrap (by omega), this]
  have hc := commitTx_writable_at_slot c t.metas t.signers u hw hj hkj hnd
  have hdata : dbData (commitTx c t.metas t.signers u) k =
      readByteArray u (V t c j).dataPtr (dbData c k).size := by
    unfold dbData Chain.acctOrEmpty
    rw [hc]
    change readByteArray u (V t c j).dataPtr (u.readU64 (V t c j + 80)).toNat = _
    rw [hsz]
    rfl
  unfold dbWord
  rw [hdata, byteArrayReadU64_readByteArray u (V t c j).dataPtr (dbData c k).size off.toNat hfit
    (by omega), UInt64.ofNat_toNat]

/-- Read back a byte from `d = commitTx c t.metas t.signers u` at writable non-dup slot `j`. -/
theorem commit_dbByte {c : AccountDb} {t : RewardDbTxn} {u : SvmState} {k : Pubkey} {j : Nat}
    {off : UInt64} (hj : j < t.metas.length) (hkj : (t.metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
      = false)
    (hw : metaIsWritable t.metas k = true)
    (hsz : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size)
    (hfit : off.toNat < (dbData c k).size) :
    dbByte (commitTx c t.metas t.signers u) k off = u.mem ((V t c j).dataPtr + off) := by
  have hc := commitTx_writable_at_slot c t.metas t.signers u hw hj hkj hnd
  have hdata : dbData (commitTx c t.metas t.signers u) k =
      readByteArray u (V t c j).dataPtr (dbData c k).size := by
    unfold dbData Chain.acctOrEmpty
    rw [hc]
    change readByteArray u (V t c j).dataPtr (u.readU64 (V t c j + 80)).toNat = _
    rw [hsz]
    rfl
  unfold dbByte
  rw [hdata, byteArrayRead_readByteArray u (V t c j).dataPtr (dbData c k).size off.toNat hfit]
  simp only [UInt64.ofNat_toNat]

/-- Read back a `Pubkey` from `d = commitTx c t.metas t.signers u` at writable non-dup slot `j`. -/
theorem commit_dbPubkey {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState}
    {k : Pubkey} {j : Nat} {off : UInt64} (hb : t.Bound L c)
    (hj : j < t.metas.length) (hkj : (t.metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
      = false)
    (hw : metaIsWritable t.metas k = true)
    (hsz : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size)
    (hfit : off.toNat + 32 ≤ (dbData c k).size)
    (hnw : off.toNat + 32 < 2 ^ 64) :
    dbPubkey (commitTx c t.metas t.signers u) k off = readPubkey u ((V t c j).dataPtr + off) := by
  have hW (d0 : UInt64) (k0 : Nat) (hd0 : d0.toNat = k0) (hlim : k0 + 8 ≤ 32) :
      dbWord (commitTx c t.metas t.signers u) k (off + d0) =
        u.readU64 (((V t c j).dataPtr + off) + d0) := by
    have hadd : (off + d0).toNat = off.toNat + k0 := by
      rw [u64_add_toNat_noWrap (by omega), hd0]
    rw [commit_dbWord hb hj hkj hnd hw hsz (by omega), u64_add_assoc]
  unfold dbPubkey readPubkey
  rw [commit_dbWord hb hj hkj hnd hw hsz (by omega),
    hW 8 8 rfl (by decide), hW 16 16 rfl (by decide), hW 24 24 rfl (by decide)]

/-- Truncating `u.readU64 p` to `UInt32` recovers `u.readU32 p`. -/
theorem readU64_toUInt32 (u : SvmState) (p : Ptr) :
    (u.readU64 p).toUInt32 = u.readU32 p := by
  unfold SvmState.readU64
  have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
    apply UInt32.toBitVec_inj.mp
    simp [UInt64.toBitVec_toUInt32]
  rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, shift, UInt32.or_zero]

end Percolator.Verify.TypedRewardDbLocal

#print axioms Percolator.Verify.TypedRewardDbLocal.local_of_allowed
#print axioms Percolator.Verify.TypedRewardDbLocal.commit_dbWord
#print axioms Percolator.Verify.TypedRewardDbLocal.commit_dbPubkey
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbLocal."
