import Percolator.Verify.TypedRewardDbOp3Pre

/-!
`Op3Mid` structure and SPL-burn branch (`burnMode == 0`) for `op3` (`handleSettleEpoch`).
-/
namespace Percolator.Verify.TypedRewardDbOp3Burn

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbBurnInv
open Percolator.Verify.TypedRewardDbOp3Pre

/-- Unified post-CPI state entering `settleTail2`. -/
structure Op3Mid (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e : Pubkey) (u z1 : SvmState) (qp : UInt64) : Prop where
  hl : 6 ≤ t.metas.length
  k0 : (t.metas[0]'(by omega)).key = L.cfgKey
  k1 : (t.metas[1]'(by omega)).key = e
  nd0 : ((txAccSpecs c t.metas t.signers)[0]'(txAccSpecs_length c t.metas t.signers ▸ by omega)).isDup
    = false
  nd1 : ((txAccSpecs c t.metas t.signers)[1]'(txAccSpecs_length c t.metas t.signers ▸ by omega)).isDup
    = false
  w0 : metaIsWritable t.metas L.cfgKey = true
  w1 : metaIsWritable t.metas e = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  qpEq : qp.toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids
  spLo : 8 ≤ z1.stackSp.toNat
  spHi : z1.stackSp.toNat ≤ STACK_MEM_HI.toNat
  allow : ∀ x : Ptr, ¬ AllowedByte t c (edits L c 3 e e) x → z1.mem x = (t.serialize L c).mem x
  cfgEp : ∀ x : Ptr, (inSpan (V t c 0).dataPtr 400 x ∨ inSpan (V t c 1).dataPtr 112 x) →
    z1.mem x = (t.serialize L c).mem x
  qMono : (∀ x : Ptr, ¬ AllowedByte t c (fun k i => edits L c 3 e e k i ∧ k ≠ L.quoteVaultKey) x →
      z1.mem x = (t.serialize L c).mem x) ∨
    (∃ (j6 : 6 < t.metas.length),
      ((txAccSpecs c t.metas t.signers)[6]'(txAccSpecs_length c t.metas t.signers ▸ j6)).isDup =
        false ∧
      (t.metas[6]'j6).key = L.quoteVaultKey ∧
      metaIsWritable t.metas L.quoteVaultKey = true ∧
      (dbData c L.quoteVaultKey).size = 165 ∧
      bal c L.quoteVaultKey ≤ (z1.readU64 ((V t c 6).dataPtr + 64)).toNat)
  tail : settleTail2 (V t c 0) (V t c 1) (dbWord c e EpochOff.epochId)
    (dbWord c e EpochOff.quotePot) (dbWord c e EpochOff.totalBids)
    (dbWord c e EpochOff.virtBids) qp z1 = .ok () u

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

theorem disj_nd {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {i j : Nat}
    (hb : t.Bound L c) (hi : i < t.metas.length) (hj : j < t.metas.length) (hne : i ≠ j)
    (ni : ((txAccSpecs c t.metas t.signers)[i]'(txAccSpecs_length c t.metas t.signers ▸ hi)).isDup =
      false)
    (nj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false) :
    (V t c i).toNat + 88 + (dbData c (t.metas[i]'hi).key).size + 10240 ≤ (V t c j).toNat ∨
    (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size + 10240 ≤ (V t c i).toNat :=
  serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds hi hj hne ni nj

private theorem mintNeTarget {a k : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (h : CompleteRewardDbInv a L c) (sz : (dbData c k).size = 82) : k ≠ L.targetEscrowKey := by
  rintro rfl
  have init := h.custody.targetInitialized
  simp [dbByte, byteArrayRead, sz] at init

/-- SPL-burn branch (`burnMode == 0`, `totBids > 0`) of `settleMid`. -/
theorem op3_burn_branch {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {t : RewardDbTxn} {u z z0 z1 : SvmState} {qp amt : UInt64} {bump : UInt8}
    (inv : CompleteRewardDbInv a L c) (hb : t.Bound L c) (p : Op3Pre L c t e u z)
    (hQpEq : qp.toNat = epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids)
    (hZ0Room : StackRoom z0 353) (hZ0Hand : z0.cpiHandler = defaultCpiHandler)
    (hZ0Mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z0.mem x = (t.serialize L c).mem x)
    (hTpId : accKey z0 (V t c 5) = splTokenProgId ∨ accKey z0 (V t c 5) = splToken2022ProgId)
    (hEscNoDel : z0.readU32 ((V t c 3).dataPtr + 72) = 0)
    (hCpi : tokenBurnSigned (V t c 5) (V t c 3) (V t c 4) (V t c 2) amt (V t c 0).keyPtr bump z0 =
      .ok () z1)
    (hTail : settleTail2 (V t c 0) (V t c 1) (dbWord c e EpochOff.epochId)
      (dbWord c e EpochOff.quotePot) (dbWord c e EpochOff.totalBids)
      (dbWord c e EpochOff.virtBids) qp z1 = .ok () u) :
    Op3Mid L c t e u z1 qp := by
  have hl := p.hl
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j3 : 3 < t.metas.length := by omega
  have j4 : 4 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  have nd0 := p.nd 0 (by decide)
  have nd1 := p.nd 1 (by decide)
  have nd2 := p.nd 2 (by decide)
  have nd3 := p.nd 3 (by decide)
  have nd4 := p.nd 4 (by decide)
  have nd5 := p.nd 5 (by decide)
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb j0 nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  obtain ⟨hLo2, hHi2⟩ := slot_bounds hb j2 nd2
  obtain ⟨hLo3, hHi3⟩ := slot_bounds hb j3 nd3
  obtain ⟨hLo4, hHi4⟩ := slot_bounds hb j4 nd4
  obtain ⟨hLo5, hHi5⟩ := slot_bounds hb j5 nd5
  have hD0 : ((V t c 0).dataPtr).toNat = (V t c 0).toNat + 88 := add_const rfl (by omega)
  have hD1 : ((V t c 1).dataPtr).toNat = (V t c 1).toNat + 88 := add_const rfl (by omega)
  have hD3 : ((V t c 3).dataPtr).toNat = (V t c 3).toNat + 88 := add_const rfl (by omega)
  have hD4 : ((V t c 4).dataPtr).toNat = (V t c 4).toNat + 88 := add_const rfl (by omega)
  have hZ0Lo := hZ0Room.1
  have hZ0Hi := hZ0Room.2
  have hRoomB : StackRoom z0 345 := ⟨by omega, hZ0Hi⟩
  obtain ⟨hSpB, hTmOwn, hTmLen, hEscLen, hBMem⟩ :=
    tokenBurnSigned_default_ok hRoomB hZ0Hand hTpId hLo5 (by omega) hLo3 (by omega) hLo4
      (by omega) hLo2 (by omega) hEscNoDel hCpi
  have hSz3 : (dbData c L.targetEscrowKey).size = 165 := by
    have h80 : (V t c 3 + 80).toNat = (V t c 3).toNat + 80 := add_const rfl (by omega)
    have h1 : z0.readU64 (V t c 3 + 80) = (t.serialize L c).readU64 (V t c 3 + 80) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hZ0Mem x (by
        unfold inSpanNat at hx
        omega)
    exact p.k3 ▸ slot_size_eq hb j3 nd3 (h1.symm.trans hEscLen)
  have hSz4 : (dbData c (t.metas[4]'j4).key).size = 82 := by
    have h80 : (V t c 4 + 80).toNat = (V t c 4).toNat + 80 := add_const rfl (by omega)
    have h1 : z0.readU64 (V t c 4 + 80) = (t.serialize L c).readU64 (V t c 4 + 80) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hZ0Mem x (by
        unfold inSpanNat at hx
        omega)
    exact slot_size_eq hb j4 nd4 (h1.symm.trans hTmLen)
  have hTmOwnDb : dbOwner c (t.metas[4]'j4).key = splTokenProgId := by
    have h40 : ((V t c 4).ownerPtr).toNat = (V t c 4).toNat + 40 := add_const rfl (by omega)
    have h1 : accOwner z0 (V t c 4) = readPubkey (t.serialize L c) (V t c 4).ownerPtr :=
      readPubkey_eq_of_mem_agree (by omega) fun x hx => hZ0Mem x (by
        unfold inSpanNat at hx
        omega)
    exact (slot_owner hb j4 nd4).symm.trans (h1.symm.trans hTmOwn)
  have hTmFor : dbOwner c (t.metas[4]'j4).key ≠ L.progId ∧
      (t.metas[4]'j4).key ≠ L.quoteVaultKey ∧ (t.metas[4]'j4).key ≠ L.targetEscrowKey :=
    ⟨hTmOwnDb ▸ inv.accounting.binding.notToken.symm, mintNeQuote inv hSz4, mintNeTarget inv hSz4⟩
  have h64_3 : ((V t c 3).dataPtr + 64).toNat = (V t c 3).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD3]
  have h36_4 : ((V t c 4).dataPtr + 36).toNat = (V t c 4).toNat + 88 + 36 := by
    rw [add_const (n := 36) rfl (by omega), hD4]
  have hNoQ : ∀ x : Ptr, ¬ AllowedByte t c
      (fun k i => edits L c 3 e e k i ∧ k ≠ L.quoteVaultKey) x →
      z1.mem x = (t.serialize L c).mem x := by
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
      Classical.byContradiction fun hlt => hx (Or.inl (by omega))
    refine (hBMem x hxLo ?_ ?_).trans (hZ0Mem x hxLo)
    · intro hin
      unfold inSpan at hin
      have : (8 : UInt64).toNat = 8 := rfl
      refine hx (Or.inr ⟨3, j3, nd3, Or.inr ⟨x.toNat - ((V t c 3).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [p.k3]
        omega
      · rw [p.k3]
        exact ⟨Or.inr (Or.inr (Or.inl ⟨by decide, rfl, by omega, by omega⟩)),
          inv.custody.distinct.symm⟩
    · intro hin
      unfold inSpan at hin
      have : (8 : UInt64).toNat = 8 := rfl
      exact hx (Or.inr ⟨4, j4, nd4, Or.inr ⟨x.toNat - ((V t c 4).toNat + 88), by omega,
        ⟨Or.inl hTmFor, hTmFor.2.1⟩, by omega⟩⟩)
  have hAllow : ∀ x : Ptr, ¬ AllowedByte t c (edits L c 3 e e) x →
      z1.mem x = (t.serialize L c).mem x := by
    intro x hx
    apply hNoQ x
    rintro (h1 | ⟨j, hj, hnd, h2⟩)
    · exact hx (Or.inl h1)
    · refine hx (Or.inr ⟨j, hj, hnd, ?_⟩)
      rcases h2 with hL | ⟨i, hi, hw, hEq⟩
      · exact Or.inl hL
      · exact Or.inr ⟨i, hi, hw.1, hEq⟩
  have hSpSub : z1.stackSp.toNat = z0.stackSp.toNat - 344 := by
    have h344 : (344 : UInt64).toNat = 344 := rfl
    rw [hSpB, u64_sub_toNat_noWrap (by omega), h344]
  have d03 := disj_nd hb j0 j3 (by decide) nd0 nd3
  have d04 := disj_nd hb j0 j4 (by decide) nd0 nd4
  have d13 := disj_nd hb j1 j3 (by decide) nd1 nd3
  have d14 := disj_nd hb j1 j4 (by decide) nd1 nd4
  refine ⟨hl, p.k0, p.k1, nd0, nd1, p.w0, p.w1, p.sz0, p.sz1, hQpEq, ?_, ?_, hAllow, ?_,
    Or.inl hNoQ, hTail⟩
  · omega
  · omega
  · intro x hx
    have h400 : (400 : UInt64).toNat = 400 := rfl
    have h112 : (112 : UInt64).toNat = 112 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hx with hC | hE
    · unfold inSpan at hC
      rw [p.k0, p.sz0] at d03 d04
      refine (hBMem x (by omega) ?_ ?_).trans (hZ0Mem x (by omega))
      · unfold inSpan
        omega
      · unfold inSpan
        omega
    · unfold inSpan at hE
      rw [p.k1, p.sz1] at d13 d14
      refine (hBMem x (by omega) ?_ ?_).trans (hZ0Mem x (by omega))
      · unfold inSpan
        omega
      · unfold inSpan
        omega

end Percolator.Verify.TypedRewardDbOp3Burn

#print axioms Percolator.Verify.TypedRewardDbOp3Burn.op3_burn_branch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp3Burn."
