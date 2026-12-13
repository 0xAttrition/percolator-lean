import Percolator.Verify.TypedRewardDbOp2Pre

/-!
Execution framing for `op2` (`handleSubmitBid`): combines `op2_pre` with `bidCreditTail_default_ok`
and `local_of_allowed` to establish `Local t c u (edits L c 2 e r)` and the tail memory/balance
postconditions.
-/
namespace Percolator.Verify.TypedRewardDbOp2Exec

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp2Tail
open Percolator.Verify.TypedRewardDbOp2Pre

/-- Shared postconditions from `bidCreditTail_default_ok` and `local_of_allowed`. -/
structure Op2Post (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e r : Pubkey) (u z1 : SvmState) : Prop where
  pre : Op2Pre L c t e r u z1
  loc : Local t c u (edits L c 2 e r)
  w5 : metaIsWritable t.metas L.targetEscrowKey = true
  sz5 : (dbData c L.targetEscrowKey).size = 165
  escLt : (splBalance z1 (V t c 5)).toNat < (splBalance u (V t c 5)).toNat
  totEq : (u.readU64 ((V t c 1).dataPtr + EpochOff.totalBids)).toNat =
    (z1.readU64 ((V t c 1).dataPtr + EpochOff.totalBids)).toNat +
      ((splBalance u (V t c 5)).toNat - (splBalance z1 (V t c 5)).toNat)
  amtEq : (u.readU64 ((V t c 2).dataPtr + BidOff.amount)).toNat =
    (z1.readU64 ((V t c 2).dataPtr + BidOff.amount)).toNat +
      ((splBalance u (V t c 5)).toNat - (splBalance z1 (V t c 5)).toNat)
  tailMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ SplTokenSpecs.SplTransferFootprintGen (V t c 4) (V t c 5) x →
    ¬ inSpan ((V t c 1).dataPtr + EpochOff.totalBids) 8 x →
    ¬ inSpan ((V t c 2).dataPtr + BidOff.amount) 8 x →
    u.mem x = z1.mem x

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

theorem disj_slots {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {i j : Nat}
    (hb : t.Bound L c) (hi : i < t.metas.length) (hj : j < t.metas.length) (hne : i ≠ j)
    (ni : ((txAccSpecs c t.metas t.signers)[i]'(txAccSpecs_length c t.metas t.signers ▸ hi)).isDup =
      false)
    (nj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false) :
    (V t c i).toNat + 88 + (dbData c (t.metas[i]'hi).key).size + 10240 ≤ (V t c j).toNat ∨
    (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size + 10240 ≤ (V t c i).toNat :=
  serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds hi hj hne ni nj

theorem z1_other {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z1 : SvmState}
    {j : Nat} (hb : t.Bound L c) (hj : j < t.metas.length) (j2 : 2 < t.metas.length) (hne : j ≠ 2)
    (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup =
      false)
    (nd2 : ((txAccSpecs c t.metas t.signers)[2]'(txAccSpecs_length c t.metas t.signers ▸ j2)).isDup =
      false)
    (sz2 : (dbData c (t.metas[2]'j2).key).size = 120)
    (hZ1 : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (V t c 2).dataPtr 120 x →
      z1.mem x = (t.serialize L c).mem x) :
    ∀ x : Ptr, (V t c j).toNat ≤ x.toNat →
      x.toNat < (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size →
      z1.mem x = (t.serialize L c).mem x := by
  obtain ⟨hLoJ, _⟩ := slot_bounds hb hj ndj
  obtain ⟨hLo2, hHi2⟩ := slot_bounds hb j2 nd2
  have hD2 : ((V t c 2).dataPtr).toNat = (V t c 2).toNat + 88 := add_const rfl (by omega)
  have hDisj := disj_slots hb hj j2 hne ndj nd2
  intro x hx1 hx2
  apply hZ1 x (by omega)
  intro hin
  unfold inSpan at hin
  have h120 : (120 : UInt64).toNat = 120 := rfl
  omega

/-- Execute `op2` tail and derive `Local t c u (edits L c 2 e r)`. -/
theorem op2_exec {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 2) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ z1 : SvmState, Op2Post L c t e r u z1 := by
  have ⟨inv, us, _, hb, _⟩ := h
  obtain ⟨z1, p⟩ := op2_pre h ep rc ok
  have hl := p.hl
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j3 : 3 < t.metas.length := by omega
  have j4 : 4 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  have j6 : 6 < t.metas.length := by omega
  have j7 : 7 < t.metas.length := by omega
  have nd1 := p.nd 1 (by decide)
  have nd2 := p.nd 2 (by decide)
  have nd3 := p.nd 3 (by decide)
  have nd4 := p.nd 4 (by decide)
  have nd5 := p.nd 5 (by decide)
  have nd6 := p.nd 6 (by decide)
  have nd7 := p.nd 7 (by decide)
  have sz2' : (dbData c (t.metas[2]'j2).key).size = 120 := p.k2 ▸ p.sz2
  have hEqJ (j : Nat) (hj : j < t.metas.length) (hne : j ≠ 2)
      (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
        = false) := z1_other hb hj j2 hne ndj nd2 sz2' p.z1Mem
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  obtain ⟨hLo2, hHi2⟩ := slot_bounds hb j2 nd2
  obtain ⟨hLo3, hHi3⟩ := slot_bounds hb j3 nd3
  obtain ⟨hLo4, hHi4⟩ := slot_bounds hb j4 nd4
  obtain ⟨hLo5, hHi5⟩ := slot_bounds hb j5 nd5
  obtain ⟨hLo6, hHi6⟩ := slot_bounds hb j6 nd6
  obtain ⟨hLo7, hHi7⟩ := slot_bounds hb j7 nd7
  have hD1 : ((V t c 1).dataPtr).toNat = (V t c 1).toNat + 88 := add_const rfl (by omega)
  have hD2 : ((V t c 2).dataPtr).toNat = (V t c 2).toNat + 88 := add_const rfl (by omega)
  have hD4 : ((V t c 4).dataPtr).toNat = (V t c 4).toNat + 88 := add_const rfl (by omega)
  have hD5 : ((V t c 5).dataPtr).toNat = (V t c 5).toNat + 88 := add_const rfl (by omega)
  have z1Key (j : Nat) (hj : j < t.metas.length) (hne : j ≠ 2)
      (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
        = false) : accKey z1 (V t c j) = (t.metas[j]'hj).key := by
    obtain ⟨hLo, hHi⟩ := slot_bounds hb hj ndj
    have h8 : ((V t c j).keyPtr).toNat = (V t c j).toNat + 8 := add_const rfl (by omega)
    exact (readPubkey_eq_of_mem_agree (by omega) fun x hx => hEqJ j hj hne ndj x (by
      unfold inSpanNat at hx
      omega) (by
      unfold inSpanNat at hx
      omega)).trans (slot_key hb hj ndj)
  have hTokId : accKey z1 (V t c 7) = splTokenProgId ∨ accKey z1 (V t c 7) = splToken2022ProgId := by
    rw [z1Key 7 j7 (by decide) nd7, p.k7, ← inv.custody.targetProgram]
    exact inv.accounting.binding.targetOwner
  have z1Len (j : Nat) (hj : j < t.metas.length) (hne : j ≠ 2)
      (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup
        = false) : (z1.readU64 (V t c j + ABI.accDataLenOffset)).toNat =
          (dbData c (t.metas[j]'hj).key).size := by
    obtain ⟨hLo, hHi⟩ := slot_bounds hb hj ndj
    have h80 : (V t c j + ABI.accDataLenOffset).toNat = (V t c j).toNat + 80 :=
      add_const (n := 80) rfl (by omega)
    have h1 : z1.readU64 (V t c j + ABI.accDataLenOffset) =
        (t.serialize L c).readU64 (V t c j + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hEqJ j hj hne ndj x (by
        unfold inSpanNat at hx
        omega) (by
        unfold inSpanNat at hx
        omega)
    have h2 : (t.serialize L c).readU64 (V t c j + ABI.accDataLenOffset) =
        UInt64.ofNat (dbData c (t.metas[j]'hj).key).size := by
      rw [RewardDbTxn.serialize, serializeTxWithCpi_default c t.metas t.signers t.ix L.progId]
      exact (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj ndj).2.2.2.2.2.2.1
    rw [h1, h2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSrcLenEq := z1Len 4 j4 (by decide) nd4
  have hEscLenEq := z1Len 5 j5 (by decide) nd5
  have hDistinct : accKey z1 (V t c 4) ≠ accKey z1 (V t c 5) := by
    rw [z1Key 4 j4 (by decide) nd4, z1Key 5 j5 (by decide) nd5, p.k5]
    exact p.k4ne5
  have d45 := disj_slots hb j4 j5 (by decide) nd4 nd5
  have d12 := disj_slots hb j1 j2 (by decide) nd1 nd2
  have d14 := disj_slots hb j1 j4 (by decide) nd1 nd4
  have d15 := disj_slots hb j1 j5 (by decide) nd1 nd5
  have d24 := disj_slots hb j2 j4 (by decide) nd2 nd4
  have d25 := disj_slots hb j2 j5 (by decide) nd2 nd5
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h64_5 : ((V t c 5).dataPtr + 64).toNat = (V t c 5).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD5]
  have h64_4 : ((V t c 4).dataPtr + 64).toNat = (V t c 4).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD4]
  have h72_4 : (V t c 4 + ABI.accLamportsOffset).toNat = (V t c 4).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have h72_5 : (V t c 5 + ABI.accLamportsOffset).toNat = (V t c 5).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have h64_1 : ((V t c 1).dataPtr + EpochOff.totalBids).toNat = (V t c 1).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD1]
  have h112_2 : ((V t c 2).dataPtr + BidOff.amount).toNat = (V t c 2).toNat + 88 + 112 := by
    rw [add_const (n := 112) rfl (by omega), hD2]
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h120 : (120 : UInt64).toNat = 120 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [p.k1, p.sz1] at d12 d14 d15
  rw [p.k2, p.sz2] at d12 d24 d25
  have hSlotsDisj : spansDisjoint (V t c 4) 253 (V t c 5) 253 := by
    unfold spansDisjoint
    omega
  have dEpRc : spansDisjoint (V t c 1).dataPtr 112 (V t c 2).dataPtr 120 := by
    unfold spansDisjoint
    omega
  have dEpEsc : spansDisjoint (V t c 1).dataPtr 112 ((V t c 5).dataPtr + 64) 8 := by
    unfold spansDisjoint
    omega
  have dRcEsc : spansDisjoint (V t c 2).dataPtr 120 ((V t c 5).dataPtr + 64) 8 := by
    unfold spansDisjoint
    omega
  have dEpXfer : ∀ x, inSpanNat ((V t c 1).dataPtr + EpochOff.totalBids) 8 x →
      ¬ SplTokenSpecs.SplTransferFootprintGen (V t c 4) (V t c 5) x := by
    intro x hx hF
    unfold inSpanNat at hx
    unfold SplTokenSpecs.SplTransferFootprintGen inSpan at hF
    omega
  have dRcXfer : ∀ x, inSpanNat ((V t c 2).dataPtr + BidOff.amount) 8 x →
      ¬ SplTokenSpecs.SplTransferFootprintGen (V t c 4) (V t c 5) x := by
    intro x hx hF
    unfold inSpanNat at hx
    unfold SplTokenSpecs.SplTransferFootprintGen inSpan at hF
    omega
  obtain ⟨amtArg, hTail⟩ := p.tail
  obtain ⟨hSrcOwn, hAuthSrc, hEscWrt, hSrcLen, hEscLen, hEscLt, hTotEq, hAmtEq, hTailMem⟩ :=
    bidCreditTail_default_ok (progId := L.progId) p.z1Room p.z1Hand hTokId hLo7 (by omega) hLo4
      (by omega) hLo5 (by omega) hLo6 (by omega) hLo3 (by omega) hDistinct hSlotsDisj (by omega)
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ dEpRc dEpEsc dRcEsc dEpXfer dRcXfer hTail
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hSz4 : (dbData c (t.metas[4]'j4).key).size = 165 := by
    have := congrArg UInt64.toNat hSrcLen
    omega
  have hSz5 : (dbData c L.targetEscrowKey).size = 165 := by
    have := congrArg UInt64.toNat hEscLen
    rw [← p.k5]
    omega
  have hZ1S4 {p : Ptr} {n : Nat} (h1 : (V t c 4).toNat ≤ p.toNat)
      (h2 : p.toNat + n ≤ (V t c 4).toNat + 88 + 165) :
      ∀ x : Ptr, inSpanNat p n x → z1.mem x = (t.serialize L c).mem x :=
    fun x hx => hEqJ 4 j4 (by decide) nd4 x (Nat.le_trans h1 hx.1)
      (Nat.lt_of_lt_of_le hx.2 (hSz4.symm ▸ h2))
  have hSrcOwnDb : dbOwner c (t.metas[4]'j4).key = splTokenProgId := by
    have h40 : ((V t c 4).ownerPtr).toNat = (V t c 4).toNat + 40 := add_const rfl (by omega)
    have hEq : accOwner z1 (V t c 4) = readPubkey (t.serialize L c) (V t c 4).ownerPtr :=
      readPubkey_eq_of_mem_agree (by omega) (hZ1S4 (by omega) (by omega))
    exact (slot_owner hb j4 nd4).symm.trans (hEq.symm.trans hSrcOwn)
  have hSrcNeProg : dbOwner c (t.metas[4]'j4).key ≠ L.progId :=
    hSrcOwnDb ▸ inv.accounting.binding.notToken.symm
  have hSrcNeQuote : (t.metas[4]'j4).key ≠ L.quoteVaultKey := by
    apply srcNeQuote inv us p.sig3
    rcases hAuthSrc with hOw | hDel
    · left
      have h32 : ((V t c 4).dataPtr + 32).toNat = (V t c 4).toNat + 88 + 32 := by
        rw [add_const (n := 32) rfl (by omega), hD4]
      have hEq : splOwner z1 (V t c 4) = readPubkey (t.serialize L c) ((V t c 4).dataPtr + 32) :=
        readPubkey_eq_of_mem_agree (p := (V t c 4).dataPtr + 32) (by omega)
          (hZ1S4 (by omega) (by omega))
      have hDb := slot_readPubkey (off := 32) hb j4 nd4 (hSz4.symm ▸ by decide) (by decide)
      rw [← hDb, ← hEq, hOw, z1Key 3 j3 (by decide) nd3]
    · right
      have h72 : ((V t c 4).dataPtr + 72).toNat = (V t c 4).toNat + 88 + 72 := by
        rw [add_const (n := 72) rfl (by omega), hD4]
      have hEq : z1.readU32 ((V t c 4).dataPtr + 72) =
          (t.serialize L c).readU32 ((V t c 4).dataPtr + 72) :=
        readU32_eq_of_mem_agree (by omega) (hZ1S4 (by omega) (by omega))
      exact (slot_readU32 (off := 72) hb j4 nd4 (hSz4.symm ▸ by decide)).symm.trans
        (hEq.symm.trans hDel)
  have hLoc : Local t c u (edits L c 2 e r) := by
    apply local_of_allowed hb
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
      Classical.byContradiction fun hlt => hx (Or.inl (by omega))
    have hNotRc : ¬ inSpan (V t c 2).dataPtr 120 x := by
      intro hin
      unfold inSpan at hin
      refine hx (Or.inr ⟨2, j2, nd2, Or.inr ⟨x.toNat - ((V t c 2).toNat + 88), by omega, ?_, by omega⟩⟩)
      rw [p.k2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))))
    have hNotX : ¬ SplTokenSpecs.SplTransferFootprintGen (V t c 4) (V t c 5) x := by
      rintro (hS | hD | hLS | hLD)
      · unfold inSpan at hS
        refine hx (Or.inr ⟨4, j4, nd4, Or.inr ⟨x.toNat - ((V t c 4).toNat + 88), by omega,
          Or.inl ⟨hSrcNeProg, hSrcNeQuote, p.k4ne5⟩, by omega⟩⟩)
      · unfold inSpan at hD
        refine hx (Or.inr ⟨5, j5, nd5, Or.inr ⟨x.toNat - ((V t c 5).toNat + 88), ?_, ?_, by omega⟩⟩)
        · rw [p.k5]
          omega
        · rw [p.k5]
          exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl, by omega, by omega⟩))
      · unfold inSpan at hLS
        exact hx (Or.inr ⟨4, j4, nd4, Or.inl ⟨by omega, by omega⟩⟩)
      · unfold inSpan at hLD
        exact hx (Or.inr ⟨5, j5, nd5, Or.inl ⟨by omega, by omega⟩⟩)
    have hNotEp : ¬ inSpan ((V t c 1).dataPtr + EpochOff.totalBids) 8 x := by
      intro hin
      unfold inSpan at hin
      refine hx (Or.inr ⟨1, j1, nd1, Or.inr ⟨x.toNat - ((V t c 1).toNat + 88), ?_, ?_, by omega⟩⟩)
      · rw [p.k1, p.sz1]
        omega
      · rw [p.k1]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩))))
    have hNotRcA : ¬ inSpan ((V t c 2).dataPtr + BidOff.amount) 8 x := by
      intro hin
      unfold inSpan at hin
      exact hNotRc (by
        unfold inSpan
        omega)
    exact (hTailMem x hxLo hNotX hNotEp hNotRcA).trans (p.z1Mem x hxLo hNotRc)
  have w5 : metaIsWritable t.metas L.targetEscrowKey = true := by
    have hPriv : z1.callerSlotPrivileges =
        (serializeTx c t.metas t.signers t.ix L.progId).callerSlotPrivileges := by
      rw [p.z1Priv, RewardDbTxn.serialize, serializeTxWithCpi_default c t.metas t.signers t.ix L.progId]
    exact p.k5 ▸ (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c t.metas t.signers t.ix
      L.progId hb.bounds hPriv j5 nd5).mp hEscWrt
  exact ⟨z1, p, hLoc, w5, hSz5, hEscLt, hTotEq, hAmtEq, hTailMem⟩

end Percolator.Verify.TypedRewardDbOp2Exec

#print axioms Percolator.Verify.TypedRewardDbOp2Exec.op2_exec
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp2Exec."
