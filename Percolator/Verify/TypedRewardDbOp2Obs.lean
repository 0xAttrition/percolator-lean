import Percolator.Verify.TypedRewardDbOp2Exec

/-!
Persistent readback for `op2` (`handleSubmitBid`): lifts `op2_exec` to
`Frame c d (edits L c 2 e r) ∧ D2 L c d e r`.
-/
namespace Percolator.Verify.TypedRewardDbOp2Obs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp2Pre
open Percolator.Verify.TypedRewardDbOp2Exec

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Derives the tight `Frame c d (edits L c 2 e r)` and persistent effects `D2 L c d e r`. -/
theorem mask2_and_obs2 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 2) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) :
    Frame c d (edits L c 2 e r) ∧ D2 L c d e r := by
  have ⟨_, _, _, hb, _⟩ := h
  obtain ⟨z1, q⟩ := op2_exec h ep rc ok
  have p := q.pre
  have hl := p.hl
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j4 : 4 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  have nd1 := p.nd 1 (by decide)
  have nd2 := p.nd 2 (by decide)
  have nd4 := p.nd 4 (by decide)
  have nd5 := p.nd 5 (by decide)
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  obtain ⟨hLo2, hHi2⟩ := slot_bounds hb j2 nd2
  obtain ⟨hLo4, hHi4⟩ := slot_bounds hb j4 nd4
  obtain ⟨hLo5, hHi5⟩ := slot_bounds hb j5 nd5
  have hD1 : ((V t c 1).dataPtr).toNat = (V t c 1).toNat + 88 := add_const rfl (by omega)
  have hD2 : ((V t c 2).dataPtr).toNat = (V t c 2).toNat + 88 := add_const rfl (by omega)
  have hD4 : ((V t c 4).dataPtr).toNat = (V t c 4).toNat + 88 := add_const rfl (by omega)
  have hD5 : ((V t c 5).dataPtr).toNat = (V t c 5).toNat + 88 := add_const rfl (by omega)
  have d12 := disj_slots hb j1 j2 (by decide) nd1 nd2
  have d24 := disj_slots hb j2 j4 (by decide) nd2 nd4
  have d25 := disj_slots hb j2 j5 (by decide) nd2 nd5
  have h64_4 : ((V t c 4).dataPtr + 64).toNat = (V t c 4).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD4]
  have h64_5 : ((V t c 5).dataPtr + 64).toNat = (V t c 5).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD5]
  have h72_4 : (V t c 4 + ABI.accLamportsOffset).toNat = (V t c 4).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have h72_5 : (V t c 5 + ABI.accLamportsOffset).toNat = (V t c 5).toNat + 72 :=
    add_const (n := 72) rfl (by omega)
  have h64_1 : ((V t c 1).dataPtr + EpochOff.totalBids).toNat = (V t c 1).toNat + 88 + 64 := by
    rw [add_const (n := 64) rfl (by omega), hD1]
  have h112_2 : ((V t c 2).dataPtr + BidOff.amount).toNat = (V t c 2).toNat + 88 + 112 := by
    rw [add_const (n := 112) rfl (by omega), hD2]
  have hFr : Frame c d (edits L c 2 e r) := eq ▸ liftFrame q.loc
  have hSz1U := (q.loc e (V t c 1) ⟨1, j1, p.k1, nd1, rfl⟩ p.w1).2.1
  have hSz2U := (q.loc r (V t c 2) ⟨2, j2, p.k2, nd2, rfl⟩ p.w2).2.1
  have hSz5U := (q.loc L.targetEscrowKey (V t c 5) ⟨5, j5, p.k5, nd5, rfl⟩ q.w5).2.1
  have sz2' : (dbData c (t.metas[2]'j2).key).size = 120 := p.k2 ▸ p.sz2
  have hRcPres (off : UInt64) (w : Nat) (hf : off.toNat + w ≤ 112) :
      ∀ x : Ptr, inSpanNat ((V t c 2).dataPtr + off) w x → u.mem x = z1.mem x := by
    intro x hx
    unfold inSpanNat at hx
    have hO : ((V t c 2).dataPtr + off).toNat = (V t c 2).toNat + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hD2]
    apply q.tailMem x (by omega)
    · rintro (hS | hD | hLS | hLD)
      · unfold inSpan at hS
        have : (65 : UInt64).toNat = 65 := rfl
        rw [p.k2, p.sz2] at d24
        omega
      · unfold inSpan at hD
        have : (8 : UInt64).toNat = 8 := rfl
        rw [p.k2, p.sz2] at d25
        omega
      · unfold inSpan at hLS
        have : (8 : UInt64).toNat = 8 := rfl
        rw [p.k2, p.sz2] at d24
        omega
      · unfold inSpan at hLD
        have : (8 : UInt64).toNat = 8 := rfl
        rw [p.k2, p.sz2] at d25
        omega
    · intro hin
      unfold inSpan at hin
      have : (8 : UInt64).toNat = 8 := rfl
      rw [p.k1, p.sz1, p.k2, p.sz2] at d12
      omega
    · intro hin
      unfold inSpan at hin
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  have hRcBoundD : RewardReceiptBound L d r e (dbWord c e EpochOff.epochId) := by
    refine ⟨(hFr.owner r).trans p.own2, ?_, ?_, ?_, ?_⟩
    · rw [eq, commit_dbWord hb j2 p.k2 nd2 p.w2 hSz2U (by
        rw [p.sz2]
        decide), readU64_toUInt32]
      exact (readU32_eq_of_mem_agree (by
        change ((V t c 2).dataPtr + 0).toNat + 4 ≤ 2 ^ 64
        rw [UInt64.add_zero]
        omega) (hRcPres BidOff.magic 4 (by decide))).trans p.z1Mg
    · rw [eq, commit_dbPubkey hb j2 p.k2 nd2 p.w2 hSz2U (by
        rw [p.sz2]
        decide) (by decide)]
      have hO : ((V t c 2).dataPtr + BidOff.cfg).toNat = (V t c 2).toNat + 88 + 8 := by
        rw [add_const (n := 8) rfl (by omega), hD2]
      exact (readPubkey_eq_of_mem_agree (by omega) (hRcPres BidOff.cfg 32 (by decide))).trans p.z1Cfg
    · rw [eq, commit_dbPubkey hb j2 p.k2 nd2 p.w2 hSz2U (by
        rw [p.sz2]
        decide) (by decide)]
      have hO : ((V t c 2).dataPtr + BidOff.epochAcc).toNat = (V t c 2).toNat + 88 + 40 := by
        rw [add_const (n := 40) rfl (by omega), hD2]
      exact (readPubkey_eq_of_mem_agree (by omega) (hRcPres BidOff.epochAcc 32 (by decide))).trans
        p.z1Ep
    · rw [eq, commit_dbWord hb j2 p.k2 nd2 p.w2 hSz2U (by
        rw [p.sz2]
        decide)]
      have hO : ((V t c 2).dataPtr + BidOff.epochId).toNat = (V t c 2).toNat + 88 + 104 := by
        rw [add_const (n := 104) rfl (by omega), hD2]
      exact (readU64_eq_of_mem_agree (by omega) (hRcPres BidOff.epochId 8 (by decide))).trans p.z1Id
  have hEscPre : (splBalance z1 (V t c 5)).toNat = bal c L.targetEscrowKey := by
    have h1 : z1.readU64 ((V t c 5).dataPtr + 64) =
        (t.serialize L c).readU64 ((V t c 5).dataPtr + 64) :=
      readU64_eq_of_mem_agree (by omega) fun x hx =>
        z1_other hb j5 j2 (by decide) nd5 nd2 sz2' p.z1Mem x (by
          unfold inSpanNat at hx
          omega) (by
          unfold inSpanNat at hx
          rw [p.k5, q.sz5]
          omega)
    have h2 := slot_readU64 (off := 64) hb j5 nd5 (by
      rw [p.k5, q.sz5]
      decide)
    rw [p.k5] at h2
    exact congrArg UInt64.toNat (h1.trans h2)
  have hEpPre : (z1.readU64 ((V t c 1).dataPtr + EpochOff.totalBids)).toNat = (E c e).totalBids := by
    have h1 : z1.readU64 ((V t c 1).dataPtr + EpochOff.totalBids) =
        (t.serialize L c).readU64 ((V t c 1).dataPtr + EpochOff.totalBids) :=
      readU64_eq_of_mem_agree (by omega) fun x hx =>
        z1_other hb j1 j2 (by decide) nd1 nd2 sz2' p.z1Mem x (by
          unfold inSpanNat at hx
          omega) (by
          unfold inSpanNat at hx
          rw [p.k1, p.sz1]
          omega)
    have h2 := slot_readU64 (off := EpochOff.totalBids) hb j1 nd1 (by
      rw [p.k1, p.sz1]
      decide)
    rw [p.k1] at h2
    exact congrArg UInt64.toNat (h1.trans h2)
  have hEscPost : bal d L.targetEscrowKey = (splBalance u (V t c 5)).toNat := by
    unfold bal N
    rw [eq, commit_dbWord hb j5 p.k5 nd5 q.w5 hSz5U (by
      rw [q.sz5]
      decide)]
    rfl
  have hEpPost : (E d e).totalBids = (u.readU64 ((V t c 1).dataPtr + EpochOff.totalBids)).toNat := by
    change (dbWord d e EpochOff.totalBids).toNat = _
    rw [eq, commit_dbWord hb j1 p.k1 nd1 p.w1 hSz1U (by
      rw [p.sz1]
      decide)]
  have hRcPost : amt d r = (u.readU64 ((V t c 2).dataPtr + BidOff.amount)).toNat := by
    unfold amt N
    rw [eq, commit_dbWord hb j2 p.k2 nd2 p.w2 hSz2U (by
      rw [p.sz2]
      decide)]
  refine ⟨hFr, p.preRc, hRcBoundD, (splBalance u (V t c 5)).toNat - (splBalance z1 (V t c 5)).toNat,
    ?_, ?_, ?_, ?_⟩
  · have := q.escLt
    omega
  · rw [hEscPost, ← hEscPre]
    have := q.escLt
    omega
  · rw [hEpPost, q.totEq, hEpPre]
  · rw [hRcPost, q.amtEq, p.z1Amt]

end Percolator.Verify.TypedRewardDbOp2Obs

#print axioms Percolator.Verify.TypedRewardDbOp2Obs.mask2_and_obs2
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp2Obs."
