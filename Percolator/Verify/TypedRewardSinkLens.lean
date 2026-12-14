import Percolator.Verify.TypedRewardSinkWire

/-!
Data-length invariance and zero-growth lemmas for the native wSOL sink CPI proposal
`settlementNativeSinkMem`.
-/
namespace Percolator.Verify.TypedRewardSinkLens

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardAccountDbLiveness (settlementNativeSinkMem)
open Percolator.Verify.TypedRewardBurnPre Percolator.Verify.TypedRewardSinkPre
open Percolator.Verify.TypedRewardSinkFields Percolator.Verify.TypedRewardSinkBounds
open Percolator.Verify.TypedRewardSinkSbuf Percolator.Verify.TypedRewardSinkWire

private theorem sinkMem_readU64_disj {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amt q : UInt64} (gw : NativeSinkWordGeometry src dst) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (h1 : q.toNat + 8 ≤ (src.dataPtr + 64).toNat ∨ (src.dataPtr + 64).toNat + 8 ≤ q.toNat)
    (h2 : q.toNat + 8 ≤ (dst.dataPtr + 64).toNat ∨ (dst.dataPtr + 64).toNat + 8 ≤ q.toNat)
    (h3 : q.toNat + 8 ≤ src.lamportsPtr.toNat ∨ src.lamportsPtr.toNat + 8 ≤ q.toNat)
    (h4 : q.toNat + 8 ≤ dst.lamportsPtr.toNat ∨ dst.lamportsPtr.toNat + 8 ≤ q.toNat) :
    memReadU64 (settlementNativeSinkMem mem src dst amt) q = memReadU64 mem q := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hd1 : spansDisjoint (src.dataPtr + 64) 8 q 8 := by
    unfold spansDisjoint
    omega
  have hd2 : spansDisjoint (dst.dataPtr + 64) 8 q 8 := by
    unfold spansDisjoint
    omega
  have hd3 : spansDisjoint src.lamportsPtr 8 q 8 := by
    unfold spansDisjoint
    omega
  have hd4 : spansDisjoint dst.lamportsPtr 8 q 8 := by
    unfold spansDisjoint
    omega
  unfold settlementNativeSinkMem sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sinkLamports hq hd4,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceLamports hq hd3,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sinkAmount hq hd2,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount hq hd1]

private theorem addOffNat (a b : UInt64) (k : Nat) (hb : b.toNat = k)
    (h : a.toNat + k < 2 ^ 64) : (a + b).toNat = a.toNat + k := by
  rw [u64_add_toNat_noWrap (by omega), hb]

theorem sinkSizes {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := sinkF0 z (v L.targetEscrowKey)
    let D0 := sinkD0 z y
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementNativeSinkMem u.mem F0 D0 N0
    ∀ i ∈ ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).infos,
      memReadU64 P0 (i.infoPtr + 16) = i.dataLen ∧
      memReadU64 u.mem (i.lamportsPtr + 8) = i.dataLen ∧
      memReadU64 P0 (i.lamportsPtr + 8) = i.dataLen ∧
      i.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  dsimp only
  intro i hi
  have hdec : memReadU64 u.mem (i.infoPtr + 16) = i.dataLen :=
    ConstructiveAuto.decodedDataLen u.mem (sinkBuf z + 104) 4 hi
  have hinfos := sinkInfosEq hw
  rw [hinfos] at hi
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨hS, hB, _, hsp2, hsp1⟩ := sinkBuf_arith hz
  have gw := sink_words (z := z) pre
  have hE88 := addOffNat (v L.targetEscrowKey) 88 88 rfl (by omega)
  have hE152 : ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 64).toNat =
      (v L.targetEscrowKey).toNat + 152 := by
    change ((v L.targetEscrowKey + 88) + 64).toNat = _
    have := addOffNat (v L.targetEscrowKey + 88) 64 64 rfl (by omega)
    omega
  have hE72 : (sinkF0 z (v L.targetEscrowKey)).lamportsPtr.toNat =
      (v L.targetEscrowKey).toNat + 72 := by
    change (v L.targetEscrowKey + 72).toNat = _
    exact addOffNat (v L.targetEscrowKey) 72 72 rfl (by omega)
  have hY88 := addOffNat y 88 88 rfl (by omega)
  have hY152 : ((sinkD0 z y).dataPtr + 64).toNat = y.toNat + 152 := by
    change ((y + 88) + 64).toNat = _
    have := addOffNat (y + 88) 64 64 rfl (by omega)
    omega
  have hY72 : (sinkD0 z y).lamportsPtr.toNat = y.toNat + 72 := by
    change (y + 72).toNat = _
    exact addOffNat y 72 72 rfl (by omega)
  have hB104 := addOffNat (sinkBuf z) 104 104 rfl (by omega)
  have hB160 := addOffNat (sinkBuf z + 104) 56 56 rfl (by omega)
  have hB216 := addOffNat (sinkBuf z + 104 + 56) 56 56 rfl (by omega)
  have hB272 := addOffNat (sinkBuf z + 104 + 56 + 56) 56 56 rfl (by omega)
  have lamEq (acc : AccountView) : (acc + 72) + 8 = acc + 80 := by
    simp only [u64_add_assoc]
    rfl
  have infoDisj (ip : Ptr) (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat)
      (hd : memReadU64 u.mem (ip + 16) = i.dataLen) :
      memReadU64 (settlementNativeSinkMem u.mem (sinkF0 z (v L.targetEscrowKey)) (sinkD0 z y)
        ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))) (ip + 16) = i.dataLen := by
    have h16 := addOffNat ip 16 16 rfl (by omega)
    exact (sinkMem_readU64_disj gw (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · have hLen : (sinkF0 z (v L.targetEscrowKey)).dataLen = 165 :=
      sink_len_eq pre hz (by omega) (by omega) pre.escSize
    have hL8 : ((expectedCpiInfo z (sinkBuf z + 104) (v L.targetEscrowKey)).lamportsPtr + 8).toNat =
        (v L.targetEscrowKey).toNat + 80 := by
      change ((v L.targetEscrowKey + 72) + 8).toNat = _
      rw [lamEq]
      exact addOffNat (v L.targetEscrowKey) 80 80 rfl (by omega)
    have hU : memReadU64 u.mem
        ((expectedCpiInfo z (sinkBuf z + 104) (v L.targetEscrowKey)).lamportsPtr + 8) =
        (expectedCpiInfo z (sinkBuf z + 104) (v L.targetEscrowKey)).dataLen := by
      change memReadU64 u.mem ((v L.targetEscrowKey + 72) + 8) = _
      rw [lamEq, hLen]
      have hs := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 80) (w := 8)
        (by omega) (by svm_frame_arith)
      exact (sinkReadU64_acc hz hw _ hs.1 hs.2).trans pre.escSize
    refine ⟨infoDisj (sinkBuf z + 104) (by omega) hdec, hU, ?_, ?_⟩
    · exact (sinkMem_readU64_disj gw (by omega) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inr (by omega)) (Or.inl (by omega))).trans hU
    · rw [hLen]
      decide
  · have hLen : (sinkM0 z m).dataLen = 82 := sink_len_eq pre hz (by omega) (by omega) pre.mintSize
    have hL8 : ((expectedCpiInfo z (sinkBuf z + 104 + 56) m).lamportsPtr + 8).toNat =
        m.toNat + 80 := by
      change ((m + 72) + 8).toNat = _
      rw [lamEq]
      exact addOffNat m 80 80 rfl (by omega)
    have hU : memReadU64 u.mem ((expectedCpiInfo z (sinkBuf z + 104 + 56) m).lamportsPtr + 8) =
        (expectedCpiInfo z (sinkBuf z + 104 + 56) m).dataLen := by
      change memReadU64 u.mem ((m + 72) + 8) = _
      rw [lamEq, hLen]
      have hs := accSpanOfBounds (acc := m) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
      exact (sinkReadU64_acc hz hw _ hs.1 hs.2).trans pre.mintSize
    refine ⟨infoDisj (sinkBuf z + 104 + 56) (by omega) hdec, hU, ?_, ?_⟩
    · exact (sinkMem_readU64_disj gw (by omega) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inr (by omega)) (Or.inl (by omega))).trans hU
    · rw [hLen]
      decide
  · have hLen : (sinkD0 z y).dataLen = 165 := sink_len_eq pre hz (by omega) (by omega) pre.sinkSize
    have hL8 : ((expectedCpiInfo z (sinkBuf z + 104 + 56 + 56) y).lamportsPtr + 8).toNat =
        y.toNat + 80 := by
      change ((y + 72) + 8).toNat = _
      rw [lamEq]
      exact addOffNat y 80 80 rfl (by omega)
    have hU : memReadU64 u.mem
        ((expectedCpiInfo z (sinkBuf z + 104 + 56 + 56) y).lamportsPtr + 8) =
        (expectedCpiInfo z (sinkBuf z + 104 + 56 + 56) y).dataLen := by
      change memReadU64 u.mem ((y + 72) + 8) = _
      rw [lamEq, hLen]
      have hs := accSpanOfBounds (acc := y) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
      exact (sinkReadU64_acc hz hw _ hs.1 hs.2).trans pre.sinkSize
    refine ⟨infoDisj (sinkBuf z + 104 + 56 + 56) (by omega) hdec, hU, ?_, ?_⟩
    · exact (sinkMem_readU64_disj gw (by omega) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inr (by omega)) (Or.inr (by omega))).trans hU
    · rw [hLen]
      decide
  · have hL8 : ((expectedCpiInfo z (sinkBuf z + 104 + 56 + 56 + 56) au).lamportsPtr + 8).toNat =
        au.toNat + 80 := by
      change ((au + 72) + 8).toNat = _
      rw [lamEq]
      exact addOffNat au 80 80 rfl (by omega)
    have hU : memReadU64 u.mem
        ((expectedCpiInfo z (sinkBuf z + 104 + 56 + 56 + 56) au).lamportsPtr + 8) =
        (expectedCpiInfo z (sinkBuf z + 104 + 56 + 56 + 56) au).dataLen := by
      change memReadU64 u.mem ((au + 72) + 8) = _
      rw [lamEq]
      have hs := accSpanOfBounds (acc := au) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
      exact (sinkReadU64_acc hz hw _ hs.1 hs.2).trans (burnReadU64_z hz _ hs.1 hs.2).symm
    refine ⟨infoDisj (sinkBuf z + 104 + 56 + 56 + 56) (by omega) hdec, hU, ?_,
      (sink_inits inv pre hz hw).2.2.2.2⟩
    exact (sinkMem_readU64_disj gw (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans hU

theorem sinkLens {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := sinkF0 z (v L.targetEscrowKey)
    let D0 := sinkD0 z y
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementNativeSinkMem u.mem F0 D0 N0
    let I0 := (sinkLayout z (v L.targetEscrowKey) m y au).call.inv u
    cpiDataLensValid u.mem P0 I0 I0.infos = true ∧
      cpiTotalDataIncrease u.mem P0 I0 I0.infos = 0 := by
  dsimp only
  have h := sinkSizes inv pre hz hw
  refine ⟨?_, ConstructiveAuto.cpiNoGrowth _ _ _ _ (fun i hi => (h i hi).1)⟩
  unfold cpiDataLensValid
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨a1, a2, a3, a4⟩ := h i hi
  simp [a1, a2, a3, a4]

end Percolator.Verify.TypedRewardSinkLens

#print axioms Percolator.Verify.TypedRewardSinkLens.sinkSizes
#print axioms Percolator.Verify.TypedRewardSinkLens.sinkLens
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkLens."
