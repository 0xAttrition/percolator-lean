import Percolator.Verify.TypedRewardBurnWire

/-!
Data-length invariance and zero-growth lemmas for the SPL burn CPI proposal `settlementBurnMem`.
-/
namespace Percolator.Verify.TypedRewardBurnLens

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardAccountDbLiveness (settlementBurnMem)
open Percolator.Verify.TypedRewardBurnPre
open Percolator.Verify.TypedRewardBurnFields
open Percolator.Verify.TypedRewardBurnWire

private theorem burnMem_readU64_disj {mem : UInt64 → UInt8} {src mint : CpiAccountInfo}
    {amt p : UInt64}
    (h1 : p.toNat + 8 ≤ (src.dataPtr + 64).toNat ∨ (src.dataPtr + 64).toNat + 8 ≤ p.toNat)
    (h2 : p.toNat + 8 ≤ (mint.dataPtr + 36).toNat ∨ (mint.dataPtr + 36).toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hs : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hm : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64) :
    memReadU64 (settlementBurnMem mem src mint amt) p = memReadU64 mem p := by
  unfold settlementBurnMem
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hd1 : spansDisjoint (src.dataPtr + 64) 8 p 8 := by
    unfold spansDisjoint
    omega
  have hd2 : spansDisjoint (mint.dataPtr + 36) 8 p 8 := by
    unfold spansDisjoint
    omega
  rw [memReadU64_writeU64_disjoint _ _ _ _ hm hp hd2]
  exact memReadU64_writeU64_disjoint _ _ _ _ hs hp hd1

private theorem addOffNat (a b : UInt64) (k : Nat) (hb : b.toNat = k)
    (h : a.toNat + k < 2 ^ 64) : (a + b).toNat = a.toNat + k := by
  rw [u64_add_toNat_noWrap (by omega), hb]

theorem sizes {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementBurnMem u.mem F0 M0 N0
    ∀ i ∈ ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).infos,
      memReadU64 P0 (i.infoPtr + 16) = i.dataLen ∧
      memReadU64 u.mem (i.lamportsPtr + 8) = i.dataLen ∧
      memReadU64 P0 (i.lamportsPtr + 8) = i.dataLen ∧
      i.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  dsimp only
  intro i hi
  have hdec : memReadU64 u.mem (i.infoPtr + 16) = i.dataLen :=
    ConstructiveAuto.decodedDataLen u.mem (burnBuf z + 88) 3 hi
  have hinfos := burnInfosEq hw
  rw [hinfos] at hi
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have bg := burnScratchBudget hz
  have hb := bg.bNat
  have hsp1 := hz.room.1
  have hsp2 := hz.room.2
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hEscD : ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr + 64).toNat =
      (v L.targetEscrowKey).toNat + 152 := by
    change ((v L.targetEscrowKey + 88) + 64).toNat = _
    have h88 := addOffNat (v L.targetEscrowKey) 88 88 rfl (by omega)
    have h64 := addOffNat (v L.targetEscrowKey + 88) 64 64 rfl (by omega)
    omega
  have hMintD : ((expectedCpiInfo z (burnBuf z + 88 + 56) m).dataPtr + 36).toNat =
      m.toNat + 124 := by
    change ((m + 88) + 36).toNat = _
    have h88 := addOffNat m 88 88 rfl (by omega)
    have h36 := addOffNat (m + 88) 36 36 rfl (by omega)
    omega
  have hB88 := addOffNat (burnBuf z) 88 88 rfl (by omega)
  have hB144 := addOffNat (burnBuf z + 88) 56 56 rfl (by omega)
  have hB200 := addOffNat (burnBuf z + 88 + 56) 56 56 rfl (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · have hInfo : ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).infoPtr + 16).toNat =
        (burnBuf z).toNat + 104 := by
      change ((burnBuf z + 88) + 16).toNat = _
      have := addOffNat (burnBuf z + 88) 16 16 rfl (by omega)
      omega
    have hLamEq : (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).lamportsPtr + 8 =
        v L.targetEscrowKey + 80 := by
      change (v L.targetEscrowKey + 72) + 8 = _
      simp only [u64_add_assoc]
      rfl
    have hLam : ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).lamportsPtr + 8).toNat =
        (v L.targetEscrowKey).toNat + 80 := by
      rw [hLamEq]
      exact addOffNat (v L.targetEscrowKey) 80 80 rfl (by omega)
    have hLen := burn_esc_len inv pre hz hw
    have hU : memReadU64 u.mem
        ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).lamportsPtr + 8) =
        (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataLen := by
      rw [hLamEq, hLen]
      have hs := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 80) (w := 8)
        (by omega) (by svm_frame_arith)
      exact (burnReadU64_acc hz hw _ hs.1 hs.2).trans pre.escSize
    refine ⟨?_, hU, ?_, ?_⟩
    · exact (burnMem_readU64_disj (Or.inl (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega)).trans hdec
    · exact (burnMem_readU64_disj (Or.inl (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega)).trans hU
    · rw [hLen]
      decide
  · have hInfo : ((expectedCpiInfo z (burnBuf z + 88 + 56) m).infoPtr + 16).toNat =
        (burnBuf z).toNat + 160 := by
      change (((burnBuf z + 88) + 56) + 16).toNat = _
      have := addOffNat (burnBuf z + 88 + 56) 16 16 rfl (by omega)
      omega
    have hLamEq : (expectedCpiInfo z (burnBuf z + 88 + 56) m).lamportsPtr + 8 = m + 80 := by
      change (m + 72) + 8 = _
      simp only [u64_add_assoc]
      rfl
    have hLam : ((expectedCpiInfo z (burnBuf z + 88 + 56) m).lamportsPtr + 8).toNat =
        m.toNat + 80 := by
      rw [hLamEq]
      exact addOffNat m 80 80 rfl (by omega)
    have hLen := burn_mint_len inv pre hz hw
    have hU : memReadU64 u.mem ((expectedCpiInfo z (burnBuf z + 88 + 56) m).lamportsPtr + 8) =
        (expectedCpiInfo z (burnBuf z + 88 + 56) m).dataLen := by
      rw [hLamEq, hLen]
      have hs := accSpanOfBounds (acc := m) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
      exact (burnReadU64_acc hz hw _ hs.1 hs.2).trans pre.mintSize
    refine ⟨?_, hU, ?_, ?_⟩
    · exact (burnMem_readU64_disj (Or.inl (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega)).trans hdec
    · exact (burnMem_readU64_disj (Or.inr (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega)).trans hU
    · rw [hLen]
      decide
  · have hInfo : ((expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).infoPtr + 16).toNat =
        (burnBuf z).toNat + 216 := by
      change ((((burnBuf z + 88) + 56) + 56) + 16).toNat = _
      have := addOffNat (burnBuf z + 88 + 56 + 56) 16 16 rfl (by omega)
      omega
    have hLamEq : (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).lamportsPtr + 8 =
        au + 80 := by
      change (au + 72) + 8 = _
      simp only [u64_add_assoc]
      rfl
    have hLam : ((expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).lamportsPtr + 8).toNat =
        au.toNat + 80 := by
      rw [hLamEq]
      exact addOffNat au 80 80 rfl (by omega)
    have hU : memReadU64 u.mem
        ((expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).lamportsPtr + 8) =
        (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).dataLen := by
      rw [hLamEq]
      have hs := accSpanOfBounds (acc := au) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
      exact (burnReadU64_acc hz hw _ hs.1 hs.2).trans (burnReadU64_z hz _ hs.1 hs.2).symm
    refine ⟨?_, hU, ?_, burn_au_len_le inv pre hz hw⟩
    · exact (burnMem_readU64_disj (Or.inl (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega)).trans hdec
    · exact (burnMem_readU64_disj (Or.inl (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega)).trans hU

theorem lens {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementBurnMem u.mem F0 M0 N0
    let I0 := (burnLayout z (v L.targetEscrowKey) m au).call.inv u
    cpiDataLensValid u.mem P0 I0 I0.infos = true ∧
      cpiTotalDataIncrease u.mem P0 I0 I0.infos = 0 := by
  dsimp only
  have h := sizes inv pre hz hw
  refine ⟨?_, ConstructiveAuto.cpiNoGrowth _ _ _ _ (fun i hi => (h i hi).1)⟩
  unfold cpiDataLensValid
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨a1, a2, a3, a4⟩ := h i hi
  simp [a1, a2, a3, a4]

end Percolator.Verify.TypedRewardBurnLens

#print axioms Percolator.Verify.TypedRewardBurnLens.sizes
#print axioms Percolator.Verify.TypedRewardBurnLens.lens
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardBurnLens."
