import Percolator.Core.Dispatch
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.ConstructiveAuto
/-!
Slot-1 market preservation across SPL transfer CPIs (`tokenTransferChecked` and
`tokenTransferCheckedSigned`) on any `ValidSerializedInput` state (including marshaled CPI callees).
-/
namespace Percolator.Verify.TypedAuthenticCorePoolFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Verify.FrameAuto Percolator Percolator.Core Percolator.Core.VaultOps
private theorem sub_not_lt_of_disj {x p w : UInt64} (hp : p.toNat + w.toNat ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + w.toNat ≤ x.toNat) : ¬ (x - p < w) := fun hlt => by
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  have hxlt := x.toNat_lt
  rcases hOut with hlo | hhi
  · have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
      rw [UInt64.toNat_sub]
      have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
      omega
    omega
  · have := UInt64.toNat_sub_of_le x p (UInt64.le_iff_toNat_le.mpr (by omega))
    omega
/-- Key geometric bounds of a non-duplicate serialized account slot. -/
theorem nonDup_slot_bounds {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hnd : (specs[k]'hk).isDup = false) :
    let a := accPtr ACC_MEM_LO specs k
    let dl := cs.readU64 (a + ABI.accDataLenOffset)
    STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
    dl = (specs[k]'hk).dataLen ∧ dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    a.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ a.toNat + (specs[k]'hk).stride.toNat ∧
    a.toNat + (specs[k]'hk).stride.toNat < 2 ^ 64 := by
  have hPk := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hTot := accOffsetNat_add_stride_le_total hk
  have hNoW := hv.noWrap
  have hSl := hv.slotsValid k hk
  simp only [ValidAccSlot, hnd, Bool.false_eq_true, ↓reduceIte] at hSl
  have hStr := accStride_bounds (specs[k]'hk).dataLen hSl.2.2.2.2.2.2.2.2
  have hStrEq : (specs[k]'hk).stride = ((specs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  have hDlEq := hSl.2.2.2.2.2.2.2.1
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  dsimp only
  rw [← hStrEq] at hStr
  rw [hDlEq]
  exact ⟨by decide, by omega, rfl, by omega, by omega, by omega⟩
private theorem accOffsetNat_step : ∀ (specs : List SerializedAccSpec) (k : Nat) (hk : k < specs.length),
    accOffsetNat specs (k + 1) = accOffsetNat specs k + (specs[k]'hk).stride.toNat
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: [], 0, _ => by simp [accOffsetNat]
  | _ :: _ :: _, 0, _ => by simp [accOffsetNat]
  | _ :: rest, k + 1, hk => by
    simp only [accOffsetNat, List.getElem_cons_succ]
    rw [accOffsetNat_step rest k (Nat.lt_of_succ_lt_succ hk)]
    omega
private theorem accOffsetNat_mono : ∀ (specs : List SerializedAccSpec) {a b : Nat},
    a ≤ b → accOffsetNat specs a ≤ accOffsetNat specs b
  | [], _, _, _ => by simp [accOffsetNat]
  | _ :: _, 0, _, _ => Nat.zero_le _
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: rest, a + 1, b + 1, h => by
    simp only [accOffsetNat]
    have := accOffsetNat_mono rest (Nat.le_of_succ_le_succ h)
    omega
/-- Distinct slots in `ValidSerializedInput` have disjoint stride spans. -/
theorem slot_disj_other {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {i j : Nat}
    (hi : i < specs.length) (hj : j < specs.length) (hne : i ≠ j) :
    (accPtr ACC_MEM_LO specs i).toNat + (specs[i]'hi).stride.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat ∨
    (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'hj).stride.toNat ≤ (accPtr ACC_MEM_LO specs i).toNat := by
  have hPi := hv.accPtr_toNat (Nat.le_of_lt hi)
  have hPj := hv.accPtr_toNat (Nat.le_of_lt hj)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have h1 := accOffsetNat_step specs i hi
    have h2 := accOffsetNat_mono specs (a := i + 1) (b := j) (by omega)
    omega
  · right
    have h1 := accOffsetNat_step specs j hj
    have h2 := accOffsetNat_mono specs (a := j + 1) (b := i) (by omega)
    omega
private theorem info_slot_avoids {cs s0 s1 sF : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    {j : Fin 7} (hj : j.val ≠ 1) {p : Ptr} (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hW : CPI.writeAccountInfo p (accPtr ACC_MEM_LO specs j.val) s0 = .ok () s1)
    (hDl0 : s0.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) = (specs[j.val]'(by omega)).dataLen)
    (hKeep : ∀ y : Ptr, inSpanNat p 40 y → sF.mem y = s1.mem y)
    {x : Ptr} (hx : inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x) :
    let info : CpiAccountInfo := ⟨p, memReadU64 sF.mem p, memReadU64 sF.mem (p + 8),
      memReadU64 sF.mem (p + 16), memReadU64 sF.mem (p + 24), memReadU64 sF.mem (p + 32),
      sF.mem (p + 48) != 0, sF.mem (p + 49) != 0⟩
    ¬ (x - info.lamportsPtr < 8) ∧
    (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
     ¬ (x - info.ownerPtr < 32) ∧ ¬ (x - (info.infoPtr + 16) < 8) ∧
     ¬ (x - (info.lamportsPtr + 8) < 8) ∧
     ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE)) := by
  have h1 := nonDup_slot_bounds hv (k := 1) (by omega) (hNd ⟨1, by decide⟩)
  have hjb := nonDup_slot_bounds hv (k := j.val) (by omega) (hNd j)
  have hD := slot_disj_other hv (i := 1) (j := j.val) (by omega) (by omega) hj.symm
  dsimp only at h1 hjb
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have sp := writeAccountInfo_ok_spec p (accPtr ACC_MEM_LO specs j.val) s0 s1 (by omega) hW
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have eqW (c : UInt64) (hc : c.toNat + 8 ≤ 40) : memReadU64 sF.mem (p + c) = s1.readU64 (p + c) := by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    refine (memReadU64_eq_readU64 sF (p + c)).trans (readU64_eq_of_memEqRange (by omega) fun y hy => ?_)
    unfold inSpan at hy
    exact hKeep y ⟨by omega, by omega⟩
  have hLPN : (memReadU64 sF.mem (p + 8)).toNat = (accPtr ACC_MEM_LO specs j.val).toNat + 72 := by
    rw [(eqW 8 (by decide)).trans sp.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h72]
  have hOPN : (memReadU64 sF.mem (p + 32)).toNat = (accPtr ACC_MEM_LO specs j.val).toNat + 40 := by
    rw [(eqW 32 (by decide)).trans sp.2.2.2.2.2.2.2.2.1, AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), h40]
  have hL8N : (memReadU64 sF.mem (p + 8) + 8).toNat = (accPtr ACC_MEM_LO specs j.val).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLPN, h8]
  have hDPN : (memReadU64 sF.mem (p + 24)).toNat = (accPtr ACC_MEM_LO specs j.val).toNat + 88 := by
    rw [(eqW 24 (by decide)).trans sp.2.2.2.2.2.2.2.1, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hI16N : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hDLN : (memReadU64 sF.mem (p + 16)).toNat =
      (cs.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset)).toNat := by
    rw [(eqW 16 (by decide)).trans (sp.2.2.2.2.2.2.1.trans hDl0), hjb.2.2.1]
  have hSum : (memReadU64 sF.mem (p + 16) + MAX_PERMITTED_DATA_INCREASE).toNat =
      (memReadU64 sF.mem (p + 16)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := u64_add_toNat_noWrap (by omega)
  unfold inSpanNat at hx
  dsimp only
  refine ⟨sub_not_lt_of_disj (by omega) (by omega), UInt64.le_iff_toNat_le.mpr (by omega),
    sub_not_lt_of_disj (by omega) (by omega), sub_not_lt_of_disj (by omega) (by omega),
    sub_not_lt_of_disj (by omega) (by omega), sub_not_lt_of_disj (by omega) (by omega)⟩
private theorem read_slot_dataLen {cs s u : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hAbv : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) (j : Fin 7) :
    u.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) =
      s.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) := by
  have hb := nonDup_slot_bounds hv (k := j.val) (by omega) (hNd j)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hnw' : (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
    omega
  exact readU64_eq_of_mem_eq_outside (W := fun y => y.toNat < ACC_MEM_LO.toNat) hnw'
    (fun y hy => hAbv y (Nat.le_of_not_lt hy)) (fun y hy => by
      have h1 := hy.1
      rw [u64_add_toNat_noWrap (by omega), h80] at h1
      omega)
private theorem mirrorTransfer_slot1 {cs s sMid s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hDlS : ∀ k : Fin 7, k.val ≠ 1 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hFMid : MemStackOr s sMid (fun _ => False))
    (hSp : 344 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {tok accs4 amount signersPtr : UInt64} {dec : UInt8}
    {j0 j1 j2 j3 : Fin 7} (hj0 : j0.val ≠ 1) (hj1 : j1.val ≠ 1) (hj2 : j2.val ≠ 1) (hj3 : j3.val ≠ 1)
    (hE0 : sMid.readU64 (accs4 + 0) = accPtr ACC_MEM_LO specs j0.val)
    (hE1 : sMid.readU64 (accs4 + 8) = accPtr ACC_MEM_LO specs j1.val)
    (hE2 : sMid.readU64 (accs4 + 16) = accPtr ACC_MEM_LO specs j2.val)
    (hE3 : sMid.readU64 (accs4 + 24) = accPtr ACC_MEM_LO specs j3.val)
    (hRun : SplTokenSpecs.mirrorExecTransferChecked tok accs4 amount dec signersPtr sMid = .ok () s') :
    ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x →
      s'.mem x = s.mem x := by
  unfold SplTokenSpecs.mirrorExecTransferChecked at hRun
  svm_symexec hRun 17
  have h1 := nonDup_slot_bounds hv (k := 1) (by omega) (hNd ⟨1, by decide⟩)
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := h1.1
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAlloc : buf.toNat + 344 ≤ sMid.stackSp.toNat := by
    have := hstack.1
    have := hstack.2
    omega
  have hAbv (u : SvmState) (hF : MemStackOr sMid u (fun _ => False)) :
      ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := fun x hx =>
    (hF x fun h => h.elim (fun hlo => by omega) id).trans (hFMid x fun h => h.elim (fun hlo => by omega) id)
  have hDl (u : SvmState) (hF : MemStackOr sMid u (fun _ => False)) (j : Fin 7) (hj : j.val ≠ 1) :=
    (read_slot_dataLen hv hLen hNd (hAbv u hF) j).trans (hDlS j hj)
  have hNoW : ∀ q : UInt64, q.toNat ≤ 344 → (buf + q).toNat = buf.toNat + q.toNat := fun q hq =>
    u64_add_toNat_noWrap (by omega)
  have hP0 : (buf + 104).toNat = buf.toNat + 104 := hNoW 104 (by decide)
  have hP1 : (buf + 104 + 56).toNat = buf.toNat + 160 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 160 (by decide))
  have hEq2 : buf + 104 + 56 + 56 = buf + 104 + 112 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc]
    rfl
  have hEq3 : buf + 104 + 56 + 56 + 56 = buf + 104 + 168 := by
    rw [hEq2, u64_add_assoc, u64_add_assoc, u64_add_assoc]
    rfl
  have hP2 : (buf + 104 + 112).toNat = buf.toNat + 216 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 216 (by decide))
  have hP3 : (buf + 104 + 168).toNat = buf.toNat + 272 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 272 (by decide))
  have hS10 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_1).2.2.2.2.2.2.2.2.2.2.2
  have hS11 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_2).2.2.2.2.2.2.2.2.2.2.2
  have hS12 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_3).2.2.2.2.2.2.2.2.2.2.2
  have hS13 := (writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction).2.2.2.2.2.2.2.2.2
  have hD (a b n m : Nat) (p q : Ptr) (hp : p.toNat = buf.toNat + a) (hq : q.toNat = buf.toNat + b)
      (hsep : a + n ≤ b ∨ b + m ≤ a) {y : Ptr} (hy : inSpanNat p n y) : ¬ inSpanNat q m y := by
    unfold inSpanNat at hy ⊢
    omega
  obtain ⟨rc, sPost, hcpi, hreq⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hreq
  intro x hx
  have hSys := sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ sMid₁₃ s' rc hcpi x (by
    dsimp only
    intro info hMem _
    dsimp only [decodeCpiInvocation] at hMem
    rw [show (4 : UInt64).toNat = 4 from rfl] at hMem
    simp only [decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · have h := info_slot_avoids hv hLen hNd hj0 (by omega) (hE0 ▸ hwriteAccountInfo)
        (hDl sMid₈ (by svm_frame_close) j0 hj0) (fun y hy =>
        (hS13 y (hD 104 0 40 40 _ _ hP0 (by omega) (Or.inr (by omega)) hy)).trans
        ((hS12 y (hD 104 272 40 51 _ _ hP0 hP3 (Or.inl (by omega)) hy)).trans
        ((hS11 y (hD 104 216 40 51 _ _ hP0 hP2 (Or.inl (by omega)) hy)).trans
        (hS10 y (hD 104 160 40 51 _ _ hP0 hP1 (Or.inl (by omega)) hy))))) hx
      exact ⟨h.1, Or.inr h.2⟩
    · have h := info_slot_avoids hv hLen hNd hj1 (by omega) (hE1 ▸ hwriteAccountInfo_1)
        (hDl sMid₉ (by svm_frame_close) j1 hj1) (fun y hy =>
        (hS13 y (hD 160 0 40 40 _ _ hP1 (by omega) (Or.inr (by omega)) hy)).trans
        ((hS12 y (hD 160 272 40 51 _ _ hP1 hP3 (Or.inl (by omega)) hy)).trans
        (hS11 y (hD 160 216 40 51 _ _ hP1 hP2 (Or.inl (by omega)) hy)))) hx
      exact ⟨h.1, Or.inr h.2⟩
    · rw [hEq2]
      have h := info_slot_avoids hv hLen hNd hj2 (by omega) (hE2 ▸ hwriteAccountInfo_2)
        (hDl sMid₁₀ (by svm_frame_close) j2 hj2) (fun y hy =>
        (hS13 y (hD 216 0 40 40 _ _ hP2 (by omega) (Or.inr (by omega)) hy)).trans
        (hS12 y (hD 216 272 40 51 _ _ hP2 hP3 (Or.inl (by omega)) hy))) hx
      exact ⟨h.1, Or.inr h.2⟩
    · rw [hEq3]
      have h := info_slot_avoids hv hLen hNd hj3 (by omega) (hE3 ▸ hwriteAccountInfo_3)
        (hDl sMid₁₁ (by svm_frame_close) j3 hj3) (fun y hy =>
        hS13 y (hD 272 0 40 40 _ _ hP3 (by omega) (Or.inr (by omega)) hy)) hx
      exact ⟨h.1, Or.inr h.2⟩)
  have hX : ACC_MEM_LO.toNat ≤ x.toNat := by
    unfold inSpanNat at hx
    omega
  exact hSys.trans (hAbv sMid₁₃ (by svm_frame_close) x hX)
/-- Unsigned `CPI.tokenTransferChecked` on non-market slots preserves every byte of slot 1. -/
theorem tokenTransferChecked_preserves_slot1 {cs s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    {jSrc jMint jDst jAuth : Fin 7} (hS : jSrc.val ≠ 1) (hM : jMint.val ≠ 1)
    (hD : jDst.val ≠ 1) (hA : jAuth.val ≠ 1) {tok amount : UInt64} {dec : UInt8}
    (hSp : 376 ≤ cs.stackSp.toNat ∧ cs.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : CPI.tokenTransferChecked tok (accPtr ACC_MEM_LO specs jSrc.val)
      (accPtr ACC_MEM_LO specs jMint.val) (accPtr ACC_MEM_LO specs jDst.val)
      (accPtr ACC_MEM_LO specs jAuth.val) amount dec cs = .ok () s') :
    ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x →
      s'.mem x = cs.mem x := by
  unfold CPI.tokenTransferChecked at hRun
  svm_symexec hRun 5
  have hS1 := hstack.1
  have hS2 := hstack.2
  exact mirrorTransfer_slot1 hv hLen hNd
    (fun k _ => (nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)).2.2.1) (by svm_frame_close)
    ⟨by omega, by omega⟩ hS hM hD hA (by svm_frame_close) (by svm_frame_close)
    (by svm_frame_close) (by svm_frame_close) hRun
/-- PDA-signed `CPI.tokenTransferCheckedSigned` on non-market slots preserves every byte of slot 1. -/
theorem tokenTransferCheckedSigned_preserves_slot1 {cs s s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hDlS : ∀ k : Fin 7, k.val ≠ 1 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    {jSrc jMint jDst jAuth : Fin 7} (hS : jSrc.val ≠ 1) (hM : jMint.val ≠ 1)
    (hD : jDst.val ≠ 1) (hA : jAuth.val ≠ 1) {tok amount keySeedPtr : UInt64} {dec bump : UInt8} {tagU32 : UInt32}
    (hSp : 448 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : CPI.tokenTransferCheckedSigned tok (accPtr ACC_MEM_LO specs jSrc.val)
      (accPtr ACC_MEM_LO specs jMint.val) (accPtr ACC_MEM_LO specs jDst.val)
      (accPtr ACC_MEM_LO specs jAuth.val) amount dec tagU32 keySeedPtr bump s = .ok () s') :
    ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x →
      s'.mem x = s.mem x := by
  unfold CPI.tokenTransferCheckedSigned at hRun
  svm_symexec hRun 15
  have hS1 := hstack.1
  have hS2 := hstack.2
  exact mirrorTransfer_slot1 hv hLen hNd hDlS (by svm_frame_close)
    ⟨by omega, by omega⟩ hS hM hD hA (by svm_frame_close) (by svm_frame_close)
    (by svm_frame_close) (by svm_frame_close) hRun
#print axioms tokenTransferChecked_preserves_slot1
#print axioms tokenTransferCheckedSigned_preserves_slot1
end Percolator.Verify.TypedAuthenticCorePoolFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticCorePoolFrame."
