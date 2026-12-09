/-
  Percolator.Verify.WindDownReachability.TradeOps
  Trade & Resolution Kernels & Opcodes (`Op 10`, `Op 11`, `Op 13`, `Op 17`).
  Pure Lean 4 kernel ONLY: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.WindDownReachability.Common

namespace Percolator.Verify.WindDownReachability

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem capRew_pres_base {dData mData : Ptr} {pPtrs : List Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hP : ∀ f ∈ pPtrs, PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size)
    (hDisjP : ∀ f1 ∈ pPtrs, ∀ f2 ∈ pPtrs, f1 ≠ f2 → spansDisjoint f1 PflOff.size f2 PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hR : ∀ x, R x → inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x ∨
                     inSpan (mData + MktOff.rewardAccrued) 8 x ∨ ∃ f ∈ pPtrs, inSpan (f + PflOff.capital) 8 x) :
    ((s'.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat) ∧
    ((s'.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat) ∧
    ((s'.readU64 (mData + MktOff.buffer)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat = (s.readU64 (mData + MktOff.buffer)).toNat + (s'.readU64 (dData + DexOff.totalBuffer)).toNat) ∧
    s'.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) ∧
    (∀ f ∈ pPtrs, (s'.readU64 (f + PflOff.totalLockedMm)).toNat = (s.readU64 (f + PflOff.totalLockedMm)).toNat) ∧
    (∀ f ∈ pPtrs, ∀ j < 8, LegCoreEq (Program.legPtrAt f (UInt64.ofNat j)) s s') := by
  have nD := fun {o : UInt64} ho (dC : ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true)
      (dR : ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalRewards, size := 8 } = true) =>
    hd.memEqOutside_readU64 (off := o) ho hMem fun x hx hr => by
      rcases hR x hr with h | h | h | ⟨f, hf, h⟩
      · exact spanValid_field_disj hd ho (by decide) dC hx h
      · exact spanValid_field_disj hd ho (by decide) dR hx h
      · exact spanValid_disj_other_acct hd hm ho (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd (hP f hf).1 ho (by decide) (hP f hf).2.1 hx h
  have nM := fun {o : UInt64} ho (mR : ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true) =>
    hm.memEqOutside_readU64 (off := o) ho hMem fun x hx hr => by
      rcases hR x hr with h | h | h | ⟨f, hf, h⟩
      · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm ho (by decide) mR hx h
      · exact spanValid_disj_other_acct hm (hP f hf).1 ho (by decide) (hP f hf).2.2 hx h
  refine ⟨by rw [nM (by decide) (by decide), nD (by decide) (by decide) (by decide)],
    by rw [nM (by decide) (by decide), nD (by decide) (by decide) (by decide)],
    by rw [nM (by decide) (by decide), nD (by decide) (by decide) (by decide)], nM (by decide) (by decide),
    fun f hf => congrArg UInt64.toNat ((hP f hf).1.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hMem fun x hx hr => by
      rcases hR x hr with h | h | h | ⟨f', hf', h⟩
      · exact spanValid_disj_other_acct (hP f hf).1 hd (by decide) (by decide) (spansDisjoint_symm (hP f hf).2.1) hx h
      · exact spanValid_disj_other_acct (hP f hf).1 hd (by decide) (by decide) (spansDisjoint_symm (hP f hf).2.1) hx h
      · exact spanValid_disj_other_acct (hP f hf).1 hm (by decide) (by decide) (spansDisjoint_symm (hP f hf).2.2) hx h
      · by_cases hfe : f' = f
        · rw [hfe] at h; exact spanValid_field_disj (hP f hf).1 (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct (hP f hf).1 (hP f' hf').1 (by decide) (by decide) (hDisjP f hf f' hf' (Ne.symm hfe)) hx h),
    fun f hf j hj => legSlot_eq_of_mem (hP f hf).1 hj hMem fun x hx hr => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hSub := legPtrAt_inSpan_pfl (hP f hf).1 hjU hx
      rcases hR x hr with h | h | h | ⟨f', hf', h⟩
      · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (hP f hf).2.1) (hd.inSpan_sub (off := DexOff.totalCapital) (w := 8) (by decide) h) hSub
      · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (hP f hf).2.1) (hd.inSpan_sub (off := DexOff.totalRewards) (w := 8) (by decide) h) hSub
      · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (hP f hf).2.2) (hm.inSpan_sub (off := MktOff.rewardAccrued) (w := 8) (by decide) h) hSub
      · by_cases hfe : f' = f
        · rw [hfe] at h; exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr (hP f hf).1 hjU) hx ((hdrValid_of_pfl (hP f hf).1).inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (hDisjP f' hf' f hf hfe)) ((hP f' hf').1.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h) hSub⟩

private theorem feePay1_pres {dData mData fData fee : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDF : spansDisjoint dData DexOff.size fData PflOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hGe : fee.toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat)
    (hok : (storeU64 fData PflOff.capital (s.readU64 (fData + PflOff.capital) - fee) >>= fun _ => Program.creditTradeFee dData mData fee) s = .ok () s') :
    SvmKernelPres dData mData [fData] s s' := by
  unfold Program.creditTradeFee at hok
  rcases (bind_ok_iff ..).mp hok with ⟨_, s1, h1, k⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff ..).mp k with ⟨_, s2, h2, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s3, h3, h4⟩
  have ⟨hM2, _, hR2⟩ := subU64At_step hd (by decide) h2; have ⟨hM3, _, hR3⟩ := addU64At_step hm (by decide) h3; have ⟨hM4, _, hR4⟩ := addU64At_step hd (by decide) h4
  have hNW_F : (fData + PflOff.capital).toNat + 8 ≤ 2 ^ 64 := (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have hM : memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x) := fun x hx => by
    rw [hM4 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))), hM3 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        hM2 x (fun h => hx (Or.inr (Or.inr (Or.inl h)))), h1, mem_writeU64_outside_span _ _ x _ hNW_F (fun h => hx (Or.inr (Or.inl h)))]
  have hBase := capRew_pres_base hd hm hDM (pPtrs := [fData]) (fun f h => by cases List.mem_singleton.mp h; exact ⟨hf, hDF, hMF⟩) (fun f1 h1 f2 h2 hne => by cases List.mem_singleton.mp h1; cases List.mem_singleton.mp h2; exact absurd rfl hne) hM fun x hr => by
    rcases hr with h | h | h | h; exact Or.inr (Or.inr (Or.inr ⟨fData, by simp, h⟩)); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h)
  have hFc' : s'.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) - fee := by
    have hEq : s'.readU64 (fData + PflOff.capital) = s1.readU64 (fData + PflOff.capital) :=
      hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM4 x (fun h => hx (Or.inr (Or.inr h))), hM3 x (fun h => hx (Or.inr (Or.inl h))), hM2 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
        fun _ hx (hr : inSpan (dData + DexOff.totalCapital) 8 _ ∨ inSpan (mData + MktOff.rewardAccrued) 8 _ ∨ inSpan (dData + DexOff.totalRewards) 8 _) => hr.elim (spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx) fun h => h.elim (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx) (spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx)
    rw [hEq, h1]; exact SvmState.readU64_writeU64_same _ _ _
  have hDc1 : s1.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) := by
    rw [h1]; exact readU64_eq_of_memEqRange (hd.off_noWrap (off := DexOff.totalCapital) (w := 8) (by decide) (by decide)).2.1 fun x hx => mem_writeU64_outside_span _ _ x _ hNW_F (spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) · hx)
  have hDc' : s'.readU64 (dData + DexOff.totalCapital) = s2.readU64 (dData + DexOff.totalCapital) :=
    hd.memEqOutside_readU64 (off := DexOff.totalCapital) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM4 x (fun h => hx (Or.inr h)), hM3 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
      fun _ hx (hr : inSpan (mData + MktOff.rewardAccrued) 8 _ ∨ inSpan (dData + DexOff.totalRewards) 8 _) => hr.elim (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx) (spanValid_field_disj hd (by decide) (by decide) (by decide) hx)
  have hMf2 : s2.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) :=
    hm.memEqOutside_readU64 (off := MktOff.rewardAccrued) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM2 x (fun h => hx (Or.inr h)), h1, mem_writeU64_outside_span _ _ x _ hNW_F (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
      fun _ hx (hr : inSpan (fData + PflOff.capital) 8 _ ∨ inSpan (dData + DexOff.totalCapital) 8 _) => hr.elim (spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx) (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx)
  have hMf' : s'.readU64 (mData + MktOff.rewardAccrued) = s3.readU64 (mData + MktOff.rewardAccrued) :=
    hm.memEqOutside_readU64 (off := MktOff.rewardAccrued) (by decide) (memEqOutside_weaken hM4 (fun _ => Or.inr)) fun _ => spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
  have hDf3 : s3.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
    hd.memEqOutside_readU64 (off := DexOff.totalRewards) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM3 x (fun h => hx (Or.inr (Or.inr h))), hM2 x (fun h => hx (Or.inr (Or.inl h))), h1, mem_writeU64_outside_span _ _ x _ hNW_F (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
      fun _ hx (hr : inSpan (fData + PflOff.capital) 8 _ ∨ inSpan (dData + DexOff.totalCapital) 8 _ ∨ inSpan (mData + MktOff.rewardAccrued) 8 _) => hr.elim (spanValid_disj_other_acct hd hf (by decide) (by decide) hDF hx) fun h => h.elim (spanValid_field_disj hd (by decide) (by decide) (by decide) hx) (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
  exact ⟨⟨hBase.1, hBase.2.1, hBase.2.2.1, by rw [hMf', hR3, hMf2, hR4, hDf3]; omega,
      by unfold svmPflTotalCap; simp only [sumListMap]; rw [hFc', u64_sub_toNat_noWrap hGe, hDc', hBase.2.2.2.2.1 fData (by simp)]; rw [hDc1] at hR2; omega⟩,
    hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2⟩

private theorem feePay2_pres {dData mData fLData fSData fee feeSum : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size) (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hGeL : fee.toNat ≤ (s.readU64 (fLData + PflOff.capital)).toNat) (hGeS : fee.toNat ≤ (s.readU64 (fSData + PflOff.capital)).toNat)
    (hSum : feeSum.toNat = fee.toNat + fee.toNat)
    (hok : (storeU64 fLData PflOff.capital (s.readU64 (fLData + PflOff.capital) - fee) >>= fun _ =>
            storeU64 fSData PflOff.capital (s.readU64 (fSData + PflOff.capital) - fee) >>= fun _ => Program.creditTradeFee dData mData feeSum) s = .ok () s') :
    SvmKernelPres dData mData [fLData, fSData] s s' := by
  unfold Program.creditTradeFee at hok
  rcases (bind_ok_iff ..).mp hok with ⟨_, s0, h0, k⟩; rw [storeU64_ok_iff] at h0
  rcases (bind_ok_iff ..).mp k with ⟨_, s1, h1, k⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff ..).mp k with ⟨_, s2, h2, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s3, h3, h4⟩
  have ⟨hM2, _, hR2⟩ := subU64At_step hd (by decide) h2; have ⟨hM3, _, hR3⟩ := addU64At_step hm (by decide) h3; have ⟨hM4, _, hR4⟩ := addU64At_step hd (by decide) h4
  have hNWL := (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have hNWS := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have hM : memEqOutside s'.mem s.mem (MemStackOr fun x => inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x) := fun x hx => by
    rw [hM4 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))), hM3 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        hM2 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))), h1, mem_writeU64_outside_span _ _ x _ hNWS (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        h0, mem_writeU64_outside_span _ _ x _ hNWL (fun h => hx (Or.inr (Or.inl h)))]
  have hBase := capRew_pres_base hd hm hDM (pPtrs := [fLData, fSData])
    (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact ⟨hfL, hDFL, hMFL⟩; exact ⟨hfS, hDFS, hMFS⟩)
    (fun f1 h1 f2 h2 hne => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl; exact absurd rfl hne; exact hLS; exact hLS.symm; exact absurd rfl hne)
    hM fun x hr => by rcases hr with h | h | h | h | h; exact Or.inr (Or.inr (Or.inr ⟨fLData, by simp, h⟩)); exact Or.inr (Or.inr (Or.inr ⟨fSData, by simp, h⟩)); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h)
  have hFcL : s'.readU64 (fLData + PflOff.capital) = s.readU64 (fLData + PflOff.capital) - fee := by
    have hEq : s'.readU64 (fLData + PflOff.capital) = s0.readU64 (fLData + PflOff.capital) :=
      hfL.memEqOutside_readU64 (off := PflOff.capital) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM4 x (fun h => hx (Or.inr (Or.inr (Or.inr h)))), hM3 x (fun h => hx (Or.inr (Or.inr (Or.inl h)))), hM2 x (fun h => hx (Or.inr (Or.inl h))), h1, mem_writeU64_outside_span _ _ x _ hNWS (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
        fun _ hx (hr : inSpan (fSData + PflOff.capital) 8 _ ∨ inSpan (dData + DexOff.totalCapital) 8 _ ∨ inSpan (mData + MktOff.rewardAccrued) 8 _ ∨ inSpan (dData + DexOff.totalRewards) 8 _) => hr.elim (spanValid_disj_other_acct hfL hfS (by decide) (by decide) hLS hx) fun h => h.elim (spanValid_disj_other_acct hfL hd (by decide) (by decide) (spansDisjoint_symm hDFL) hx) fun h => h.elim (spanValid_disj_other_acct hfL hm (by decide) (by decide) (spansDisjoint_symm hMFL) hx) (spanValid_disj_other_acct hfL hd (by decide) (by decide) (spansDisjoint_symm hDFL) hx)
    rw [hEq, h0]; exact SvmState.readU64_writeU64_same _ _ _
  have hFcS : s'.readU64 (fSData + PflOff.capital) = s.readU64 (fSData + PflOff.capital) - fee := by
    have hEq : s'.readU64 (fSData + PflOff.capital) = s1.readU64 (fSData + PflOff.capital) :=
      hfS.memEqOutside_readU64 (off := PflOff.capital) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM4 x (fun h => hx (Or.inr (Or.inr h))), hM3 x (fun h => hx (Or.inr (Or.inl h))), hM2 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
        fun _ hx (hr : inSpan (dData + DexOff.totalCapital) 8 _ ∨ inSpan (mData + MktOff.rewardAccrued) 8 _ ∨ inSpan (dData + DexOff.totalRewards) 8 _) => hr.elim (spanValid_disj_other_acct hfS hd (by decide) (by decide) (spansDisjoint_symm hDFS) hx) fun h => h.elim (spanValid_disj_other_acct hfS hm (by decide) (by decide) (spansDisjoint_symm hMFS) hx) (spanValid_disj_other_acct hfS hd (by decide) (by decide) (spansDisjoint_symm hDFS) hx)
    rw [hEq, h1]; exact SvmState.readU64_writeU64_same _ _ _
  have hDc1 : s1.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) :=
    hd.memEqOutside_readU64 (off := DexOff.totalCapital) (by decide) (memEqOutside_weaken (fun x hx => by rw [h1, mem_writeU64_outside_span _ _ x _ hNWS (fun h => hx (Or.inr h)), h0, mem_writeU64_outside_span _ _ x _ hNWL (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
      fun _ hx (hr : inSpan (fLData + PflOff.capital) 8 _ ∨ inSpan (fSData + PflOff.capital) 8 _) => hr.elim (spanValid_disj_other_acct hd hfL (by decide) (by decide) hDFL hx) (spanValid_disj_other_acct hd hfS (by decide) (by decide) hDFS hx)
  have hDc' : s'.readU64 (dData + DexOff.totalCapital) = s2.readU64 (dData + DexOff.totalCapital) :=
    hd.memEqOutside_readU64 (off := DexOff.totalCapital) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM4 x (fun h => hx (Or.inr h)), hM3 x (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
      fun _ hx (hr : inSpan (mData + MktOff.rewardAccrued) 8 _ ∨ inSpan (dData + DexOff.totalRewards) 8 _) => hr.elim (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx) (spanValid_field_disj hd (by decide) (by decide) (by decide) hx)
  have hMf2 : s2.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) :=
    hm.memEqOutside_readU64 (off := MktOff.rewardAccrued) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM2 x (fun h => hx (Or.inr (Or.inr h))), h1, mem_writeU64_outside_span _ _ x _ hNWS (fun h => hx (Or.inr (Or.inl h))), h0, mem_writeU64_outside_span _ _ x _ hNWL (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
      fun _ hx (hr : inSpan (fLData + PflOff.capital) 8 _ ∨ inSpan (fSData + PflOff.capital) 8 _ ∨ inSpan (dData + DexOff.totalCapital) 8 _) => hr.elim (spanValid_disj_other_acct hm hfL (by decide) (by decide) hMFL hx) fun h => h.elim (spanValid_disj_other_acct hm hfS (by decide) (by decide) hMFS hx) (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx)
  have hMf' : s'.readU64 (mData + MktOff.rewardAccrued) = s3.readU64 (mData + MktOff.rewardAccrued) :=
    hm.memEqOutside_readU64 (off := MktOff.rewardAccrued) (by decide) (memEqOutside_weaken hM4 (fun _ => Or.inr)) fun _ => spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
  have hDf3 : s3.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
    hd.memEqOutside_readU64 (off := DexOff.totalRewards) (by decide) (memEqOutside_weaken (fun x hx => by rw [hM3 x (fun h => hx (Or.inr (Or.inr (Or.inr h)))), hM2 x (fun h => hx (Or.inr (Or.inr (Or.inl h)))), h1, mem_writeU64_outside_span _ _ x _ hNWS (fun h => hx (Or.inr (Or.inl h))), h0, mem_writeU64_outside_span _ _ x _ hNWL (fun h => hx (Or.inl h))]) (fun _ => Or.inr))
      fun _ hx (hr : inSpan (fLData + PflOff.capital) 8 _ ∨ inSpan (fSData + PflOff.capital) 8 _ ∨ inSpan (dData + DexOff.totalCapital) 8 _ ∨ inSpan (mData + MktOff.rewardAccrued) 8 _) => hr.elim (spanValid_disj_other_acct hd hfL (by decide) (by decide) hDFL hx) fun h => h.elim (spanValid_disj_other_acct hd hfS (by decide) (by decide) hDFS hx) fun h => h.elim (spanValid_field_disj hd (by decide) (by decide) (by decide) hx) (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
  exact ⟨⟨hBase.1, hBase.2.1, hBase.2.2.1, by rw [hMf', hR3, hMf2, hR4, hDf3]; omega,
      by unfold svmPflTotalCap; simp only [sumListMap]; rw [hFcL, hFcS, u64_sub_toNat_noWrap hGeL, u64_sub_toNat_noWrap hGeS, hDc', hBase.2.2.2.2.1 fLData (by simp), hBase.2.2.2.2.1 fSData (by simp)]; rw [hDc1] at hR2; omega⟩,
    hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2⟩

private theorem applyExecSpread_pres {dData mData fLData fSData qty execPrice : Ptr} {clamp : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size) (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 24) (hok : Program.applyExecSpread mData fLData fSData qty execPrice clamp s = .ok () s') :
    SvmKernelPres dData mData [fLData, fSData] s s' := by
  have acc : ∀ st : SvmState, AccMemUnchanged s st → SvmKernelPres dData mData [fLData, fSData] s st := fun st hA =>
    skp_of_accMem hd hm (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact hfL; exact hfS) hA
  have hMove : ∀ (fA fB : Ptr) (hfA : PflPtrValid fA) (hfB : PflPtrValid fB) (hDFA : spansDisjoint dData DexOff.size fA PflOff.size) (hDFB : spansDisjoint dData DexOff.size fB PflOff.size)
      (hMFA : spansDisjoint mData MktOff.size fA PflOff.size) (hMFB : spansDisjoint mData MktOff.size fB PflOff.size) (hAB : spansDisjoint fA PflOff.size fB PflOff.size)
      (sp : Ptr) (st st' : SvmState) (hGe : sp.toNat ≤ (st.readU64 (fA + PflOff.capital)).toNat),
      (storeU64 fA PflOff.capital (st.readU64 (fA + PflOff.capital) - sp) >>= fun _ => Program.addU64At fB PflOff.capital sp) st = .ok () st' →
      SvmKernelPres dData mData [fA, fB] st st' := fun fA fB hfA hfB hDFA hDFB hMFA hMFB hAB sp st st' hGe hM => by
    rcases (bind_ok_iff ..).mp hM with ⟨_, s1, h1, h2⟩; rw [storeU64_ok_iff] at h1
    have ⟨hM2, _, hR2⟩ := addU64At_step hfB (by decide) h2
    have hNWA := (hfA.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
    have hMem : memEqOutside st'.mem st.mem (MemStackOr fun x => inSpan (fA + PflOff.capital) 8 x ∨ inSpan (fB + PflOff.capital) 8 x) := fun x hx => by
      rw [hM2 x (fun h => hx (Or.inr (Or.inr h))), h1, mem_writeU64_outside_span _ _ x _ hNWA (fun h => hx (Or.inr (Or.inl h)))]
    have hBase := capRew_pres_base hd hm hDM (pPtrs := [fA, fB])
      (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact ⟨hfA, hDFA, hMFA⟩; exact ⟨hfB, hDFB, hMFB⟩)
      (fun f1 h1' f2 h2' hne => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1' h2'; rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl; exact absurd rfl hne; exact hAB; exact hAB.symm; exact absurd rfl hne)
      hMem fun x hr => Or.inr (Or.inr (Or.inr (hr.elim (fun h => ⟨fA, by simp, h⟩) (fun h => ⟨fB, by simp, h⟩))))
    have hCA : st'.readU64 (fA + PflOff.capital) = st.readU64 (fA + PflOff.capital) - sp := by
      have hEq := hfA.memEqOutside_readU64 (off := PflOff.capital) (by decide) (memEqOutside_weaken hM2 (fun _ => Or.inr)) fun _ => spanValid_disj_other_acct hfA hfB (by decide) (by decide) hAB
      rw [hEq, h1]; exact SvmState.readU64_writeU64_same _ _ _
    have hCB1 : s1.readU64 (fB + PflOff.capital) = st.readU64 (fB + PflOff.capital) := by
      rw [h1]; exact readU64_eq_of_memEqRange (hfB.off_noWrap (by decide) (by decide)).2.1 fun x hx => mem_writeU64_outside_span _ _ x _ hNWA (spanValid_disj_other_acct hfA hfB (by decide) (by decide) hAB · hx)
    have hDC : st'.readU64 (dData + DexOff.totalCapital) = st.readU64 (dData + DexOff.totalCapital) :=
      hd.memEqOutside_readU64 (by decide) hMem fun _ hx hr => hr.elim (spanValid_disj_other_acct hd hfA (by decide) (by decide) hDFA hx) (spanValid_disj_other_acct hd hfB (by decide) (by decide) hDFB hx)
    have hRw : st'.readU64 (mData + MktOff.rewardAccrued) = st.readU64 (mData + MktOff.rewardAccrued) ∧ st'.readU64 (dData + DexOff.totalRewards) = st.readU64 (dData + DexOff.totalRewards) :=
      ⟨hm.memEqOutside_readU64 (by decide) hMem fun _ hx hr => hr.elim (spanValid_disj_other_acct hm hfA (by decide) (by decide) hMFA hx) (spanValid_disj_other_acct hm hfB (by decide) (by decide) hMFB hx),
       hd.memEqOutside_readU64 (by decide) hMem fun _ hx hr => hr.elim (spanValid_disj_other_acct hd hfA (by decide) (by decide) hDFA hx) (spanValid_disj_other_acct hd hfB (by decide) (by decide) hDFB hx)⟩
    exact ⟨⟨hBase.1, hBase.2.1, hBase.2.2.1, by rw [hRw.1, hRw.2],
        by unfold svmPflTotalCap; simp only [sumListMap]; rw [hCA, u64_sub_toNat_noWrap hGe, hR2, hCB1, hDC, hBase.2.2.2.2.1 fA (by simp), hBase.2.2.2.2.1 fB (by simp)]; omega⟩,
      hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2⟩
  unfold Program.applyExecSpread at hok
  rcases ite_sol_cases hok with hE0 | hok
  · rw [pure_ok_iff] at hE0; rw [hE0.2]; exact acc s (AccMemUnchanged.refl s)
  · have hok := bind_loadU64_ok hok
    rcases ite_sol_cases hok with hEM | hok
    · rw [pure_ok_iff] at hEM; rw [hEM.2]; exact acc s (AccMemUnchanged.refl s)
    · have hBody : ∀ (st : SvmState), AccMemUnchanged s st → StackRoom st 16 →
          (do let spread ← Math.mulDiv64Ceil qty (if execPrice > s.readU64 (mData + MktOff.markPrice) then execPrice - s.readU64 (mData + MktOff.markPrice) else s.readU64 (mData + MktOff.markPrice) - execPrice) POS_SCALE
              if spread > 0 then
                if execPrice > s.readU64 (mData + MktOff.markPrice) then do
                  let cL ← loadU64 fLData PflOff.capital; SolanaM.require (decide (cL ≥ spread)) PErr.insufficientFunds; storeU64 fLData PflOff.capital (cL - spread); Program.addU64At fSData PflOff.capital spread
                else do
                  let cS ← loadU64 fSData PflOff.capital; SolanaM.require (decide (cS ≥ spread)) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cS - spread); Program.addU64At fLData PflOff.capital spread) st = .ok () s' →
          SvmKernelPres dData mData [fLData, fSData] s s' := fun st hA1 hSp1 hB => by
        rcases (bind_ok_iff ..).mp hB with ⟨sp, s2, hSpd, hB⟩
        have ⟨_, _, _, _, _, _, hM2, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ _ sp st s2 (hSp1.mono (by omega)) hSpd
        have hA2 : AccMemUnchanged st s2 := hM2
        have hA02 := hA1.trans hA2
        rcases ite_sol_cases hB with hPos | hZ
        · rcases ite_sol_cases hPos with hGt | hLe
          · have hGt := bind_loadU64_ok hGt; have ⟨hReq, hGt⟩ := bind_require_ok hGt
            exact skp_trans (acc s2 hA02) (hMove fLData fSData hfL hfS hDFL hDFS hMFL hMFS hLS sp s2 s' (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq)) hGt)
          · have hLe := bind_loadU64_ok hLe; have ⟨hReq, hLe⟩ := bind_require_ok hLe
            have hSw := hMove fSData fLData hfS hfL hDFS hDFL hMFS hMFL hLS.symm sp s2 s' (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq)) hLe
            exact skp_trans (acc s2 hA02) ⟨sbd_swap2 hSw.1, hSw.2, fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> exact hSw.3 _ (by simp), fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> exact hSw.4 _ (by simp)⟩
        · rw [pure_ok_iff] at hZ; rw [hZ.2]; exact acc s2 hA02
      cases clamp <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok
      · exact hBody s (AccMemUnchanged.refl s) (hSp.mono (by omega)) hok
      · rcases (bind_ok_iff ..).mp hok with ⟨_, s1', h1, hok⟩; rw [loadU64_ok_iff] at h1; rcases h1 with ⟨_, h1s⟩; subst s1'
        rcases (bind_ok_iff ..).mp hok with ⟨_, s2', h2, hok⟩; rw [loadU64_ok_iff] at h2; rcases h2 with ⟨_, h2s⟩; subst s2'
        rcases (bind_ok_iff ..).mp hok with ⟨mx, sm, hm', hr'⟩
        have ⟨_, _, _, _, hStm, hAm, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ mx s sm (hSp.mono (by omega)) hm'
        have ⟨_, hB⟩ := bind_require_ok hr'
        exact hBody sm hAm (hStm.room_after (need := 16) hSp) hB

private theorem bilateralReduceCore_step {dData mData fLData fSData slotL slotS qty redL redS curSlot : Ptr} (mktK : Pubkey) (mid : Ptr)
    {reqPos : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 112) (hZL : SvmPflSlotsZeroClean fLData s) (hZS : SvmPflSlotsZeroClean fSData s)
    (hActL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0) (hActS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0)
    (hSL : readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = mid)
    (hSS : readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = mid)
    (hok : Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot reqPos s = .ok () s') :
    SvmMktStep dData mData mktK mid [fLData, fSData] s s' := by
  have hP : ∀ f ∈ [fLData, fSData], PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size :=
    fun f hf' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'; rcases hf' with rfl | rfl; exact ⟨hfL, hDFL, hMFL⟩; exact ⟨hfS, hDFS, hMFS⟩
  have hZAll : ∀ f ∈ [fLData, fSData], SvmPflSlotsZeroClean f s := fun f hf' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'; rcases hf' with rfl | rfl <;> assumption
  unfold Program.bilateralReduceCore at hok; iterate 4 (have hok := bind_loadU64_ok hok)
  have ⟨_, hok⟩ := bind_require_ok hok; iterate 2 (have hok := bind_loadU64_ok hok)
  have ⟨_, hok⟩ := bind_require_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
  rcases (bind_ok_iff ..).mp hok with ⟨adlL', sa, hDa, hok⟩; have ⟨_, hAccA, hStA⟩ := deriveAdlU64_spec _ _ adlL' s sa (hSp.mono (by omega)) hDa
  rcases (bind_ok_iff ..).mp hok with ⟨adlS', sb, hDb, hok⟩; have ⟨_, hAccB, hStB⟩ := deriveAdlU64_spec _ _ adlS' sa sb (hStA.room_after (need := 8) (hSp.mono (by omega))) hDb
  have hAccAB := hAccA.trans hAccB; have hSpB := (hStA.trans hStB).room_after (need := 96) hSp
  have hC : ∃ sc, AccMemUnchanged sb sc ∧ StackStep sb sc 16 ∧
      (do storeU64 mData MktOff.oiLong (s.readU64 (mData + MktOff.oiLong) - qty)
          storeU64 mData MktOff.oiShort (s.readU64 (mData + MktOff.oiShort) - qty)
          storeU64 mData MktOff.rawBasisLong (s.readU64 (mData + MktOff.rawBasisLong) - redL)
          storeU64 mData MktOff.rawBasisShort (s.readU64 (mData + MktOff.rawBasisShort) - redS)
          storeU64 mData MktOff.adlLong adlL'; storeU64 mData MktOff.adlShort adlS'
          Program.debitLegRaw mData fLData slotL redL curSlot; Program.debitLegRaw mData fSData slotS redS curSlot) sc = .ok () s' := by
    have hChk : ∀ {r' adl' : UInt64} {st : SvmState} (k : SolanaM Unit), StackRoom st 8 →
        (if r' > 0 then do SolanaM.require (decide ((← Math.mulDiv64 r' adl' ADL_ONE) > 0)) PErr.invalidParams; k else k) st = .ok () s' →
        ∃ st', AccMemUnchanged st st' ∧ StackStep st st' 8 ∧ k st' = .ok () s' := fun {r' adl' st} k hSp' h => by
      rcases ite_sol_cases h with hP' | hNP'
      · rcases (bind_ok_iff ..).mp hP' with ⟨x, sx, hMx, hk'⟩; have ⟨_, _, _, _, hStx, hAx, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ x st sx hSp' hMx
        have ⟨_, hk'⟩ := bind_require_ok hk'; exact ⟨sx, hAx, hStx, hk'⟩
      · exact ⟨st, AccMemUnchanged.refl st, StackStep.refl st 8, hNP'⟩
    cases reqPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok; exact ⟨sb, AccMemUnchanged.refl sb, StackStep.refl sb 16, hok⟩
    · simp only [↓reduceIte] at hok
      obtain ⟨sc1, hAc1, hSc1, hok2⟩ := hChk _ (hSpB.mono (by omega)) hok
      obtain ⟨sc2, hAc2, hSc2, hok3⟩ := hChk _ (hSc1.room_after (need := 8) (hSpB.mono (by omega))) hok2
      exact ⟨sc2, hAc1.trans hAc2, stackStep_mono (hSc1.trans hSc2) (by omega), hok3⟩
  rcases hC with ⟨sc, hAccC, hStC, hok⟩; have hSpC : StackRoom sc 80 := hStC.room_after (need := 80) hSpB
  rcases (bind_ok_iff ..).mp hok with ⟨_, s1, h1, hok⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff ..).mp hok with ⟨_, s2, h2, hok⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff ..).mp hok with ⟨_, s3, h3, hok⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp hok with ⟨_, s4, h4, hok⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp hok with ⟨_, s5, h5, hok⟩; rw [storeU64_ok_iff] at h5
  rcases (bind_ok_iff ..).mp hok with ⟨_, s6, h6, hok⟩; rw [storeU64_ok_iff] at h6
  have hM06 : memEqOutside s6.mem s.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) := fun x hx => by
    have hN := fun {o : Ptr} ho => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
    rw [h6, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
        h5, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        h4, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        h3, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        h2, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        h1, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        hAccC x (fun h => hx (Or.inl h)), hAccAB x (fun h => hx (Or.inl h))]
  have hR6 := nonBucket_mkt_pres_rel hd hm hDM (fun f hf' => ⟨(hP f hf').1, (hP f hf').2.2⟩) hM06
    (fun _ hr => by rcases hr with h | h | h | h | h | h <;> exact hm.inSpan_sub (by decide) h)
    (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
    (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
    (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
    (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
    (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
  have hK06 := skp_toMktStep hR6 mktK mid hZAll
  have hDisj06 : ∀ {f : Ptr}, PflPtrValid f → spansDisjoint mData MktOff.size f PflOff.size →
      ∀ x, inSpan f PflOff.size x → s6.mem x = s.mem x := fun hf' hMF' x hx =>
    hM06 x fun hr => hr.elim (fun hSt => by have := hf'.1; have := hx.1; have hSL : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := (by decide); exact absurd hSt (by omega))
      fun h => by rcases h with h | h | h | h | h | h <;> exact not_inSpan_of_spansDisjoint hMF'.symm (hm.inSpan_sub (by decide) h) hx
  have hLp6 : ∀ {f slot} (hf' : PflPtrValid f) (hMF' : spansDisjoint mData MktOff.size f PflOff.size) (hi : slot.toNat < 8),
      s6.readU8 (Program.legPtrAt f slot + LegOff.active) = s.readU8 (Program.legPtrAt f slot + LegOff.active) ∧
      readPubkey s6 (Program.legPtrAt f slot + LegOff.market) = readPubkey s (Program.legPtrAt f slot + LegOff.market) ∧
      s6.readU64 (Program.legPtrAt f slot + LegOff.marketId) = s.readU64 (Program.legPtrAt f slot + LegOff.marketId) := fun hf' hMF' hi =>
    let hl := legPtrAt_spanValid hf' hi
    ⟨hDisj06 hf' hMF' _ (legPtrAt_inSpan_pfl hf' hi (hl.inSpan_sub (off := LegOff.active) (w := 1) (by decide) legSlot_in1)),
     readPubkey_eq_of_memEqRange (hl.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
       (fun _ h => hDisj06 hf' hMF' _ (legPtrAt_inSpan_pfl hf' hi (hl.inSpan_sub (off := LegOff.market) (w := 32) (by decide) h))),
     readU64_eq_of_memEqRange (hl.off_noWrap (off := LegOff.marketId) (w := 8) (by decide) (by decide)).2.1
       (fun _ h => hDisj06 hf' hMF' _ (legPtrAt_inSpan_pfl hf' hi (hl.inSpan_sub (off := LegOff.marketId) (w := 8) (by decide) h)))⟩
  rcases (bind_ok_iff ..).mp hok with ⟨_, s7, h7, h8⟩
  have hSyncPfl : ∀ {f slot x}, PflPtrValid f → slot.toNat < 8 → SyncLegFootprint f slot x → inSpan f PflOff.size x :=
    fun {f slot x} hf' hi h => by
      rcases h with h | h | h | h | h
      · exact hf'.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h
      · exact hf'.inSpan_sub (off := PflOff.totalLockedMm) (w := 8) (by decide) h
      · exact hf'.inSpan_sub (off := PflOff.totalMm) (w := 8) (by decide) h
      · exact hf'.inSpan_sub (off := PflOff.totalIm) (w := 8) (by decide) h
      · exact legPtrAt_inSpan_pfl hf' hi h
  have hSp6 : StackRoom s6 80 := by unfold StackRoom at hSpC ⊢; rw [h6, h5, h4, h3, h2, h1]; exact hSpC
  have hL6 := hLp6 hfL hMFL hIdxL; have hS6 := hLp6 hfS hMFS hIdxS
  have ⟨hM7, hSt7, _⟩ := kernel_debitLegRaw_spec mData fLData slotL redL curSlot s6 s7 hm hfL hIdxL hMFL (hSp6.mono (by omega)) h7
  have hK67 := sms_of_one_disj (debitLegRaw_step mktK mid hd hm hfL hIdxL hDM hDFL hMFL (hSp6.mono (by omega)) (hK06.zClean _ (by simp))
    (by rw [hL6.1]; exact hActL) ⟨hL6.2.1.trans hSL.1, hL6.2.2.trans hSL.2⟩ h7) hfS hM7
    (fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMFS hx (hm.inSpan_sub (by decide) h))
      fun h => not_inSpan_of_spansDisjoint hLS hx (hSyncPfl hfL hIdxL h))
    (hK06.zClean _ (by simp))
  have hSp7 : StackRoom s7 40 := hSt7.room_after (need := 40) hSp6
  have hS7_read : s7.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 ∧
      readPubkey s7 (Program.legPtrAt fSData slotS + LegOff.market) = mktK ∧
      s7.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = mid :=
    let hl := legPtrAt_spanValid hfS hIdxS
    have hDisj7 : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ∀ x, inSpan (Program.legPtrAt fSData slotS + o) w x →
          ¬ (inSpan (mData + MktOff.activeLegs) 8 x ∨ SyncLegFootprint fLData slotL x) := fun ho x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hIdxS (hl.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h))
        (fun h => not_inSpan_of_spansDisjoint hLS.symm (hSyncPfl hfL hIdxL h) (legPtrAt_inSpan_pfl hfS hIdxS (hl.inSpan_sub ho hx)))
    ⟨by rw [hl.memEqOutside_readU8 (off := LegOff.active) (by decide) hM7 (hDisj7 (by decide) _ legSlot_in1), hS6.1]; exact hActS,
     by rw [hl.memEqOutside_readPubkey (off := LegOff.market) (by decide) hM7 (hDisj7 (by decide)), hS6.2.1]; exact hSS.1,
     by rw [hl.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hM7 (hDisj7 (by decide)), hS6.2.2]; exact hSS.2⟩
  have ⟨hM8, _⟩ := kernel_debitLegRaw_spec mData fSData slotS redS curSlot s7 s' hm hfS hIdxS hMFS hSp7 h8
  have hK78 := (sms_of_one_disj (debitLegRaw_step mktK mid hd hm hfS hIdxS hDM hDFS hMFS hSp7 (hK67.zClean _ (by simp))
    hS7_read.1 ⟨hS7_read.2.1, hS7_read.2.2⟩ h8) hfL hM8
    (fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMFL hx (hm.inSpan_sub (by decide) h))
      fun h => not_inSpan_of_spansDisjoint hLS.symm hx (hSyncPfl hfS hIdxS h))
    (hK67.zClean _ (by simp))).swap2
  exact (hK06.trans hK67).trans hK78

private theorem findAllocL_two {dData mData fLData fSData mktKeyPtr slotIdx : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDF : spansDisjoint dData DexOff.size fLData PflOff.size) (hMF : spansDisjoint mData MktOff.size fLData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hMkPtr : readPubkey s mktKeyPtr = mktK) (hMkNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64) (hMkDisj : spansDisjoint fLData PflOff.size mktKeyPtr 32)
    (hZL : SvmPflSlotsZeroClean fLData s) (hZS : SvmPflSlotsZeroClean fSData s) (hok : Program.findOrAllocLegSlot fLData mktKeyPtr mid s = .ok slotIdx s') :
    slotIdx.toNat < 8 ∧ SvmMktStep dData mData mktK mid [fLData, fSData] s s' ∧ s'.stackSp = s.stackSp ∧
    s'.readU8 (Program.legPtrAt fLData slotIdx + LegOff.active) ≠ 0 ∧ s'.readU64 (Program.legPtrAt fLData slotIdx + LegOff.marketId) = mid ∧ readPubkey s' (Program.legPtrAt fLData slotIdx + LegOff.market) = mktK := by
  have ⟨hIdx, hStep, hA, hM, hMk⟩ := findOrAllocLegSlot_step mktK mid hd hm hfL hDF hMF hMkPtr hMkNW hMkDisj hZL hok
  have ⟨_, hSp, hMem⟩ := findOrAllocLegSlot_spec fLData mktKeyPtr mid slotIdx s s' hfL hok
  exact ⟨hIdx, sms_of_one_disj hStep hfS (memEqOutside_weaken hMem (fun _ => Or.inr)) (fun x hx hin => not_inSpan_of_spansDisjoint hLS hx (legPtrAt_inSpan_pfl hfL hIdx hin)) hZS, hSp, hA, hM, hMk⟩

private theorem settleL_two {dData mData fLData fSData slotIdx curSlot sf : Ptr} (mktK : Pubkey) (mid : Ptr) {ab : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 56) (hZL : SvmPflSlotsZeroClean fLData s) (hZS : SvmPflSlotsZeroClean fSData s)
    (hSlot : s.readU8 (Program.legPtrAt fLData slotIdx + LegOff.active) ≠ 0 → readPubkey s (Program.legPtrAt fLData slotIdx + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fLData slotIdx + LegOff.marketId) = mid)
    (hok : Program.settleAndRefreshLeg dData mData fLData slotIdx curSlot ab s = .ok sf s') :
    SvmMktStep dData mData mktK mid [fLData, fSData] s s' ∧ StackStep s s' 56 := by
  have hKs := kernel_settleAndRefreshLeg_spec dData mData fLData slotIdx curSlot sf ab s s' hd hm hfL hIdx hDM hDFL hMFL hSp hok
  have hStep := settleAndRefreshLeg_step mktK mid hd hm hfL hIdx hDM hDFL hMFL hSp hZL hSlot hok
  refine ⟨sms_of_one_disj hStep hfS hKs.1 (fun x hx hr => ?_) hZS, hKs.2.1⟩
  rcases settleRefreshFootprint_sub_accts hd hm hfL hIdx hr with h | h | h
  · exact not_inSpan_of_spansDisjoint hDFS hx h
  · exact not_inSpan_of_spansDisjoint hMFS hx h
  · exact not_inSpan_of_spansDisjoint hLS hx h

private theorem creditL_two {dData mData fLData fSData slotIdx : Ptr} {side : UInt8} {rawAdd curSlot : Ptr} (mktK : Pubkey) (mid : Ptr) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 40) (hZL : SvmPflSlotsZeroClean fLData s) (hZS : SvmPflSlotsZeroClean fSData s) (hAct : s.readU8 (Program.legPtrAt fLData slotIdx + LegOff.active) ≠ 0)
    (hSlot : readPubkey s (Program.legPtrAt fLData slotIdx + LegOff.market) = mktK ∧ s.readU64 (Program.legPtrAt fLData slotIdx + LegOff.marketId) = mid)
    (hok : Program.creditLegRaw mData fLData slotIdx side rawAdd curSlot s = .ok () s') :
    SvmMktStep dData mData mktK mid [fLData, fSData] s s' ∧ StackStep s s' 40 := by
  have hKs := kernel_creditLegRaw_spec mData fLData slotIdx side rawAdd curSlot s s' hm hfL hIdx hMFL hSp hok
  have hStep := creditLegRaw_step mktK mid hd hm hfL hIdx hDM hDFL hMFL hSp hZL hAct hSlot hok
  refine ⟨sms_of_one_disj hStep hfS hKs.1 (fun x hx hr => ?_) hZS, hKs.2.1⟩
  rcases hr with h | h
  · exact not_inSpan_of_spansDisjoint hMFS hx (hm.inSpan_sub (by decide) h)
  · exact not_inSpan_of_spansDisjoint hLS hx ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL)

theorem tradeCoreFootprint_sub_accts {dData mData fLData fSData x : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (h : TradeCoreFootprint dData mData fLData fSData x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fLData PflOff.size x ∨ inSpan fSData PflOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (h.subset_pfl hfL)))
  · exact Or.inr (Or.inr (Or.inr (h.subset_pfl hfS)))

private theorem do_bind2_req_jp_ok {α β γ : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM β} {m2 : β → SolanaM γ} {m3 : γ → SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun a => m2 a >>= fun b => m3 b >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun a => m2 a >>= m3) else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff, pure_ok_iff] at h ⊢
  · rcases h with ⟨a, s1, h1, b, s2, h2, u3, s3, h3, hjp⟩; exact ⟨s3, ⟨a, s1, h1, b, s2, h2, h3⟩, hjp⟩
  · exact ⟨s, ⟨trivial, rfl⟩, h⟩

private theorem do_bind1_m3_jp_ok {α β : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM β} {m2 m3 m4 : β → SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun b => m2 b >>= fun _ => m3 b >>= fun _ => m4 b >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun b => m2 b >>= fun _ => m3 b >>= fun _ => m4 b) else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff, pure_ok_iff] at h ⊢
  · rcases h with ⟨b, s1, h1, u2, s2, h2, u3, s3, h3, u4, s4, h4, hjp⟩; exact ⟨s4, ⟨b, s1, h1, u2, s2, h2, u3, s3, h3, h4⟩, hjp⟩
  · exact ⟨s, ⟨trivial, rfl⟩, h⟩

private theorem do_if_nested_jp_ok {α : Type} {c1 c2 : Prop} [Decidable c1] [Decidable c2]
    {m : SolanaM Unit} {jp : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (if c1 then (if c2 then (m >>= jp) else jp ()) else jp ()) s = .ok r s') :
    ∃ s1, (if c1 then (if c2 then m else pure ()) else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases h1 : c1 <;> by_cases h2 : c2 <;> simp only [h1, h2, ↓reduceIte, bind_ok_iff, pure_ok_iff] at h ⊢
  · rcases h with ⟨⟨⟩, s1, h1', h2'⟩; exact ⟨s1, h1', h2'⟩
  · exact ⟨s, ⟨trivial, rfl⟩, h⟩
  · exact ⟨s, ⟨trivial, rfl⟩, h⟩
  · exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem tradeCore_step {dData mData fLData fSData argsPtr : Ptr} (mktK : Pubkey) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size) (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (hZL : SvmPflSlotsZeroClean fLData s) (hZS : SvmPflSlotsZeroClean fSData s)
    (hMkPtr : readPubkey s (s.readU64 argsPtr) = mktK) (hMkNW : (s.readU64 argsPtr).toNat + 32 ≤ 2 ^ 64)
    (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 argsPtr).toNat)
    (hMkDisj : spansDisjoint dData DexOff.size (s.readU64 argsPtr) 32 ∧ spansDisjoint mData MktOff.size (s.readU64 argsPtr) 32 ∧
      spansDisjoint fLData PflOff.size (s.readU64 argsPtr) 32 ∧ spansDisjoint fSData PflOff.size (s.readU64 argsPtr) 32)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    SvmMktStep dData mData mktK (s.readU64 (mData + MktOff.marketId)) [fLData, fSData] s s' ∧
    StackStep s s' (tradeCoreStackNeed (s.readU8 (argsPtr + 8))) ∧ readPubkey s' (s.readU64 argsPtr) = mktK ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) := by
  have hNeedGe : 704 ≤ tradeCoreStackNeed (s.readU8 (argsPtr + 8)) := by unfold tradeCoreStackNeed; split <;> omega
  have hCore := kernel_tradeCore_core_spec dData mData fLData fSData argsPtr s s' hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hok
  have hMkOut : readPubkey s' (s.readU64 argsPtr) = mktK := by
    rw [← hMkPtr]
    refine readPubkey_eq_of_memEqRange hMkNW fun x hx => hCore.memOut x fun hR => by
      rcases hR with h | h
      · exact absurd h (by unfold inSpan at hx; omega)
      · rcases tradeCoreFootprint_sub_accts hd hm hfL hfS h with h' | h' | h' | h'
        · exact not_inSpan_of_spansDisjoint hMkDisj.1 hx h'
        · exact not_inSpan_of_spansDisjoint hMkDisj.2.1 hx h'
        · exact not_inSpan_of_spansDisjoint hMkDisj.2.2.1 hx h'
        · exact not_inSpan_of_spansDisjoint hMkDisj.2.2.2 hx h'
  refine ⟨?_, hCore.st, hMkOut, hCore.midEq⟩
  have hP2 : ∀ f ∈ [fLData, fSData], PflPtrValid f ∧ spansDisjoint dData DexOff.size f PflOff.size ∧ spansDisjoint mData MktOff.size f PflOff.size :=
    fun f hf' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'; rcases hf' with rfl | rfl; exact ⟨hfL, hDFL, hMFL⟩; exact ⟨hfS, hDFS, hMFS⟩
  have hZ2 : ∀ {st}, SvmPflSlotsZeroClean fLData st → SvmPflSlotsZeroClean fSData st → ∀ f ∈ [fLData, fSData], SvmPflSlotsZeroClean f st :=
    fun h1 h2 f hf' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'; rcases hf' with rfl | rfl <;> assumption
  have hP2A : ∀ f ∈ [fLData, fSData], PflPtrValid f := fun f hf' => (hP2 f hf').1
  let mid := s.readU64 (mData + MktOff.marketId)
  let mktKeyPtr := s.readU64 argsPtr; let mode := s.readU8 (argsPtr + 8); let qty := s.readU64 (argsPtr + 16)
  let execPrice := s.readU64 (argsPtr + 24); let freshCtx := s.readU64 (argsPtr + 32)
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; rw [UInt64.add_zero] at hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp.mono (by omega)) hClk
  have hKClk := SvmMktStep.of_accMem mktK mid hd hm hP2A (hZ2 hZL hZS) hAccClk
  have hMidClk : sClk.readU64 (mData + MktOff.marketId) = mid :=
    readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
      hAccClk x (by have hS := (hm.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) hx).1; have := hm.1; omega)
  have hMkClk : readPubkey sClk mktKeyPtr = mktK := by
    dsimp only [mktKeyPtr]; rw [← hMkPtr]
    exact readPubkey_eq_of_memEqRange hMkNW fun x hx => hAccClk x (by unfold inSpan at hx; omega)
  have hok := bind_loadU64_ok hok; rw [hMidClk] at hok
  by_cases hM0 : (mode == 0) = true
  · have hSpNeed0 : tradeCoreStackNeed mode = 736 := by
      unfold tradeCoreStackNeed; rw [beq_iff_eq.mp hM0]; rfl
    have hSpClk : StackRoom sClk 696 := hStClk.room_after (need := 696) (hSp.mono (by dsimp [mode]; rw [hSpNeed0]; omega))
    rw [ite_eq_left_of_eq_true _ _ (eq_true hM0)] at hok
    have ⟨_, hok⟩ := bind_require_ok hok; rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hok with ⟨_, _, hok⟩
    rcases (bind_ok_iff ..).mp hok with ⟨slotL, s1, hFL, hok⟩
    have ⟨hIdxL, hK1, hSp1Eq, hActL1, hMidL1, hMktL1⟩ := findAllocL_two mktK mid hd hm hfL hfS hDFL hMFL hLS hMkClk hMkNW hMkDisj.2.2.1 (hKClk.zClean _ (by simp)) (hKClk.zClean _ (by simp)) hFL
    have hMk1 : readPubkey s1 mktKeyPtr = mktK := by
      have ⟨_, _, hMem1⟩ := findOrAllocLegSlot_spec fLData mktKeyPtr mid slotL sClk s1 hfL hFL
      rw [← hMkClk]; exact readPubkey_eq_of_memEqRange hMkNW fun x hx => hMem1 x (fun hin => not_inSpan_of_spansDisjoint hMkDisj.2.2.1 hx (legPtrAt_inSpan_pfl hfL hIdxL hin))
    rcases (bind_ok_iff ..).mp hok with ⟨slotS, s2, hFS, hok⟩
    have ⟨hIdxS, hK2', hSp2Eq, hActS2, hMidS2, hMktS2⟩ := findAllocL_two mktK mid hd hm hfS hfL hDFS hMFS hLS.symm hMk1 hMkNW hMkDisj.2.2.2 (hK1.zClean _ (by simp)) (hK1.zClean _ (by simp)) hFS
    have hK02 := (hKClk.trans hK1).trans hK2'.swap2
    have hSp2 : StackRoom s2 696 := by unfold StackRoom at hSpClk ⊢; rw [hSp2Eq, hSp1Eq]; exact hSpClk
    have hActL2 : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
      have hM2' := (findOrAllocLegSlot_spec fSData mktKeyPtr mid slotS s1 s2 hfS hFS).2.2; have hLpL := legPtrAt_spanValid hfL hIdxL
      rw [hLpL.memEqOutside_readU8 (off := LegOff.active) (by decide) (memEqOutside_weaken hM2' fun _ => Or.inr) fun h =>
        not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxS h) (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (by decide) legSlot_in1))]; exact hActL1
    have hSlotL2 := hK2'.swap2.slot_id_of_act (by simp) hIdxL hActL2 ⟨hMktL1, hMidL1⟩
    have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
    rcases (bind_ok_iff ..).mp hok with ⟨sfL, s3, hSetL, hok⟩
    have ⟨hK23, hSt23⟩ := settleL_two mktK mid hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS (hSp2.mono (by omega)) (hK02.zClean _ (by simp)) (hK02.zClean _ (by simp)) (fun _ => hSlotL2) hSetL
    have hSp3 : StackRoom s3 640 := hSt23.room_after (need := 640) hSp2
    have hActS3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
      have hM3 := (kernel_settleAndRefreshLeg_spec dData mData fLData slotL curSlot sfL false s2 s3 hd hm hfL hIdxL hDM hDFL hMFL (hSp2.mono (by omega)) hSetL).1
      have hLpS := legPtrAt_spanValid hfS hIdxS
      rw [hLpS.memEqOutside_readU8 (off := LegOff.active) (by decide) hM3 fun hr => (settleRefreshFootprint_sub_accts hd hm hfL hIdxL hr).elim
        (not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1)))
        (fun h => h.elim (not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1)))
          (not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1))))]; exact hActS2
    have hSlotS3 := hK23.slot_id_of_act (by simp) hIdxS hActS3 ⟨hMktS2, hMidS2⟩
    rcases (bind_ok_iff ..).mp hok with ⟨sfS, s4, hSetS, hok⟩
    have ⟨hK34', hSt34⟩ := settleL_two mktK mid hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL hLS.symm (hSp3.mono (by omega)) (hK23.zClean _ (by simp)) (hK23.zClean _ (by simp)) (fun _ => hSlotS3) hSetS
    have hK04 := (hK02.trans hK23).trans hK34'.swap2; have hSp4 : StackRoom s4 584 := hSt34.room_after (need := 584) hSp3
    rcases (bind_ok_iff ..).mp hok with ⟨_, s5, hSpr, hok⟩
    have hKP45 := applyExecSpread_pres hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (hSp4.mono (by omega)) hSpr
    have hSt45 := (kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s4 s5 hfL hfS hLS (hSp4.mono (by omega)) hSpr).2.1
    have hSp5 : StackRoom s5 568 := hSt45.room_after (need := 568) hSp4
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨oiL', _, hok⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨oiS', _, hok⟩
    have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok
    rcases (bind_ok_iff ..).mp hok with ⟨openNot, s6, hON, hok⟩
    have ⟨_, _, hSt6, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hON
    have hA56 : AccMemUnchanged s5 s6 := WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hSp5.2 hON
    have hSp6 : StackRoom s6 560 := (StackStep.of_mulDiv (hSp5.mono (by omega)) hSt6).room_after (need := 560) hSp5
    have ⟨_, hok⟩ := bind_require_ok hok; rcases (bind_ok_iff ..).mp hok with ⟨rawAddL, s7, hRAL, hok⟩
    have ⟨hA67, hSt67, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddL s6 s7 (hSp6.mono (by omega)) hRAL
    have hSp7 : StackRoom s7 552 := hSt67.room_after (need := 552) hSp6
    rcases (bind_ok_iff ..).mp hok with ⟨rawAddS, s8, hRAS, hok⟩
    have ⟨hA78, hSt78, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddS s7 s8 (hSp7.mono (by omega)) hRAS
    have hSp8 : StackRoom s8 544 := hSt78.room_after (need := 544) hSp7
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨rL', _, hok⟩; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨rS', _, hok⟩
    have ⟨_, hok⟩ := bind_require_ok hok; rcases (bind_ok_iff ..).mp hok with ⟨adlL', s8a, hDL, hok⟩
    have ⟨_, hA8a, hSt8a⟩ := deriveAdlU64_spec oiL' rL' adlL' s8 s8a (hSp8.mono (by omega)) hDL
    have hSp8a : StackRoom s8a 536 := hSt8a.room_after (need := 536) hSp8
    rcases (bind_ok_iff ..).mp hok with ⟨adlS', s8b, hDS, hok⟩
    have ⟨_, hAab, hStab⟩ := deriveAdlU64_spec oiS' rS' adlS' s8a s8b (hSp8a.mono (by omega)) hDS
    have hSp8b : StackRoom s8b 528 := hStab.room_after (need := 528) hSp8a
    have hok := bind_loadU64_ok hok; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newRawL, _, hok⟩
    have hok := bind_loadU64_ok hok; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newRawS, _, hok⟩
    rcases (bind_ok_iff ..).mp hok with ⟨effL', s8c, hEL, hok⟩
    have ⟨_, _, _, _, hStbc, hAbc, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawL adlL' ADL_ONE effL' s8b s8c (hSp8b.mono (by omega)) hEL
    have hSp8c : StackRoom s8c 520 := hStbc.room_after (need := 520) hSp8b
    rcases (bind_ok_iff ..).mp hok with ⟨effS', s8d, hES, hok⟩
    have ⟨_, _, _, _, hStcd, hAcd, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawS adlS' ADL_ONE effS' s8c s8d (hSp8c.mono (by omega)) hES
    have hSp8d : StackRoom s8d 512 := hStcd.room_after (need := 512) hSp8c
    have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok
    rcases (bind_ok_iff ..).mp hok with ⟨fee, s9, hFee, hok⟩
    have ⟨_, hAd9, hSt9⟩ := computeMarginReq_spec qty _ _ fee s8d s9 (hSp8d.mono (by omega)) hFee
    have hSp9 : StackRoom s9 496 := hSt9.room_after (need := 496) hSp8d
    have hKP49 := skp_trans hKP45 (skp_of_accMem hd hm hP2A (((((((hA56.trans hA67).trans hA78).trans hA8a).trans hAab).trans hAbc).trans hAcd).trans hAd9))
    have hFeeBlk : ∃ s10, SvmKernelPres dData mData [fLData, fSData] s9 s10 ∧ StackRoom s10 496 ∧
        (storeU64 mData MktOff.oiLong oiL' >>= fun _ => storeU64 mData MktOff.oiShort oiS' >>= fun _ =>
          storeU64 mData MktOff.rawBasisLong rL' >>= fun _ => storeU64 mData MktOff.rawBasisShort rS' >>= fun _ =>
          storeU64 mData MktOff.adlLong adlL' >>= fun _ => storeU64 mData MktOff.adlShort adlS' >>= fun _ =>
          Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot >>= fun _ =>
          Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot >>= fun _ =>
          Program.requirePortfolioIm fLData freshCtx curSlot >>= fun _ => Program.requirePortfolioIm fSData freshCtx curSlot) s10 = .ok () s' := by
      rcases ite_sol_cases hok with hFPos | hFZ
      · have hFPos := bind_loadU64_ok hFPos; have hFPos := bind_loadU64_ok hFPos; have ⟨hReqF, hFPos⟩ := bind_require_ok hFPos
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hReqF
        rcases (bind_ok_iff ..).mp hFPos with ⟨_, sa, ha, hFPos⟩; rw [storeU64_ok_iff] at ha
        rcases (bind_ok_iff ..).mp hFPos with ⟨_, sb, hb, hFPos⟩; rw [storeU64_ok_iff] at hb
        rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFPos with ⟨fSum, hFSum, hFPos⟩
        rcases (bind_ok_iff ..).mp hFPos with ⟨_, s10, hCred, hRest⟩
        have hK10 := feePay2_pres hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (UInt64.le_iff_toNat_le.mp hReqF.1) (UInt64.le_iff_toNat_le.mp hReqF.2)
          ((checkedAdd64_ok_iff ..).mp hFSum).2.2.1
          (by simp only [bind_ok_iff, storeU64_ok_iff]; exact ⟨(), sa, ha, (), sb, hb, hCred⟩)
        have hStC := kernel_creditTradeFee_spec dData mData fSum sb s10 hd hm hDM hCred
        have hSp10 : StackRoom s10 496 := by unfold StackRoom at hSp9 ⊢; rw [hStC.2.1, hb, ha]; exact hSp9
        exact ⟨s10, hK10, hSp10, hRest⟩
      · exact ⟨s9, skp_refl _ _ _ _, hSp9, hFZ⟩
    rcases hFeeBlk with ⟨s10, hKP9_10, hSp10, hok⟩
    rcases (bind_ok_iff ..).mp hok with ⟨_, sa, h1, hok⟩; rw [storeU64_ok_iff] at h1
    rcases (bind_ok_iff ..).mp hok with ⟨_, sb, h2, hok⟩; rw [storeU64_ok_iff] at h2
    rcases (bind_ok_iff ..).mp hok with ⟨_, sc, h3, hok⟩; rw [storeU64_ok_iff] at h3
    rcases (bind_ok_iff ..).mp hok with ⟨_, sd, h4, hok⟩; rw [storeU64_ok_iff] at h4
    rcases (bind_ok_iff ..).mp hok with ⟨_, se, h5, hok⟩; rw [storeU64_ok_iff] at h5
    rcases (bind_ok_iff ..).mp hok with ⟨_, s11, h6, hok⟩; rw [storeU64_ok_iff] at h6
    have hM6 : memEqOutside s11.mem s10.mem (MemStackOr fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
        inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) := fun x hx => by
      have hN := fun {o : Ptr} ho => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
      rw [h6, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
          h5, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          h4, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          h3, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          h2, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          h1, mem_writeU64_outside_span _ _ x _ (hN (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
    have hKP10_11 := nonBucket_mkt_pres_rel hd hm hDM (fun f hf' => ⟨(hP2 f hf').1, (hP2 f hf').2.2⟩) hM6
      (fun _ hr => by rcases hr with h | h | h | h | h | h <;> exact hm.inSpan_sub (by decide) h)
      (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
      (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
      (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
      (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
      (fun _ hx hr => by rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
    have hKP4_11 := skp_trans (skp_trans hKP49 hKP9_10) hKP10_11
    have hK0_11 := hK04.trans (skp_toMktStep hKP4_11 mktK mid (fun f hf' => hK04.zClean f hf'))
    have hSp11 : StackRoom s11 496 := by unfold StackRoom at hSp10 ⊢; rw [h6, h5, h4, h3, h2, h1]; exact hSp10
    have hActL4 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
      have h3Eq := (settleAndRefreshLeg_preserves_slot_fields hd hm hfL hIdxL hDM hDFL hMFL (hSp2.mono (by omega)) hSetL).1
      have h4Eq := (legPtrAt_spanValid hfL hIdxL).memEqOutside_readU8 (off := LegOff.active) (by decide)
        (kernel_settleAndRefreshLeg_spec dData mData fSData slotS curSlot sfS false s3 s4 hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSetS).1
        fun hr => (settleRefreshFootprint_sub_accts hd hm hfS hIdxS hr).elim
          (not_inSpan_of_spansDisjoint hDFL (legPtrAt_inSpan_pfl hfL hIdxL ((legPtrAt_spanValid hfL hIdxL).inSpan_sub (by decide) legSlot_in1)))
          (fun h => h.elim (not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdxL ((legPtrAt_spanValid hfL hIdxL).inSpan_sub (by decide) legSlot_in1)))
            (not_inSpan_of_spansDisjoint hLS.symm (legPtrAt_inSpan_pfl hfL hIdxL ((legPtrAt_spanValid hfL hIdxL).inSpan_sub (by decide) legSlot_in1))))
      rw [h4Eq, h3Eq]; exact hActL2
    have hActS4 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
      rw [(settleAndRefreshLeg_preserves_slot_fields hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSetS).1]; exact hActS3
    have hEqL4_11 := hKP4_11.4 fLData (by simp) slotL.toNat hIdxL; rw [UInt64.ofNat_toNat] at hEqL4_11
    have hEqS4_11 := hKP4_11.4 fSData (by simp) slotS.toNat hIdxS; rw [UInt64.ofNat_toNat] at hEqS4_11
    have hActL11 : s11.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by rw [hEqL4_11.1]; exact hActL4
    have hSlotL11' : readPubkey s11 (Program.legPtrAt fLData slotL + LegOff.market) = mktK ∧ s11.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = mid := by
      have h3Eq := (settleAndRefreshLeg_preserves_slot_fields hd hm hfL hIdxL hDM hDFL hMFL (hSp2.mono (by omega)) hSetL).1
      have h34 := hK34'.swap2.slot_id_of_act (by simp) hIdxL hActL4 (hK23.slot_id_of_act (by simp) hIdxL (by rw [h3Eq]; exact hActL2) hSlotL2)
      exact ⟨hEqL4_11.2.2.1.trans h34.1, hEqL4_11.2.2.2.1.trans h34.2⟩
    have hSlotS11' : readPubkey s11 (Program.legPtrAt fSData slotS + LegOff.market) = mktK ∧ s11.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = mid := by
      have h34 := hK34'.swap2.slot_id_of_act (by simp) hIdxS hActS4 hSlotS3
      exact ⟨hEqS4_11.2.2.1.trans h34.1, hEqS4_11.2.2.2.1.trans h34.2⟩
    rcases (bind_ok_iff ..).mp hok with ⟨_, s12, hCredL, hok⟩
    have ⟨hK11_12, hSt12⟩ := creditL_two mktK mid hd hm hfL hfS hIdxL hDM hDFL hMFL hMFS hLS (hSp11.mono (by omega)) (hK0_11.zClean _ (by simp)) (hK0_11.zClean _ (by simp)) hActL11 hSlotL11' hCredL
    have hSp12 : StackRoom s12 456 := hSt12.room_after (need := 456) hSp11
    have hActS12 : s12.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
      have hM12 := (kernel_creditLegRaw_spec mData fLData slotL SIDE_LONG rawAddL curSlot s11 s12 hm hfL hIdxL hMFL (hSp11.mono (by omega)) hCredL).1
      have hLpS := legPtrAt_spanValid hfS hIdxS
      rw [hLpS.memEqOutside_readU8 (off := LegOff.active) (by decide) hM12 fun hr => hr.elim
        (fun h => not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1)) (hm.inSpan_sub (by decide) h))
        (fun hr => not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1)) ((syncLegFootprint_sub_pflMut hfL hIdxL hr).subset_pfl hfL))]
      rw [hEqS4_11.1]; exact hActS4
    have hSlotS12 := hK11_12.slot_id_of_act (by simp) hIdxS hActS12 hSlotS11'
    rcases (bind_ok_iff ..).mp hok with ⟨_, s13, hCredS, hok⟩
    have ⟨hK12_13', hSt13⟩ := creditL_two mktK mid hd hm hfS hfL hIdxS hDM hDFS hMFS hMFL hLS.symm (hSp12.mono (by omega)) (hK11_12.zClean _ (by simp)) (hK11_12.zClean _ (by simp)) hActS12 hSlotS12 hCredS
    have hK0_13 := (hK0_11.trans hK11_12).trans hK12_13'.swap2
    have hSp13 : StackRoom s13 416 := hSt13.room_after (need := 416) hSp12
    rcases (bind_ok_iff ..).mp hok with ⟨_, s14, hImL, hImS⟩
    have ⟨hAImL, hStImL, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13.mono (by omega)) hImL
    have ⟨hAImS, _, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s14 s' hfS ((hStImL.room_after (need := 224) hSp13).mono (by omega)) hImS
    exact hK0_13.trans (SvmMktStep.of_accMem mktK mid hd hm hP2A (fun f hf' => hK0_13.zClean f hf') (hAImL.trans hAImS))
  · have hSpClk : StackRoom sClk 664 := hStClk.room_after (need := 664) (hSp.mono (by omega))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hM0)] at hok
    by_cases hM1 : (mode == 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hM1)] at hok
      have ⟨_, hok⟩ := bind_require_ok hok
      rcases (bind_ok_iff ..).mp hok with ⟨slotL, s1, hFL, hok⟩; have rfl1 := findLegLoop_pure fLData mid 0 sClk slotL s1 hFL; subst s1
      rcases (bind_ok_iff ..).mp hok with ⟨slotS, s2, hFS, hok⟩; have rfl2 := findLegLoop_pure fSData mid 0 sClk slotS s2 hFS; subst s2
      have ⟨hReqL, hok⟩ := bind_require_ok hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hReqL
      have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hReqL.1; have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hReqL.2
      have ⟨_, hActL0, hMidL0⟩ := findLegLoop_found fLData mid 0 slotL sClk sClk hFL hIdxL
      have ⟨_, hActS0, hMidS0⟩ := findLegLoop_found fSData mid 0 slotS sClk sClk hFS hIdxS
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hKEqL, hok⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hKEqS, hok⟩
      have hMktL0 : readPubkey sClk (Program.legPtrAt fLData slotL + LegOff.market) = mktK := ((prog_requireKeyEq_ok_iff ..).mp hKEqL).1.symm.trans hMkClk
      have hMktS0 : readPubkey sClk (Program.legPtrAt fSData slotS + LegOff.market) = mktK := ((prog_requireKeyEq_ok_iff ..).mp hKEqS).1.symm.trans hMkClk
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
      rcases (bind_ok_iff ..).mp hok with ⟨sfL, s3, hSetL, hok⟩
      have ⟨hK12, hSt12⟩ := settleL_two mktK mid hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS (hSpClk.mono (by omega)) (hKClk.zClean _ (by simp)) (hKClk.zClean _ (by simp)) (fun _ => ⟨hMktL0, hMidL0⟩) hSetL
      have hSp3 : StackRoom s3 608 := hSt12.room_after (need := 608) hSpClk
      have hM3 := (kernel_settleAndRefreshLeg_spec dData mData fLData slotL curSlot sfL false sClk s3 hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hSetL).1
      have hActS3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
        have hLpS := legPtrAt_spanValid hfS hIdxS
        rw [hLpS.memEqOutside_readU8 (off := LegOff.active) (by decide) hM3 fun hr => (settleRefreshFootprint_sub_accts hd hm hfL hIdxL hr).elim
          (not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1)))
          (fun h => h.elim (not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1)))
            (not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1))))]; exact hActS0
      have hSlotS3 := hK12.slot_id_of_act (by simp) hIdxS hActS3 ⟨hMktS0, hMidS0⟩
      rcases (bind_ok_iff ..).mp hok with ⟨sfS, s4, hSetS, hok⟩
      have ⟨hK23', hSt23⟩ := settleL_two mktK mid hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL hLS.symm (hSp3.mono (by omega)) (hK12.zClean _ (by simp)) (hK12.zClean _ (by simp)) (fun _ => hSlotS3) hSetS
      have hK04 := (hKClk.trans hK12).trans hK23'.swap2; have hSp4 : StackRoom s4 552 := hSt23.room_after (need := 552) hSp3
      have hActL4 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
        have h3Eq := (settleAndRefreshLeg_preserves_slot_fields hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hSetL).1
        have hM4 := (kernel_settleAndRefreshLeg_spec dData mData fSData slotS curSlot sfS false s3 s4 hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSetS).1
        have hLpL := legPtrAt_spanValid hfL hIdxL
        rw [hLpL.memEqOutside_readU8 (off := LegOff.active) (by decide) hM4 fun hr => (settleRefreshFootprint_sub_accts hd hm hfS hIdxS hr).elim
          (not_inSpan_of_spansDisjoint hDFL (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (by decide) legSlot_in1)))
          (fun h => h.elim (not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (by decide) legSlot_in1)))
            (not_inSpan_of_spansDisjoint hLS.symm (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (by decide) legSlot_in1)))), h3Eq]; exact hActL0
      have hActS4 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
        rw [(settleAndRefreshLeg_preserves_slot_fields hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSetS).1]; exact hActS3
      have hSlotL4 := (hK12.trans hK23'.swap2).slot_id_of_act (by simp) hIdxL hActL4 ⟨hMktL0, hMidL0⟩
      have hSlotS4 := hK23'.swap2.slot_id_of_act (by simp) hIdxS hActS4 hSlotS3
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      rcases (bind_ok_iff ..).mp hok with ⟨redL, s5, hRL, hok⟩
      have ⟨hA45, hSt45, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redL s4 s5 (hSp4.mono (by omega)) hRL
      have hSp5 : StackRoom s5 536 := hSt45.room_after (need := 536) hSp4
      rcases (bind_ok_iff ..).mp hok with ⟨redS, s6, hRS, hok⟩
      have ⟨hA56, hSt56, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redS s5 s6 (hSp5.mono (by omega)) hRS
      have hSp6 : StackRoom s6 520 := hSt56.room_after (need := 520) hSp5
      have hKP46 := skp_of_accMem hd hm hP2A (hA45.trans hA56)
      have hK46 := skp_toMktStep hKP46 mktK mid (fun f hf' => hK04.zClean f hf')
      have hEqL46 := hKP46.4 fLData (by simp) slotL.toNat hIdxL; rw [UInt64.ofNat_toNat] at hEqL46
      have hEqS46 := hKP46.4 fSData (by simp) slotS.toNat hIdxS; rw [UInt64.ofNat_toNat] at hEqS46
      have hActL6 : s6.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by rw [hEqL46.1]; exact hActL4
      have hActS6 : s6.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by rw [hEqS46.1]; exact hActS4
      have hSlotL6 : readPubkey s6 (Program.legPtrAt fLData slotL + LegOff.market) = mktK ∧ s6.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = mid :=
        ⟨hEqL46.2.2.1.trans hSlotL4.1, hEqL46.2.2.2.1.trans hSlotL4.2⟩
      have hSlotS6 : readPubkey s6 (Program.legPtrAt fSData slotS + LegOff.market) = mktK ∧ s6.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = mid :=
        ⟨hEqS46.2.2.1.trans hSlotS4.1, hEqS46.2.2.2.1.trans hSlotS4.2⟩
      rcases (bind_ok_iff ..).mp hok with ⟨_, s7, hBil, hok⟩
      have hK67 := bilateralReduceCore_step mktK mid hd hm hfL hfS hIdxL hIdxS hDM hDFL hDFS hMFL hMFS hLS (hSp6.mono (by omega)) (hK46.zClean _ (by simp)) (hK46.zClean _ (by simp)) hActL6 hActS6 hSlotL6 hSlotS6 hBil
      have hSt67 := (kernel_bilateralReduceCore_spec mData fLData fSData slotL slotS qty redL redS curSlot true s6 s7 hm hfL hfS hIdxL hIdxS hMFL hMFS hLS (hSp6.mono (by omega)) hBil).st
      have hSp7 : StackRoom s7 408 := hSt67.room_after (need := 408) hSp6
      rcases (bind_ok_iff ..).mp hok with ⟨_, s8, hSpr, hok⟩
      have hKP78 := skp_swap2 (applyExecSpread_pres hd hm hfS hfL hDM hDFS hDFL hMFS hMFL hLS.symm (hSp7.mono (by omega)) hSpr)
      have hSt78 := (kernel_applyExecSpread_spec mData fSData fLData qty execPrice _ s7 s8 hfS hfL hLS.symm (hSp7.mono (by omega)) hSpr).2.1
      have hSp8 : StackRoom s8 392 := hSt78.room_after (need := 392) hSp7
      have hok := bind_loadU64_ok hok
      have hOptIm : ∃ s9, AccMemUnchanged s8 s9 ∧ StackStep s8 s9 192 ∧ (Program.freeLegIfEmpty fLData slotL >>= fun _ => Program.freeLegIfEmpty fSData slotS) s9 = .ok () s' := by
        rcases ite_sol_cases hok with hC | hNC
        · rcases ite_sol_cases hC with hGt | hLe
          · rcases (bind_ok_iff ..).mp hGt with ⟨_, s9, hIm, hT⟩
            have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s8 s9 hfS (hSp8.mono (by omega)) hIm
            exact ⟨s9, hA, hSt, hT⟩
          · rcases (bind_ok_iff ..).mp hLe with ⟨_, s9, hIm, hT⟩
            have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s8 s9 hfL (hSp8.mono (by omega)) hIm
            exact ⟨s9, hA, hSt, hT⟩
        · exact ⟨s8, AccMemUnchanged.refl s8, StackStep.refl s8 192, hNC⟩
      rcases hOptIm with ⟨s9, hA89, _, hok⟩
      have hKP79 := skp_trans hKP78 (skp_of_accMem hd hm hP2A hA89)
      have hK79 := skp_toMktStep hKP79 mktK mid (fun f hf' => hK67.zClean f hf')
      have hK09 := ((hK04.trans hK46).trans hK67).trans hK79
      have hEqL79 := hKP79.4 fLData (by simp) slotL.toNat hIdxL; rw [UInt64.ofNat_toNat] at hEqL79
      have hEqS79 := hKP79.4 fSData (by simp) slotS.toNat hIdxS; rw [UInt64.ofNat_toNat] at hEqS79
      rcases (bind_ok_iff ..).mp hok with ⟨_, s10, hFrL, hFrS⟩
      have hSlotL9 : s9.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 → readPubkey s9 (Program.legPtrAt fLData slotL + LegOff.market) = mktK := fun hA =>
        (hK79.slot_id_of_act (by simp) hIdxL hA (hK67.slot_id_of_act (by simp) hIdxL
          (Classical.byContradiction fun h0 => absurd hA (by rw [hEqL79.1]; exact h0)) hSlotL6)).1
      have ⟨hK9_10, _⟩ := freeL_two mktK mid hd hm hfL hfS hIdxL hDM hDFL hMFL hLS (hK09.zClean _ (by simp)) (hK09.zClean _ (by simp)) hSlotL9 hFrL
      have hK0_10 := hK09.trans hK9_10
      have hSlotS10 : s10.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 → readPubkey s10 (Program.legPtrAt fSData slotS + LegOff.market) = mktK := by
        intro hA
        have hM10 := (kernel_freeLegIfEmpty_spec fLData slotL s9 s10 hfL hIdxL hFrL).1
        have hLpS := legPtrAt_spanValid hfS hIdxS
        have hEqA := hLpS.memEqOutside_readU8 (off := LegOff.active) (by decide) (memEqOutside_weaken hM10 fun _ => Or.inr) fun h =>
          not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (by decide) legSlot_in1)) (legPtrAt_inSpan_pfl hfL hIdxL h)
        have hActS9 : s9.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by rwa [← hEqA]
        have hActS7 : s7.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by rwa [← hEqS79.1]
        have hS9 := hK79.slot_id_of_act (by simp) hIdxS hActS9 (hK67.slot_id_of_act (by simp) hIdxS hActS7 hSlotS6)
        exact (hK9_10.slot_id_of_act (by simp) hIdxS hA hS9).1
      have ⟨hK10_11', _⟩ := freeL_two mktK mid hd hm hfS hfL hIdxS hDM hDFS hMFS hLS.symm (hK0_10.zClean _ (by simp)) (hK0_10.zClean _ (by simp)) hSlotS10 hFrS
      exact hK0_10.trans hK10_11'.swap2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hM1)] at hok
      rcases ite_sol_cases hok with h23 | hFail
      · have ⟨_, hok⟩ := bind_require_ok h23
        rcases do_if_jp_ok hok with ⟨s0, hOrac, hok⟩
        have rfl0 : s0 = sClk := by
          split at hOrac
          · exact checkOracleFresh_pure mData curSlot sClk () s0 hOrac
          · exact ((pure_ok_iff ..).mp hOrac).2
        subst s0
        have hok := bind_loadU64_ok (bind_loadU64_ok hok); have ⟨_, hok⟩ := bind_require_ok hok
        rcases (bind_ok_iff ..).mp hok with ⟨slotSell, s1, hFL, hok⟩; have rfl1 := findLegLoop_pure fLData mid 0 sClk slotSell s1 hFL; subst s1
        have ⟨hReqL, hok⟩ := bind_require_ok hok; have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hReqL)
        have ⟨_, hActSell0, hMidSell0⟩ := findLegLoop_found fLData mid 0 slotSell sClk sClk hFL hIdxSell
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hKEq, hok⟩
        have hMktSell0 : readPubkey sClk (Program.legPtrAt fLData slotSell + LegOff.market) = mktK := ((prog_requireKeyEq_ok_iff ..).mp hKEq).1.symm.trans hMkClk
        have ⟨_, hok⟩ := bind_require_ok (bind_loadU8_ok hok)
        rcases (bind_ok_iff ..).mp hok with ⟨slotBuy, s2, hFB, hok⟩
        have ⟨hIdxBuy, hK12', hSp2Eq, hActBuy2, hMidBuy2, hMktBuy2⟩ := findAllocL_two mktK mid hd hm hfS hfL hDFS hMFS hLS.symm hMkClk hMkNW hMkDisj.2.2.2 (hKClk.zClean _ (by simp)) (hKClk.zClean _ (by simp)) hFB
        have hK02 := hKClk.trans hK12'.swap2; have hSp2 : StackRoom s2 664 := by unfold StackRoom at hSpClk ⊢; rw [hSp2Eq]; exact hSpClk
        have hActSell2 : s2.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := by
          have hM2' := (findOrAllocLegSlot_spec fSData mktKeyPtr mid slotBuy sClk s2 hfS hFB).2.2; have hLp := legPtrAt_spanValid hfL hIdxSell
          rw [hLp.memEqOutside_readU8 (off := LegOff.active) (by decide) (memEqOutside_weaken hM2' fun _ => Or.inr) fun h =>
            not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxBuy h) (legPtrAt_inSpan_pfl hfL hIdxSell (hLp.inSpan_sub (by decide) legSlot_in1))]; exact hActSell0
        have hSlotSell2 := hK12'.swap2.slot_id_of_act (by simp) hIdxSell hActSell2 ⟨hMktSell0, hMidSell0⟩
        have ⟨_, hok⟩ := bind_require_ok (bind_loadU8_ok hok)
        rcases (bind_ok_iff ..).mp hok with ⟨sfL, s3, hSetL, hok⟩
        have ⟨hK23, hSt23⟩ := settleL_two mktK mid hd hm hfL hfS hIdxSell hDM hDFL hDFS hMFL hMFS hLS (hSp2.mono (by omega)) (hK02.zClean _ (by simp)) (hK02.zClean _ (by simp)) (fun _ => hSlotSell2) hSetL
        have hSp3 : StackRoom s3 608 := hSt23.room_after (need := 608) hSp2
        have hM3 := (kernel_settleAndRefreshLeg_spec dData mData fLData slotSell curSlot sfL false s2 s3 hd hm hfL hIdxSell hDM hDFL hMFL (hSp2.mono (by omega)) hSetL).1
        have hActBuy3 : s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by
          have hLp := legPtrAt_spanValid hfS hIdxBuy
          rw [hLp.memEqOutside_readU8 (off := LegOff.active) (by decide) hM3 fun hr => (settleRefreshFootprint_sub_accts hd hm hfL hIdxSell hr).elim
            (not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hIdxBuy (hLp.inSpan_sub (by decide) legSlot_in1)))
            (fun h => h.elim (not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hIdxBuy (hLp.inSpan_sub (by decide) legSlot_in1)))
              (not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxBuy (hLp.inSpan_sub (by decide) legSlot_in1))))]; exact hActBuy2
        have hSlotBuy3 := hK23.slot_id_of_act (by simp) hIdxBuy hActBuy3 ⟨hMktBuy2, hMidBuy2⟩
        rcases (bind_ok_iff ..).mp hok with ⟨sfS, s4, hSetS, hok⟩
        have ⟨hK34', hSt34⟩ := settleL_two mktK mid hd hm hfS hfL hIdxBuy hDM hDFS hDFL hMFS hMFL hLS.symm (hSp3.mono (by omega)) (hK23.zClean _ (by simp)) (hK23.zClean _ (by simp)) (fun _ => hSlotBuy3) hSetS
        have hK04 := (hK02.trans hK23).trans hK34'.swap2; have hSp4 : StackRoom s4 552 := hSt34.room_after (need := 552) hSp3
        have hActSell4 : s4.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := by
          have h3Eq := (settleAndRefreshLeg_preserves_slot_fields hd hm hfL hIdxSell hDM hDFL hMFL (hSp2.mono (by omega)) hSetL).1
          have hM4 := (kernel_settleAndRefreshLeg_spec dData mData fSData slotBuy curSlot sfS false s3 s4 hd hm hfS hIdxBuy hDM hDFS hMFS (hSp3.mono (by omega)) hSetS).1
          have hLp := legPtrAt_spanValid hfL hIdxSell
          rw [hLp.memEqOutside_readU8 (off := LegOff.active) (by decide) hM4 fun hr => (settleRefreshFootprint_sub_accts hd hm hfS hIdxBuy hr).elim
            (not_inSpan_of_spansDisjoint hDFL (legPtrAt_inSpan_pfl hfL hIdxSell (hLp.inSpan_sub (by decide) legSlot_in1)))
            (fun h => h.elim (not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdxSell (hLp.inSpan_sub (by decide) legSlot_in1)))
              (not_inSpan_of_spansDisjoint hLS.symm (legPtrAt_inSpan_pfl hfL hIdxSell (hLp.inSpan_sub (by decide) legSlot_in1)))), h3Eq]; exact hActSell2
        have hActBuy4 : s4.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by
          rw [(settleAndRefreshLeg_preserves_slot_fields hd hm hfS hIdxBuy hDM hDFS hMFS (hSp3.mono (by omega)) hSetS).1]; exact hActBuy3
        have hSlotSell4 := (hK23.trans hK34'.swap2).slot_id_of_act (by simp) hIdxSell hActSell4 hSlotSell2
        have hSlotBuy4 := hK34'.swap2.slot_id_of_act (by simp) hIdxBuy hActBuy4 hSlotBuy3
        have hok := bind_loadU64_ok hok
        rcases (bind_ok_iff ..).mp hok with ⟨rawXfer, s5, hRed, hok⟩
        have ⟨hA45, hSt45, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty rawXfer s4 s5 (hSp4.mono (by omega)) hRed
        have hSp5 : StackRoom s5 536 := hSt45.room_after (need := 536) hSp4
        rcases do_bind2_req_jp_ok hok with ⟨s6, hOptMul, hok⟩
        have ⟨hA56, hSt56⟩ : AccMemUnchanged s5 s6 ∧ StackStep s5 s6 8 := by
          split at hOptMul
          · have hP' := bind_loadU64_ok hOptMul; rcases (bind_ok_iff ..).mp hP' with ⟨x, sx, hMx, hRest⟩
            have ⟨_, _, _, _, hStx, hAx, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE x s5 sx (hSp5.mono (by omega)) hMx
            rcases (require_ok_iff ..).mp hRest with ⟨_, rfl⟩; exact ⟨hAx, hStx⟩
          · rcases (pure_ok_iff ..).mp hOptMul with ⟨_, hs6⟩; rw [hs6]; exact ⟨AccMemUnchanged.refl _, StackStep.refl _ 8⟩
        have hSp6 : StackRoom s6 528 := hSt56.room_after (need := 528) hSp5
        have hKP46 := skp_of_accMem hd hm hP2A (hA45.trans hA56)
        have hK46 := skp_toMktStep hKP46 mktK mid (fun f hf' => hK04.zClean f hf')
        have hEqSell46 := hKP46.4 fLData (by simp) slotSell.toNat hIdxSell; rw [UInt64.ofNat_toNat] at hEqSell46
        have hEqBuy46 := hKP46.4 fSData (by simp) slotBuy.toNat hIdxBuy; rw [UInt64.ofNat_toNat] at hEqBuy46
        have hActSell6 : s6.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := by rw [hEqSell46.1]; exact hActSell4
        have hActBuy6 : s6.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by rw [hEqBuy46.1]; exact hActBuy4
        have hSlotSell6 : readPubkey s6 (Program.legPtrAt fLData slotSell + LegOff.market) = mktK ∧ s6.readU64 (Program.legPtrAt fLData slotSell + LegOff.marketId) = mid :=
          ⟨hEqSell46.2.2.1.trans hSlotSell4.1, hEqSell46.2.2.2.1.trans hSlotSell4.2⟩
        have hSlotBuy6 : readPubkey s6 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK ∧ s6.readU64 (Program.legPtrAt fSData slotBuy + LegOff.marketId) = mid :=
          ⟨hEqBuy46.2.2.1.trans hSlotBuy4.1, hEqBuy46.2.2.2.1.trans hSlotBuy4.2⟩
        rcases (bind_ok_iff ..).mp hok with ⟨_, s7, hDeb, hok⟩
        have ⟨hK67, hSt67⟩ := debitL_two mktK mid hd hm hfL hfS hIdxSell hDM hDFL hMFL hMFS hLS (hSp6.mono (by omega)) (hK46.zClean _ (by simp)) (hK46.zClean _ (by simp)) hActSell6 hSlotSell6 hDeb
        have hSp7 : StackRoom s7 488 := hSt67.room_after (need := 488) hSp6
        have hActBuy7 : s7.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by
          have hM7 := (kernel_debitLegRaw_spec mData fLData slotSell rawXfer curSlot s6 s7 hm hfL hIdxSell hMFL (hSp6.mono (by omega)) hDeb).1
          have hLp := legPtrAt_spanValid hfS hIdxBuy
          rw [hLp.memEqOutside_readU8 (off := LegOff.active) (by decide) hM7 fun hr => hr.elim
            (fun h => not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hIdxBuy (hLp.inSpan_sub (by decide) legSlot_in1)) (hm.inSpan_sub (by decide) h))
            (fun hr => not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxBuy (hLp.inSpan_sub (by decide) legSlot_in1)) ((syncLegFootprint_sub_pflMut hfL hIdxSell hr).subset_pfl hfL))]
          exact hActBuy6
        have hSlotBuy7 := hK67.slot_id_of_act (by simp) hIdxBuy hActBuy7 hSlotBuy6
        rcases do_if_val_jp_ok hok with ⟨⟨⟩, s8, hSpr, hok⟩
        have hKP78 : SvmKernelPres dData mData [fLData, fSData] s7 s8 ∧ StackStep s7 s8 16 := by
          split at hSpr
          · exact ⟨skp_swap2 (applyExecSpread_pres hd hm hfS hfL hDM hDFS hDFL hMFS hMFL hLS.symm (hSp7.mono (by omega)) hSpr),
              (kernel_applyExecSpread_spec mData fSData fLData qty execPrice _ s7 s8 hfS hfL hLS.symm (hSp7.mono (by omega)) hSpr).2.1⟩
          · exact ⟨applyExecSpread_pres hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (hSp7.mono (by omega)) hSpr,
              (kernel_applyExecSpread_spec mData fLData fSData qty execPrice _ s7 s8 hfL hfS hLS (hSp7.mono (by omega)) hSpr).2.1⟩
        have hSp8 : StackRoom s8 472 := hKP78.2.room_after (need := 472) hSp7
        have hok := bind_loadU64_ok hok
        have hok := bind_loadU64_ok hok
        rcases (bind_ok_iff ..).mp hok with ⟨fee, s9, hFee, hok⟩
        have ⟨_, hA89, hSt89⟩ := computeMarginReq_spec qty _ _ fee s8 s9 (hSp8.mono (by omega)) hFee
        have hSp9 : StackRoom s9 456 := hSt89.room_after (need := 456) hSp8
        have hKP79 := skp_trans hKP78.1 (skp_of_accMem hd hm hP2A hA89)
        rcases do_bind1_m3_jp_ok hok with ⟨s10, hFeeBr, hok⟩
        have ⟨hKP9_10, hSp10⟩ : SvmKernelPres dData mData [fLData, fSData] s9 s10 ∧ StackRoom s10 456 := by
          split at hFeeBr
          · have hFPos := bind_loadU64_ok hFeeBr; have ⟨hReq, hFPos⟩ := bind_require_ok hFPos
            rcases (bind_ok_iff ..).mp hFPos with ⟨_, sa, ha, hCred⟩; rw [storeU64_ok_iff] at ha
            have hKP10' := feePay1_pres hd hm hfS hDM hDFS hMFS (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq))
              ((bind_ok_iff ..).mpr ⟨(), sa, (storeU64_ok_iff ..).mpr ha, hCred⟩)
            have hCredMem := kernel_creditTradeFee_spec dData mData fee sa s10 hd hm hDM hCred
            have hSp10' : StackRoom s10 456 := by unfold StackRoom at hSp9 ⊢; rw [hCredMem.2.1, ha]; exact hSp9
            have hM10 : memEqOutside s10.mem s9.mem (MemStackOr fun x => inSpan (fSData + PflOff.capital) 8 x ∨
                inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x) := fun x hx => by
              have hC1 : s10.mem x = sa.mem x := hCredMem.1 x fun h => by
                rcases h with h | h | h
                · exact hx (Or.inr (Or.inr (Or.inl h)))
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inr h))))
                · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
              rw [hC1, ha, mem_writeU64_outside_span _ _ x _ (hfS.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h)))]
            have hKP10 := skp_swap2 (skp_of_one_disj hKP10' hfL hM10 fun x hx (hr : inSpan (fSData + PflOff.capital) 8 x ∨
                inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x) =>
              hr.elim (fun h => not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (by decide) h) hx)
                (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint hDFL hx (hd.inSpan_sub (by decide) h))
                  (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint hMFL hx (hm.inSpan_sub (by decide) h))
                    (fun h => not_inSpan_of_spansDisjoint hDFL hx (hd.inSpan_sub (by decide) h)))))
            exact ⟨hKP10, hSp10'⟩
          · rcases (pure_ok_iff ..).mp hFeeBr with ⟨_, rfl⟩; exact ⟨skp_refl _ _ _ _, hSp9⟩
        have hKP7_10 := skp_trans hKP79 hKP9_10
        have hEqBuy7_10 := hKP7_10.4 fSData (by simp) slotBuy.toNat hIdxBuy; rw [UInt64.ofNat_toNat] at hEqBuy7_10
        have hActBuy10 : s10.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by rw [hEqBuy7_10.1]; exact hActBuy7
        have hSlotBuy10 : readPubkey s10 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK ∧ s10.readU64 (Program.legPtrAt fSData slotBuy + LegOff.marketId) = mid :=
          ⟨hEqBuy7_10.2.2.1.trans hSlotBuy7.1, hEqBuy7_10.2.2.2.1.trans hSlotBuy7.2⟩
        have hK07 := (hK04.trans hK46).trans hK67
        have hK7_10 := skp_toMktStep hKP7_10 mktK mid (fun f hf' => hK07.zClean f hf')
        rcases (bind_ok_iff ..).mp hok with ⟨_, s11, hCredB, hok⟩
        have ⟨hK10_11', hSt11⟩ := creditL_two mktK mid hd hm hfS hfL hIdxBuy hDM hDFS hMFS hMFL hLS.symm (hSp10.mono (by omega)) (hK7_10.zClean _ (by simp)) (hK7_10.zClean _ (by simp)) hActBuy10 hSlotBuy10 hCredB
        have hSp11 : StackRoom s11 416 := hSt11.room_after (need := 416) hSp10
        rcases (bind_ok_iff ..).mp hok with ⟨_, s12, hImS, hok⟩
        have ⟨hA11_12, hSt12, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s11 s12 hfS (hSp11.mono (by omega)) hImS
        have hSp12 : StackRoom s12 224 := hSt12.room_after (need := 224) hSp11
        rcases do_if_nested_jp_ok hok with ⟨s13, hImBr, hFrL⟩
        have hA12_13 : AccMemUnchanged s12 s13 := by
          split at hImBr
          · split at hImBr
            · have ⟨hA, _, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s12 s13 hfL (hSp12.mono (by omega)) hImBr; exact hA
            · rcases (pure_ok_iff ..).mp hImBr with ⟨_, hs13⟩; rw [hs13]; exact AccMemUnchanged.refl _
          · rcases (pure_ok_iff ..).mp hImBr with ⟨_, hs13⟩; rw [hs13]; exact AccMemUnchanged.refl _
        have hK0_11 := (hK07.trans hK7_10).trans hK10_11'.swap2
        have hK11_13 := SvmMktStep.of_accMem mktK mid hd hm hP2A (fun f hf' => hK0_11.zClean f hf') (hA11_12.trans hA12_13)
        have hK0_13 := hK0_11.trans hK11_13
        have hSlotSell13 : s13.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 → readPubkey s13 (Program.legPtrAt fLData slotSell + LegOff.market) = mktK := fun hA =>
          (((hK67.trans hK7_10).trans hK10_11'.swap2 |>.trans hK11_13).slot_id_of_act (by simp) hIdxSell hA hSlotSell6).1
        have ⟨hK13_14, _⟩ := freeL_two mktK mid hd hm hfL hfS hIdxSell hDM hDFL hMFL hLS (hK0_13.zClean _ (by simp)) (hK0_13.zClean _ (by simp)) hSlotSell13 hFrL
        exact hK0_13.trans hK13_14
      · cases hFail

private theorem readU8_writeU64_same_w (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by rw [UInt64.add_assoc]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by rw [UInt64.add_assoc, UInt64.add_assoc]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm,
    beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  change ((v.toNat % 2 ^ 32) % 2 ^ 16) % 2 ^ 8 = v.toNat % 2 ^ 8
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]

private theorem cf_legCloseCapU64_w {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.legCloseCapU64 mD fD mid side s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.legCloseCapU64 at h
  rcases bind_pureM_ok (findLegLoop_pure fD mid 0) h with ⟨slot, _, h⟩
  rcases ite_sol_cases h with h1 | h1
  · rw [pure_ok_iff] at h1; rcases h1 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with h2 | h2
    · rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · have h2 := bind_loadU64_ok h2
      rcases ite_sol_cases h2 with h3 | h3
      · rw [pure_ok_iff] at h3; rcases h3 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
      · have h3 := bind_loadU64_ok h3; have h3 := bind_loadU64_ok h3
        rcases ite_sol_cases h3 with h4 | h4
        · rw [pure_ok_iff] at h4; rcases h4 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
        · rcases ite_sol_cases h4 with h5 | h5
          · rw [pure_ok_iff] at h5; rcases h5 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
          · rw [bind_ok_iff] at h5; rcases h5 with ⟨_, s1, hMd, hRet⟩
            rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
            have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64_ok_spec _ _ _ _ s s1 hSp.1 hMd
            exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩

theorem tradeNettedCore_step {dData mData fBuyer fSeller argsPtr : Ptr} (mktK : Pubkey) {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232) (hZB : SvmPflSlotsZeroClean fBuyer s) (hZS : SvmPflSlotsZeroClean fSeller s)
    (hMkPtr : readPubkey s (s.readU64 argsPtr) = mktK) (hMkNW : (s.readU64 argsPtr).toNat + 32 ≤ 2 ^ 64)
    (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 argsPtr).toNat)
    (hMkDisj : spansDisjoint dData DexOff.size (s.readU64 argsPtr) 32 ∧ spansDisjoint mData MktOff.size (s.readU64 argsPtr) 32 ∧
      spansDisjoint fBuyer PflOff.size (s.readU64 argsPtr) 32 ∧ spansDisjoint fSeller PflOff.size (s.readU64 argsPtr) 32)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    SvmMktStep dData mData mktK (s.readU64 (mData + MktOff.marketId)) [fBuyer, fSeller] s s' ∧
    CallerFramePres 2232 s s' ∧ s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) := by
  have hCore := kernel_tradeNettedCore_core_spec dData mData fBuyer fSeller argsPtr s s' hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hok
  have hCf := cf_tradeNettedCore hd hm hfB hfS hSp hok
  refine ⟨?_, hCf, hCore.midEq⟩
  have hPB : ∀ f ∈ [fBuyer, fSeller], PflPtrValid f := fun f hf' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'; rcases hf' with rfl | rfl; exact hfB; exact hfS
  have hZB2 : ∀ {st}, SvmPflSlotsZeroClean fBuyer st → SvmPflSlotsZeroClean fSeller st → ∀ f ∈ [fBuyer, fSeller], SvmPflSlotsZeroClean f st :=
    fun h1 h2 f hf' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'; rcases hf' with rfl | rfl <;> assumption
  let mid := s.readU64 (mData + MktOff.marketId)
  let mktKeyPtr := s.readU64 argsPtr
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; rw [UInt64.add_zero] at hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hSp1 : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1.mono (by omega)) hCS
  have hSp2 : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  let sa := s2.stackSp - 40
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have h40 : (40 : UInt64).toNat = 40 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSaBound : sa.toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2.1; have := hSp2.2; dsimp [sa]; rw [u64_sub_toNat_noWrap (by omega), h40]; omega
  have hStMem : ∀ (off v : UInt64) (st : SvmState), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (sa + off) v) := fun off v st hFit x hx => by
    have hAdd : (sa + off).toNat = sa.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span st (sa + off) x v (by rw [hAdd]; omega) fun hin => by unfold inSpan at hin; rw [hAdd, h8] at hin; omega
  have hStMem8 : ∀ (off : UInt64) (v : UInt8) (st : SvmState), off.toNat + 1 ≤ 40 → AccMemUnchanged st (st.writeU8 (sa + off) v) := fun off v st hFit x hx => by
    have hAdd : (sa + off).toNat = sa.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    exact mem_writeU8_outside st (sa + off) x v fun hin => by unfold inSpan at hin; rw [hAdd, h1] at hin; omega
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA03 : AccMemUnchanged s s3 := by
    have h1 : AccMemUnchanged s2 s3b := by rw [hW1]; exact hStMem 0 _ _ (by decide)
    have h2 : AccMemUnchanged s3b s3c := by rw [hW2]; exact hStMem 24 _ _ (by decide)
    have h3 : AccMemUnchanged s3c s3 := by rw [hW3]; exact hStMem 32 _ _ (by decide)
    exact ((hA1.trans hA2).trans h1).trans (h2.trans h3)
  have hK03 := SvmMktStep.of_accMem mktK mid hd hm hPB (hZB2 hZB hZS) hA03
  have hS3Sp : s3.stackSp = sa := by rw [hW3, hW2, hW1]; rfl
  have hSp3 : StackRoom s3 2176 := by
    unfold StackRoom at hSp2 ⊢; rw [hS3Sp]; dsimp [sa]; rw [u64_sub_toNat_noWrap (by omega), h40]; omega
  have hSaSp3 : s3.stackSp.toNat ≤ sa.toNat := by rw [hS3Sp]; exact Nat.le_refl _
  have hSa0_3 : s3.readU64 sa = mktKeyPtr := by
    have hNW24 : (sa + 24).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h24]; omega
    have hNW32 : (sa + 32).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h32]; omega
    have hNW0 : sa.toNat + 8 ≤ 2 ^ 64 := by omega
    have hDisj24 : spansDisjoint sa 8 (sa + 24) 8 := by unfold spansDisjoint; rw [u64_add_toNat_noWrap (by omega), h24, h8]; left; omega
    have hDisj32 : spansDisjoint sa 8 (sa + 32) 8 := by unfold spansDisjoint; rw [u64_add_toNat_noWrap (by omega), h32, h8]; left; omega
    rw [hW3, readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU64_outside_span _ _ x _ hNW32 (not_inSpan_of_spansDisjoint hDisj32.symm hx),
        hW2, readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU64_outside_span _ _ x _ hNW24 (not_inSpan_of_spansDisjoint hDisj24.symm hx),
        hW1, UInt64.add_zero, SvmState.readU64_writeU64_same]
  have hMid3 : s3.readU64 (mData + MktOff.marketId) = mid :=
    readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
      hA03 x (by have hS := (hm.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) hx).1; have := hm.1; omega)
  have hRunTC : ∀ {st sa' : SvmState} {fA fB : Ptr} {m q : UInt64},
      (fA = fBuyer ∧ fB = fSeller) ∨ (fA = fSeller ∧ fB = fBuyer) →
      SvmMktStep dData mData mktK mid [fBuyer, fSeller] s st →
      st.stackSp.toNat ≤ sa.toNat → st.readU64 sa = mktKeyPtr →
      st.readU64 (mData + MktOff.marketId) = mid → readPubkey st mktKeyPtr = mktK →
      StackRoom st (tradeCoreStackNeed m.toUInt8) →
      (storeU64 sa 8 m >>= fun _ => storeU64 sa 16 q >>= fun _ => Program.tradeCore dData mData fA fB sa) st = .ok () sa' →
      SvmMktStep dData mData mktK mid [fBuyer, fSeller] s sa' ∧ sa'.stackSp.toNat ≤ sa.toNat ∧
        sa'.readU64 sa = mktKeyPtr ∧ sa'.readU64 (mData + MktOff.marketId) = mid ∧ readPubkey sa' mktKeyPtr = mktK ∧
        StackStep st sa' (tradeCoreStackNeed m.toUInt8) := by
    intro st sa' fA fB m q hOrd hKst hSpLe hSaEq hMidSt hMkSt hSpSt hCall
    rcases (bind_ok_iff ..).mp hCall with ⟨_, sb1, hW8, hCall⟩; rw [storeU64_ok_iff] at hW8
    rcases (bind_ok_iff ..).mp hCall with ⟨_, sb, hW16, hTC⟩; rw [storeU64_ok_iff] at hW16
    have hAst : AccMemUnchanged st sb := by
      have h1 : AccMemUnchanged st sb1 := by rw [hW8]; exact hStMem 8 m _ (by decide)
      have h2 : AccMemUnchanged sb1 sb := by rw [hW16]; exact hStMem 16 q _ (by decide)
      exact h1.trans h2
    have hKsb := hKst.trans (SvmMktStep.of_accMem mktK mid hd hm hPB (fun f hf' => hKst.zClean f hf') hAst)
    have hNW0 : sa.toNat + 8 ≤ 2 ^ 64 := by omega
    have hNW8 : (sa + 8).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h8]; omega
    have hNW16 : (sa + 16).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h16]; omega
    have hSaSb : sb.readU64 sa = mktKeyPtr := by
      have d8 : spansDisjoint sa 8 (sa + 8) 8 := by unfold spansDisjoint; rw [u64_add_toNat_noWrap (by omega), h8]; left; omega
      have d16 : spansDisjoint sa 8 (sa + 16) 8 := by unfold spansDisjoint; rw [u64_add_toNat_noWrap (by omega), h16, h8]; left; omega
      rw [hW16, readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU64_outside_span _ _ x _ hNW16 (not_inSpan_of_spansDisjoint d16.symm hx),
          hW8, readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU64_outside_span _ _ x _ hNW8 (not_inSpan_of_spansDisjoint d8.symm hx), hSaEq]
    have hModeSb : sb.readU8 (sa + 8) = m.toUInt8 := by
      have hNot16 : ¬ inSpan (sa + 16) 8 (sa + 8) := by unfold inSpan; rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), h8, h16]; omega
      change sb.mem (sa + 8) = m.toUInt8
      rw [hW16, mem_writeU64_outside_span _ _ _ q hNW16 hNot16, hW8]; exact readU8_writeU64_same_w _ _ _ hNW8
    have hMkSb : readPubkey sb (sb.readU64 sa) = mktK := by
      rw [hSaSb, ← hMkSt]; exact readPubkey_eq_of_memEqRange hMkNW fun x hx => hAst x (by unfold inSpan at hx; dsimp only [mktKeyPtr] at hx; rw [h32] at hx; omega)
    have hSpSb : StackRoom sb (tradeCoreStackNeed (sb.readU8 (sa + 8))) := by
      rw [hModeSb]; unfold StackRoom at hSpSt ⊢; have : sb.stackSp = st.stackSp := by rw [hW16, hW8]; rfl
      rw [this]; exact hSpSt
    have hMidSb : sb.readU64 (mData + MktOff.marketId) = mid := by
      rw [← hMidSt]; exact readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hAst x (by have hS := (hm.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) hx).1; have := hm.1; omega)
    have hSpEq : sb.stackSp = st.stackSp := by rw [hW16, hW8]; rfl
    have hCfTC : CallerFramePres (tradeCoreStackNeed m.toUInt8) sb sa' := by
      rcases hOrd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h := cf_tradeCore hd hm hfB hfS hSpSb hTC; rwa [hModeSb] at h
      · have h := cf_tradeCore hd hm hfS hfB hSpSb hTC; rwa [hModeSb] at h
    have hSaEnd : sa'.readU64 sa = mktKeyPtr := by
      rw [← hSaSb]; exact hCfTC.readU64_eq (by rw [hSpEq]; exact hSpLe) (by omega)
    have hStEnd : StackStep st sa' (tradeCoreStackNeed m.toUInt8) :=
      ⟨by have := hCfTC.1.1; rw [hSpEq] at this; exact this, by have := hCfTC.1.2; rw [hSpEq] at this; exact this⟩
    have hTCRes : SvmMktStep dData mData mktK (sb.readU64 (mData + MktOff.marketId)) [fBuyer, fSeller] sb sa' ∧
        readPubkey sa' (sb.readU64 sa) = mktK ∧ sa'.readU64 (mData + MktOff.marketId) = sb.readU64 (mData + MktOff.marketId) := by
      rcases hOrd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ⟨hK, _, hMk', hMd'⟩ := tradeCore_step mktK hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSpSb (hKsb.zClean _ (by simp)) (hKsb.zClean _ (by simp))
          hMkSb (by rw [hSaSb]; exact hMkNW) (by rw [hSaSb]; exact hMkHi) (by rw [hSaSb]; exact hMkDisj) hTC
        exact ⟨hK, hMk', hMd'⟩
      · have ⟨hK, _, hMk', hMd'⟩ := tradeCore_step mktK hd hm hfS hfB hDM hDFS hDFB hMFS hMFB hBS.symm hSpSb (hKsb.zClean _ (by simp)) (hKsb.zClean _ (by simp))
          hMkSb (by rw [hSaSb]; exact hMkNW) (by rw [hSaSb]; exact hMkHi)
          (by rw [hSaSb]; exact ⟨hMkDisj.1, hMkDisj.2.1, hMkDisj.2.2.2, hMkDisj.2.2.1⟩) hTC
        exact ⟨hK.swap2, hMk', hMd'⟩
    have hKRes := hKsb.trans (by rw [hMidSb] at hTCRes; exact hTCRes.1)
    have hMkEnd : readPubkey sa' mktKeyPtr = mktK := by have h := hTCRes.2.1; rw [hSaSb] at h; exact h
    exact ⟨hKRes, Nat.le_trans hCfTC.1.2 (by rw [hSpEq]; exact hSpLe), hSaEnd, by rw [hTCRes.2.2, hMidSb], hMkEnd, hStEnd⟩
  have hMk3 : readPubkey s3 mktKeyPtr = mktK := by
    dsimp only [mktKeyPtr]; rw [← hMkPtr]; exact readPubkey_eq_of_memEqRange hMkNW fun x hx => hA03 x (by unfold inSpan at hx; rw [h32] at hx; omega)
  have hPh3 : ∀ (rem2 : UInt64) (st : SvmState),
      SvmMktStep dData mData mktK mid [fBuyer, fSeller] s st →
      st.stackSp.toNat ≤ sa.toNat → st.readU64 sa = mktKeyPtr →
      st.readU64 (mData + MktOff.marketId) = mid → readPubkey st mktKeyPtr = mktK →
      StackRoom st 736 →
      (if rem2 > 0 then storeU64 sa 8 0 >>= fun _ => storeU64 sa 16 rem2 >>= fun _ => Program.tradeCore dData mData fBuyer fSeller sa else pure ()) st = .ok () s' →
      SvmMktStep dData mData mktK mid [fBuyer, fSeller] s s' := fun rem2 st hKst hSpLe hSaEq hMidSt hMkSt hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZ
    · exact (hRunTC (Or.inl ⟨rfl, rfl⟩) hKst hSpLe hSaEq hMidSt hMkSt (by change StackRoom st 736; exact hSpSt) hPos).1
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact hKst
  have hPh2 : ∀ (rem1 : UInt64) (st : SvmState),
      SvmMktStep dData mData mktK mid [fBuyer, fSeller] s st →
      st.stackSp.toNat ≤ sa.toNat → st.readU64 sa = mktKeyPtr →
      st.readU64 (mData + MktOff.marketId) = mid → readPubkey st mktKeyPtr = mktK →
      StackRoom st 1456 →
      (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
        let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 sa 8 2
          storeU64 sa 16 (if rem1 < remS then rem1 else remS)
          Program.tradeCore dData mData fSeller fBuyer sa
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
            storeU64 sa 8 0; storeU64 sa 16 (rem1 - (if rem1 < remS then rem1 else remS)); Program.tradeCore dData mData fBuyer fSeller sa
          else pure ()
        else if remB > 0 then do
          storeU64 sa 8 3
          storeU64 sa 16 (if rem1 < remB then rem1 else remB)
          Program.tradeCore dData mData fBuyer fSeller sa
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
            storeU64 sa 8 0; storeU64 sa 16 (rem1 - (if rem1 < remB then rem1 else remB)); Program.tradeCore dData mData fBuyer fSeller sa
          else pure ()
        else if rem1 > 0 then do
          storeU64 sa 8 0; storeU64 sa 16 rem1; Program.tradeCore dData mData fBuyer fSeller sa
        else pure ()
      else if rem1 > 0 then do
        storeU64 sa 8 0; storeU64 sa 16 rem1; Program.tradeCore dData mData fBuyer fSeller sa
      else pure ()) st = .ok () s' →
      SvmMktStep dData mData mktK mid [fBuyer, fSeller] s s' := fun rem1 st hKst hSpLe hSaEq hMidSt hMkSt hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZ
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨remS, sta, hRS, hPos⟩
      have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sta (hSpSt.mono (by omega)) hRS
      have hCfa := cf_legCloseCapU64_w (hSpSt.mono (by omega)) hRS
      have hSpa : StackRoom sta 1448 := hSta.room_after (need := 1448) hSpSt
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨remB, stb, hRB, hPos⟩
      have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sta stb (hSpa.mono (by omega)) hRB
      have hCfb := cf_legCloseCapU64_w (hSpa.mono (by omega)) hRB
      have hSpb : StackRoom stb 1440 := hStb.room_after (need := 1440) hSpa
      have hAab := hAa.trans hAb; have hCfab := hCfa.trans hCfb
      have hKstb := hKst.trans (SvmMktStep.of_accMem mktK mid hd hm hPB (fun f hf' => hKst.zClean f hf') hAab)
      have hSaB : stb.readU64 sa = mktKeyPtr := by rw [← hSaEq]; exact hCfab.readU64_eq hSpLe (by omega)
      have hMidB : stb.readU64 (mData + MktOff.marketId) = mid := by
        rw [← hMidSt]; exact readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
          hAab x (by have hS := (hm.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) hx).1; have := hm.1; omega)
      have hMkB : readPubkey stb mktKeyPtr = mktK := by
        rw [← hMkSt]; exact readPubkey_eq_of_memEqRange hMkNW fun x hx => hAab x (by unfold inSpan at hx; dsimp only [mktKeyPtr] at hx; rw [h32] at hx; omega)
      have hSpLeB : stb.stackSp.toNat ≤ sa.toNat := Nat.le_trans hStb.2 (Nat.le_trans hSta.2 hSpLe)
      rcases ite_sol_cases hPos with hS | hNotS
      · rcases (bind_ok_iff ..).mp hS with ⟨_, sc, hW1, hS⟩; rcases (bind_ok_iff ..).mp hS with ⟨_, sd, hW2, hS⟩
        rcases (bind_ok_iff ..).mp hS with ⟨_, se, hTC, hTail⟩
        have hTCCall : (storeU64 sa 8 2 >>= fun _ => storeU64 sa 16 (if rem1 < remS then rem1 else remS) >>= fun _ => Program.tradeCore dData mData fSeller fBuyer sa) stb = .ok () se :=
          (bind_ok_iff ..).mpr ⟨(), sc, hW1, (bind_ok_iff ..).mpr ⟨(), sd, hW2, hTC⟩⟩
        have ⟨hK1, hLe1, hSa1, hMd1, hMk1, hSt1'⟩ := hRunTC (Or.inr ⟨rfl, rfl⟩) hKstb hSpLeB hSaB hMidB hMkB
          (by change StackRoom stb 704; exact hSpb.mono (by omega)) hTCCall
        exact hPh3 _ se hK1 hLe1 hSa1 hMd1 hMk1 (hSt1'.room_after (need := 736) hSpb) hTail
      · rcases ite_sol_cases hNotS with hB | hSkip
        · rcases (bind_ok_iff ..).mp hB with ⟨_, sc, hW1, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, sd, hW2, hB⟩
          rcases (bind_ok_iff ..).mp hB with ⟨_, se, hTC, hTail⟩
          have hTCCall : (storeU64 sa 8 3 >>= fun _ => storeU64 sa 16 (if rem1 < remB then rem1 else remB) >>= fun _ => Program.tradeCore dData mData fBuyer fSeller sa) stb = .ok () se :=
            (bind_ok_iff ..).mpr ⟨(), sc, hW1, (bind_ok_iff ..).mpr ⟨(), sd, hW2, hTC⟩⟩
          have ⟨hK1, hLe1, hSa1, hMd1, hMk1, hSt1'⟩ := hRunTC (Or.inl ⟨rfl, rfl⟩) hKstb hSpLeB hSaB hMidB hMkB
            (by change StackRoom stb 704; exact hSpb.mono (by omega)) hTCCall
          exact hPh3 _ se hK1 hLe1 hSa1 hMd1 hMk1 (hSt1'.room_after (need := 736) hSpb) hTail
        · exact hPh3 rem1 stb hKstb hSpLeB hSaB hMidB hMkB (hSpb.mono (by omega)) hSkip
    · exact hPh3 rem1 st hKst hSpLe hSaEq hMidSt hMkSt (hSpSt.mono (by omega)) hZ
  rcases ite_sol_cases hok with hBth | hNoBth
  · rcases (bind_ok_iff ..).mp hBth with ⟨_, s4a, hW1, hBth⟩; rw [storeU64_ok_iff] at hW1
    rcases (bind_ok_iff ..).mp hBth with ⟨_, s4b, hW2, hBth⟩; rw [storeU8_ok_iff] at hW2
    rcases (bind_ok_iff ..).mp hBth with ⟨_, s4c, hW3', hBth⟩; rw [storeU64_ok_iff] at hW3'
    rcases (bind_ok_iff ..).mp hBth with ⟨_, s4, hTC, hRest⟩
    have hA1' : AccMemUnchanged s3 s4a := by rw [hW1]; exact hStMem 8 1 _ (by decide)
    have hA2' : AccMemUnchanged s4a s4b := by rw [hW2]; exact hStMem8 9 _ _ (by decide)
    have hA3' : AccMemUnchanged s4b s4c := by rw [hW3']; exact hStMem 16 _ _ (by decide)
    have hA34 : AccMemUnchanged s3 s4c := (hA1'.trans hA2').trans hA3'
    have hK3c := hK03.trans (SvmMktStep.of_accMem mktK mid hd hm hPB (fun f hf' => hK03.zClean f hf') hA34)
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hNW8 : (sa + 8).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h8]; omega
    have hNW16 : (sa + 16).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega), h16]; omega
    have hNW0 : sa.toNat + 8 ≤ 2 ^ 64 := by omega
    have hSa4c : s4c.readU64 sa = mktKeyPtr := by
      have d8 : spansDisjoint sa 8 (sa + 8) 8 := by unfold spansDisjoint; rw [u64_add_toNat_noWrap (by omega), h8]; left; omega
      have d16 : spansDisjoint sa 8 (sa + 16) 8 := by unfold spansDisjoint; rw [u64_add_toNat_noWrap (by omega), h16, h8]; left; omega
      have hnotin9 : ∀ x, inSpan sa 8 x → x ≠ sa + 9 := by
        intro x hx e; unfold inSpan at hx; rw [e, u64_add_toNat_noWrap (by omega), h9, h8] at hx; omega
      rw [hW3', readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU64_outside_span _ _ x _ hNW16 (not_inSpan_of_spansDisjoint d16.symm hx),
          hW2, readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU8_ne _ _ x _ (hnotin9 x hx),
          hW1, readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU64_outside_span _ _ x _ hNW8 (not_inSpan_of_spansDisjoint d8.symm hx), hSa0_3]
    have hMode1 : s4c.readU8 (sa + 8) = 1 := by
      have hNot16 : ¬ inSpan (sa + 16) 8 (sa + 8) := by unfold inSpan; rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), h8, h16]; omega
      have hNe9 : sa + 8 ≠ sa + 9 := fun e => by have := congrArg UInt64.toNat e; rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), h8, h9] at this; omega
      change s4c.mem (sa + 8) = 1
      rw [hW3', mem_writeU64_outside_span _ _ _ _ hNW16 hNot16, hW2, mem_writeU8_ne _ _ _ _ hNe9, hW1]
      exact readU8_writeU64_same_w _ _ _ hNW8
    have hSpEq4c : s4c.stackSp = s3.stackSp := by rw [hW3', hW2, hW1]; rfl
    have hSp4c : StackRoom s4c (tradeCoreStackNeed (s4c.readU8 (sa + 8))) := by
      rw [hMode1]; unfold StackRoom at hSp3 ⊢; rw [hSpEq4c]; exact ⟨by change 704 ≤ _; omega, by have := hSp3.2; omega⟩
    have hMid4c : s4c.readU64 (mData + MktOff.marketId) = mid := by
      rw [← hMid3]; exact readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hA34 x (by have hS := (hm.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) hx).1; have := hm.1; omega)
    have hMk4c : readPubkey s4c (s4c.readU64 sa) = mktK := by
      rw [hSa4c, ← hMk3]; exact readPubkey_eq_of_memEqRange hMkNW fun x hx => hA34 x (by unfold inSpan at hx; dsimp only [mktKeyPtr] at hx; rw [h32] at hx; omega)
    have hCfTC := cf_tradeCore hd hm hfS hfB hSp4c hTC
    have hNeed1 : tradeCoreStackNeed (s4c.readU8 (sa + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hMode1]; rfl
    rw [hNeed1] at hCfTC
    have ⟨hK4, _, hMk4', hMd4'⟩ := tradeCore_step mktK hd hm hfS hfB hDM hDFS hDFB hMFS hMFB hBS.symm hSp4c
      (hK3c.zClean _ (by simp)) (hK3c.zClean _ (by simp)) hMk4c (by rw [hSa4c]; exact hMkNW) (by rw [hSa4c]; exact hMkHi)
      (by rw [hSa4c]; exact ⟨hMkDisj.1, hMkDisj.2.1, hMkDisj.2.2.2, hMkDisj.2.2.1⟩) hTC
    have hK04 := hK3c.trans (by rw [hMid4c] at hK4; exact hK4.swap2)
    have hSa4 : s4.readU64 sa = mktKeyPtr := by rw [← hSa4c]; exact hCfTC.readU64_eq (by rw [hSpEq4c]; exact hSaSp3) (by omega)
    have hMk4 : readPubkey s4 mktKeyPtr = mktK := by rwa [hSa4c] at hMk4'
    have hSp4 : StackRoom s4 1472 := hCfTC.1.room_after (need := 1472) (by unfold StackRoom at hSp3 ⊢; rw [hSpEq4c]; exact hSp3)
    exact hPh2 _ s4 hK04 (Nat.le_trans hCfTC.1.2 (by rw [hSpEq4c]; exact hSaSp3)) hSa4 (by rw [hMd4', hMid4c]) hMk4 (hSp4.mono (by omega)) hRest
  · exact hPh2 _ s3 hK03 hSaSp3 hSa0_3 hMid3 hMk3 (hSp3.mono (by omega)) hNoBth

private theorem tradeCore_hdr_disj {dData mData fLData fSData : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size) (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) :
    (∀ x, inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.status) 1 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x →
      ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fLData + 0) 4 x ∨ inSpan (fLData + PflOff.dex) 32 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fSData + 0) 4 x ∨ inSpan (fSData + PflOff.dex) 32 x → ¬ TradeCoreFootprint dData mData fLData fSData x) := by
  have djD : ∀ x, (inSpan (dData + 0) 4 x ∨ inSpan (dData + DexOff.nextMarketId) 8 x) →
      ∀ {o : UInt64}, o.toNat + 8 ≤ DexOff.size.toNat → 80 ≤ o.toNat → ¬ inSpan (dData + o) 8 x := fun x hx o ho hb h =>
    hx.elim (fun h1 => spanValid_field_disj hd (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h1 h)
      (fun h2 => spanValid_field_disj hd (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : DexOff.nextMarketId.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h2 h)
  have djM : ∀ x, (inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.status) 1 x ∨ inSpan (mData + MktOff.dex) 32 x ∨ inSpan (mData + MktOff.marketId) 8 x) →
      ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat → 48 ≤ o.toNat → ¬ inSpan (mData + o) 8 x := fun x hx o ho hb h =>
    hx.elim (fun h1 => spanValid_field_disj hm (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h1 h) <| fun hx =>
    hx.elim (fun h2 => spanValid_field_disj hm (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.status.toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h2 h) <| fun hx =>
    hx.elim (fun h3 => spanValid_field_disj hm (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.dex.toNat = 16 := rfl; have : (32 : UInt64).toNat = 32 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h3 h)
      (fun h4 => spanValid_field_disj hm (by decide) ho (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.marketId.toNat = 8 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h4 h)
  have mSub : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat → ∀ {x}, inSpan (mData + o) 8 x → inSpan mData MktOff.size x := fun ho _ h => hm.inSpan_sub ho h
  have dSub : ∀ {o : UInt64}, o.toNat + 8 ≤ DexOff.size.toNat → ∀ {x}, inSpan (dData + o) 8 x → inSpan dData DexOff.size x := fun ho _ h => hd.inSpan_sub ho h
  refine ⟨fun x hx hT => ?_, fun x hx hT => ?_, fun x hx hT => ?_, fun x hx hT => ?_⟩
  · have hxD : inSpan dData DexOff.size x := hx.elim (hd.inSpan_sub (by decide)) (hd.inSpan_sub (by decide))
    rcases hT with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact djD x hx (by decide) (by decide) h
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact djD x hx (by decide) (by decide) h
    · exact djD x hx (by decide) (by decide) h
    · exact djD x hx (by decide) (by decide) h
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDM hxD (mSub (by decide) h)
    · exact spansDisjoint_elim' hDFL hxD (h.subset_pfl hfL)
    · exact spansDisjoint_elim' hDFS hxD (h.subset_pfl hfS)
  · have hxM : inSpan mData MktOff.size x := hx.elim (hm.inSpan_sub (by decide)) fun hx =>
      hx.elim (hm.inSpan_sub (w := 1) (by decide)) fun hx => hx.elim (hm.inSpan_sub (by decide)) (hm.inSpan_sub (by decide))
    rcases hT with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact spansDisjoint_elim' hDM (dSub (by decide) h) hxM
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact spansDisjoint_elim' hDM (dSub (by decide) h) hxM
    · exact spansDisjoint_elim' hDM (dSub (by decide) h) hxM
    · exact spansDisjoint_elim' hDM (dSub (by decide) h) hxM
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact djM x hx (by decide) (by decide) h
    · exact spansDisjoint_elim' hMFL hxM (h.subset_pfl hfL)
    · exact spansDisjoint_elim' hMFS hxM (h.subset_pfl hfS)
  · have hxL : inSpan fLData PflOff.size x := hx.elim (hfL.inSpan_sub (by decide)) (hfL.inSpan_sub (by decide))
    rcases hT with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact spansDisjoint_elim' hDFL (dSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hDFL (dSub (by decide) h) hxL
    · exact spansDisjoint_elim' hDFL (dSub (by decide) h) hxL
    · exact spansDisjoint_elim' hDFL (dSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact spansDisjoint_elim' hMFL (mSub (by decide) h) hxL
    · exact pflMut_hdr_disj hfL x hx h
    · exact spansDisjoint_elim' hLS hxL (h.subset_pfl hfS)
  · have hxS : inSpan fSData PflOff.size x := hx.elim (hfS.inSpan_sub (by decide)) (hfS.inSpan_sub (by decide))
    rcases hT with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact spansDisjoint_elim' hDFS (dSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hDFS (dSub (by decide) h) hxS
    · exact spansDisjoint_elim' hDFS (dSub (by decide) h) hxS
    · exact spansDisjoint_elim' hDFS (dSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hMFS (mSub (by decide) h) hxS
    · exact spansDisjoint_elim' hLS (h.subset_pfl hfL) hxS
    · exact pflMut_hdr_disj hfS x hx h

theorem op11_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    (hRun : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleTrade at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ixSl, progId⟩, _, hP, hRun⟩
  obtain ⟨rfl, hLen6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse6_ok hP
  have hMLen : 6 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact hLen6
  obtain ⟨h0, h1, h2, h3, h4⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd2, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd3, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hNd4, hRun⟩
  have hnd0 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hNd0).1
  have hnd1 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hNd1).1
  have hnd2 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hNd2).1
  have hnd3 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h3) ((prog_requireNonDup_ok_iff ..).mp hNd3).1
  have hnd4 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h4) ((prog_requireNonDup_ok_iff ..).mp hNd4).1
  rcases (bind_ok_iff ..).mp hRun with ⟨ownerS, sRes, hRes, hRun⟩
  obtain ⟨rfl, _, _, _, _, _, _⟩ := resolveDup_txAccSpecs_ok hB rfl (by omega) h3 hRes
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW2, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW4, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC2, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC4, hRun⟩
  obtain ⟨dPre, hDGet, hDOwn, hDSz, hDMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hC0
  obtain ⟨mPre, hMGet, hMOwn, hMSz, hMMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hC1
  obtain ⟨fLPre, hLGet, hLOwn, hLSz, hLMag, hfLSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h2 hnd2 (by decide) hC2
  obtain ⟨fSPre, hSGet, hSOwn, hSSz, hSMag, hfSSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h4 hnd4 (by decide) hC4
  have hLiveD : isLiveDexAcct df.percProgId dPre := ⟨hDOwn, hDSz, hDMag⟩
  have hLiveM : isLiveMktAcct df.percProgId mPre := ⟨hMOwn, hMSz, hMMag⟩
  have hLiveL : isLivePflAcct df.percProgId fLPre := ⟨hLOwn, hLSz, hLMag⟩
  have hLiveS : isLivePflAcct df.percProgId fSPre := ⟨hSOwn, hSSz, hSMag⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqL, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqS, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key; let k4 := (metas[4]'h4).key
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hOrD : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hDGet]
  have hOrM : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hMGet]
  have hOrL : c.acctOrEmpty k2 = fLPre := by unfold Chain.acctOrEmpty; rw [hLGet]
  have hOrS : c.acctOrEmpty k4 = fSPre := by unfold Chain.acctOrEmpty; rw [hSGet]
  have hDexM : acctMktDex mPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOrM, hMSz]; decide)
    rw [hOrM] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqM).1).symm.trans hI0.2.2.2.1)
  have hDexL : acctPflDex fLPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 (off := PflOff.dex.toNat) (by rw [hOrL, hLSz]; decide)
    rw [hOrL] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqL).1).symm.trans hI0.2.2.2.1)
  have hDexS : acctPflDex fSPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h4 hnd4 (off := PflOff.dex.toNat) (by rw [hOrS, hSSz]; decide)
    rw [hOrS] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqS).1).symm.trans hI0.2.2.2.1)
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hW2).1
  have hWrt4 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h4 hnd4 ((prog_requireWritable_ok_iff ..).mp hW4).1
  have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU64_ok hRun
  rcases do_if_val_jp_ok hRun with ⟨_, sEP, hEP, hRun⟩
  have hEPEq : sEP = sPre := by split at hEP; rw [loadU64_ok_iff] at hEP; exact hEP.2; rw [pure_ok_iff] at hEP; exact hEP.2
  subst sEP
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨nAccs, sN, hN, hRun⟩
  have rflN : sN = sPre := PureM.numAccounts ACC_MEM_LO _ _ _ hN
  subst sN
  rcases do_if_val_jp_ok hRun with ⟨trailStart, sTr, hTr, hRun⟩
  have rflTr : sTr = sPre := by
    rcases ite_sol_cases hTr with hT | hF
    · exact PureM.nextCursor _ _ _ _ hT
    · exact (pure_ok_iff ..).mp hF |>.2
  subst sTr
  rcases (bind_ok_iff ..).mp hRun with ⟨mktArr, sa1, hA1, hRun⟩; rw [stackAlloc_ok_iff] at hA1; rcases hA1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa2, hW1a, hRun⟩; rw [storeU64_ok_iff] at hW1a; subst sa2
  rcases (bind_ok_iff ..).mp hRun with ⟨freshCtx, sa3, hA2, hRun⟩; rw [stackAlloc_ok_iff] at hA2; rcases hA2 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa4, hW2a, hRun⟩; rw [storeU64_ok_iff] at hW2a; subst sa4
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa5, hW3a, hRun⟩; rw [storeU64_ok_iff] at hW3a; subst sa5
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa6, hW4a, hRun⟩; rw [storeU64_ok_iff] at hW4a; subst sa6
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa7, hW5a, hRun⟩; rw [storeU64_ok_iff] at hW5a; subst sa7
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa8, hW6a, hRun⟩; rw [storeU64_ok_iff] at hW6a; subst sa8
  rcases (bind_ok_iff ..).mp hRun with ⟨args, sa9, hA3, hRun⟩; rw [stackAlloc_ok_iff] at hA3; rcases hA3 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa10, hW1b, hRun⟩; rw [storeU64_ok_iff] at hW1b; subst sa10
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa11, hW2b, hRun⟩; rw [storeU64_ok_iff] at hW2b; subst sa11
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa12, hW3b, hRun⟩; rw [storeU8_ok_iff] at hW3b; subst sa12
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa13, hW4b, hRun⟩; rw [storeU64_ok_iff] at hW4b; subst sa13
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa14, hW5b, hRun⟩; rw [storeU64_ok_iff] at hW5b; subst sa14
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s0, hW6b, hRun⟩; rw [storeU64_ok_iff] at hW6b
  have hPreSp : sPre.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hAl8 : ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
  have hAl40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hS0Sp : s0.stackSp = STACK_MEM_HI - 8 - 40 - 40 := by
    rw [hW6b]; simp only [writeU64_stackSp, writeU8_stackSp, hPreSp, hAl8, hAl40]
  have hSp0 : StackRoom s0 2240 := ⟨by rw [hS0Sp]; decide, by rw [hS0Sp]; decide⟩
  have hStkLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hS0Acc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = sPre.mem x := fun x hx => by
    have hWrSt64 : ∀ (p : UInt64) (v : UInt64) (st : SvmState), p.toNat + 8 ≤ STACK_MEM_HI.toNat →
        (st.writeU64 p v).mem x = st.mem x := fun p v st hp => by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      have : (8 : UInt64).toNat = 8 := rfl
      exact mem_writeU64_outside_span _ _ x _ (by omega) fun hin => by unfold inSpan at hin; omega
    have hWrSt8 : ∀ (p : UInt64) (v : UInt8) (st : SvmState), p.toNat < STACK_MEM_HI.toNat →
        (st.writeU8 p v).mem x = st.mem x := fun p v st hp =>
      mem_writeU8_ne _ _ x _ (fun e => by subst e; omega)
    rw [hW6b]; simp only [writeU64_stackSp, hPreSp, hAl8, hAl40]
    rw [hWrSt64 _ _ _ (by decide), hWrSt64 _ _ _ (by decide), hWrSt64 _ _ _ (by decide),
        hWrSt8 _ _ _ (by decide), hWrSt64 _ _ _ (by decide), hWrSt64 _ _ _ (by decide),
        hWrSt64 _ _ _ (by decide), hWrSt64 _ _ _ (by decide), hWrSt64 _ _ _ (by decide),
        hWrSt64 _ _ _ (by decide), hWrSt64 _ _ _ (by decide), hWrSt64 _ _ _ (by decide)]
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)
  have hdV : DexPtrValid dData := ⟨hdSpan.1, hdSpan.2⟩; have hmV : MktPtrValid mData := ⟨hmSpan.1, hmSpan.2⟩
  have hfLV : PflPtrValid fLData := ⟨hfLSpan.1, hfLSpan.2⟩; have hfSV : PflPtrValid fSData := ⟨hfSSpan.1, hfSSpan.2⟩
  have hSz0 : (c.acctOrEmpty k0).data.size = 136 := by rw [hOrD, hDSz]; rfl
  have hSz1 : (c.acctOrEmpty k1).data.size = 464 := by rw [hOrM, hMSz]; rfl
  have hSz2 : (c.acctOrEmpty k2).data.size = 976 := by rw [hOrL, hLSz]; rfl
  have hSz4 : (c.acctOrEmpty k4).data.size = 976 := by rw [hOrS, hSSz]; rfl
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size) (by rw [hSz0]; decide) (by rw [hSz1]; decide)
  have hDisjDL := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size) (by rw [hSz0]; decide) (by rw [hSz2]; decide)
  have hDisjDS := txSlot_disj_data_any df.percProgId hB h0 h4 (by decide) hnd0 hnd4 (li := DexOff.size) (lj := PflOff.size) (by rw [hSz0]; decide) (by rw [hSz4]; decide)
  have hDisjML := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size) (by rw [hSz1]; decide) (by rw [hSz2]; decide)
  have hDisjMS := txSlot_disj_data_any df.percProgId hB h1 h4 (by decide) hnd1 hnd4 (li := MktOff.size) (lj := PflOff.size) (by rw [hSz1]; decide) (by rw [hSz4]; decide)
  have hDisjLS := txSlot_disj_data_any df.percProgId hB h2 h4 (by decide) hnd2 hnd4 (li := PflOff.size) (lj := PflOff.size) (by rw [hSz2]; decide) (by rw [hSz4]; decide)
  have hAgree0 : (∀ x, inSpan dData DexOff.size x → s0.mem x = sPre.mem x) ∧
      (∀ x, inSpan mData MktOff.size x → s0.mem x = sPre.mem x) ∧
      (∀ x, inSpan fLData PflOff.size x → s0.mem x = sPre.mem x) ∧
      (∀ x, inSpan fSData PflOff.size x → s0.mem x = sPre.mem x) :=
    ⟨fun x hx => hS0Acc x (Nat.le_trans hdV.1 hx.1),
     fun x hx => hS0Acc x (Nat.le_trans hmV.1 hx.1),
     fun x hx => hS0Acc x (Nat.le_trans hfLV.1 hx.1),
     fun x hx => hS0Acc x (Nat.le_trans hfSV.1 hx.1)⟩
  let argsPtr := (sPre.stackSp - 8 - 40 - 40 : Ptr)
  have hArgsPtrEq : argsPtr = STACK_MEM_HI - 8 - 40 - 40 := by simp [argsPtr, hPreSp]
  have hArgsV : argsPtr.toNat + 40 ≤ STACK_MEM_HI.toNat := by simp [argsPtr, hPreSp]; decide
  have hArgs0 : s0.readU64 argsPtr = AccountView.keyPtr (accPtr ACC_MEM_LO specs 1) := by
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hNW0 : argsPtr.toNat + 8 ≤ 2 ^ 64 := by omega
    have hNotIn : ∀ (o : UInt64) (_ho1 : 8 ≤ o.toNat) (ho2 : o.toNat + 8 ≤ 40),
        ∀ x, inSpan argsPtr 8 x → ¬ inSpan (argsPtr + o) 8 x := fun o ho1 ho2 x hx hin => by
      have ha := u64_add_toNat_noWrap (a := argsPtr) (b := o) (by omega)
      unfold inSpan at hx hin; rw [ha] at hin; omega
    have hNW : ∀ (o : UInt64), o.toNat + 8 ≤ 40 → (argsPtr + o).toNat + 8 ≤ 2 ^ 64 := fun o ho => by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hN9 : ∀ x, inSpan argsPtr 8 x → x ≠ argsPtr + 9 := fun x hx e => by
      have : (9 : UInt64).toNat = 9 := rfl
      have ha := u64_add_toNat_noWrap (a := argsPtr) (b := 9) (by omega)
      unfold inSpan at hx; rw [e, ha] at hx; omega
    have hStep64 : ∀ (p v : UInt64) (st : SvmState), (∀ x, inSpan argsPtr 8 x → ¬ inSpan p 8 x) →
        p.toNat + 8 ≤ 2 ^ 64 → (st.writeU64 p v).readU64 argsPtr = st.readU64 argsPtr :=
      fun p v st hNo hpNW => readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU64_outside_span _ _ x _ hpNW (hNo x hx)
    have hStep8 : ∀ (st : SvmState) (v : UInt8), (st.writeU8 (argsPtr + 9) v).readU64 argsPtr = st.readU64 argsPtr :=
      fun st v => readU64_eq_of_memEqRange hNW0 fun x hx => mem_writeU8_ne _ _ x _ (hN9 x hx)
    rw [hW6b]; simp only [writeU64_stackSp, hPreSp, hAl8, hAl40, ← hArgsPtrEq]
    rw [hStep64 (argsPtr + 32) _ _ (hNotIn 32 (by decide) (by decide)) (hNW 32 (by decide)),
        hStep64 (argsPtr + 24) _ _ (hNotIn 24 (by decide) (by decide)) (hNW 24 (by decide)),
        hStep64 (argsPtr + 16) _ _ (hNotIn 16 (by decide) (by decide)) (hNW 16 (by decide)),
        hStep8,
        hStep64 (argsPtr + 8) _ _ (hNotIn 8 (by decide) (by decide)) (hNW 8 (by decide)),
        u64_add_0 argsPtr]
    exact SvmState.readU64_writeU64_same _ _ _
  have hMkNW : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat + 32 ≤ 2 ^ 64 := by
    have := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by dsimp only [specs]; have := hI1.2.1; omega)
    dsimp only [specs] at *; have := hI1.2.1; omega
  have hMkHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat := by
    have := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by dsimp only [specs]; have := hI1.2.1; omega)
    have := hI1.1; dsimp only [specs] at *; omega
  have hMkPtr : readPubkey s0 (s0.readU64 argsPtr) = k1 := by
    rw [hArgs0]
    exact (readPubkey_eq_of_memEqRange hMkNW fun x hx => hS0Acc x (Nat.le_trans hMkHi hx.1)).trans hI1.2.2.2.1
  have hMkDisj : spansDisjoint dData DexOff.size (s0.readU64 argsPtr) 32 ∧
      spansDisjoint mData MktOff.size (s0.readU64 argsPtr) 32 ∧
      spansDisjoint fLData PflOff.size (s0.readU64 argsPtr) 32 ∧
      spansDisjoint fSData PflOff.size (s0.readU64 argsPtr) 32 := by
    rw [hArgs0]
    have hK1 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
    have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
    have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
    have hPD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
    have hPD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; omega)
    have h01 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by decide) hnd0 hnd1
    have h12 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h2 (by decide) hnd1 hnd2
    have h14 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h4 (by decide) hnd1 hnd4
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl; have hDxSz : DexOff.size.toNat = 136 := rfl
    have hMSz' : MktOff.size.toNat = 464 := rfl; have hPSz' : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint
    dsimp only [dData, mData, fLData, fSData, k0, k1, k2, k4, specs] at hPD0 hD1 hPD2 hPD4 hSz0 hSz1 hSz2 hSz4 ⊢
    simp only [hK1, hPD0, hD1, hPD2, hPD4, hSz0, hSz1, hSz2, hSz4, hMax] at h01 h12 h14 ⊢
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hRunCore : (if (s0.readU8 (argsPtr + 8) == 4) then Program.tradeNettedCore dData mData fLData fSData argsPtr else Program.tradeCore dData mData fLData fSData argsPtr) s0 = .ok () sPost := by
    have hR8 : s0.readU8 (argsPtr + 8) = sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) := by
      have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hNW8 : (argsPtr + 8).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
      have hNW : ∀ (o : UInt64), o.toNat + 8 ≤ 40 → (argsPtr + o).toNat + 8 ≤ 2 ^ 64 := fun o ho => by rw [u64_add_toNat_noWrap (by omega)]; omega
      have hNot8 : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 40 → 9 ≤ o.toNat → ¬ inSpan (argsPtr + o) w (argsPtr + 8) := by
        intro o w ho1 ho2 hin
        have h1 := u64_add_toNat_noWrap (a := argsPtr) (b := 8) (by omega)
        have h2 := u64_add_toNat_noWrap (a := argsPtr) (b := o) (by omega)
        unfold inSpan at hin; rw [h1, h2] at hin; omega
      have hR8Step64 : ∀ (o : UInt64) (_ho1 : 9 ≤ o.toNat) (ho2 : o.toNat + 8 ≤ 40) (v : UInt64) (st : SvmState),
          (st.writeU64 (argsPtr + o) v).readU8 (argsPtr + 8) = st.readU8 (argsPtr + 8) := fun o ho1 ho2 v st =>
        mem_writeU64_outside_span _ _ _ _ (hNW o (by omega)) (hNot8 ho2 ho1)
      have hR8Step8 : ∀ (v : UInt8) (st : SvmState), (st.writeU8 (argsPtr + 9) v).readU8 (argsPtr + 8) = st.readU8 (argsPtr + 8) := fun v st =>
        mem_writeU8_ne _ _ _ _ (fun e => by
          have h1 := u64_add_toNat_noWrap (a := argsPtr) (b := 8) (by omega)
          have h2 := u64_add_toNat_noWrap (a := argsPtr) (b := 9) (by have : (9 : UInt64).toNat = 9 := rfl; omega)
          have ht := congrArg UInt64.toNat e; rw [h1, h2] at ht
          have : (9 : UInt64).toNat = 9 := rfl; omega)
      change s0.readU8 (argsPtr + 8) = _
      rw [hW6b]; simp only [writeU64_stackSp, hPreSp, hAl8, hAl40, ← hArgsPtrEq]
      rw [hR8Step64 32 (by decide) (by decide), hR8Step64 24 (by decide) (by decide),
          hR8Step64 16 (by decide) (by decide), hR8Step8, readU8_writeU64_same_w _ _ _ hNW8]
      exact UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (UInt8.toNat_lt _)])
    have hModeEq : (s0.readU8 (argsPtr + 8) == 4) = ((sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)) == 4) := by rw [hR8]
    rw [hModeEq]; exact hRun
  have hCorePost : TradeCoreCorePost dData mData fLData fSData (if s0.readU8 (argsPtr + 8) == 4 then 2232 else tradeCoreStackNeed (s0.readU8 (argsPtr + 8))) s0 sPost := by
    by_cases hM4 : (s0.readU8 (argsPtr + 8) == 4) = true
    · simp only [hM4, ↓reduceIte] at hRunCore ⊢
      exact kernel_tradeNettedCore_core_spec dData mData fLData fSData argsPtr s0 sPost hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hSp0.mono (by decide)) hRunCore
    · simp only [hM4, Bool.false_eq_true, ↓reduceIte] at hRunCore ⊢
      have hSpTC : StackRoom s0 (tradeCoreStackNeed (s0.readU8 (argsPtr + 8))) := hSp0.mono (by unfold tradeCoreStackNeed; split <;> omega)
      exact kernel_tradeCore_core_spec dData mData fLData fSData argsPtr s0 sPost hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS hSpTC hRunCore
  have hStep0 : k0 = df.dexKey → SvmMktStep dData mData k1 (s0.readU64 (mData + MktOff.marketId)) [fLData, fSData] s0 sPost := fun hEq => by
    have hZL := (svm_pfl_pre_bridge hB h2 hnd2 hLGet hLSz hAgree0.2.2.1).2.2.2.2.1 (hInv.2.2.2.2.1 k2 fLPre hLGet hLiveL (hDexL.trans hEq)).2.1
    have hZS := (svm_pfl_pre_bridge hB h4 hnd4 hSGet hSSz hAgree0.2.2.2).2.2.2.2.1 (hInv.2.2.2.2.1 k4 fSPre hSGet hLiveS (hDexS.trans hEq)).2.1
    by_cases hM4 : (s0.readU8 (argsPtr + 8) == 4) = true
    · simp only [hM4, ↓reduceIte] at hRunCore
      exact (tradeNettedCore_step k1 hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hSp0.mono (by decide)) hZL hZS hMkPtr (hArgs0 ▸ hMkNW) (hArgs0 ▸ hMkHi) (hArgs0 ▸ hMkDisj) hRunCore).1
    · simp only [hM4, Bool.false_eq_true, ↓reduceIte] at hRunCore
      have hSpTC : StackRoom s0 (tradeCoreStackNeed (s0.readU8 (argsPtr + 8))) := hSp0.mono (by unfold tradeCoreStackNeed; split <;> omega)
      exact (tradeCore_step k1 hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS hSpTC hZL hZS hMkPtr (hArgs0 ▸ hMkNW) (hArgs0 ▸ hMkHi) (hArgs0 ▸ hMkDisj) hRunCore).1
  have hMemC : memEqOutside sPost.mem sPre.mem (MemStackOr fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fLData PflOff.size x ∨ inSpan fSData PflOff.size x) := fun x hx => by
    have hNSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hNTC : ¬ MemStackOr (TradeCoreFootprint dData mData fLData fSData) x := fun hr =>
      hr.elim hNSt fun h => by
        rcases tradeCoreFootprint_sub_accts hdV hmV hfLV hfSV h with h | h | h | h
        · exact hx (Or.inr (Or.inl h))
        · exact hx (Or.inr (Or.inr (Or.inl h)))
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rw [hCorePost.memOut x hNTC, hS0Acc x (by omega)]
  have hDisjTC := tradeCore_hdr_disj hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
  have hDPre0 : s0.readU32 (dData + 0) = MAGIC_DEX ∧ s0.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre := by
    refine ⟨(readU32_eq_of_memEqRange (hdV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgree0.1 x (hdV.inSpan_sub (by decide) hx)).trans ?_,
            (readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1 fun x hx => hAgree0.1 x (hdV.inSpan_sub (by decide) hx)).trans ?_⟩
    · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h0 hnd0 hDGet 0 (by rw [hDSz]; decide)).trans hDMag
    · unfold acctDexNextMarketId; exact serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h0 hnd0 hDGet DexOff.nextMarketId (by rw [hDSz]; decide)
  have hMPre0 : s0.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey s0 (mData + MktOff.dex) = k0 := by
    refine ⟨(readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgree0.2.1 x (hmV.inSpan_sub (by decide) hx)).trans ?_,
            (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx => hAgree0.2.1 x (hmV.inSpan_sub (by decide) hx)).trans ?_⟩
    · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h1 hnd1 hMGet 0 (by rw [hMSz]; decide)).trans hMMag
    · rw [← hDexM]; unfold acctMktDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.dex (by rw [hMSz]; decide)
  have hLPre0 : s0.readU32 (fLData + 0) = MAGIC_PORTFOLIO ∧ readPubkey s0 (fLData + PflOff.dex) = k0 := by
    refine ⟨(readU32_eq_of_memEqRange (hfLV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgree0.2.2.1 x (hfLV.inSpan_sub (by decide) hx)).trans ?_,
            (readPubkey_eq_of_memEqRange (hfLV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx => hAgree0.2.2.1 x (hfLV.inSpan_sub (by decide) hx)).trans ?_⟩
    · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h2 hnd2 hLGet 0 (by rw [hLSz]; decide)).trans hLMag
    · rw [← hDexL]; unfold acctPflDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h2 hnd2 hLGet PflOff.dex (by rw [hLSz]; decide)
  have hSPre0 : s0.readU32 (fSData + 0) = MAGIC_PORTFOLIO ∧ readPubkey s0 (fSData + PflOff.dex) = k0 := by
    refine ⟨(readU32_eq_of_memEqRange (hfSV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgree0.2.2.2 x (hfSV.inSpan_sub (by decide) hx)).trans ?_,
            (readPubkey_eq_of_memEqRange (hfSV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx => hAgree0.2.2.2 x (hfSV.inSpan_sub (by decide) hx)).trans ?_⟩
    · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h4 hnd4 hSGet 0 (by rw [hSSz]; decide)).trans hSMag
    · rw [← hDexS]; unfold acctPflDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h4 hnd4 hSGet PflOff.dex (by rw [hSSz]; decide)
  have hDFz : sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre :=
    ⟨(span_memEqOutside_readU32 hdV (off := 0) (by decide) hCorePost.memOut fun _ hx hr => hDisjTC.1 _ (Or.inl hx) hr).trans hDPre0.1,
     (hdV.memEqOutside_readU64 (off := DexOff.nextMarketId) (by decide) hCorePost.memOut fun _ hx hr => hDisjTC.1 _ (Or.inr hx) hr).trans hDPre0.2⟩
  have hMFz : sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPost (mData + MktOff.dex) = k0 :=
    ⟨(span_memEqOutside_readU32 hmV (off := 0) (by decide) hCorePost.memOut fun _ hx hr => hDisjTC.2.1 _ (Or.inl hx) hr).trans hMPre0.1,
     (hmV.memEqOutside_readPubkey (off := MktOff.dex) (by decide) hCorePost.memOut fun _ hx hr => hDisjTC.2.1 _ (Or.inr (Or.inr (Or.inl hx))) hr).trans hMPre0.2⟩
  have hLFz : sPost.readU32 (fLData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fLData + PflOff.dex) = k0 :=
    ⟨(span_memEqOutside_readU32 hfLV (off := 0) (by decide) hCorePost.memOut fun _ hx hr => hDisjTC.2.2.1 _ (Or.inl hx) hr).trans hLPre0.1,
     (hfLV.memEqOutside_readPubkey (off := PflOff.dex) (by decide) hCorePost.memOut fun _ hx hr => hDisjTC.2.2.1 _ (Or.inr hx) hr).trans hLPre0.2⟩
  have hSFz : sPost.readU32 (fSData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fSData + PflOff.dex) = k0 :=
    ⟨(span_memEqOutside_readU32 hfSV (off := 0) (by decide) hCorePost.memOut fun _ hx hr => hDisjTC.2.2.2 _ (Or.inl hx) hr).trans hSPre0.1,
     (hfSV.memEqOutside_readPubkey (off := PflOff.dex) (by decide) hCorePost.memOut fun _ hx hr => hDisjTC.2.2.2 _ (Or.inr hx) hr).trans hSPre0.2⟩
  have hDirtyMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k4) (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hMemC x fun hr => hr.elim (fun hlt => by omega) fun hr' => hr'.elim
      (fun h => hNo 0 h0 hnd0 (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := 0) (w := DexOff.size) (by rw [hSz0]; decide) (by rwa [u64_add_0])))
      (fun h => h.elim
        (fun h => hNo 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := 0) (w := MktOff.size) (by rw [hSz1]; decide) (by rwa [u64_add_0])))
        (fun h => h.elim
          (fun h => hNo 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h2 hnd2 (off := 0) (w := PflOff.size) (by rw [hSz2]; decide) (by rwa [u64_add_0])))
          (fun h => hNo 4 h4 hnd4 (Or.inr (Or.inr (Or.inr rfl))) (slot_inSlotFull_of_span (progId := df.percProgId) hB h4 hnd4 (off := 0) (w := PflOff.size) (by rw [hSz4]; decide) (by rwa [u64_add_0])))))
  have hHdr0124 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 → ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun j hj hnd hj0 x hx => by
    let pj := accPtr ACC_MEM_LO specs j
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have h40 := ptr_add (b := pj) 40 40 (by have := hIj.2.1; dsimp only [pj, specs] at *; omega)
    have h80 := ptr_add (b := pj) 80 80 (by have := hIj.2.1; dsimp only [pj, specs] at *; omega)
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSlotOwnerDataLen inSpanNat at hx; have := hIj.1; dsimp only [pj, specs] at *; rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> omega
    have hInF : inSlotFull pj (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotOwnerDataLen inSpanNat at hx; unfold inSlotFull inSpanNat; have := hIj.2.1; dsimp only [pj, specs] at *; rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> omega
    have hDisjAny : ∀ {i} (hi : i < metas.length) (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {sz : UInt64},
        (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat → (i = j → False) → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) sz x := fun {i} hi hndi {sz} hOrI hne hSp' =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj hi (fun e => hne e.symm) hnd hndi
        (slot_inSlotFull_of_span (progId := df.percProgId) hB hi hndi (off := 0) (w := sz) (by rw [hOrI, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add]; exact Nat.le_refl _) (by rwa [u64_add_0])) hInF
    have hNotSelf : ∀ {sz : UInt64}, (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat → ¬ inSpan (AccountView.dataPtr pj) sz x := fun {sz} _ hSp' => by
      have hPD := dataPtr_toNat_of_lt (a := pj) (by have := hIj.2.1; dsimp only [pj, specs] at *; omega)
      unfold inSlotOwnerDataLen inSpanNat at hx; unfold inSpan at hSp'; have := hIj.2.1; dsimp only [pj, specs] at hSp' hx ⊢
      rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> (rw [hPD] at hSp'; omega)
    exact hMemC x fun hr => hr.elim (fun hlt => by omega) fun hr' => hr'.elim
      (fun h => by by_cases e : j = 0; subst e; exact hNotSelf (by exact hSz0) h; exact hDisjAny h0 hnd0 (by exact hSz0) (fun e' => e e'.symm) h)
      (fun h => h.elim
        (fun h => by by_cases e : j = 1; subst e; exact hNotSelf (by exact hSz1) h; exact hDisjAny h1 hnd1 (by exact hSz1) (fun e' => e e'.symm) h)
        (fun h => h.elim
          (fun h => by by_cases e : j = 2; subst e; exact hNotSelf (by exact hSz2) h; exact hDisjAny h2 hnd2 (by exact hSz2) (fun e' => e e'.symm) h)
          (fun h => by by_cases e : j = 4; subst e; exact hNotSelf (by exact hSz4) h; exact hDisjAny h4 hnd4 (by exact hSz4) (fun e' => e e'.symm) h)))
  have hWrtM : metaIsWritable metas k1 = true := hWrt1
  have hWrtL : metaIsWritable metas k2 = true := hWrt2
  have hWrtS : metaIsWritable metas k4 = true := hWrt4
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, _, _, hdPU32, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k0 dPre hB hDGet 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr0124 0 h0 hnd0 (Or.inl rfl) x (Or.inl hx)) (fun x hx => hHdr0124 0 h0 hnd0 (Or.inl rfl) x (Or.inr hx))
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, hmPU32, _, hmPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k1 mPre hB hMGet 1 h1 rfl hnd1 hWrtM (fun x hx => hHdr0124 1 h1 hnd1 (Or.inr (Or.inl rfl)) x (Or.inl hx)) (fun x hx => hHdr0124 1 h1 hnd1 (Or.inr (Or.inl rfl)) x (Or.inr hx))
  obtain ⟨fLPost, hLPost, hLPOwn, hLPSz, _, _, _, hLPU32, _, hLPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k2 fLPre hB hLGet 2 h2 rfl hnd2 hWrtL (fun x hx => hHdr0124 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) x (Or.inl hx)) (fun x hx => hHdr0124 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) x (Or.inr hx))
  obtain ⟨fSPost, hSPost, hSPOwn, hSPSz, _, _, _, hSPU32, _, hSPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k4 fSPre hB hSGet 4 h4 rfl hnd4 hWrtS (fun x hx => hHdr0124 4 h4 hnd4 (Or.inr (Or.inr (Or.inr rfl))) x (Or.inl hx)) (fun x hx => hHdr0124 4 h4 hnd4 (Or.inr (Or.inr (Or.inr rfl))) x (Or.inr hx))
  by_cases hk0df : k0 = df.dexKey
  · have hClean := dirty_mem_clean_pair_noMag hB (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k4) hDirtyMem
    have hNe24 : k2 ≠ k4 := txAccSpecs_nonDup_key_ne c metas signers h2 h4 (by decide) hnd2 hnd4
    refine commitTx_svmMultiMkt_dexLifecycleInv hB hInv hGlob' hSideAny hCoh' h0 hnd0 hWrt0 hk0df (hk0df ▸ hDGet) hLiveD
      [(k1, 1)] (by simp)
      (fun mk jM hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨h1, by decide, hnd1, hWrtM, rfl, mPre, hMGet, hLiveM, hDexM.trans hk0df⟩)
      [(k2, 2), (k4, 4)] (by simp [hNe24])
      (fun pk jP hMem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h2, by decide, by simp, hnd2, hWrtL, rfl, fLPre, hLGet, hLiveL, hDexL.trans hk0df⟩
        · exact ⟨h4, by decide, by simp, hnd4, hWrtS, rfl, fSPre, hSGet, hLiveS, hDexS.trans hk0df⟩)
      ⟨hAgree0.1,
       fun mk jM hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact hAgree0.2.1,
       fun pk jP hMem => by
         simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
         rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hAgree0.2.2.1; exact hAgree0.2.2.2⟩
      (fun j hj hj0124 => hHdr0124 j hj
        (by
          rcases hj0124 with rfl | hM | hP
          · exact hnd0
          · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM
            simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hnd1
          · obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hnd2; exact hnd4)
        (by
          rcases hj0124 with rfl | hM | hP
          · exact Or.inl rfl
          · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM
            simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact Or.inr (Or.inl rfl)
          · obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
      (SvmMktStep.embed (by simp) (by simp) (by dsimp only [mData, specs]; simp) hCorePost.midEq
        (fun _ hM' hne _ => by simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hM'; exact absurd hM'.2 hne)
        (hStep0 hk0df))
      hDFz
      (fun mk jM hMem => by simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩; exact ⟨hMFz.1, hMFz.2.trans hk0df⟩)
      (fun pk jP hMem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hLFz.1, hLFz.2.trans hk0df⟩; exact ⟨hSFz.1, hSFz.2.trans hk0df⟩)
      (fun mk jM mPost' hMem hM' => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
        rw [hmPost] at hM'; cases hM'
        have hEqSt : sPost.readU8 (mData + MktOff.status) = acctMktStatus mPre := by
          rw [hmV.memEqOutside_readU8 (off := MktOff.status) (by decide) hCorePost.memOut (hDisjTC.2.1 _ (Or.inr (Or.inl legSlot_in1)))]
          change s0.mem _ = _; rw [hAgree0.2.1 _ (hmV.inSpan_sub (w := 1) (by decide) legSlot_in1)]
          exact serializeTx_slot_readU8_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.status (by rw [hMSz]; decide)
        have hS4 : (byteArrayRead mPost.data MktOff.status.toNat : UInt8) = sPost.readU8 (mData + MktOff.status) := hmPByte MktOff.status.toNat (by rw [hMSz]; decide)
        change acctMktStatus mPost = _ ∨ _ ∨ _
        unfold acctMktStatus at hEqSt ⊢; rw [hS4, hEqSt]
        exact hInv.2.2.2.2.2.1 k1 mPre hMGet hLiveM (hDexM.trans hk0df))
      (fun k a hkd hkm hkp => hClean k a (by rintro (rfl | rfl | rfl | rfl); exact hkd hk0df; exact hkm (by simp); exact hkp (by simp); exact hkp (by simp)))
  · have hLDPost : isLiveDexAcct df.percProgId dPost := ⟨hdPOwn.trans hDOwn, hdPSz.trans hDSz, by unfold acctMagic; rw [hdPU32 0 (by rw [hDSz]; decide)]; exact hDFz.1⟩
    have hLMPost : isLiveMktAcct df.percProgId mPost := ⟨hmPOwn.trans hMOwn, hmPSz.trans hMSz, by unfold acctMagic; rw [hmPU32 0 (by rw [hMSz]; decide)]; exact hMFz.1⟩
    have hLLPost : isLivePflAcct df.percProgId fLPost := ⟨hLPOwn.trans hLOwn, hLPSz.trans hLSz, by unfold acctMagic; rw [hLPU32 0 (by rw [hLSz]; decide)]; exact hLFz.1⟩
    have hLSPost : isLivePflAcct df.percProgId fSPost := ⟨hSPOwn.trans hSOwn, hSPSz.trans hSSz, by unfold acctMagic; rw [hSPU32 0 (by rw [hSSz]; decide)]; exact hSFz.1⟩
    have hMDxP : acctMktDex mPost = k0 := by unfold acctMktDex; rw [hmPPk MktOff.dex.toNat (by rw [hMSz]; decide)]; exact hMFz.2
    have hLDxP : acctPflDex fLPost = k0 := by unfold acctPflDex; rw [hLPPk PflOff.dex.toNat (by rw [hLSz]; decide)]; exact hLFz.2
    have hSDxP : acctPflDex fSPost = k0 := by unfold acctPflDex; rw [hSPPk PflOff.dex.toNat (by rw [hSSz]; decide)]; exact hSFz.2
    have hNe1D : k1 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hMGet] at hD0; cases hD0; exact isLiveMktAcct_not_dex hLiveM hLD0
    have hNe2D : k2 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hLGet] at hD0; cases hD0; exact isLivePflAcct_not_dex hLiveL hLD0
    have hNe4D : k4 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e, hSGet] at hD0; cases hD0; exact isLivePflAcct_not_dex hLiveS hLD0
    refine dexLifecycleInv_of_nonDf_dirty hB hInv hGlob' (fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k4) (fun _ => False) (fun x hx hD _ => hDirtyMem x hx hD) ?_ ?_ ?_
    · intro k a hMod hA
      rcases hMod with rfl | rfl | rfl | rfl
      · rw [hDGet] at hA; cases hA; exact ⟨fun h => isLiveDexAcct_not_mkt hLiveD h.1, fun h => isLiveDexAcct_not_pfl hLiveD h.1, isLiveDexAcct_not_closed hLiveD, hk0df⟩
      · rw [hMGet] at hA; cases hA; exact ⟨fun h => hk0df (hDexM.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLiveM h.1, isLiveMktAcct_not_closed hLiveM, hNe1D⟩
      · rw [hLGet] at hA; cases hA; exact ⟨fun h => isLivePflAcct_not_mkt hLiveL h.1, fun h => hk0df (hDexL.symm.trans h.2), isLivePflAcct_not_closed hLiveL, hNe2D⟩
      · rw [hSGet] at hA; cases hA; exact ⟨fun h => isLivePflAcct_not_mkt hLiveS h.1, fun h => hk0df (hDexS.symm.trans h.2), isLivePflAcct_not_closed hLiveS, hNe4D⟩
    · intro k a hMod hA _ _
      rcases hMod with rfl | rfl | rfl | rfl
      · rw [hDGet] at hA; cases hA; exact ⟨dPost, hdPost, hLDPost.1, by rw [hLDPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLDPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLDPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hMGet] at hA; cases hA; exact ⟨mPost, hmPost, hLMPost.1, by rw [hLMPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hMDxP.symm.trans (isLiveDexMktBool_eq_true_iff.mp h).2),
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLMPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hLGet] at hA; cases hA; exact ⟨fLPost, hLPost, hLLPost.1, by rw [hLLPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLLPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hLDxP.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)⟩
      · rw [hSGet] at hA; cases hA; exact ⟨fSPost, hSPost, hLSPost.1, by rw [hLSPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLSPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hSDxP.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)⟩
    · intro k a' hMod hA'
      rcases hMod with rfl | rfl | rfl | rfl
      · rw [hdPost] at hA'; cases hA'; exact ⟨fun h => isLiveDexAcct_not_mkt hLDPost h.1, fun h => isLiveDexAcct_not_pfl hLDPost h.1, hk0df⟩
      · rw [hmPost] at hA'; cases hA'; exact ⟨fun h => hk0df (hMDxP.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLMPost h.1, hNe1D⟩
      · rw [hLPost] at hA'; cases hA'; exact ⟨fun h => isLivePflAcct_not_mkt hLLPost h.1, fun h => hk0df (hLDxP.symm.trans h.2), hNe2D⟩
      · rw [hSPost] at hA'; cases hA'; exact ⟨fun h => isLivePflAcct_not_mkt hLSPost h.1, fun h => hk0df (hSDxP.symm.trans h.2), hNe4D⟩

theorem op13_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    (hRun : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleClearDeadLeg at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨n, dex, _, progId⟩, _, hP, hRun⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hRun
  have ⟨hNGe, hRun⟩ := bind_require_ok hRun
  have hMLen : 3 ≤ metas.length := by
    have hGe3 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNGe)
    have hLen := hB.1; have hM : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hGe3; exact hGe3
  obtain ⟨h0, h1, h2⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length := ⟨by omega, by omega, by omega⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hN1, hRun⟩; rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hN1; cases hN1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hN2, hRun⟩; rw [hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; exact h1)] at hN2; cases hN2
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND2, hRun⟩
  have hnd0 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  have hnd2 := slot_isDup_false_of_nonDup hv (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hND2).1
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW2, hRun⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hW2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hC2, hRun⟩
  obtain ⟨dPre, hDGet, hDOwn, hDSz, hDMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hC0
  obtain ⟨mPre, hMGet, hMOwn, hMSz, hMMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hC1
  obtain ⟨pPre, hPGet, hPOwn, hPSz, hPMag, hpSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h2 hnd2 (by decide) hC2
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqP, hRun⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOrM : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hMGet]
  have hOrP : c.acctOrEmpty k2 = pPre := by unfold Chain.acctOrEmpty; rw [hPGet]
  have hDexM : acctMktDex mPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOrM, hMSz]; decide)
    rw [hOrM] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqM).1).symm.trans hI0.2.2.2.1)
  have hDexP : acctPflDex pPre = k0 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 (off := PflOff.dex.toNat) (by rw [hOrP, hPSz]; decide)
    rw [hOrP] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hReqP).1).symm.trans hI0.2.2.2.1)
  have hStPre : acctMktStatus mPre = STATUS_ACTIVE ∨ acctMktStatus mPre = STATUS_WINDDOWN := by
    have hRunSt := bind_loadU8_ok hRun; have ⟨hStB, _⟩ := bind_require_ok hRunSt
    have hStR : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status) = acctMktStatus mPre := by
      unfold acctMktStatus; have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOrM, hMSz]; decide)
      rw [hOrM] at hR; exact hR
    rw [hStR] at hStB; simpa [Bool.or_eq_true, beq_iff_eq] using hStB
  have hRun := bind_loadU8_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hSp0 : StackRoom sPre 512 := ⟨by change 512 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨curSlot, sClk, hClk, hRun⟩
  have ⟨_, hClkMem, hClkSt⟩ := getClockSlot_step curSlot sPre sClk (hSp0.mono (by omega)) hClk
  have hClkSp := hClkSt.room_after (need := 472) hSp0
  have hRun := bind_loadU64_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨slotIdx, sFind, hFind, hRun⟩
  have rflF := findLegLoop_pure _ _ 0 sClk slotIdx sFind hFind; subst sFind
  have ⟨hIdxB, hRun⟩ := bind_require_ok hRun; have hIdx : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hReqMk, hRun⟩
  have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have hdV : DexPtrValid dData := ⟨hdSpan.1, hdSpan.2⟩; have hmV : MktPtrValid mData := ⟨hmSpan.1, hmSpan.2⟩; have hfV : PflPtrValid fData := ⟨hpSpan.1, hpSpan.2⟩
  have hOrD' : (c.acctOrEmpty k0).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; rfl
  have hOrM' : (c.acctOrEmpty k1).data.size = 464 := by rw [hOrM, hMSz]; rfl
  have hOrP' : (c.acctOrEmpty k2).data.size = 976 := by rw [hOrP, hPSz]; rfl
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size) (by rw [hOrD']; decide) (by rw [hOrM']; decide)
  have hDisjDF := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size) (by rw [hOrD']; decide) (by rw [hOrP']; decide)
  have hDisjMF := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size) (by rw [hOrM']; decide) (by rw [hOrP']; decide)
  have hStkLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAgreeClk : (∀ x, inSpan dData DexOff.size x → sClk.mem x = sPre.mem x) ∧
      (∀ x, inSpan mData MktOff.size x → sClk.mem x = sPre.mem x) ∧ (∀ x, inSpan fData PflOff.size x → sClk.mem x = sPre.mem x) :=
    ⟨fun x hx => hClkMem x (by have := hdV.1; have := hx.1; omega),
     fun x hx => hClkMem x (by have := hmV.1; have := hx.1; omega),
     fun x hx => hClkMem x (by have := hfV.1; have := hx.1; omega)⟩
  have hSlotClk : readPubkey sClk (Program.legPtrAt fData slotIdx + LegOff.market) = k1 ∧
      sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = sClk.readU64 (mData + MktOff.marketId) := by
    have ⟨_, hAct, hMid⟩ := findLegLoop_found fData (sClk.readU64 (mData + MktOff.marketId)) 0 slotIdx sClk sClk hFind hIdx
    have hK1 : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) = k1 := by
      have hNW := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by dsimp only [specs]; have := hI1.2.1; omega)
      exact (readPubkey_eq_of_memEqRange (by rw [hNW]; dsimp only [specs]; have := hI1.2.1; omega) fun x hx =>
        hClkMem x (by unfold inSpan at hx; rw [hNW] at hx; have := hI1.1; dsimp only [specs] at hx ⊢; omega)).trans hI1.2.2.2.1
    exact ⟨((prog_requireKeyEq_ok_iff ..).mp hReqMk).1.symm.trans hK1, hMid⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨sf, sSet, hSet, hRun⟩
  have hSetSp := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf true sClk sSet hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF (hClkSp.mono (by decide)) hSet
  have hSetSlot := settleAndRefreshLeg_preserves_slot_fields hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF (hClkSp.mono (by decide)) hSet
  have hSpSet : StackRoom sSet 416 := hSetSp.2.1.room_after (need := 416) hClkSp
  have hFrSpec : ∃ sFr, AccMemUnchanged sSet sFr ∧ StackStep sSet sFr 248 ∧
      ((if sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then
          Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis))
            (sPre.readU8 (mData + MktOff.status) == STATUS_WINDDOWN)
        else
          Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis))
            (sPre.readU8 (mData + MktOff.status) == STATUS_WINDDOWN)) >>= fun _ => do
          storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis 0
          Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fData slotIdx curSlot
          Program.freeLegIfEmpty fData slotIdx) sFr = .ok () sPost := by
    have hPack : ∀ sFr,
        (if sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then do
          Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis))
            (sPre.readU8 (mData + MktOff.status) == STATUS_WINDDOWN)
          storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis 0
          Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fData slotIdx curSlot
          Program.freeLegIfEmpty fData slotIdx
        else do
          Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis))
            (sPre.readU8 (mData + MktOff.status) == STATUS_WINDDOWN)
          storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis 0
          Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fData slotIdx curSlot
          Program.freeLegIfEmpty fData slotIdx) sFr = .ok () sPost →
        ((if sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then
            Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis))
              (sPre.readU8 (mData + MktOff.status) == STATUS_WINDDOWN)
          else
            Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis))
              (sPre.readU8 (mData + MktOff.status) == STATUS_WINDDOWN)) >>= fun _ => do
            storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis 0
            Program.subU64At mData MktOff.activeLegs 1
            Program.syncLegMargins mData fData slotIdx curSlot
            Program.freeLegIfEmpty fData slotIdx) sFr = .ok () sPost := fun sFr h => by
      by_cases hSide : sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG
      · simp only [hSide, ↓reduceIte] at h ⊢; exact h
      · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
    by_cases hSf : sf > 0
    · rw [ite_eq_left hSf] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, sa1, hA1, hFrBr⟩; rw [stackAlloc_ok_iff] at hA1; rcases hA1 with ⟨rfl, rfl⟩
      rcases (bind_ok_iff ..).mp hFrBr with ⟨_, sa2, hW0a, hFrBr⟩; rw [storeU64_ok_iff] at hW0a; subst sa2
      have hTcBr : ∀ {cont : SolanaM Unit} (ts : UInt64) (sTc : SvmState),
          sTc = ({ sSet with stackSp := sSet.stackSp - (((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) } : SvmState).writeU64
              (sSet.stackSp - (((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) + 0) (accPtr ACC_MEM_LO specs 1) →
          (do
            let freshCtx ← stackAlloc 40
            storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
            storeU64 freshCtx 8 (sSet.stackSp - (((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8))
            storeU64 freshCtx 16 1
            storeU64 freshCtx 24 ts
            storeU64 freshCtx 32 (if UInt64.ofNat specs.length > 3 then UInt64.ofNat specs.length - 3 else 0)
            Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
            cont) sTc = .ok () sPost →
          ∃ sFr, AccMemUnchanged sSet sFr ∧ StackStep sSet sFr 248 ∧ cont sFr = .ok () sPost := fun {cont} ts sTc hsTc hRest => by
        have hAl8 : ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
        have hAl40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
        have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have h40n : (40 : UInt64).toNat = 40 := rfl
        have hGe8 : (8 : UInt64).toNat ≤ sSet.stackSp.toNat := by have := hSpSet.1; omega
        have h8n' : (sSet.stackSp - 8).toNat + 8 ≤ STACK_MEM_HI.toNat := by rw [u64_sub_toNat_noWrap hGe8]; have := hSpSet.2; omega
        have hGe40 : (40 : UInt64).toNat ≤ (sSet.stackSp - 8).toNat := by rw [u64_sub_toNat_noWrap hGe8]; have := hSpSet.1; omega
        have hSub48 : (sSet.stackSp - 8 - 40).toNat = sSet.stackSp.toNat - 48 := by
          rw [u64_sub_toNat_noWrap hGe40, u64_sub_toNat_noWrap hGe8]; omega
        have hOff : ∀ (o : UInt64), o.toNat + 8 ≤ 40 → ((sSet.stackSp - 8 - 40) + o).toNat + 8 ≤ STACK_MEM_HI.toNat := fun o ho => by
          have := hSpSet.2; have := hHi
          rw [u64_add_toNat_noWrap (by rw [hSub48]; omega), hSub48]; omega
        have hStepW : ∀ {st1 st2 : SvmState} {p v : UInt64},
            p.toNat + 8 ≤ STACK_MEM_HI.toNat → st2 = st1.writeU64 p v →
            AccMemUnchanged st1 st2 ∧ st2.stackSp = st1.stackSp := fun {st1 st2 p v} hp heq => by
          subst heq
          exact ⟨fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) fun hin => by unfold inSpan at hin; omega, writeU64_stackSp ..⟩
        let sTc0 : SvmState := { sSet with stackSp := sSet.stackSp - 8 }
        have ⟨hATc0, hSpTc⟩ := hStepW (st1 := sTc0) (st2 := sTc) (p := (sSet.stackSp - 8) + 0) (by rw [u64_add_0]; exact h8n') (by rw [hAl8] at hsTc; exact hsTc)
        have hATc : AccMemUnchanged sSet sTc := fun x hx => hATc0 x hx
        have hSpTc' : sTc.stackSp = sSet.stackSp - 8 := hSpTc
        rcases (bind_ok_iff ..).mp hRest with ⟨freshCtx, sa4, hA2, hRest⟩; rw [stackAlloc_ok_iff] at hA2
        rcases hA2 with ⟨hFcEq, hSa4Eq⟩; rw [hAl40, hSpTc'] at hFcEq; subst hFcEq
        have hA4Acc : AccMemUnchanged sTc sa4 := by rw [hSa4Eq]; exact AccMemUnchanged.refl _
        have hSa4Sp : sa4.stackSp = sSet.stackSp - 8 - 40 := by rw [hSa4Eq]
        rcases (bind_ok_iff ..).mp hRest with ⟨_, sa5, hW1a, hRest⟩; rw [storeU64_ok_iff] at hW1a
        have ⟨hA5, hS5⟩ := hStepW (hOff 0 (by decide)) hW1a
        rcases (bind_ok_iff ..).mp hRest with ⟨_, sa6, hW2a, hRest⟩; rw [storeU64_ok_iff] at hW2a
        have ⟨hA6, hS6⟩ := hStepW (hOff 8 (by decide)) hW2a
        rcases (bind_ok_iff ..).mp hRest with ⟨_, sa7, hW3a, hRest⟩; rw [storeU64_ok_iff] at hW3a
        have ⟨hA7, hS7⟩ := hStepW (hOff 16 (by decide)) hW3a
        rcases (bind_ok_iff ..).mp hRest with ⟨_, sa8, hW4a, hRest⟩; rw [storeU64_ok_iff] at hW4a
        have ⟨hA8, hS8⟩ := hStepW (hOff 24 (by decide)) hW4a
        rcases (bind_ok_iff ..).mp hRest with ⟨_, sa9, hW5a, hRest⟩; rw [storeU64_ok_iff] at hW5a
        have ⟨hA9, hS9⟩ := hStepW (hOff 32 (by decide)) hW5a
        have hSa9Sp : sa9.stackSp = sSet.stackSp - 8 - 40 := by rw [hS9, hS8, hS7, hS6, hS5, hSa4Sp]
        have hAL0 : AccMemUnchanged sSet sa9 := hATc.trans (hA4Acc.trans (hA5.trans (hA6.trans (hA7.trans (hA8.trans hA9)))))
        rcases (bind_ok_iff ..).mp hRest with ⟨_, sFr, hLoop, hEnd⟩
        have hMLegs : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
        have ⟨hALoop, hStLoop⟩ := kernel_checkAllLegsFreshLoop_spec fData _ curSlot 0 false sa9 sFr
          (by unfold StackRoom; rw [hMLegs, hSa9Sp]; exact ⟨by rw [hSub48]; have := hSpSet.1; omega, by rw [hSub48]; have := hSpSet.2; omega⟩) hLoop
        exact ⟨sFr, hAL0.trans hALoop,
          ⟨by have := hStLoop.1; rw [hSa9Sp, hSub48] at this; have := hSpSet.1; omega,
           by have := hStLoop.2; rw [hSa9Sp, hSub48] at this; omega⟩,
          hEnd⟩
      by_cases hTc : (if UInt64.ofNat specs.length > 3 then UInt64.ofNat specs.length - 3 else 0) > 0
      · rw [ite_eq_left hTc] at hFrBr; rcases (bind_ok_iff ..).mp hFrBr with ⟨ts, sa3, hT, hRest⟩
        obtain ⟨sFr, hA, hS, hE⟩ := hTcBr ts sa3 (PureM.nextCursor _ _ _ _ hT) hRest
        exact ⟨sFr, hA, hS, hPack sFr hE⟩
      · rw [ite_eq_right hTc] at hFrBr; rcases (bind_ok_iff ..).mp hFrBr with ⟨ts, sa3, hP', hRest⟩
        rw [pure_ok_iff] at hP'; obtain ⟨sFr, hA, hS, hE⟩ := hTcBr ts sa3 hP'.2 hRest
        exact ⟨sFr, hA, hS, hPack sFr hE⟩
    · rw [ite_eq_right hSf] at hRun; exact ⟨sSet, AccMemUnchanged.refl _, StackStep.refl _ 248, hPack sSet hRun⟩
  rcases hFrSpec with ⟨sFr, hFrAcc, hFrSt, hRun⟩
  have hFrSpec : AccMemUnchanged sSet sFr ∧ StackStep sSet sFr 248 := ⟨hFrAcc, hFrSt⟩
  have hSpFr : StackRoom sFr 168 := hFrSpec.2.room_after (need := 168) hSpSet
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sCl, hCl, hRun⟩
  have hClMem : memEqOutside sCl.mem sFr.mem (MemStackOr fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
      inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) ∧
      StackStep sFr sCl 16 := by
    split at hCl
    · have ⟨hm1, hst1⟩ := closeSingleLegSide_memOut hmV (hSpFr.mono (by omega)) (Or.inl ⟨rfl, rfl, rfl⟩) hCl
      exact ⟨memEqOutside_weaken hm1 (fun _ hx => hx.elim Or.inl fun h => Or.inr (by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))), hst1⟩
    · have ⟨hm1, hst1⟩ := closeSingleLegSide_memOut hmV (hSpFr.mono (by omega)) (Or.inr ⟨rfl, rfl, rfl⟩) hCl
      exact ⟨memEqOutside_weaken hm1 (fun _ hx => hx.elim Or.inl fun h => Or.inr (by rcases h with h | h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))), hst1⟩
  have hSpCl : StackRoom sCl 152 := hClMem.2.room_after (need := 152) hSpFr
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa, hW1, hRun⟩; rw [storeU8_ok_iff] at hW1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sb, hW2, hRun⟩; rw [storeU64_ok_iff] at hW2
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sRaw, hSubA, hRun⟩
  have ⟨hSubMem, hSubSp, _⟩ := subU64At_step hmV (by decide) hSubA
  have hSpRaw : StackRoom sRaw 152 := by unfold StackRoom at hSpCl ⊢; rw [hSubSp, hW2, hW1]; exact hSpCl
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sSync, hSync, hFree⟩
  have hSyncSpec := kernel_syncLegMargins_spec mData fData slotIdx curSlot sRaw sSync hfV hIdx (hSpRaw.mono (by decide)) hSync
  have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx sSync sPost hfV hIdx hFree
  let lp := Program.legPtrAt fData slotIdx; have hLpV := legPtrAt_spanValid hfV hIdx
  have hRawMem : memEqOutside sRaw.mem sCl.mem (MemStackOr fun x =>
      inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) := fun x hx => by
    rw [hSubMem x (fun h => hx (Or.inr (Or.inl h))),
        hW2, mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        hW1, mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inl h))))]
  have hAllFootSub : ∀ x, ¬ x.toNat < STACK_MEM_HI.toNat →
      ¬ (inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x) → sPost.mem x = sPre.mem x := fun x hNSt hNot => by
    have hND : ¬ inSpan dData DexOff.size x := fun h => hNot (Or.inl h)
    have hNM : ¬ inSpan mData MktOff.size x := fun h => hNot (Or.inr (Or.inl h))
    have hNP : ¬ inSpan fData PflOff.size x := fun h => hNot (Or.inr (Or.inr h))
    have hNSet : ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdx true) x := fun hr =>
      hr.elim hNSt fun hS => by rcases settleRefreshFootprint_sub_accts hdV hmV hfV hIdx hS with h | h | h; exact hND h; exact hNM h; exact hNP h
    have hNCl : ¬ MemStackOr (fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
        inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) x := fun hr =>
      hr.elim hNSt fun h => by rcases h with h | h | h | h | h | h <;> exact hNM (hmV.inSpan_sub (by decide) h)
    have hNRaw : ¬ MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) x := fun hr =>
      hr.elim hNSt fun h => by
        rcases h with h | h | h | h
        · exact hNM (hmV.inSpan_sub (by decide) h)
        · exact hNP (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (w := 1) (by decide) h))
        · exact hNP (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))
        · exact hNP (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (by decide) h))
    have hNSy : ¬ MemStackOr (SyncLegFootprint fData slotIdx) x := fun hr =>
      hr.elim hNSt fun h => hNP ((syncLegFootprint_sub_pflMut hfV hIdx h).subset_pfl hfV)
    have hNFr : ¬ FreeLegFootprint fData slotIdx x := fun h => hNP (legPtrAt_inSpan_pfl hfV hIdx h)
    rw [hFreeSpec.1 x hNFr, hSyncSpec.1 x hNSy, hRawMem x hNRaw, hClMem.1 x hNCl, hFrSpec.1 x hNSt, hSetSp.1 x hNSet, hClkMem x hNSt]
  have hMemC : memEqOutside sPost.mem sPre.mem (MemStackOr fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x) := fun x hx =>
    hAllFootSub x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
  have hDisjSR := settleRefresh_hdr_disj (ab := true) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF
  have hMPre : sClk.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sClk (mData + MktOff.dex) = k0 ∧
      sClk.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId) ∧
      (sClk.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sClk.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) := by
    have h32 : sClk.readU32 (mData + 0) = acctMagic mPre := by
      rw [readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.1 x (hmV.inSpan_sub (by decide) hx)]
      exact serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h1 hnd1 hMGet 0 (by rw [hMSz]; decide)
    have hdx : readPubkey sClk (mData + MktOff.dex) = k0 := by
      rw [readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.1 x (hmV.inSpan_sub (by decide) hx), ← hDexM]
      exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.dex (by rw [hMSz]; decide)
    have hst : sClk.readU8 (mData + MktOff.status) = acctMktStatus mPre := by
      change sClk.mem _ = _; rw [hAgreeClk.2.1 _ (hmV.inSpan_sub (w := 1) (by decide) legSlot_in1)]
      exact serializeTx_slot_readU8_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.status (by rw [hMSz]; decide)
    exact ⟨h32.trans hMMag, hdx, rfl, hst ▸ hStPre⟩
  have hDPre0 : sClk.readU32 (dData + 0) = MAGIC_DEX ∧ sClk.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre := by
    refine ⟨(readU32_eq_of_memEqRange (hdV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.1 x (hdV.inSpan_sub (by decide) hx)).trans ?_,
            (readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.1 x (hdV.inSpan_sub (by decide) hx)).trans ?_⟩
    · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h0 hnd0 hDGet 0 (by rw [hDSz]; decide)).trans hDMag
    · unfold acctDexNextMarketId; exact serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h0 hnd0 hDGet DexOff.nextMarketId (by rw [hDSz]; decide)
  have hPPre0 : sClk.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sClk (fData + PflOff.dex) = k0 := by
    refine ⟨(readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.2 x (hfV.inSpan_sub (by decide) hx)).trans ?_,
            (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx => hAgreeClk.2.2 x (hfV.inSpan_sub (by decide) hx)).trans ?_⟩
    · exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h2 hnd2 hPGet 0 (by rw [hPSz]; decide)).trans hPMag
    · rw [← hDexP]; unfold acctPflDex; exact serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h2 hnd2 hPGet PflOff.dex (by rw [hPSz]; decide)
  have hAfterSet_M : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ MktOff.size.toNat → o.toNat + w.toNat ≤ 200 →
      ∀ x, inSpan (mData + o) w x → sPost.mem x = sSet.mem x := fun {o w} ho hb x hx => by
    have hNCl : ¬ MemStackOr (fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
        inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) x := fun hr =>
      hr.elim (fun hlt => by have := (hmV.inSpan_sub ho hx).1; have := hmV.1; omega) fun h => by
        have dj := fun {o2 : UInt64} (ho2 : o2.toNat + 8 ≤ MktOff.size.toNat) (hle : 208 ≤ o2.toNat) (h' : inSpan (mData + o2) 8 x) =>
          spanValid_field_disj hmV ho ho2 (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : (8 : UInt64).toNat = 8 := rfl; omega) hx h'
        rcases h with h | h | h | h | h | h
        · exact dj (by decide) (by decide) h
        · exact dj (by decide) (by decide) h
        · exact dj (by decide) (by decide) h
        · exact dj (by decide) (by decide) h
        · exact dj (by decide) (by decide) h
        · exact dj (by decide) (by decide) h
    have hNRaw : ¬ MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) x := fun hr =>
      hr.elim (fun hlt => by have := (hmV.inSpan_sub ho hx).1; have := hmV.1; omega) fun h =>
        h.elim (fun h1 => spanValid_field_disj hmV ho (by decide) (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq]; change _ ∨ _; have : MktOff.activeLegs.toNat = 288 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx h1)
          (fun h2 => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx)
            (legPtrAt_inSpan_pfl hfV hIdx (h2.elim (hLpV.inSpan_sub (w := 1) (by decide)) (fun h3 => h3.elim (hLpV.inSpan_sub (by decide)) (hLpV.inSpan_sub (by decide))))))
    have hNSy : ¬ MemStackOr (SyncLegFootprint fData slotIdx) x := fun hr =>
      hr.elim (fun hlt => by have := (hmV.inSpan_sub ho hx).1; have := hmV.1; omega)
        (fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx) ((syncLegFootprint_sub_pflMut hfV hIdx h).subset_pfl hfV))
    have hNFr : ¬ FreeLegFootprint fData slotIdx x := fun h => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub ho hx) (legPtrAt_inSpan_pfl hfV hIdx h)
    rw [hFreeSpec.1 x hNFr, hSyncSpec.1 x hNSy, hRawMem x hNRaw, hClMem.1 x hNCl, hFrSpec.1 x (by have := (hmV.inSpan_sub ho hx).1; have := hmV.1; omega)]
  have hAfterSet_D : ∀ x, inSpan dData DexOff.size x → sPost.mem x = sSet.mem x := fun x hx => by
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := by have := hdV.1; have := hx.1; omega
    have hNCl : ¬ MemStackOr (fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
        inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) x := fun hr =>
      hr.elim hxSt fun h => by rcases h with h | h | h | h | h | h <;> exact spansDisjoint_elim' hDisjDM hx (hmV.inSpan_sub (by decide) h)
    have hNRaw : ¬ MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) x := fun hr =>
      hr.elim hxSt fun h => h.elim (fun h1 => spansDisjoint_elim' hDisjDM hx (hmV.inSpan_sub (by decide) h1))
        (fun h2 => spansDisjoint_elim' hDisjDF hx (legPtrAt_inSpan_pfl hfV hIdx (h2.elim (hLpV.inSpan_sub (w := 1) (by decide)) (fun h3 => h3.elim (hLpV.inSpan_sub (by decide)) (hLpV.inSpan_sub (by decide))))))
    have hNSy : ¬ MemStackOr (SyncLegFootprint fData slotIdx) x := fun hr =>
      hr.elim hxSt fun h => spansDisjoint_elim' hDisjDF hx ((syncLegFootprint_sub_pflMut hfV hIdx h).subset_pfl hfV)
    have hNFr : ¬ FreeLegFootprint fData slotIdx x := fun h => spansDisjoint_elim' hDisjDF hx (legPtrAt_inSpan_pfl hfV hIdx h)
    rw [hFreeSpec.1 x hNFr, hSyncSpec.1 x hNSy, hRawMem x hNRaw, hClMem.1 x hNCl, hFrSpec.1 x (by have := hdV.1; have := hx.1; omega)]
  have hAfterSet_FHdr : ∀ x, inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x → sPost.mem x = sSet.mem x := fun x hx => by
    have hHdrV := hdrValid_of_pfl hfV
    have hxH : inSpan fData PflOff.headerSize x := hx.elim (hHdrV.inSpan_sub (by decide)) (hHdrV.inSpan_sub (by decide))
    have hxF : inSpan fData PflOff.size x := hx.elim (hfV.inSpan_sub (by decide)) (hfV.inSpan_sub (by decide))
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := by have := hfV.1; have := hxF.1; omega
    have hNCl : ¬ MemStackOr (fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
        inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) x := fun hr =>
      hr.elim hxSt fun h => by rcases h with h | h | h | h | h | h <;> exact spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h) hxF
    have hNRaw : ¬ MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) x := fun hr =>
      hr.elim hxSt fun h => h.elim (fun h1 => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h1) hxF)
        (fun h2 => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) (h2.elim (hLpV.inSpan_sub (w := 1) (by decide)) (fun h3 => h3.elim (hLpV.inSpan_sub (by decide)) (hLpV.inSpan_sub (by decide)))) hxH)
    have hNSy : ¬ MemStackOr (SyncLegFootprint fData slotIdx) x := fun hr => hr.elim hxSt fun h => syncLeg_hdr_disj hfV hIdx x hx h
    have hNFr : ¬ FreeLegFootprint fData slotIdx x := fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hIdx) h hxH
    rw [hFreeSpec.1 x hNFr, hSyncSpec.1 x hNSy, hRawMem x hNRaw, hClMem.1 x hNCl, hFrSpec.1 x (by have := hfV.1; have := hxF.1; omega)]
  have hDFz : sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre :=
    ⟨(readU32_eq_of_memEqRange (hdV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
        (hAfterSet_D x (hdV.inSpan_sub (by decide) hx)).trans (hSetSp.1 x fun hr => hr.elim (fun hlt => by have := hStkLo; have := hdV.1; have := (hdV.inSpan_sub (by decide) hx).1; omega) (hDisjSR.1 _ (Or.inl hx)))).trans hDPre0.1,
     (readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        (hAfterSet_D x (hdV.inSpan_sub (by decide) hx)).trans (hSetSp.1 x fun hr => hr.elim (fun hlt => by have := hStkLo; have := hdV.1; have := (hdV.inSpan_sub (by decide) hx).1; omega) (hDisjSR.1 _ (Or.inr hx)))).trans hDPre0.2⟩
  have hMFz : sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ readPubkey sPost (mData + MktOff.dex) = k0 :=
    ⟨(readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
        (hAfterSet_M (by decide) (by decide) x hx).trans (hSetSp.1 x fun hr => hr.elim (fun hlt => by have := hStkLo; have := hmV.1; have := (hmV.inSpan_sub (by decide) hx).1; omega) (hDisjSR.2.1 _ (Or.inl hx)))).trans hMPre.1,
     (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
        (hAfterSet_M (by decide) (by decide) x hx).trans (hSetSp.1 x fun hr => hr.elim (fun hlt => by have := hStkLo; have := hmV.1; have := (hmV.inSpan_sub (by decide) hx).1; omega) (hDisjSR.2.1 _ (Or.inr (Or.inl hx))))).trans hMPre.2.1⟩
  have hPFz : sPost.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧ readPubkey sPost (fData + PflOff.dex) = k0 :=
    ⟨(readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
        (hAfterSet_FHdr x (Or.inl hx)).trans (hSetSp.1 x fun hr => hr.elim (fun hlt => by have := hStkLo; have := hfV.1; have := (hfV.inSpan_sub (by decide) hx).1; omega) (hDisjSR.2.2 _ (Or.inl hx)))).trans hPPre0.1,
     (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
        (hAfterSet_FHdr x (Or.inr hx)).trans (hSetSp.1 x fun hr => hr.elim (fun hlt => by have := hStkLo; have := hfV.1; have := (hfV.inSpan_sub (by decide) hx).1; omega) (hDisjSR.2.2 _ (Or.inr hx)))).trans hPPre0.2⟩
  have hMidEqP : sPost.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId) :=
    readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
      (hAfterSet_M (by decide) (by decide) x hx).trans (hSetSp.1 x fun hr => hr.elim (fun hlt => by have := hStkLo; have := hmV.1; have := (hmV.inSpan_sub (by decide) hx).1; omega) (hDisjSR.2.1 _ (Or.inr (Or.inr (Or.inl hx)))))
  have hMStP : sPost.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sPost.readU8 (mData + MktOff.status) = STATUS_WINDDOWN ∨ sPost.readU8 (mData + MktOff.status) = STATUS_RESOLVED := by
    have hEq1 : sPost.readU8 (mData + MktOff.status) = sSet.readU8 (mData + MktOff.status) := hAfterSet_M (w := 1) (by decide) (by decide) _ legSlot_in1
    rw [hEq1]
    rcases hSetSp.2.2.2.2.2.2.2.2.2.2.1 with h | ⟨_, _, _, h⟩
    · rw [h]; rcases hMPre.2.2.2 with hs | hs; exact Or.inl hs; exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inl h)
  have hStep : k0 = df.dexKey → SvmMktStep dData mData k1 (sClk.readU64 (mData + MktOff.marketId)) [fData] sClk sPost := fun hEq => by
    have hZClk : SvmPflSlotsZeroClean fData sClk :=
      (svm_pfl_pre_bridge hB h2 hnd2 hPGet hPSz hAgreeClk.2.2).2.2.2.2.1 (hInv.2.2.2.2.1 k2 pPre hPGet ⟨hPOwn, hPSz, hPMag⟩ (hDexP.trans hEq)).2.1
    have hK1 := settleAndRefreshLeg_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF (hClkSp.mono (by decide)) hZClk (fun _ => hSlotClk) hSet
    have hK2 := hK1.trans (SvmMktStep.of_accMem k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV (fun f hf' => by cases List.mem_singleton.mp hf'; exact hfV)
      (fun f hf' => by cases List.mem_singleton.mp hf'; exact hK1.zClean fData (by simp)) hFrSpec.1)
    have ⟨_, hActClk, _⟩ := findLegLoop_found fData (sClk.readU64 (mData + MktOff.marketId)) 0 slotIdx sClk sClk hFind hIdx
    have hFrNSt : ¬ (lp + LegOff.active).toNat < STACK_MEM_HI.toNat := by
      have hBase := legPtrAt_toNat hfV hIdx; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.headerSize.toNat = 144 := rfl
      have hAdd := u64_add_toNat_noWrap (a := lp) (b := LegOff.active) (by dsimp only [lp]; have := hLpV.2; have : LegOff.active.toNat = 0 := rfl; omega)
      dsimp only [lp] at hBase hAdd ⊢; have := hfV.1; omega
    have hFrAct : sFr.readU8 (lp + LegOff.active) ≠ 0 := by
      change sFr.mem (lp + LegOff.active) ≠ 0
      dsimp only [lp] at hFrNSt ⊢
      rw [hFrSpec.1 _ hFrNSt]
      have hR : sSet.mem (Program.legPtrAt fData slotIdx + LegOff.active) = sSet.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) := rfl
      rw [hR, hSetSlot.1]; exact hActClk
    have hSlotFr : readPubkey sFr (lp + LegOff.market) = k1 ∧ sFr.readU64 (lp + LegOff.marketId) = sClk.readU64 (mData + MktOff.marketId) := by
      have hFnd := hK2.slot_id_of_act (by simp) hIdx hFrAct hSlotClk; exact ⟨hFnd.1, hFnd.2⟩
    have hK3 : SvmMktStep dData mData k1 (sClk.readU64 (mData + MktOff.marketId)) [fData] sFr sCl := by
      split at hCl
      · exact closeSingleLegSide_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hDisjDM (fun f hf' => by cases List.mem_singleton.mp hf'; exact ⟨hfV, hDisjMF⟩)
          (fun f hf' => by cases List.mem_singleton.mp hf'; exact hK2.zClean fData (by simp)) (hSpFr.mono (by omega)) (Or.inl ⟨rfl, rfl, rfl⟩) hCl
      · exact closeSingleLegSide_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hDisjDM (fun f hf' => by cases List.mem_singleton.mp hf'; exact ⟨hfV, hDisjMF⟩)
          (fun f hf' => by cases List.mem_singleton.mp hf'; exact hK2.zClean fData (by simp)) (hSpFr.mono (by omega)) (Or.inr ⟨rfl, rfl, rfl⟩) hCl
    have hK23 := hK2.trans hK3
    have hClAct : sCl.readU8 (lp + LegOff.active) ≠ 0 := by
      have hNCl : ¬ MemStackOr (fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
          inSpan (mData + MktOff.oiShort) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) (lp + LegOff.active) := fun hr =>
        hr.elim (fun hlt => by have := hStkLo; omega) fun h =>
          spansDisjoint_elim' hDisjMF (by rcases h with h | h | h | h | h | h <;> exact hmV.inSpan_sub (by decide) h)
            (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (w := 1) (by decide) legSlot_in1))
      change sCl.mem (lp + LegOff.active) ≠ 0; rw [hClMem.1 _ hNCl]; exact hFrAct
    have hSlotCl := hK23.slot_id_of_act (by simp) hIdx hClAct hSlotClk
    have hK4 := leg_raw_write_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF
      (hK23.zClean _ (by simp)) hClAct hSlotCl hRawMem
    have hK24 := hK23.trans hK4
    have hRawAct : sRaw.readU8 (lp + LegOff.active) ≠ 0 := by
      have hNRaw : ¬ MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) (lp + LegOff.active) := fun hr =>
        hr.elim (fun hlt => by have := hStkLo; omega) fun h =>
          h.elim (fun h1 => spansDisjoint_elim' hDisjMF (hmV.inSpan_sub (by decide) h1) (legPtrAt_inSpan_pfl hfV hIdx (hLpV.inSpan_sub (w := 1) (by decide) legSlot_in1)))
            (fun h2 => by rcases h2 with h2 | h2 | h2 <;> exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) legSlot_in1 h2)
      change sRaw.mem (lp + LegOff.active) ≠ 0; rw [hRawMem _ hNRaw]; exact hClAct
    have hSlotRaw := hK24.slot_id_of_act (by simp) hIdx hRawAct hSlotClk
    have hK5 := syncLegMargins_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF
      (hSpRaw.mono (by decide)) (hK24.zClean _ (by simp)) (fun _ => hSlotRaw) hSync
    have hK25 := hK24.trans hK5
    have hSlotSync : sSync.readU8 (lp + LegOff.active) ≠ 0 → readPubkey sSync (lp + LegOff.market) = k1 := fun hA =>
      (hK25.slot_id_of_act (by simp) hIdx hA hSlotClk).1
    exact hK25.trans (freeLegIfEmpty_step k1 (sClk.readU64 (mData + MktOff.marketId)) hdV hmV hfV hIdx hDisjDM hDisjDF hDisjMF
      (hK25.zClean _ (by simp)) hSlotSync hFree)
  exact threeSlot_post_dexLifecycleInv hB hInv hGlob' hSideAny hCoh' h0 h1 h2 (by decide) (by decide) (by decide)
    hnd0 hnd1 hnd2 hWrt0 hWrt1 hWrt2 hDGet ⟨hDOwn, hDSz, hDMag⟩ hMGet ⟨hMOwn, hMSz, hMMag⟩ hDexM
    hPGet ⟨hPOwn, hPSz, hPMag⟩ hDexP hAgreeClk hStep hMemC hDFz ⟨hMFz.1, hMFz.2⟩ ⟨hPFz.1, hPFz.2⟩ hMidEqP hMStP


end Percolator.Verify.WindDownReachability
