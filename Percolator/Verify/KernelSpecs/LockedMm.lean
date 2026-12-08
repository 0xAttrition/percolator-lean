/-
  Percolator.Verify.KernelSpecs.LockedMm
  SvmPflTotalLockedMmExact and OtherMktLegsPres preservation across all kernels.
-/
import Percolator.Verify.KernelSpecs.TradeCoreBounds

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal

/-! ===========================================================================
    SECTION 9: `SvmPflTotalLockedMmExact` PRESERVATION (ISSUE #41)
    =========================================================================== -/

private theorem inSpan_self_one (x : UInt64) : inSpan x 1 x :=
  ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩

/-- Per-slot locked-MM contribution at slot `j` of SVM portfolio `fData`. -/
def svmPflLegLockedContribution (fData : Ptr) (j : UInt64) (s : SvmState) : Nat :=
  let lp := Program.legPtrAt fData j
  if s.readU8 (lp + LegOff.active) ≠ 0 then (s.readU64 (lp + LegOff.lockedMm)).toNat else 0

/-- Sum of `lockedMm` across all 8 leg slots of SVM portfolio `fData`. -/
def svmPflSumLegLockedMm (fData : Ptr) (s : SvmState) : Nat :=
  svmPflLegLockedContribution fData 0 s + svmPflLegLockedContribution fData 1 s +
  svmPflLegLockedContribution fData 2 s + svmPflLegLockedContribution fData 3 s +
  svmPflLegLockedContribution fData 4 s + svmPflLegLockedContribution fData 5 s +
  svmPflLegLockedContribution fData 6 s + svmPflLegLockedContribution fData 7 s

/-- SVM-level invariant matching `Spec.PflTotalLockedMmExact`:
    `totalLockedMm` equals the exact sum of `lockedMm` over all active leg slots `0..7`. -/
def SvmPflTotalLockedMmExact (fData : Ptr) (s : SvmState) : Prop :=
  (s.readU64 (fData + PflOff.totalLockedMm)).toNat = svmPflSumLegLockedMm fData s

theorem svmPflTotalLockedMmExact_iff_chain {fData : Ptr} {s : SvmState} {a : ChainAcct}
    (hHdrL : s.readU64 (fData + PflOff.totalLockedMm) = acctPflTotalLockedMm a)
    (hLegAct : ∀ j : UInt64, j.toNat < 8 →
      s.readU8 (Program.legPtrAt fData j + LegOff.active) = acctLegActive a j.toNat)
    (hLegLock : ∀ j : UInt64, j.toNat < 8 →
      s.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) = acctLegLockedMm a j.toNat) :
    SvmPflTotalLockedMmExact fData s ↔ PflTotalLockedMmExact a := by
  have hCon : ∀ j : UInt64, j.toNat < 8 →
      svmPflLegLockedContribution fData j s = pflLegLockedContribution a j.toNat := by
    intro j hj
    unfold svmPflLegLockedContribution pflLegLockedContribution; dsimp only
    rw [hLegAct j hj, hLegLock j hj]
  unfold SvmPflTotalLockedMmExact PflTotalLockedMmExact svmPflSumLegLockedMm
  rw [hHdrL, pflSumLegLockedMm_eq_sum8,
      hCon 0 (by decide), hCon 1 (by decide), hCon 2 (by decide), hCon 3 (by decide),
      hCon 4 (by decide), hCon 5 (by decide), hCon 6 (by decide), hCon 7 (by decide)]
  rfl

theorem svmPflTotalLockedMmExact_of_memEqOutside {fData : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisjTot : ∀ x, inSpan (fData + PflOff.totalLockedMm) 8 x → ¬ R x)
    (hDisjLegs : ∀ j : UInt64, j.toNat < 8 →
      (∀ x, inSpan (Program.legPtrAt fData j + LegOff.active) 1 x → ¬ R x) ∧
      (∀ x, inSpan (Program.legPtrAt fData j + LegOff.lockedMm) 8 x → ¬ R x)) :
    SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s' := by
  have hTot : s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hMem hDisjTot
  have hCon : ∀ j : UInt64, j.toNat < 8 →
      svmPflLegLockedContribution fData j s' = svmPflLegLockedContribution fData j s := by
    intro j hj
    have hLp := legPtrAt_spanValid hf hj
    have hAct : s'.readU8 (Program.legPtrAt fData j + LegOff.active) =
        s.readU8 (Program.legPtrAt fData j + LegOff.active) :=
      hLp.memEqOutside_readU8 (off := LegOff.active) (by decide) hMem fun hr =>
        (hDisjLegs j hj).1 _ (inSpan_self_one _) hr
    have hLock : s'.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) =
        s.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) :=
      hLp.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) hMem (hDisjLegs j hj).2
    unfold svmPflLegLockedContribution; dsimp only
    rw [hAct, hLock]
  intro hEx
  unfold SvmPflTotalLockedMmExact svmPflSumLegLockedMm at hEx ⊢
  rw [hTot, hCon 0 (by decide), hCon 1 (by decide), hCon 2 (by decide), hCon 3 (by decide),
      hCon 4 (by decide), hCon 5 (by decide), hCon 6 (by decide), hCon 7 (by decide)]
  exact hEx

theorem svmPflTotalLockedMmExact_of_accMemUnchanged {fData : Ptr} {s s' : SvmState}
    (hf : PflPtrValid fData) (hAcc : AccMemUnchanged s s') :
    SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s' :=
  svmPflTotalLockedMmExact_of_memEqOutside hf (memEqOutside_weaken hAcc (fun _ h => Or.inl h))
    (fun _ _ h => h) (fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h⟩)

theorem svmPflTotalLockedMmExact_of_disjPfl {fData : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan fData PflOff.size x → ¬ R x) :
    SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s' :=
  svmPflTotalLockedMmExact_of_memEqOutside hf hMem
    (fun x hx hr => hDisj x (hf.inSpan_sub (by decide) hx) hr)
    (fun j hj =>
      have hLp := legPtrAt_spanValid hf hj
      ⟨fun x hx hr => hDisj x (legPtrAt_inSpan_pfl hf hj (hLp.inSpan_sub (by decide) hx)) hr,
       fun x hx hr => hDisj x (legPtrAt_inSpan_pfl hf hj (hLp.inSpan_sub (by decide) hx)) hr⟩)

private theorem svmPflTotalLockedMmExact_of_single_slot_delta
    {fData slotIdx : Ptr} {s s' : SvmState}
    (hIdx : slotIdx.toNat < 8)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      svmPflLegLockedContribution fData j s' = svmPflLegLockedContribution fData j s)
    (hDelta : (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + svmPflLegLockedContribution fData slotIdx s =
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat + svmPflLegLockedContribution fData slotIdx s') :
    SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s' := by
  intro hEx
  unfold SvmPflTotalLockedMmExact svmPflSumLegLockedMm at hEx ⊢
  rcases u64_lt_8_cases hIdx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 2 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide),
        hOther 6 (by decide) (by decide)]; omega

theorem kernel_findOrAllocLegSlot_preserves_totalLockedMmExact
    (fData mktKey mid slot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData)
    (hok : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s' := by
  unfold Program.findOrAllocLegSlot at hok
  rcases bind_pureM_ok (findLegLoop_pure fData mid 0) hok with ⟨ex, _, hRest⟩
  by_cases hEx : ex < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, _, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩; exact id
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (findEmptySlotLoop_pure fData 0) hRest with ⟨emp, hEmpF, hRest2⟩
    have ⟨hEmpLtB, hWrites⟩ := bind_require_ok hRest2
    have hEmpLt : emp.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLtB)
    have ⟨_, hPreAct0⟩ := findEmptySlotLoop_found fData 0 emp s s hEmpF hEmpLt
    have hLpV := legPtrAt_spanValid hf hEmpLt
    have hW : ∀ (st : SvmState) (r : UInt64) (s'' : SvmState),
        (do storeU8 (Program.legPtrAt fData emp) LegOff.active 1
            storeU8 (Program.legPtrAt fData emp) LegOff.side SIDE_FLAT
            storeU64 (Program.legPtrAt fData emp) LegOff.marketId mid
            pubkeyCopy (Program.legPtrAt fData emp + LegOff.market) mktKey
            storeU64 (Program.legPtrAt fData emp) LegOff.rawBasis 0
            storeU64 (Program.legPtrAt fData emp) LegOff.entryK K_ZERO
            storeU64 (Program.legPtrAt fData emp) LegOff.posPnl 0
            storeU64 (Program.legPtrAt fData emp) LegOff.cachedMm 0
            storeU64 (Program.legPtrAt fData emp) LegOff.cachedIm 0
            storeU64 (Program.legPtrAt fData emp) LegOff.lastRefreshSlot 0
            storeU64 (Program.legPtrAt fData emp) LegOff.lockedMm 0
            pure emp) st = .ok r s'' →
        memEqOutside s''.mem st.mem (fun x => inSpan (Program.legPtrAt fData emp) PflOff.legStride x) ∧
        s''.readU64 (Program.legPtrAt fData emp + LegOff.lockedMm) = 0 := fun st r s'' hw => by
      have hNW := fun o hfit => (hLpV.off_noWrap (off := o) (w := 8) hfit (by decide)).2.1
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s1, w1, hw⟩; rw [storeU8_ok_iff] at w1; subst s1
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s2, w2, hw⟩; rw [storeU8_ok_iff] at w2; subst s2
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s3, w3, hw⟩; rw [storeU64_ok_iff] at w3; subst s3
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s4, w4, hw⟩
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s5, w5, hw⟩; rw [storeU64_ok_iff] at w5; subst s5
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s6, w6, hw⟩; rw [storeU64_ok_iff] at w6; subst s6
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s7, w7, hw⟩; rw [storeU64_ok_iff] at w7; subst s7
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s8, w8, hw⟩; rw [storeU64_ok_iff] at w8; subst s8
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s9, w9, hw⟩; rw [storeU64_ok_iff] at w9; subst s9
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s10, w10, hw⟩; rw [storeU64_ok_iff] at w10; subst s10
      rw [bind_ok_iff] at hw; rcases hw with ⟨_, s11, w11, hw⟩; rw [storeU64_ok_iff] at w11; subst s11
      rw [pure_ok_iff] at hw; rcases hw with ⟨_, rfl⟩
      have hPc := WritesWithin.pubkeyCopy (Program.legPtrAt fData emp + LegOff.market) mktKey
        (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 _ _ _ w4
      refine ⟨fun x hx => ?_, SvmState.readU64_writeU64_same _ _ _⟩
      have hxNot : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat →
          ¬ inSpan (Program.legPtrAt fData emp + off) w x := fun off w hf' hin =>
        hx (hLpV.inSpan_sub hf' hin)
      rw [mem_writeU64_outside_span _ _ x _ (hNW LegOff.lockedMm (by decide)) (hxNot LegOff.lockedMm 8 (by decide)),
          mem_writeU64_outside_span _ _ x _ (hNW LegOff.lastRefreshSlot (by decide)) (hxNot LegOff.lastRefreshSlot 8 (by decide)),
          mem_writeU64_outside_span _ _ x _ (hNW LegOff.cachedIm (by decide)) (hxNot LegOff.cachedIm 8 (by decide)),
          mem_writeU64_outside_span _ _ x _ (hNW LegOff.cachedMm (by decide)) (hxNot LegOff.cachedMm 8 (by decide)),
          mem_writeU64_outside_span _ _ x _ (hNW LegOff.posPnl (by decide)) (hxNot LegOff.posPnl 8 (by decide)),
          mem_writeU64_outside_span _ _ x _ (hNW LegOff.entryK (by decide)) (hxNot LegOff.entryK 8 (by decide)),
          mem_writeU64_outside_span _ _ x _ (hNW LegOff.rawBasis (by decide)) (hxNot LegOff.rawBasis 8 (by decide)),
          hPc x (hxNot LegOff.market 32 (by decide)),
          mem_writeU64_outside_span _ _ x _ (hNW LegOff.marketId (by decide)) (hxNot LegOff.marketId 8 (by decide)),
          mem_writeU8_outside _ _ x _ (hxNot LegOff.side 1 (by decide)),
          mem_writeU8_outside _ _ x _ (hxNot LegOff.active 1 (by decide))]
    have ⟨hMemW, hPostLock0⟩ := hW s slot s' hWrites
    have hHdrV : SpanValid fData PflOff.headerSize :=
      ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
    have hDisjHdr := legPtrAt_disj_hdr hf hEmpLt
    have hTotEq : s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1
        fun x hx => hMemW x fun hin => not_inSpan_of_spansDisjoint hDisjHdr hin (hHdrV.inSpan_sub (by decide) hx)
    refine svmPflTotalLockedMmExact_of_single_slot_delta hEmpLt (fun j hj hne => ?_) ?_
    · have hLpJ := legPtrAt_spanValid hf hj
      have hDisjJ := legPtrAt_disj_slots hf hj hEmpLt hne
      have hA : s'.readU8 (Program.legPtrAt fData j + LegOff.active) =
          s.readU8 (Program.legPtrAt fData j + LegOff.active) :=
        hMemW _ fun hin => not_inSpan_of_spansDisjoint hDisjJ hin
          (hLpJ.inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _))
      have hL : s'.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) =
          s.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) :=
        readU64_eq_of_memEqRange (hLpJ.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
          fun x hx => hMemW x fun hin => not_inSpan_of_spansDisjoint hDisjJ hin (hLpJ.inSpan_sub (by decide) hx)
      unfold svmPflLegLockedContribution; dsimp only; rw [hA, hL]
    · have hC1 : svmPflLegLockedContribution fData emp s = 0 := by
        unfold svmPflLegLockedContribution; dsimp only; simp [hPreAct0]
      have hC2 : svmPflLegLockedContribution fData emp s' = 0 := by
        unfold svmPflLegLockedContribution; dsimp only; rw [hPostLock0]; simp
      rw [hTotEq, hC1, hC2]

theorem kernel_freeLegIfEmpty_preserves_totalLockedMmExact
    (fData slotIdx : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s' := by
  have ⟨hMem, _, _, hTot⟩ := kernel_freeLegIfEmpty_spec fData slotIdx s s' hf hIdx hok
  have hFreeLockZero : s' = s ∨
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = 0 ∧
       s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0) := by
    let lp := Program.legPtrAt fData slotIdx
    have hLpV := legPtrAt_spanValid hf hIdx
    unfold Program.freeLegIfEmpty at hok
    have hok := bind_loadU8_ok hok
    by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
    · simp only [hAct, ↓reduceIte] at hok
      have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      by_cases hEmp : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
          s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
          s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
          s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
      · simp only [hEmp, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
        right; refine ⟨hEmp.2, ?_⟩
        unfold Program.zeroWordsLoop at hok
        split at hok
        · rename_i h0; exact absurd h0 (by decide)
        · rw [bind_ok_iff] at hok; rcases hok with ⟨_, s0, hSt0, hRest⟩
          rw [storeU64_ok_iff] at hSt0; subst s0
          have hNWrest : (lp + (0 + 8)).toNat + ((PflOff.legStride >>> 3) - 1).toNat * 8 ≤ 2 ^ 64 := by
            have h2 : ((PflOff.legStride >>> 3) - 1 : UInt64).toNat = 12 := by decide
            have h3 : (lp + 8).toNat = lp.toNat + 8 := (hLpV.off_noWrap (off := 8) (w := 8) (by decide) (by decide)).1
            have hL2 : lp.toNat + PflOff.legStride.toNat < 2 ^ 64 := hLpV.2
            have : PflOff.legStride.toNat = 104 := rfl; rw [show (0 + 8 : UInt64) = 8 from rfl, h3, h2]; omega
          have hOutRest := zeroWordsLoop_writesWithin lp (0 + 8) ((PflOff.legStride >>> 3) - 1) hNWrest (by decide) _ () s' hRest
          have hNotIn : ¬ inSpanNat (lp + (0 + 8)) (((PflOff.legStride >>> 3) - 1).toNat * 8) (lp + LegOff.active) := by
            unfold inSpanNat
            have h3 : (lp + 8).toNat = lp.toNat + 8 := (hLpV.off_noWrap (off := 8) (w := 8) (by decide) (by decide)).1
            have hAct0 : lp + LegOff.active = lp := by change lp + 0 = lp; exact u64_add_0 lp
            rw [show (0 + 8 : UInt64) = 8 from rfl, h3, hAct0]; omega
          show s'.mem (lp + LegOff.active) = 0
          rw [hOutRest (lp + LegOff.active) hNotIn]
          change (s.writeU64 (lp + 0) 0).mem (lp + 0) = 0
          unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8; simp
      · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact Or.inl rfl
    · simp only [hAct, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact Or.inl rfl
  rcases hFreeLockZero with rfl | ⟨hLock0, hAct2⟩
  · exact id
  · refine svmPflTotalLockedMmExact_of_single_slot_delta hIdx (fun j hj hne => ?_) ?_
    · have hLpJ := legPtrAt_spanValid hf hj
      have hDisjJ := legPtrAt_disj_slots hf hj hIdx hne
      have hA : s'.readU8 (Program.legPtrAt fData j + LegOff.active) =
          s.readU8 (Program.legPtrAt fData j + LegOff.active) :=
        hMem _ (fun hr => not_inSpan_of_spansDisjoint hDisjJ hr
          (hLpJ.inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)))
      have hL : s'.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) =
          s.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) :=
        hLpJ.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) (memEqOutside_weaken hMem fun _ h => Or.inr h)
          fun x hx hr => not_inSpan_of_spansDisjoint hDisjJ hr (hLpJ.inSpan_sub (by decide) hx)
      unfold svmPflLegLockedContribution; dsimp only; rw [hA, hL]
    · have hC1 : svmPflLegLockedContribution fData slotIdx s = 0 := by
        unfold svmPflLegLockedContribution; dsimp only; rw [hLock0]; simp
      have hC2 : svmPflLegLockedContribution fData slotIdx s' = 0 := by
        unfold svmPflLegLockedContribution; dsimp only; simp [hAct2]
      rw [hTot, hC1, hC2]

theorem kernel_syncLegMargins_preserves_totalLockedMmExact
    (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    (SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s') ∧
    s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) := by
  have hAct2 := (kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot s s' hf hIdx hSp hok).1
  refine ⟨fun hEx => ?_, hAct2⟩
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.syncLegMargins at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
  have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
  have hSp1 := hSt1.room_after (need := 32) hSp
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
  have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
  have hSp2 := hSt2.room_after (need := 16) hSp1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
  have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec eff _ _ _ newIm0 s2 s3 hSp2 hIm
  have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
  let newMm : UInt64 :=
    if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
        decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
        decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true
    then s1.readU64 (mData + MktOff.minMm) else newMm0
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hA, hok⟩; rw [storeU64_ok_iff] at hA; subst sa
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hB, hok⟩; rw [storeU64_ok_iff] at hB; subst sb
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hC, hok⟩; rw [storeU64_ok_iff] at hC; subst sc
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sd, hD, hok⟩; rw [storeU64_ok_iff] at hD; subst sd
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, se, hE, hok⟩; rw [storeU64_ok_iff] at hE; subst se
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sf1, hF, hok⟩; rw [storeU8_ok_iff] at hF; subst sf1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hG, hok⟩; rw [storeU8_ok_iff] at hG
  have hS4Out : memEqOutside s4.mem s3.mem (fun x =>
      inSpan (fData + PflOff.totalMm) 8 x ∨ inSpan (fData + PflOff.totalIm) 8 x ∨
      inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨
      inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.bankruptMark) 1 x ∨
      inSpan (lp + LegOff.postOracle) 1 x) := by
    subst s4
    intro x hx
    have hInL : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat →
        (¬ inSpan (lp + off) w x) → True := fun _ _ _ _ => trivial
    rw [mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
        mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inl h))]
  have hEx3 : SvmPflTotalLockedMmExact fData s3 := svmPflTotalLockedMmExact_of_accMemUnchanged hf hAcc03 hEx
  have hEx4 : SvmPflTotalLockedMmExact fData s4 := by
    refine svmPflTotalLockedMmExact_of_memEqOutside hf (memEqOutside_weaken hS4Out fun _ h => Or.inr h) ?_ (fun j hj => ?_) hEx3
    · intro x hx hr
      rcases hr with h | h | h | h | h | h | h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
    · have hLpJ := legPtrAt_spanValid hf hj
      have hDisjOr : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 104 →
          ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedMm, size := 8 } = true →
          ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedIm, size := 8 } = true →
          ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true →
          ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.bankruptMark, size := 1 } = true →
          ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.postOracle, size := 1 } = true →
          ∀ x, inSpan (Program.legPtrAt fData j + o) w x →
          (inSpan (fData + PflOff.totalMm) 8 x ∨ inSpan (fData + PflOff.totalIm) 8 x ∨
            inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨
            inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.bankruptMark) 1 x ∨
            inSpan (lp + LegOff.postOracle) 1 x) → False :=
        fun o w hf' d1 d2 d3 d4 d5 x hx hr => by
        by_cases hEqJ : j = slotIdx
        · subst hEqJ
          rcases hr with h | h | h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
          · exact spanValid_field_disj hLpV hf' (by decide) d1 hx h
          · exact spanValid_field_disj hLpV hf' (by decide) d2 hx h
          · exact spanValid_field_disj hLpV hf' (by decide) d3 hx h
          · exact spanValid_field_disj hLpV hf' (by decide) d4 hx h
          · exact spanValid_field_disj hLpV hf' (by decide) d5 hx h
        · have hDisjJ := legPtrAt_disj_slots hf hj hIdx hEqJ
          rcases hr with h | h | h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
      exact ⟨hDisjOr LegOff.active 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
             hDisjOr LegOff.lockedMm 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hAct4 : s4.readU8 (lp + LegOff.active) ≠ 0 := by
    have hA4 : s4.readU8 (lp + LegOff.active) = s3.readU8 (lp + LegOff.active) :=
      hS4Out _ fun hr => by
        have hx := hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)
        rcases hr with h | h | h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp hx (hHdrV.inSpan_sub (by decide) h)
        · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) (inSpan_self_one _) h
        · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) (inSpan_self_one _) h
        · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) (inSpan_self_one _) h
        · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) (inSpan_self_one _) h
        · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) (inSpan_self_one _) h
    have hA3 : s3.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) :=
      (accMem_preserves_leg_fields hf hIdx hAcc03).1
    rw [hA4, hA3]; exact hAct
  -- Tail: s4 → s'
  have hok := bind_loadU64_ok hok
  let oldLock := s4.readU64 (lp + LegOff.lockedMm)
  by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
  · have hGt' := hGt; dsimp only [newMm] at hGt'
    simp only [hGt', ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst s4a
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hSubL, hAddC⟩
    have ⟨hML, _, hRL⟩ := subU64At_step hf (by decide) hSubL
    have ⟨hMC, _, _⟩ := addU64At_step hf (by decide) hAddC
    have hReadL4a : (s4.writeU64 (lp + LegOff.lockedMm) newMm).readU64 (fData + PflOff.totalLockedMm) =
        s4.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
    have hTot4' : s'.readU64 (fData + PflOff.totalLockedMm) = s4b.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        hMC x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)
    have hMemTail : memEqOutside s'.mem s4.mem
        (fun x => inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x) := by
      intro x hx
      rw [hMC x (fun h => hx (Or.inl h)),
          hML x (fun h => hx (Or.inr (Or.inl h))),
          mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h)))]
    have hActS4' : s'.readU8 (lp + LegOff.active) ≠ 0 := by
      have hA : s'.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) :=
        hMemTail _ fun hr => by
          have h1 := inSpan_self_one (lp + LegOff.active)
          rcases hr with h | h | h
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h1) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h1) (hHdrV.inSpan_sub (by decide) h)
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) h1 h
      rw [hA]; exact hAct4
    have hLockS' : s'.readU64 (lp + LegOff.lockedMm) = newMm := by
      have hReadEq : s'.readU64 (lp + LegOff.lockedMm) =
          (s4.writeU64 (lp + LegOff.lockedMm) newMm).readU64 (lp + LegOff.lockedMm) :=
        readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx => by
          change s'.mem x = (s4.writeU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) newMm).mem x
          rw [hMC x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)),
              hML x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h))]
      rw [hReadEq, SvmState.readU64_writeU64_same]
    refine svmPflTotalLockedMmExact_of_single_slot_delta hIdx (fun j hj hne => ?_) ?_ hEx4
    · have hLpJ := legPtrAt_spanValid hf hj
      have hDisjJ := legPtrAt_disj_slots hf hj hIdx hne
      have hA : s'.readU8 (Program.legPtrAt fData j + LegOff.active) =
          s4.readU8 (Program.legPtrAt fData j + LegOff.active) :=
        hMemTail _ fun hr => by
          have h1 := inSpan_self_one (Program.legPtrAt fData j + LegOff.active)
          rcases hr with h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub (by decide) h1) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub (by decide) h1) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub (by decide) h1) (hLpV.inSpan_sub (by decide) h)
      have hL : s'.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) =
          s4.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) :=
        hLpJ.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) (memEqOutside_weaken hMemTail fun _ h => Or.inr h)
          fun x hx hr => by
            rcases hr with h | h | h
            · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub (by decide) hx) (hLpV.inSpan_sub (by decide) h)
      unfold svmPflLegLockedContribution; dsimp only; rw [hA, hL]
    · have hC1 : svmPflLegLockedContribution fData slotIdx s4 = oldLock.toNat := by
        unfold svmPflLegLockedContribution; dsimp only [oldLock]; dsimp only [lp] at hAct4 ⊢
        simp only [hAct4, ne_eq, not_false_eq_true, ↓reduceIte]
      have hC2 : svmPflLegLockedContribution fData slotIdx s' = newMm.toNat := by
        unfold svmPflLegLockedContribution; dsimp only; dsimp only [lp] at hActS4' hLockS' ⊢
        simp only [hActS4', ne_eq, not_false_eq_true, ↓reduceIte, hLockS']
      have hGtNat : newMm.toNat < oldLock.toNat := UInt64.lt_iff_toNat_lt.mp hGt
      have hSubNat : (oldLock - newMm).toNat = oldLock.toNat - newMm.toNat :=
        u64_sub_toNat_noWrap (Nat.le_of_lt hGtNat)
      rw [hC1, hC2, hTot4']
      rw [hReadL4a] at hRL
      change (s4b.readU64 (fData + PflOff.totalLockedMm)).toNat + (oldLock - newMm).toNat = (s4.readU64 (fData + PflOff.totalLockedMm)).toNat at hRL
      omega
  · have hGt' := hGt; dsimp only [newMm] at hGt'
    simp only [hGt', ↓reduceIte] at hok
    by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
    · have hLt' := hLt; dsimp only [newMm] at hLt'
      simp only [hLt', ↓reduceIte] at hok
      have hok := bind_loadU64_ok hok
      let need := newMm - oldLock
      let topUp := if need < s4.readU64 (fData + PflOff.capital) then need else s4.readU64 (fData + PflOff.capital)
      change (if topUp > 0 then (storeU64 fData PflOff.capital (s4.readU64 (fData + PflOff.capital) - topUp) >>= fun _ => Program.addU64At fData PflOff.totalLockedMm topUp >>= fun _ => storeU64 lp LegOff.lockedMm (oldLock + topUp)) else pure ()) s4 = .ok () s' at hok
      by_cases hTop : topUp > 0
      · simp only [hTop, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst s4a
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL
        have ⟨hML, _, hRL⟩ := addU64At_step hf (by decide) hAddL
        have hReadL4a : (s4.writeU64 (fData + PflOff.capital) (s4.readU64 (fData + PflOff.capital) - topUp)).readU64 (fData + PflOff.totalLockedMm) =
            s4.readU64 (fData + PflOff.totalLockedMm) :=
          readU64_writeU64_field_disj s4 fData PflOff.totalLockedMm PflOff.capital _ (by decide)
            (by have := hf.2; have : PflOff.size.toNat = 976 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
            (by have := hf.2; have : PflOff.size.toNat = 976 := rfl; have : PflOff.capital.toNat = 88 := rfl; omega)
        have hTot4' : s'.readU64 (fData + PflOff.totalLockedMm) = s4b.readU64 (fData + PflOff.totalLockedMm) := by
          rw [hStL]
          exact readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
            mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
        have hMemTail : memEqOutside s'.mem s4.mem
            (fun x => inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x) := by
          intro x hx
          rw [hStL,
              mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h))),
              hML x (fun h => hx (Or.inr (Or.inl h))),
              mem_writeU64_outside_span s4 _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inl h))]
        have hActS4' : s'.readU8 (lp + LegOff.active) ≠ 0 := by
          have hA : s'.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) :=
            hMemTail _ fun hr => by
              have h1 := inSpan_self_one (lp + LegOff.active)
              rcases hr with h | h | h
              · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h1) (hHdrV.inSpan_sub (by decide) h)
              · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h1) (hHdrV.inSpan_sub (by decide) h)
              · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) h1 h
          rw [hA]; exact hAct4
        have hLockS' : s'.readU64 (lp + LegOff.lockedMm) = oldLock + topUp := by
          rw [hStL]; exact SvmState.readU64_writeU64_same _ _ _
        refine svmPflTotalLockedMmExact_of_single_slot_delta hIdx (fun j hj hne => ?_) ?_ hEx4
        · have hLpJ := legPtrAt_spanValid hf hj
          have hDisjJ := legPtrAt_disj_slots hf hj hIdx hne
          have hA : s'.readU8 (Program.legPtrAt fData j + LegOff.active) =
              s4.readU8 (Program.legPtrAt fData j + LegOff.active) :=
            hMemTail _ fun hr => by
              have h1 := inSpan_self_one (Program.legPtrAt fData j + LegOff.active)
              rcases hr with h | h | h
              · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub (by decide) h1) (hHdrV.inSpan_sub (by decide) h)
              · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub (by decide) h1) (hHdrV.inSpan_sub (by decide) h)
              · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub (by decide) h1) (hLpV.inSpan_sub (by decide) h)
          have hL : s'.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) =
              s4.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) :=
            hLpJ.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) (memEqOutside_weaken hMemTail fun _ h => Or.inr h)
              fun x hx hr => by
                rcases hr with h | h | h
                · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
                · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) (hLpJ.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
                · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjJ) (hLpJ.inSpan_sub (by decide) hx) (hLpV.inSpan_sub (by decide) h)
          unfold svmPflLegLockedContribution; dsimp only; rw [hA, hL]
        · have hC1 : svmPflLegLockedContribution fData slotIdx s4 = oldLock.toNat := by
            unfold svmPflLegLockedContribution; dsimp only [oldLock]; dsimp only [lp] at hAct4 ⊢
            simp only [hAct4, ne_eq, not_false_eq_true, ↓reduceIte]
          have hC2 : svmPflLegLockedContribution fData slotIdx s' = (oldLock + topUp).toNat := by
            unfold svmPflLegLockedContribution; dsimp only; dsimp only [lp] at hActS4' hLockS' ⊢
            simp only [hActS4', ne_eq, not_false_eq_true, ↓reduceIte, hLockS']
          have hLtNat : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
          have hTopLe : topUp.toNat ≤ need.toNat := by
            dsimp only [topUp]
            by_cases hlt : need < s4.readU64 (fData + PflOff.capital)
            · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
            · simp only [hlt, ↓reduceIte]; exact Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
          have hSubNat : need.toNat = newMm.toNat - oldLock.toNat :=
            u64_sub_toNat_noWrap (Nat.le_of_lt hLtNat)
          have hAddNoWrap : (oldLock + topUp).toNat = oldLock.toNat + topUp.toNat := by
            have h1 : oldLock.toNat + topUp.toNat < 2 ^ 64 := by
              have := newMm.toNat_lt; omega
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt h1]
          rw [hC1, hC2, hTot4', hAddNoWrap]
          rw [hReadL4a] at hRL
          change (s4b.readU64 (fData + PflOff.totalLockedMm)).toNat = (s4.readU64 (fData + PflOff.totalLockedMm)).toNat + topUp.toNat at hRL
          omega
      · simp only [hTop, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact hEx4
    · have hLt' := hLt; dsimp only [newMm] at hLt'
      simp only [hLt', ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact hEx4

theorem kernel_settleFirewallLoss_preserves_totalLockedMmExact
    (dData mData fData slotIdx posPnl loss posPnl' sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hok : Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) posPnl loss allowBankrupt s = .ok (posPnl', sf) s') :
    (SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s') ∧
    s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    have : slotIdx.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    have : slotIdx.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  have ⟨hMemFW, _⟩ := kernel_settleFirewallLoss_spec dData mData fData lp posPnl loss posPnl' sf allowBankrupt s s'
    hd hm hf slotIdx hIdx rfl hDM hDF hMF hok
  have hFwDisj : ∀ (j : UInt64) (hj : j.toNat < 8) (o w : UInt64) (ho : o.toNat + w.toNat ≤ 104),
      (j = slotIdx → FieldSpan.disjoint ⟨o, w⟩ ⟨LegOff.lockedMm, 8⟩ = true) →
      ∀ x, inSpan (Program.legPtrAt fData j + o) w x → ¬ SettleFirewallFootprint dData mData fData lp allowBankrupt x := by
    intro j hj o w ho hSelf x hx hr
    have hLpJ := legPtrAt_spanValid hf hj
    have hDisjDJ : spansDisjoint dData DexOff.size (Program.legPtrAt fData j) PflOff.legStride := by
      have hL := legPtrAt_toNat hf hj; unfold legOffNat at hL
      have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
      have : j.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
      unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
    have hDisjMJ : spansDisjoint mData MktOff.size (Program.legPtrAt fData j) PflOff.legStride := by
      have hL := legPtrAt_toNat hf hj; unfold legOffNat at hL
      have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
      have : j.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
      unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
    have hxJ := hLpJ.inSpan_sub ho hx
    have hNotD := fun (od : UInt64) (hod : od.toNat + 8 ≤ DexOff.size.toNat) (hd' : inSpan (dData + od) 8 x) =>
      not_inSpan_of_spansDisjoint hDisjDJ hxJ (hd.inSpan_sub hod hd')
    have hNotM := fun (om : UInt64) (hom : om.toNat + 8 ≤ MktOff.size.toNat) (hm' : inSpan (mData + om) 8 x) =>
      not_inSpan_of_spansDisjoint hDisjMJ hxJ (hm.inSpan_sub hom hm')
    have hNotH := fun (oh : UInt64) (hoh : oh.toNat + 8 ≤ PflOff.headerSize.toNat) (hh' : inSpan (fData + oh) 8 x) =>
      not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hxJ (hHdrV.inSpan_sub hoh hh')
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
    · exact hNotD DexOff.totalInsurance (by decide) h
    · exact hNotM MktOff.insurance (by decide) h
    · exact hNotM MktOff.insFronted (by decide) h
    · exact hNotM MktOff.cumRepaid (by decide) h
    · exact hNotH PflOff.capital (by decide) h
    · exact hNotH PflOff.totalLockedMm (by decide) h
    · by_cases hEq : j = slotIdx
      · subst hEq; exact spanValid_field_disj hLpV ho (by decide) (hSelf rfl) hx h
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hIdx hj (Ne.symm hEq)) hxJ (hLpV.inSpan_sub (by decide) h)
    · exact hNotD DexOff.totalCapital (by decide) h
    · exact hNotD DexOff.totalResidual (by decide) h
    · exact hNotM MktOff.realizedPool (by decide) h
    · exact hNotM MktOff.totalPosPnl (by decide) h
    · exact hNotM MktOff.buffer (by decide) h
    · exact hNotD DexOff.totalBuffer (by decide) h
    · exact hNotM MktOff.cumBadDebtPaid (by decide) h
  have hAct2 : s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) :=
    hMemFW _ (hFwDisj slotIdx hIdx LegOff.active 1 (by decide) (fun _ => by decide) _ (inSpan_self_one _))
  refine ⟨fun hEx => ?_, hAct2⟩
  -- Peel `settleFirewallLoss` just for `s'.readU64 (lp + LegOff.lockedMm)` vs `s'.readU64 (fData + PflOff.totalLockedMm)`
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
  unfold Program.settleFirewallLoss at hok
  rcases do_if_jp_ok hok with ⟨s1, h1, hok⟩
  have hM01 : memEqOutside s1.mem s.mem (inSpan (mData + MktOff.totalPosPnl) 8) := by
    rcases ite_sol_cases h1 with hPos | hZ
    · exact (subU64At_step hm (by decide) hPos).1
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact memEqOutside_refl _ _
  have hok := bind_loadU64_ok hok
  rcases do_if_jp_ok hok with ⟨s2, h2, hok⟩
  have hM12 : memEqOutside s2.mem s1.mem (inSpan (fData + PflOff.capital) 8) := by
    rcases ite_sol_cases h2 with hPos | hZ
    · rw [storeU64_ok_iff] at hPos; subst s2; intro x hx; exact mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) hx
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact memEqOutside_refl _ _
  have hok := bind_loadU64_ok hok
  rcases do_if2_jp_ok hok with ⟨s3, h3, hok⟩
  have hLock1 : s2.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange hNW_L fun x hx => by
      rw [hM12 x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)),
          hM01 x (fun h => not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hx) (hm.inSpan_sub (by decide) h))]
  have hTot1 : s2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => by
      rw [hM12 x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
          hM01 x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)]
  have hDelta23 :
      (s3.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat =
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s3.readU64 (lp + LegOff.lockedMm)).toNat ∧
      memEqOutside s'.mem s3.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x)) := by
    have hTail : memEqOutside s'.mem s3.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x)) := by
      have hCreditSub : ∀ x, CreditLoserFootprint dData mData x →
          inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x := fun x hr => by
        rcases hr with h | h | h | h | h | h
        · exact Or.inr (hm.inSpan_sub (by decide) h)
        · exact Or.inr (hm.inSpan_sub (by decide) h)
        · exact Or.inl (hd.inSpan_sub (by decide) h)
        · exact Or.inr (hm.inSpan_sub (by decide) h)
        · exact Or.inr (hm.inSpan_sub (by decide) h)
        · exact Or.inl (hd.inSpan_sub (by decide) h)
      have hWoSub : ∀ x, WriteOffShortfallFootprint dData mData allowBankrupt x →
          inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x := fun x ⟨_, hr⟩ => by
        rcases hr with h | h | h | h
        · exact Or.inr (hm.inSpan_sub (by decide) h)
        · exact Or.inl (hd.inSpan_sub (by decide) h)
        · exact Or.inr (hm.inSpan_sub (by decide) h)
        · exact hCreditSub x h
      rw [bind_ok_iff] at hok; rcases hok with ⟨sf0, s4, hWr, hok⟩
      have hMWr := (kernel_writeOffShortfall_spec dData mData _ sf0 allowBankrupt s3 s4 hd hm hDM hWr).1
      rcases do_if2_jp_ok hok with ⟨s5, h5, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      have hM45 : memEqOutside s5.mem s4.mem (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x) := by
        rcases ite_sol_cases h5 with hPos | hZ
        · rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s4a, hSub, hCr⟩
          have ⟨hMSub, _⟩ := subU64At_step hd (by decide) hSub
          have hMCr := (kernel_creditMarketFromLoser_spec dData mData _ s4a s5 hd hm hDM hCr).1
          intro x hx; rw [hMCr x (fun h => hx (hCreditSub x h)), hMSub x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h)))]
        · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact memEqOutside_refl _ _
      intro x hx
      rw [hM45 x (fun h => hx (Or.inr h)), hMWr x (fun h => hx (Or.inr (hWoSub x h)))]
    refine ⟨?_, hTail⟩
    rcases ite_sol_cases h3 with hPos | hZ
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s3a, hSt, hSub⟩; rw [storeU64_ok_iff] at hSt; subst s3a
      have ⟨hMSub, _, hSubTot⟩ := subU64At_step hf (by decide) hSub
      let rem2 := (loss - (if loss < posPnl then loss else posPnl)) -
        (if loss - (if loss < posPnl then loss else posPnl) < s1.readU64 (fData + PflOff.capital)
         then loss - (if loss < posPnl then loss else posPnl) else s1.readU64 (fData + PflOff.capital))
      let lockDeb := if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)
      have hReadT : (s2.writeU64 (lp + LegOff.lockedMm) (s2.readU64 (lp + LegOff.lockedMm) - lockDeb)).readU64 (fData + PflOff.totalLockedMm) =
          s.readU64 (fData + PflOff.totalLockedMm) := by
        rw [← hTot1]; exact readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          mem_writeU64_outside_span s2 _ x _ hNW_L fun hxL =>
            not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
      have hReadLp : s3.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) - lockDeb := by
        rw [readU64_eq_of_memEqRange hNW_L fun x hx =>
              hMSub x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)),
            SvmState.readU64_writeU64_same]
      have hLe : lockDeb.toNat ≤ (s2.readU64 (lp + LegOff.lockedMm)).toNat := by
        dsimp only [lockDeb]; by_cases h : rem2 < s2.readU64 (lp + LegOff.lockedMm)
        · simp only [h, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
        · simp only [h, ↓reduceIte]; exact Nat.le_refl _
      rw [hReadT] at hSubTot
      change (s3.readU64 (fData + PflOff.totalLockedMm)).toNat + lockDeb.toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat at hSubTot
      have hLpSub : (s3.readU64 (lp + LegOff.lockedMm)).toNat = (s2.readU64 (lp + LegOff.lockedMm)).toNat - lockDeb.toNat := by
        rw [hReadLp, u64_sub_toNat_noWrap hLe]
      rw [hLock1] at hLe
      rw [hLpSub, hLock1]; omega
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; rw [hTot1, hLock1]
  rcases hDelta23 with ⟨hD23, hTail⟩
  have hPostTot : s'.readU64 (fData + PflOff.totalLockedMm) = s3.readU64 (fData + PflOff.totalLockedMm) :=
    hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hTail fun x hx hr =>
      hr.elim (fun hd' => not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) hx) hd')
        (fun hm' => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) hx) hm')
  have hPostLpLock : s'.readU64 (lp + LegOff.lockedMm) = s3.readU64 (lp + LegOff.lockedMm) :=
    hLpV.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) hTail fun x hx hr =>
      hr.elim (fun hd' => not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub (by decide) hx) hd')
        (fun hm' => not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hx) hm')
  refine svmPflTotalLockedMmExact_of_single_slot_delta hIdx (fun j hj hne => ?_) ?_ hEx
  · have hLpJ := legPtrAt_spanValid hf hj
    have hA : s'.readU8 (Program.legPtrAt fData j + LegOff.active) = s.readU8 (Program.legPtrAt fData j + LegOff.active) :=
      hMemFW _ (hFwDisj j hj LegOff.active 1 (by decide) (fun _ => by decide) _ (inSpan_self_one _))
    have hL : s'.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData j + LegOff.lockedMm) :=
      hLpJ.memEqOutside_readU64 (off := LegOff.lockedMm) (by decide) (memEqOutside_weaken hMemFW fun _ h => Or.inr h)
        fun x hx hr => hFwDisj j hj LegOff.lockedMm 8 (by decide) (fun h => absurd h hne) x hx hr
    unfold svmPflLegLockedContribution; dsimp only; rw [hA, hL]
  · have hC1 : svmPflLegLockedContribution fData slotIdx s = (s.readU64 (lp + LegOff.lockedMm)).toNat := by
      unfold svmPflLegLockedContribution; dsimp only; dsimp only [lp] at hAct ⊢
      simp only [hAct, ne_eq, not_false_eq_true, ↓reduceIte]
    have hC2 : svmPflLegLockedContribution fData slotIdx s' = (s'.readU64 (lp + LegOff.lockedMm)).toNat := by
      unfold svmPflLegLockedContribution; dsimp only; dsimp only [lp] at hAct2 ⊢
      have hAct' : s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by rw [hAct2]; exact hAct
      simp only [hAct', ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hC1, hC2, hPostTot, hPostLpLock]; exact hD23

private theorem accMem_of_mulDiv64 {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') : AccMemUnchanged s s' :=
  have ⟨_, _, _, hMem⟩ := Math.mulDiv64_ok_spec a b d q s s' hSp.1 h
  fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSp.2; omega)))

private theorem accMem_of_mulDiv64Ceil {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : AccMemUnchanged s s' :=
  have ⟨_, _, _, hMem⟩ := Math.mulDiv64Ceil_ok_spec a b d q s s' hSp.1 h
  fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSp.2; omega)))

private theorem accMem_of_mulDiv64Sat {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64Sat a b d s = .ok q s') : AccMemUnchanged s s' := by
  unfold Program.mulDiv64Sat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, hs'⟩; subst s'; exact AccMemUnchanged.refl s
  · exact accMem_of_mulDiv64 hSp hMd

private theorem accMem_of_mulDiv64CeilSat {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64CeilSat a b d s = .ok q s') : AccMemUnchanged s s' := by
  unfold Program.mulDiv64CeilSat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, hs'⟩; subst s'; exact AccMemUnchanged.refl s
  · rw [bind_ok_iff] at hMd; rcases hMd with ⟨qv, s1, h1, h2⟩
    have hs' : s' = s1 := by
      rcases ite_sol_cases h2 with hM | h2
      · exact ((pure_ok_iff _ _ _ _).mp hM).2
      · rcases ite_sol_cases h2 with hLo | hHi
        · rcases ite_sol_cases hLo with h0 | h1'
          · exact ((pure_ok_iff _ _ _ _).mp h0).2
          · exact ((pure_ok_iff _ _ _ _).mp h1').2
        · rcases ite_sol_cases hHi with h0 | h1'
          · exact ((pure_ok_iff _ _ _ _).mp h0).2
          · exact ((pure_ok_iff _ _ _ _).mp h1').2
    subst hs'; exact accMem_of_mulDiv64 hSp h1

private theorem accMem_of_deriveAdlU64 {oi rb r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.deriveAdlU64 oi rb s = .ok r s') : AccMemUnchanged s s' := by
  unfold Program.deriveAdlU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact AccMemUnchanged.refl s
  · exact accMem_of_mulDiv64 hSp hNz

private theorem accMem_of_computeMarginReq {q p bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : Program.computeMarginReq q p bps s = .ok r s') : AccMemUnchanged s s' := by
  unfold Program.computeMarginReq at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact AccMemUnchanged.refl s
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨_, s1, h1, h2⟩
    have c1 := cf_mulDiv64Ceil (hSp.mono (by omega)) h1
    exact (accMem_of_mulDiv64Ceil (hSp.mono (by omega)) h1).trans (accMem_of_mulDiv64Ceil (c1.1.room_after (need := 8) hSp) h2)

private theorem accMem_of_postAdlRawAddU64 {qty oiS rS r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.postAdlRawAddU64 qty oiS rS s = .ok r s') : AccMemUnchanged s s' := by
  unfold Program.postAdlRawAddU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact AccMemUnchanged.refl s
  · have ⟨_, hNz⟩ := bind_require_ok hNz
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact AccMemUnchanged.refl s
    · have ⟨_, hNe⟩ := bind_require_ok hNe
      rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      exact accMem_of_mulDiv64 hSp hMd

private theorem accMem_of_getClockSlot {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Program.getClockSlot s = .ok r s') : AccMemUnchanged s s' := by
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have h40 : 40 ≤ s.stackSp.toNat := by have := hSp.1; omega
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40u]; exact h40), h40u]
  have hNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have : (s.stackSp - 40).toNat = 0 := by rw [h0]; rfl
    have := hSp.1; omega
  have ⟨_, _, hMem⟩ := getClockSlot_ok_spec r s s' h40 hNe ((prog_getClockSlot_ok_iff_leanSVM r s s').mp h)
  exact fun x hx => hMem x (fun hin => by unfold inSpan at hin; rw [hSubNat, h40u] at hin; have := hSp.2; omega)

private theorem legActive_not_in_stack {fData slotIdx : Ptr} (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (h : (Program.legPtrAt fData slotIdx + LegOff.active).toNat < STACK_MEM_HI.toNat) : False := by
  have hLp := legPtrAt_spanValid hf hIdx
  have hIn := hLp.inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold inSpan at hIn; have := hLp.1; have := hIn.1; omega

theorem kernel_settleAndRefreshLeg_preserves_totalLockedMmExact
    (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    (SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s') ∧
    s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    have : slotIdx.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    have : slotIdx.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  have hPresReal : ∀ (pp : UInt64) (ret : UInt64) (st st' : SvmState), StackRoom st 8 →
      Program.realizeWinnerPnl dData mData fData pp st = .ok ret st' →
      (SvmPflTotalLockedMmExact fData st → SvmPflTotalLockedMmExact fData st') ∧
      st'.readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) := fun pp ret st st' hsp hRel => by
    have hRelSpec := kernel_realizeWinnerPnl_spec dData mData fData pp ret st st' hd hm hf hDM hDF hMF hsp hRel
    have hMemR := hRelSpec.1
    have hNotR : ∀ x, inSpan (fData + PflOff.totalLockedMm) 8 x → ¬ RealizeWinnerFootprint dData mData fData x := fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
    have hNotRLeg : ∀ j : UInt64, j.toNat < 8 →
        ∀ x, inSpan (Program.legPtrAt fData j) PflOff.legStride x → ¬ RealizeWinnerFootprint dData mData fData x := fun j hj x hx hr => by
      have hDisjDJ : spansDisjoint dData DexOff.size (Program.legPtrAt fData j) PflOff.legStride := by
        have hL := legPtrAt_toNat hf hj; unfold legOffNat at hL
        have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
        have : j.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
        unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
      have hDisjMJ : spansDisjoint mData MktOff.size (Program.legPtrAt fData j) PflOff.legStride := by
        have hL := legPtrAt_toNat hf hj; unfold legOffNat at hL
        have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
        have : j.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
        unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDisjDJ hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMJ hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMJ hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMJ hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDJ hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDJ hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMJ hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMJ hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
    refine ⟨svmPflTotalLockedMmExact_of_memEqOutside hf hMemR hNotR (fun j hj =>
      ⟨fun x hx => hNotRLeg j hj x ((legPtrAt_spanValid hf hj).inSpan_sub (by decide) hx),
       fun x hx => hNotRLeg j hj x ((legPtrAt_spanValid hf hj).inSpan_sub (by decide) hx)⟩), ?_⟩
    have hIn := hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)
    exact hMemR _ fun hr => hr.elim (fun h => legActive_not_in_stack hf hIdx h) (hNotRLeg slotIdx hIdx _ hIn)
  have hPresStoreLp : ∀ (o v : UInt64) (hf' : o.toNat + 8 ≤ 104)
      (_ : ({ off := LegOff.active, size := 1 } : FieldSpan).disjoint { off := o, size := 8 } = true)
      (_ : ({ off := LegOff.lockedMm, size := 8 } : FieldSpan).disjoint { off := o, size := 8 } = true)
      (st : SvmState),
      (SvmPflTotalLockedMmExact fData st → SvmPflTotalLockedMmExact fData (st.writeU64 (lp + o) v)) ∧
      (st.writeU64 (lp + o) v).readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) := fun o v hf' dA dL st => by
    have hNW := (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hM : memEqOutside (st.writeU64 (lp + o) v).mem st.mem (MemStackOr (inSpan (lp + o) 8)) := fun x hx =>
      mem_writeU64_outside_span st _ x _ hNW fun hin => hx (Or.inr hin)
    refine ⟨svmPflTotalLockedMmExact_of_memEqOutside hf hM
      (fun x hx hr => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hr) (hHdrV.inSpan_sub (by decide) hx))
      (fun j hj => by
        by_cases hEq : j = slotIdx
        · subst hEq
          exact ⟨fun x hx hr => spanValid_field_disj hLpV (by decide) hf' dA hx hr,
                 fun x hx hr => spanValid_field_disj hLpV (by decide) hf' dL hx hr⟩
        · exact ⟨fun x hx hr => not_inSpan_of_spansDisjoint (spansDisjoint_symm (legPtrAt_disj_slots hf hj hIdx hEq))
                   ((legPtrAt_spanValid hf hj).inSpan_sub (by decide) hx) (hLpV.inSpan_sub hf' hr),
                 fun x hx hr => not_inSpan_of_spansDisjoint (spansDisjoint_symm (legPtrAt_disj_slots hf hj hIdx hEq))
                   ((legPtrAt_spanValid hf hj).inSpan_sub (by decide) hx) (hLpV.inSpan_sub hf' hr)⟩),
      mem_writeU64_outside_span st _ _ _ hNW (spanValid_field_disj hLpV (by decide) hf' dA (inSpan_self_one _))⟩
  have hPresMkt : ∀ {st st' : SvmState},
      memEqOutside st'.mem st.mem (MemStackOr (inSpan mData MktOff.size)) →
      (SvmPflTotalLockedMmExact fData st → SvmPflTotalLockedMmExact fData st') ∧
      st'.readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) := fun {st st'} hM =>
    ⟨svmPflTotalLockedMmExact_of_disjPfl hf hM fun x hx hr => not_inSpan_of_spansDisjoint (spansDisjoint_symm hMF) hr hx,
     hM _ fun hr => hr.elim (fun h => legActive_not_in_stack hf hIdx h)
       (fun hm' => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _))) hm')⟩
  have hTail : ∀ (pp sf0 : UInt64) (st : SvmState), StackRoom st 48 →
      st.readU8 (lp + LegOff.active) ≠ 0 →
      (do let posPnl ← Program.realizeWinnerPnl dData mData fData pp
          storeU64 lp LegOff.posPnl posPnl
          Program.syncLegMargins mData fData slotIdx curSlot
          return sf0) st = .ok sf s' →
      (SvmPflTotalLockedMmExact fData st → SvmPflTotalLockedMmExact fData s') ∧
      s'.readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) := fun pp sf0 st hsp hA ht => by
    rw [bind_ok_iff] at ht; rcases ht with ⟨pp2, s2, hRel, ht⟩
    have c2 := cf_realizeWinnerPnl hd hm hf (hsp.mono (by omega)) hRel
    have p2 := hPresReal pp pp2 st s2 (hsp.mono (by omega)) hRel
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s3, hSt, ht⟩; rw [storeU64_ok_iff] at hSt; subst s3
    have p3 := hPresStoreLp LegOff.posPnl pp2 (by decide) (by decide) (by decide) s2
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s4, hSy, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
    have hA4 : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU8 (lp + LegOff.active) ≠ 0 := by
      rw [p3.2, p2.2]; exact hA
    have p4 := kernel_syncLegMargins_preserves_totalLockedMmExact mData fData slotIdx curSlot (s2.writeU64 (lp + LegOff.posPnl) pp2) s4
      hf hIdx (c2.1.room_after (need := 40) (by have := hsp; omega)) hA4 hSy
    exact ⟨fun h => p4.1 (p3.1 (p2.1 h)), p4.2.trans (p3.2.trans p2.2)⟩
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  dsimp only at hok
  rcases ite_sol_cases hok with hActBranch | hNo
  · have hActBranch := bind_loadU64_ok hActBranch; have hActBranch := bind_loadU64_ok hActBranch
    have hAfterK : ∀ (pp sf0 : UInt64) (st : SvmState), StackRoom st 48 →
        st.readU8 (lp + LegOff.active) ≠ 0 →
        (do storeU64 lp LegOff.entryK
              (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            let posPnl ← Program.realizeWinnerPnl dData mData fData pp
            storeU64 lp LegOff.posPnl posPnl
            Program.syncLegMargins mData fData slotIdx curSlot
            return sf0) st = .ok sf s' →
        (SvmPflTotalLockedMmExact fData st → SvmPflTotalLockedMmExact fData s') ∧
        s'.readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) := fun pp sf0 st hsp hA hk => by
      rw [bind_ok_iff] at hk; rcases hk with ⟨_, sb, hSt, hk⟩; rw [storeU64_ok_iff] at hSt; subst sb
      let kSide := s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      have pb := hPresStoreLp LegOff.entryK kSide (by decide) (by decide) (by decide) st
      have pt := hTail pp sf0 (st.writeU64 (lp + LegOff.entryK) kSide) hsp (by rw [pb.2]; exact hA) hk
      exact ⟨fun h => pt.1 (pb.1 h), pt.2.trans pb.2⟩
    rcases ite_sol_cases hActBranch with hG | hL
    · rw [bind_ok_iff] at hG; rcases hG with ⟨_, sb, hMd, hCr⟩
      have cb := cf_mulDiv64Sat (hSp.mono (by omega)) hMd
      have ab := accMem_of_mulDiv64Sat (hSp.mono (by omega)) hMd
      have pb : (SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData sb) ∧
          sb.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) :=
        ⟨svmPflTotalLockedMmExact_of_accMemUnchanged hf ab, (accMem_preserves_leg_fields hf hIdx ab).1⟩
      rw [bind_ok_iff] at hCr; rcases hCr with ⟨pp', sc, hCs, hK⟩
      unfold Program.creditSatGain at hCs
      have hCs := bind_loadU64_ok hCs
      rw [bind_ok_iff] at hCs; rcases hCs with ⟨_, sd, hSt, hR2⟩; rw [storeU64_ok_iff] at hSt
      rw [pure_ok_iff] at hR2; rcases hR2 with ⟨_, rfl⟩
      have hMCr : memEqOutside sc.mem sb.mem (MemStackOr (inSpan mData MktOff.size)) := fun x hx => by
        rw [hSt]; exact mem_writeU64_outside_span sb _ x _
          (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
          fun hin => hx (Or.inr (hm.inSpan_sub (by decide) hin))
      have pc := hPresMkt hMCr
      have hSpC : StackRoom sc 48 := by
        have hEqSp : sc.stackSp = sb.stackSp := by rw [hSt]; rfl
        have hSpB := cb.1.room_after (need := 48) hSp
        unfold StackRoom at hSpB ⊢; rw [hEqSp]; exact hSpB
      have pk := hAfterK pp' 0 sc hSpC (by rw [pc.2, pb.2]; exact hAct) hK
      exact ⟨fun h => pk.1 (pc.1 (pb.1 h)), pk.2.trans (pc.2.trans pb.2)⟩
    · rcases ite_sol_cases hL with hLoss | hEq
      · rw [bind_ok_iff] at hLoss; rcases hLoss with ⟨_, sb, hMd, hLoss⟩
        have cb := cf_mulDiv64CeilSat (hSp.mono (by omega)) hMd
        have ab := accMem_of_mulDiv64CeilSat (hSp.mono (by omega)) hMd
        have pb : (SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData sb) ∧
            sb.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) :=
          ⟨svmPflTotalLockedMmExact_of_accMemUnchanged hf ab, (accMem_preserves_leg_fields hf hIdx ab).1⟩
        rw [bind_ok_iff] at hLoss; rcases hLoss with ⟨⟨pp', sf'⟩, sc, hFl, hLoss⟩
        have pc := kernel_settleFirewallLoss_preserves_totalLockedMmExact dData mData fData slotIdx _ _ pp' sf'
          allowBankrupt sb sc hd hm hf hIdx hDM hDF hMF (by rw [pb.2]; exact hAct) hFl
        have hSpC : StackRoom sc 48 := by
          have ⟨_, hStFl, _⟩ := kernel_settleFirewallLoss_spec dData mData fData lp _ _ pp' sf' allowBankrupt sb sc
            hd hm hf slotIdx hIdx rfl hDM hDF hMF hFl
          have : sc.stackSp = sb.stackSp := hStFl
          have hStB := cb.1.room_after (need := 48) hSp
          unfold StackRoom at hStB ⊢; rw [this]; exact hStB
        rcases ite_sol_cases hLoss with hW | hP
        · have hW := bind_loadU8_ok hW
          rcases ite_sol_cases hW with hWD | hNoWD
          · rw [bind_ok_iff] at hWD; rcases hWD with ⟨_, sd1, hSt1, hK⟩
            rw [storeU8_ok_iff] at hSt1
            have hMWd : memEqOutside sd1.mem sc.mem (MemStackOr (inSpan mData MktOff.size)) := fun x hx => by
              rw [hSt1]; exact mem_writeU8_outside sc _ x _ fun hin => hx (Or.inr (hm.inSpan_sub (by decide) hin))
            have pd := hPresMkt hMWd
            have hSpD1 : StackRoom sd1 48 := by
              have hEqSp : sd1.stackSp = sc.stackSp := by rw [hSt1]; rfl
              unfold StackRoom at hSpC ⊢; rw [hEqSp]; exact hSpC
            have pk := hAfterK pp' sf' sd1 hSpD1 (by rw [pd.2, pc.2, pb.2]; exact hAct) hK
            exact ⟨fun h => pk.1 (pd.1 (pc.1 (pb.1 h))), pk.2.trans (pd.2.trans (pc.2.trans pb.2))⟩
          · have pk := hAfterK pp' sf' sc hSpC (by rw [pc.2, pb.2]; exact hAct) hNoWD
            exact ⟨fun h => pk.1 (pc.1 (pb.1 h)), pk.2.trans (pc.2.trans pb.2)⟩
        · have pk := hAfterK pp' sf' sc hSpC (by rw [pc.2, pb.2]; exact hAct) hP
          exact ⟨fun h => pk.1 (pc.1 (pb.1 h)), pk.2.trans (pc.2.trans pb.2)⟩
      · exact hAfterK _ 0 s (hSp.mono (by omega)) hAct hEq
  · exact hTail _ 0 s (hSp.mono (by omega)) hAct hNo

theorem kernel_creditLegRaw_preserves_totalLockedMmExact
    (mData fData slotIdx : UInt64) (targetSide : UInt8) (rawAdd curSlot : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 40)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hok : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    (SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s') ∧
    s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  unfold Program.creditLegRaw at hok
  have hok := bind_loadU8_ok hok
  have hS1 : ∃ s1, memEqOutside s1.mem s.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.entryK) 8 x) ∧
      s1.stackSp = s.stackSp ∧
      (do Program.addU64At lp LegOff.rawBasis rawAdd; Program.syncLegMargins mData fData slotIdx curSlot) s1 = .ok () s' := by
    by_cases hFl : (s.readU8 (lp + LegOff.side) == SIDE_FLAT) = true
    · have hFl' : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT) = true := hFl
      simp only [hFl', ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, wa, hFl⟩; rw [storeU8_ok_iff] at wa; subst sa
      have hFl := bind_loadU64_ok hFl
      rw [bind_ok_iff] at hFl; rcases hFl with ⟨_, sb, wb, hFl⟩; rw [storeU64_ok_iff] at wb; subst sb
      rw [bind_ok_iff] at hFl; rcases hFl with ⟨_, s1, hAddA, hRest⟩
      have ⟨hMc, hSpC, _⟩ := addU64At_step hm (by decide) hAddA
      refine ⟨s1, fun x hx => ?_, hSpC, hRest⟩
      rw [hMc x (fun h => hx (Or.inl h)),
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
            (fun h => hx (Or.inr (Or.inr h))),
          mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inl h)))]
    · have hFlF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT) = false := Bool.eq_false_iff.mpr hFl
      simp only [hFlF, Bool.false_eq_true, ↓reduceIte] at hok
      exact ⟨s, memEqOutside_refl _ _, rfl, hok⟩
  rcases hS1 with ⟨s1, hM01, hSp1Eq, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hAdd, hSy⟩
  have ⟨hM2, hSp2, _⟩ := addU64At_step hLpV (by decide) hAdd
  have hM02 : memEqOutside s2.mem s.mem (MemStackOr (fun x =>
      inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨
      inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x)) := fun x hx => by
    rw [hM2 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        hM01 x (fun h => hx (Or.inr (by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))))]
  have hEx2 : SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s2 :=
    svmPflTotalLockedMmExact_of_memEqOutside hf hM02
      (fun x hx hr => by
        rcases hr with h | h | h | h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx))
      (fun j hj => by
        have hLpJ := legPtrAt_spanValid hf hj
        have hDisjOr : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 104 →
            ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.side, size := 1 } = true →
            ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.entryK, size := 8 } = true →
            ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.rawBasis, size := 8 } = true →
            ∀ x, inSpan (Program.legPtrAt fData j + o) w x →
            (inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨
             inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) → False :=
          fun o w hf' d1 d2 d3 x hx hr => by
          rcases hr with h | h | h | h
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hj (hLpJ.inSpan_sub hf' hx)) (hm.inSpan_sub (by decide) h)
          · by_cases hEq : j = slotIdx
            · subst hEq; exact spanValid_field_disj hLpV hf' (by decide) d1 hx h
            · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (legPtrAt_disj_slots hf hj hIdx hEq)) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
          · by_cases hEq : j = slotIdx
            · subst hEq; exact spanValid_field_disj hLpV hf' (by decide) d2 hx h
            · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (legPtrAt_disj_slots hf hj hIdx hEq)) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
          · by_cases hEq : j = slotIdx
            · subst hEq; exact spanValid_field_disj hLpV hf' (by decide) d3 hx h
            · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (legPtrAt_disj_slots hf hj hIdx hEq)) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
        exact ⟨hDisjOr LegOff.active 1 (by decide) (by decide) (by decide) (by decide),
               hDisjOr LegOff.lockedMm 8 (by decide) (by decide) (by decide) (by decide)⟩)
  have hAct2 : s2.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) :=
    hM02 _ fun hr => by
      have h1 := inSpan_self_one (lp + LegOff.active)
      rcases hr with h | h | h | h | h
      · exact legActive_not_in_stack hf hIdx h
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h1)) (hm.inSpan_sub (by decide) h)
      · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) h1 h
      · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) h1 h
      · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) h1 h
  have hSp2r : StackRoom s2 40 := by unfold StackRoom at hSp ⊢; rw [hSp2, hSp1Eq]; exact hSp
  have p3 := kernel_syncLegMargins_preserves_totalLockedMmExact mData fData slotIdx curSlot s2 s'
    hf hIdx hSp2r (by rw [hAct2]; exact hAct) hSy
  exact ⟨fun h => p3.1 (hEx2 h), p3.2.trans hAct2⟩

theorem kernel_debitLegRaw_preserves_totalLockedMmExact
    (mData fData slotIdx rawSub curSlot : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 40)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    (SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s') ∧
    s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  unfold Program.debitLegRaw at hok
  have hok := bind_loadU64_ok hok
  let rNew := s.readU64 (lp + LegOff.rawBasis) - rawSub
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, w1, hok⟩; rw [storeU64_ok_iff] at w1; subst s1
  rcases cf_if_unit2_jp hok with ⟨s2, hClr, hSy⟩
  have hP12 : memEqOutside s2.mem (s.writeU64 (lp + LegOff.rawBasis) rNew).mem
      (fun x => inSpan (lp + LegOff.side) 1 x ∨ inSpan (mData + MktOff.activeLegs) 8 x) ∧
      s2.stackSp = s.stackSp := by
    rcases hClr with ⟨sa, wa, wb⟩ | rfl
    · rw [storeU8_ok_iff] at wa; subst sa
      have ⟨hMb, hSpb, _⟩ := subU64At_step hm (by decide) wb
      exact ⟨fun x hx => by rw [hMb x (fun h => hx (Or.inr h)), mem_writeU8_outside _ _ x _ (fun h => hx (Or.inl h))], hSpb⟩
    · exact ⟨memEqOutside_refl _ _, rfl⟩
  have hM02 : memEqOutside s2.mem s.mem (MemStackOr (fun x =>
      inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.rawBasis) 8 x)) := fun x hx => by
    rw [hP12.1 x (fun h => hx (Or.inr (by rcases h with h | h; exact Or.inr (Or.inl h); exact Or.inl h))),
        mem_writeU64_outside_span s _ x _ (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (fun h => hx (Or.inr (Or.inr (Or.inr h))))]
  have hEx2 : SvmPflTotalLockedMmExact fData s → SvmPflTotalLockedMmExact fData s2 :=
    svmPflTotalLockedMmExact_of_memEqOutside hf hM02
      (fun x hx hr => by
        rcases hr with h | h | h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx))
      (fun j hj => by
        have hLpJ := legPtrAt_spanValid hf hj
        have hDisjOr : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 104 →
            ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.side, size := 1 } = true →
            ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.rawBasis, size := 8 } = true →
            ∀ x, inSpan (Program.legPtrAt fData j + o) w x →
            (inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.rawBasis) 8 x) → False :=
          fun o w hf' d1 d2 x hx hr => by
          rcases hr with h | h | h
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hj (hLpJ.inSpan_sub hf' hx)) (hm.inSpan_sub (by decide) h)
          · by_cases hEq : j = slotIdx
            · subst hEq; exact spanValid_field_disj hLpV hf' (by decide) d1 hx h
            · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (legPtrAt_disj_slots hf hj hIdx hEq)) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
          · by_cases hEq : j = slotIdx
            · subst hEq; exact spanValid_field_disj hLpV hf' (by decide) d2 hx h
            · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (legPtrAt_disj_slots hf hj hIdx hEq)) (hLpJ.inSpan_sub hf' hx) (hLpV.inSpan_sub (by decide) h)
        exact ⟨hDisjOr LegOff.active 1 (by decide) (by decide) (by decide),
               hDisjOr LegOff.lockedMm 8 (by decide) (by decide) (by decide)⟩)
  have hAct2 : s2.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) :=
    hM02 _ fun hr => by
      have h1 := inSpan_self_one (lp + LegOff.active)
      rcases hr with h | h | h | h
      · exact legActive_not_in_stack hf hIdx h
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h1)) (hm.inSpan_sub (by decide) h)
      · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) h1 h
      · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) h1 h
  have hSp2r : StackRoom s2 40 := by unfold StackRoom at hSp ⊢; rw [hP12.2]; exact hSp
  have p3 := kernel_syncLegMargins_preserves_totalLockedMmExact mData fData slotIdx curSlot s2 s'
    hf hIdx hSp2r (by rw [hAct2]; exact hAct) hSy
  exact ⟨fun h => p3.1 (hEx2 h), p3.2.trans hAct2⟩

theorem kernel_bilateralReduceCore_preserves_totalLockedMmExact
    (mData fLData fSData slotL slotS qty redL redS curSlot : UInt64)
    (reqPos : Bool) (s s' : SvmState)
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 112)
    (hActL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0)
    (hActS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0)
    (hok : Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot reqPos s = .ok () s') :
    (SvmPflTotalLockedMmExact fLData s → SvmPflTotalLockedMmExact fLData s') ∧
    (SvmPflTotalLockedMmExact fSData s → SvmPflTotalLockedMmExact fSData s') := by
  unfold Program.bilateralReduceCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨adlL', s1, hDL, hok⟩
  have c1 := cf_deriveAdlU64 (hSp.mono (by omega)) hDL
  have a1 := accMem_of_deriveAdlU64 (hSp.mono (by omega)) hDL
  have hSp1 : StackRoom s1 104 := c1.1.room_after (need := 104) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨adlS', s2, hDS, hok⟩
  have c2 := cf_deriveAdlU64 (hSp1.mono (by omega)) hDS
  have a2 := accMem_of_deriveAdlU64 (hSp1.mono (by omega)) hDS
  have hSp2 : StackRoom s2 96 := c2.1.room_after (need := 96) hSp1
  have hOptEff : ∀ (rest : SolanaM Unit),
      (if reqPos = true then do
        if s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL > 0 then do
          let __do_lift ← Math.mulDiv64 (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL) adlL' ADL_ONE
          SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
        else pure ()
        if s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS > 0 then do
          let __do_lift ← Math.mulDiv64 (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS) adlS' ADL_ONE
          SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
        else pure ()
        rest
      else rest) s2 = .ok () s' → ∃ s4, AccMemUnchanged s s4 ∧ StackRoom s4 80 ∧ rest s4 = .ok () s' := fun rest hE => by
    have hAcc02 : AccMemUnchanged s s2 := a1.trans a2
    rcases ite_sol_cases hE with hReq | hNoReq
    · have hEL : ∀ (r2 : SolanaM Unit),
          (if s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL > 0 then do
            let __do_lift ← Math.mulDiv64 (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL) adlL' ADL_ONE
            SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
            r2
          else r2) s2 = .ok () s' → ∃ s3, AccMemUnchanged s2 s3 ∧ StackRoom s3 88 ∧ r2 s3 = .ok () s' := fun r2 h1 => by
        rcases ite_sol_cases h1 with hP | hZ
        · rw [bind_ok_iff] at hP; rcases hP with ⟨_, s3, hMd, hP⟩
          have ⟨_, hR⟩ := bind_require_ok hP
          have c3 := cf_mulDiv64 (hSp2.mono (by omega)) hMd
          have a3 := accMem_of_mulDiv64 (hSp2.mono (by omega)) hMd
          exact ⟨s3, a3, c3.1.room_after (need := 88) hSp2, hR⟩
        · exact ⟨s2, AccMemUnchanged.refl _, hSp2.mono (by omega), hZ⟩
      rcases hEL _ hReq with ⟨s3, a3, hSp3, hReq⟩
      rcases ite_sol_cases hReq with hP | hZ
      · rw [bind_ok_iff] at hP; rcases hP with ⟨_, s4, hMd, hP⟩
        have ⟨_, hR⟩ := bind_require_ok hP
        have c4 := cf_mulDiv64 (hSp3.mono (by omega)) hMd
        have a4 := accMem_of_mulDiv64 (hSp3.mono (by omega)) hMd
        exact ⟨s4, (hAcc02.trans a3).trans a4, c4.1.room_after (need := 80) hSp3, hR⟩
      · exact ⟨s3, hAcc02.trans a3, hSp3.mono (by omega), hZ⟩
    · exact ⟨s2, hAcc02, hSp2.mono (by omega), hNoReq⟩
  rcases hOptEff _ hok with ⟨s4, hAcc04, hSp4, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st1, w1, hok⟩; rw [storeU64_ok_iff] at w1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st2, w2, hok⟩; rw [storeU64_ok_iff] at w2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st3, w3, hok⟩; rw [storeU64_ok_iff] at w3
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st4, w4, hok⟩; rw [storeU64_ok_iff] at w4
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, st5, w5, hok⟩; rw [storeU64_ok_iff] at w5
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, w6, hok⟩; rw [storeU64_ok_iff] at w6
  have hM45 : memEqOutside s5.mem s4.mem (MemStackOr (inSpan mData MktOff.size)) := fun x hx => by
    have hW := fun (st : SvmState) (o v : UInt64) (hf' : o.toNat + 8 ≤ MktOff.size.toNat) =>
      mem_writeU64_outside_span st _ x v (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
        fun hin => hx (Or.inr (hm.inSpan_sub hf' hin))
    rw [w6, w5, w4, w3, w2, w1]
    rw [hW _ MktOff.adlShort _ (by decide), hW _ MktOff.adlLong _ (by decide),
        hW _ MktOff.rawBasisShort _ (by decide), hW _ MktOff.rawBasisLong _ (by decide),
        hW _ MktOff.oiShort _ (by decide), hW _ MktOff.oiLong _ (by decide)]
  have hM05 : memEqOutside s5.mem s.mem (MemStackOr (inSpan mData MktOff.size)) := fun x hx =>
    (hM45 x hx).trans (hAcc04 x (by have := STACK_MEM_HI.toNat_lt; intro h; exact hx (Or.inl h)))
  have hL05 : (SvmPflTotalLockedMmExact fLData s → SvmPflTotalLockedMmExact fLData s5) ∧
      s5.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
    refine ⟨svmPflTotalLockedMmExact_of_disjPfl hfL hM05 fun x hx hr => not_inSpan_of_spansDisjoint hMFL hx hr, ?_⟩
    have hIn := (legPtrAt_spanValid hfL hIdxL).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)
    have hEq := hM05 _ fun hr => hr.elim (fun h => legActive_not_in_stack hfL hIdxL h)
      (fun hm' => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdxL hIn) hm')
    rw [show s5.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) from hEq]; exact hActL
  have hS05 : (SvmPflTotalLockedMmExact fSData s → SvmPflTotalLockedMmExact fSData s5) ∧
      s5.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
    refine ⟨svmPflTotalLockedMmExact_of_disjPfl hfS hM05 fun x hx hr => not_inSpan_of_spansDisjoint hMFS hx hr, ?_⟩
    have hIn := (legPtrAt_spanValid hfS hIdxS).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)
    have hEq := hM05 _ fun hr => hr.elim (fun h => legActive_not_in_stack hfS hIdxS h)
      (fun hm' => not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hIdxS hIn) hm')
    rw [show s5.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) from hEq]; exact hActS
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hDebL, hDebS⟩
  have hSp5 : StackRoom s5 80 := by
    have hSpEq : s5.stackSp = s4.stackSp := by rw [w6, w5, w4, w3, w2, w1]; rfl
    unfold StackRoom at hSp4 ⊢; rw [hSpEq]; exact hSp4
  have ⟨hDebLMem, hDebLSt, _⟩ := kernel_debitLegRaw_spec mData fLData slotL redL curSlot s5 s6 hm hfL hIdxL hMFL (hSp5.mono (by omega)) hDebL
  have hSp6 : StackRoom s6 40 := hDebLSt.room_after (need := 40) (hSp5.mono (by omega))
  have ⟨hDebSMem, _⟩ := kernel_debitLegRaw_spec mData fSData slotS redS curSlot s6 s' hm hfS hIdxS hMFS hSp6 hDebS
  have pDebL := kernel_debitLegRaw_preserves_totalLockedMmExact mData fLData slotL redL curSlot s5 s6 hm hfL hIdxL hMFL (hSp5.mono (by omega)) hL05.2 hDebL
  have hS56 : (SvmPflTotalLockedMmExact fSData s5 → SvmPflTotalLockedMmExact fSData s6) ∧
      s6.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
    have hDisj56 : ∀ x, inSpan fSData PflOff.size x → ¬ LegRawFootprint mData fLData slotL x := fun x hx hr =>
      hr.elim (fun hm' => not_inSpan_of_spansDisjoint hMFS hx (hm.inSpan_sub (by decide) hm'))
        (fun hs' => not_inSpan_of_spansDisjoint hLS hx ((syncLegFootprint_sub_pflMut hfL hIdxL hs').subset_pfl hfL))
    refine ⟨svmPflTotalLockedMmExact_of_disjPfl hfS hDebLMem hDisj56, ?_⟩
    have hIn := legPtrAt_inSpan_pfl hfS hIdxS ((legPtrAt_spanValid hfS hIdxS).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _))
    have hEq := hDebLMem _ fun hr => hr.elim (fun h => legActive_not_in_stack hfS hIdxS h) (hDisj56 _ hIn)
    rw [show s6.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = s5.readU8 (Program.legPtrAt fSData slotS + LegOff.active) from hEq]; exact hS05.2
  have pDebS := kernel_debitLegRaw_preserves_totalLockedMmExact mData fSData slotS redS curSlot s6 s' hm hfS hIdxS hMFS hSp6 hS56.2 hDebS
  have hL6' : SvmPflTotalLockedMmExact fLData s6 → SvmPflTotalLockedMmExact fLData s' :=
    svmPflTotalLockedMmExact_of_disjPfl hfL hDebSMem fun x hx hr =>
      hr.elim (fun hm' => not_inSpan_of_spansDisjoint hMFL hx (hm.inSpan_sub (by decide) hm'))
        (fun hs' => not_inSpan_of_spansDisjoint (spansDisjoint_symm hLS) hx ((syncLegFootprint_sub_pflMut hfS hIdxS hs').subset_pfl hfS))
  exact ⟨fun h => hL6' (pDebL.1 (hL05.1 h)), fun h => pDebS.1 (hS56.1 (hS05.1 h))⟩

private theorem applyExecSpread_preserves_totalLockedMmExact
    {mData fLData fSData qty execPrice : UInt64} {clamp : Bool} {s s' : SvmState}
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 16)
    (hok : Program.applyExecSpread mData fLData fSData qty execPrice clamp s = .ok () s') :
    (SvmPflTotalLockedMmExact fLData s → SvmPflTotalLockedMmExact fLData s') ∧
    (SvmPflTotalLockedMmExact fSData s → SvmPflTotalLockedMmExact fSData s') := by
  have ⟨hMem, _⟩ := kernel_applyExecSpread_spec mData fLData fSData qty execPrice clamp s s' hfL hfS hLS hSp hok
  have hDisjCap := fun (fA fB : Ptr) (hfA : PflPtrValid fA) (hfB : PflPtrValid fB) (hAB : spansDisjoint fA PflOff.size fB PflOff.size)
      (hMemAB : memEqOutside s'.mem s.mem (MemStackOr (ApplySpreadFootprint fA fB))) =>
    svmPflTotalLockedMmExact_of_memEqOutside hfA hMemAB
      (fun x hx hr => hr.elim (fun hL => spanValid_field_disj hfA (by decide) (by decide) (by decide) hx hL)
        (fun hS => not_inSpan_of_spansDisjoint hAB (hfB.inSpan_sub (by decide) hS) (hfA.inSpan_sub (by decide) hx)))
      (fun j hj =>
        have hLp := legPtrAt_spanValid hfA hj
        have hHdr : SpanValid fA PflOff.headerSize :=
          ⟨hfA.1, by have := hfA.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
        ⟨fun x hx hr => hr.elim
          (fun hL => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfA hj) (hLp.inSpan_sub (by decide) hx) (hHdr.inSpan_sub (by decide) hL))
          (fun hS => not_inSpan_of_spansDisjoint hAB (hfB.inSpan_sub (by decide) hS) (legPtrAt_inSpan_pfl hfA hj (hLp.inSpan_sub (by decide) hx))),
         fun x hx hr => hr.elim
          (fun hL => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfA hj) (hLp.inSpan_sub (by decide) hx) (hHdr.inSpan_sub (by decide) hL))
          (fun hS => not_inSpan_of_spansDisjoint hAB (hfB.inSpan_sub (by decide) hS) (legPtrAt_inSpan_pfl hfA hj (hLp.inSpan_sub (by decide) hx)))⟩)
  exact ⟨hDisjCap fLData fSData hfL hfS hLS hMem, fun h => by
    have hMemS : memEqOutside s'.mem s.mem (MemStackOr (ApplySpreadFootprint fSData fLData)) :=
      memEqOutside_weaken hMem fun _ h => h.elim Or.inl fun h => Or.inr h.symm
    exact hDisjCap fSData fLData hfS hfL (spansDisjoint_symm hLS) hMemS h⟩

theorem kernel_tradeCore_preserves_totalLockedMmExact
    (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 736)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    (SvmPflTotalLockedMmExact fLData s → SvmPflTotalLockedMmExact fLData s') ∧
    (SvmPflTotalLockedMmExact fSData s → SvmPflTotalLockedMmExact fSData s') := by
  -- Helper: any step with `memEqOutside st'.mem st.mem (MemStackOr (fun x => inSpan fA PflOff.size x))` preserves the OTHER portfolio `fB`
  have hOtherPfl : ∀ {fA fB : Ptr} {st st' : SvmState},
      PflPtrValid fB → spansDisjoint fA PflOff.size fB PflOff.size →
      memEqOutside st'.mem st.mem (MemStackOr (inSpan fA PflOff.size)) →
      SvmPflTotalLockedMmExact fB st → SvmPflTotalLockedMmExact fB st' := fun {fA fB st st'} hfB hAB hM =>
    svmPflTotalLockedMmExact_of_disjPfl hfB hM fun x hx hr => not_inSpan_of_spansDisjoint (spansDisjoint_symm hAB) hr hx
  have hSetRefPres : ∀ {fA fB : Ptr} {slot cur sf : UInt64} {st st' : SvmState},
      PflPtrValid fA → PflPtrValid fB →
      spansDisjoint dData DexOff.size fA PflOff.size → spansDisjoint dData DexOff.size fB PflOff.size →
      spansDisjoint mData MktOff.size fA PflOff.size → spansDisjoint mData MktOff.size fB PflOff.size →
      spansDisjoint fA PflOff.size fB PflOff.size →
      slot.toNat < 8 → StackRoom st 56 →
      st.readU8 (Program.legPtrAt fA slot + LegOff.active) ≠ 0 →
      Program.settleAndRefreshLeg dData mData fA slot cur false st = .ok sf st' →
      ((SvmPflTotalLockedMmExact fA st → SvmPflTotalLockedMmExact fA st') ∧
       (SvmPflTotalLockedMmExact fB st → SvmPflTotalLockedMmExact fB st') ∧
       st'.readU8 (Program.legPtrAt fA slot + LegOff.active) ≠ 0 ∧
       ∀ slotB : UInt64, slotB.toNat < 8 →
         st'.readU8 (Program.legPtrAt fB slotB + LegOff.active) = st.readU8 (Program.legPtrAt fB slotB + LegOff.active)) :=
    fun {fA fB slot cur sf st st'} hfA hfB hDA hDB hMA hMB hAB hIdx hsp hAct hSet => by
      have pA := kernel_settleAndRefreshLeg_preserves_totalLockedMmExact dData mData fA slot cur sf false st st'
        hd hm hfA hIdx hDM hDA hMA hsp hAct hSet
      have ⟨hMem, _⟩ := kernel_settleAndRefreshLeg_spec dData mData fA slot cur sf false st st'
        hd hm hfA hIdx hDM hDA hMA hsp hSet
      have hDisjB : ∀ x, inSpan fB PflOff.size x → ¬ SettleRefreshFootprint dData mData fA slot false x := fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
        · exact not_inSpan_of_spansDisjoint hDB hx (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMB hx (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMB hx (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMB hx (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMB hx (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDB hx (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDB hx (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMB hx (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMB hx (hm.inSpan_sub (by decide) h)
        · exact Bool.noConfusion hcF
        · exact not_inSpan_of_spansDisjoint hAB hx ((syncLegFootprint_sub_pflMut hfA hIdx h).subset_pfl hfA)
      refine ⟨pA.1, svmPflTotalLockedMmExact_of_disjPfl hfB hMem hDisjB, by rw [pA.2]; exact hAct, fun slotB hj => ?_⟩
      have hIn := legPtrAt_inSpan_pfl hfB hj ((legPtrAt_spanValid hfB hj).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _))
      exact hMem _ fun hr => hr.elim (fun h => legActive_not_in_stack hfB hj h) (hDisjB _ hIn)
  have hCredPres : ∀ {fA fB : Ptr} {slot : UInt64} {side : UInt8} {rawAdd cur : UInt64} {st st' : SvmState},
      PflPtrValid fA → PflPtrValid fB →
      spansDisjoint mData MktOff.size fA PflOff.size → spansDisjoint mData MktOff.size fB PflOff.size →
      spansDisjoint fA PflOff.size fB PflOff.size →
      slot.toNat < 8 → StackRoom st 40 →
      st.readU8 (Program.legPtrAt fA slot + LegOff.active) ≠ 0 →
      Program.creditLegRaw mData fA slot side rawAdd cur st = .ok () st' →
      ((SvmPflTotalLockedMmExact fA st → SvmPflTotalLockedMmExact fA st') ∧
       (SvmPflTotalLockedMmExact fB st → SvmPflTotalLockedMmExact fB st') ∧
       ∀ slotB : UInt64, slotB.toNat < 8 →
         st'.readU8 (Program.legPtrAt fB slotB + LegOff.active) = st.readU8 (Program.legPtrAt fB slotB + LegOff.active)) :=
    fun {fA fB slot side rawAdd cur st st'} hfA hfB hMA hMB hAB hIdx hsp hAct hCr => by
      have pA := kernel_creditLegRaw_preserves_totalLockedMmExact mData fA slot side rawAdd cur st st'
        hm hfA hIdx hMA hsp hAct hCr
      have ⟨hMem, _⟩ := kernel_creditLegRaw_spec mData fA slot side rawAdd cur st st' hm hfA hIdx hMA hsp hCr
      have hDisjB : ∀ x, inSpan fB PflOff.size x → ¬ LegRawFootprint mData fA slot x := fun x hx hr => by
        rcases hr with hM' | hS'
        · exact not_inSpan_of_spansDisjoint hMB hx (hm.inSpan_sub (by decide) hM')
        · exact not_inSpan_of_spansDisjoint hAB hx ((syncLegFootprint_sub_pflMut hfA hIdx hS').subset_pfl hfA)
      refine ⟨pA.1, svmPflTotalLockedMmExact_of_disjPfl hfB hMem hDisjB, fun slotB hj => ?_⟩
      have hIn := legPtrAt_inSpan_pfl hfB hj ((legPtrAt_spanValid hfB hj).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _))
      exact hMem _ fun hr => hr.elim (fun h => legActive_not_in_stack hfB hj h) (hDisjB _ hIn)
  have hDebPres : ∀ {fA fB : Ptr} {slot rawSub cur : UInt64} {st st' : SvmState},
      PflPtrValid fA → PflPtrValid fB →
      spansDisjoint mData MktOff.size fA PflOff.size → spansDisjoint mData MktOff.size fB PflOff.size →
      spansDisjoint fA PflOff.size fB PflOff.size →
      slot.toNat < 8 → StackRoom st 40 →
      st.readU8 (Program.legPtrAt fA slot + LegOff.active) ≠ 0 →
      Program.debitLegRaw mData fA slot rawSub cur st = .ok () st' →
      ((SvmPflTotalLockedMmExact fA st → SvmPflTotalLockedMmExact fA st') ∧
       (SvmPflTotalLockedMmExact fB st → SvmPflTotalLockedMmExact fB st') ∧
       ∀ slotB : UInt64, slotB.toNat < 8 →
         st'.readU8 (Program.legPtrAt fB slotB + LegOff.active) = st.readU8 (Program.legPtrAt fB slotB + LegOff.active)) :=
    fun {fA fB slot rawSub cur st st'} hfA hfB hMA hMB hAB hIdx hsp hAct hDb => by
      have pA := kernel_debitLegRaw_preserves_totalLockedMmExact mData fA slot rawSub cur st st'
        hm hfA hIdx hMA hsp hAct hDb
      have ⟨hMem, _⟩ := kernel_debitLegRaw_spec mData fA slot rawSub cur st st' hm hfA hIdx hMA hsp hDb
      have hDisjB : ∀ x, inSpan fB PflOff.size x → ¬ LegRawFootprint mData fA slot x := fun x hx hr => by
        rcases hr with hM' | hS'
        · exact not_inSpan_of_spansDisjoint hMB hx (hm.inSpan_sub (by decide) hM')
        · exact not_inSpan_of_spansDisjoint hAB hx ((syncLegFootprint_sub_pflMut hfA hIdx hS').subset_pfl hfA)
      refine ⟨pA.1, svmPflTotalLockedMmExact_of_disjPfl hfB hMem hDisjB, fun slotB hj => ?_⟩
      have hIn := legPtrAt_inSpan_pfl hfB hj ((legPtrAt_spanValid hfB hj).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _))
      exact hMem _ fun hr => hr.elim (fun h => legActive_not_in_stack hfB hj h) (hDisjB _ hIn)
  have hFreePres : ∀ {fA fB : Ptr} {slot : UInt64} {st st' : SvmState},
      PflPtrValid fA → PflPtrValid fB → spansDisjoint fA PflOff.size fB PflOff.size →
      slot.toNat < 8 → Program.freeLegIfEmpty fA slot st = .ok () st' →
      (SvmPflTotalLockedMmExact fA st → SvmPflTotalLockedMmExact fA st') ∧
      (SvmPflTotalLockedMmExact fB st → SvmPflTotalLockedMmExact fB st') :=
    fun {fA fB slot st st'} hfA hfB hAB hIdx hFr =>
      have ⟨hMem, _⟩ := kernel_freeLegIfEmpty_spec fA slot st st' hfA hIdx hFr
      ⟨kernel_freeLegIfEmpty_preserves_totalLockedMmExact fA slot st st' hfA hIdx hFr,
       svmPflTotalLockedMmExact_of_disjPfl hfB (memEqOutside_weaken hMem fun _ h => Or.inr h) fun x hx hr =>
         not_inSpan_of_spansDisjoint hAB hx (hfA.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfA hIdx hr))⟩
  -- Peel `Program.tradeCore`
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have cClk := cf_getClockSlot (hSp.mono (by omega)) hClk
  have aClk := accMem_of_getClockSlot (hSp.mono (by omega)) hClk
  have pClk : (SvmPflTotalLockedMmExact fLData s → SvmPflTotalLockedMmExact fLData sClk) ∧
      (SvmPflTotalLockedMmExact fSData s → SvmPflTotalLockedMmExact fSData sClk) :=
    ⟨svmPflTotalLockedMmExact_of_accMemUnchanged hfL aClk, svmPflTotalLockedMmExact_of_accMemUnchanged hfS aClk⟩
  have hSpClk : StackRoom sClk 696 := cClk.1.room_after (need := 696) hSp
  have hok := bind_loadU64_ok hok
  by_cases hMode0B : (s.readU8 (argsPtr + 8) == 0) = true
  · have hM0 := hok; simp only [hMode0B, ↓reduceIte] at hM0
    have ⟨_, hM0⟩ := bind_require_ok hM0
    rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hM0 with ⟨_, _, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨slotL, s1, hFL, hM0⟩
    have ⟨hIdxL, hActL1, _⟩ := findOrAllocLegSlot_leg_props fLData _ _ slotL sClk s1 hfL hFL
    have ⟨_, _, hMemFL⟩ := findOrAllocLegSlot_spec fLData _ _ slotL sClk s1 hfL hFL
    have pFL_L := kernel_findOrAllocLegSlot_preserves_totalLockedMmExact fLData _ _ slotL sClk s1 hfL hFL
    have pFL_S : SvmPflTotalLockedMmExact fSData sClk → SvmPflTotalLockedMmExact fSData s1 :=
      hOtherPfl hfS hLS (memEqOutside_weaken hMemFL fun _ h => Or.inr (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)))
    have c1 := cf_findOrAllocLegSlot hfL hFL
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨slotS, s2, hFS, hM0⟩
    have ⟨hIdxS, hActS2, _⟩ := findOrAllocLegSlot_leg_props fSData _ _ slotS s1 s2 hfS hFS
    have ⟨_, _, hMemFS⟩ := findOrAllocLegSlot_spec fSData _ _ slotS s1 s2 hfS hFS
    have pFS_S := kernel_findOrAllocLegSlot_preserves_totalLockedMmExact fSData _ _ slotS s1 s2 hfS hFS
    have pFS_L : SvmPflTotalLockedMmExact fLData s1 → SvmPflTotalLockedMmExact fLData s2 :=
      hOtherPfl hfL (spansDisjoint_symm hLS) (memEqOutside_weaken hMemFS fun _ h => Or.inr (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)))
    have hActL2 : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
      have hIn := legPtrAt_inSpan_pfl hfL hIdxL ((legPtrAt_spanValid hfL hIdxL).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _))
      have hEq := hMemFS _ (fun hs' => not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS hs')) hIn)
      change s2.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = s1.readU8 (Program.legPtrAt fLData slotL + LegOff.active) at hEq
      rw [hEq]; exact hActL1
    have c2 := cf_findOrAllocLegSlot hfS hFS
    have hSp2 : StackRoom s2 696 := (c1.1.trans c2.1).1.room_after (need := 696) hSpClk
    have hM0 := bind_loadU8_ok hM0; have hM0 := bind_loadU8_ok hM0
    have ⟨_, hM0⟩ := bind_require_ok hM0; have ⟨_, hM0⟩ := bind_require_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s3, hSetL, hM0⟩
    have c3 := cf_settleAndRefreshLeg hd hm hfL hIdxL (hSp2.mono (by omega)) hSetL
    have p3 := hSetRefPres hfL hfS hDFL hDFS hMFL hMFS hLS hIdxL (hSp2.mono (by omega)) hActL2 hSetL
    have hSp3 : StackRoom s3 640 := c3.1.room_after (need := 640) hSp2
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s4, hSetS, hM0⟩
    have c4 := cf_settleAndRefreshLeg hd hm hfS hIdxS (hSp3.mono (by omega)) hSetS
    have p4 := hSetRefPres hfS hfL hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) hIdxS (hSp3.mono (by omega))
      (by rw [p3.2.2.2 slotS hIdxS]; exact hActS2) hSetS
    have hSp4 : StackRoom s4 584 := c4.1.room_after (need := 584) hSp3
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s5, hSpr, hM0⟩
    have c5 := cf_applyExecSpread hfL hfS (hSp4.mono (by omega)) hSpr
    have p5 := applyExecSpread_preserves_totalLockedMmExact hfL hfS hLS (hSp4.mono (by omega)) hSpr
    have ⟨hSprMem, _⟩ := kernel_applyExecSpread_spec mData fLData fSData _ _ true s4 s5 hfL hfS hLS (hSp4.mono (by omega)) hSpr
    have hSp5 : StackRoom s5 568 := c5.1.room_after (need := 568) hSp4
    have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨_, _, hM0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨_, _, hM0⟩
    have ⟨_, hM0⟩ := bind_require_ok hM0; have hM0 := bind_loadU64_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s6, hON, hM0⟩; have c6 := cf_mulDiv64Ceil (hSp5.mono (by omega)) hON
    have a6 := accMem_of_mulDiv64Ceil (hSp5.mono (by omega)) hON
    have ⟨_, hM0⟩ := bind_require_ok hM0; have hSp6 : StackRoom s6 560 := c6.1.room_after (need := 560) hSp5
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨rawAddL, s7, hRAL, hM0⟩; have c7 := cf_postAdlRawAddU64 (hSp6.mono (by omega)) hRAL
    have a7 := accMem_of_postAdlRawAddU64 (hSp6.mono (by omega)) hRAL
    have hSp7 : StackRoom s7 552 := c7.1.room_after (need := 552) hSp6
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨rawAddS, s8, hRAS, hM0⟩; have c8 := cf_postAdlRawAddU64 (hSp7.mono (by omega)) hRAS
    have a8 := accMem_of_postAdlRawAddU64 (hSp7.mono (by omega)) hRAS
    have hSp8 : StackRoom s8 544 := c8.1.room_after (need := 544) hSp7
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨_, _, hM0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨_, _, hM0⟩
    have ⟨_, hM0⟩ := bind_require_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s8a, hDL, hM0⟩; have cDL := cf_deriveAdlU64 (hSp8.mono (by omega)) hDL
    have aDL := accMem_of_deriveAdlU64 (hSp8.mono (by omega)) hDL
    have hSp8a : StackRoom s8a 536 := cDL.1.room_after (need := 536) hSp8
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s8b, hDS, hM0⟩; have cDS := cf_deriveAdlU64 (hSp8a.mono (by omega)) hDS
    have aDS := accMem_of_deriveAdlU64 (hSp8a.mono (by omega)) hDS
    have hSp8b : StackRoom s8b 528 := cDS.1.room_after (need := 528) hSp8a
    have hM0 := bind_loadU64_ok hM0; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨_, _, hM0⟩
    have hM0 := bind_loadU64_ok hM0; rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨_, _, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s8c, hEL, hM0⟩; have cEL := cf_mulDiv64 (hSp8b.mono (by omega)) hEL
    have aEL := accMem_of_mulDiv64 (hSp8b.mono (by omega)) hEL
    have hSp8c : StackRoom s8c 520 := cEL.1.room_after (need := 520) hSp8b
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s8d, hES, hM0⟩; have cES := cf_mulDiv64 (hSp8c.mono (by omega)) hES
    have aES := accMem_of_mulDiv64 (hSp8c.mono (by omega)) hES
    have hSp8d : StackRoom s8d 512 := cES.1.room_after (need := 512) hSp8c
    have ⟨_, hM0⟩ := bind_require_ok hM0; have hM0 := bind_loadU64_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨fee, s9, hFee, hM0⟩; have c9 := cf_computeMarginReq (hSp8d.mono (by omega)) hFee
    have a9 := accMem_of_computeMarginReq (hSp8d.mono (by omega)) hFee
    have hSp9 : StackRoom s9 496 := c9.1.room_after (need := 496) hSp8d
    have hAcc59 : AccMemUnchanged s5 s9 := (((((((a6.trans a7).trans a8).trans aDL).trans aDS).trans aEL).trans aES).trans a9)
    have hFeeBlk : ∀ (rest : SolanaM Unit),
        (if fee > 0 then do
          let cL ← loadU64 fLData PflOff.capital
          let cS ← loadU64 fSData PflOff.capital
          SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
          storeU64 fLData PflOff.capital (cL - fee)
          storeU64 fSData PflOff.capital (cS - fee)
          let __do_lift ← checkedAdd64 fee fee
          Program.creditTradeFee dData mData __do_lift
          rest
        else rest) s9 = .ok () s' →
        ∃ s10, (SvmPflTotalLockedMmExact fLData s9 → SvmPflTotalLockedMmExact fLData s10) ∧
          (SvmPflTotalLockedMmExact fSData s9 → SvmPflTotalLockedMmExact fSData s10) ∧
          memEqOutside s10.mem s9.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
            inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x)) ∧
          StackRoom s10 472 ∧ rest s10 = .ok () s' := fun rest hF => by
      rcases ite_sol_cases hF with hPos | hZero
      · have hPos := bind_loadU64_ok hPos; have hPos := bind_loadU64_ok hPos; have ⟨_, hPos⟩ := bind_require_ok hPos
        rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, wa, hPos⟩; rw [storeU64_ok_iff] at wa; subst sa
        rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sb, wb, hPos⟩; rw [storeU64_ok_iff] at wb; subst sb
        rcases bind_pureM_ok (PureM.checkedAdd64 fee fee) hPos with ⟨_, _, hPos⟩
        rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s10, hc, hRest⟩
        have ⟨hMc, hSpc, _⟩ := kernel_creditTradeFee_spec dData mData _ _ s10 hd hm hDM hc
        have hM910 : memEqOutside s10.mem s9.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
            inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x)) := fun x hx => by
          rw [hMc x (fun hr => hx (Or.inr (by
                rcases hr with h | h | h
                · exact Or.inl (hd.inSpan_sub (by decide) h)
                · exact Or.inl (hd.inSpan_sub (by decide) h)
                · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))))),
              mem_writeU64_outside_span _ _ x _ (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
                (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
              mem_writeU64_outside_span _ _ x _ (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
                (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h)))))]
        have hDisjCap := fun (fA fB : Ptr) (hfA : PflPtrValid fA) (hfB : PflPtrValid fB) (hDA : spansDisjoint dData DexOff.size fA PflOff.size)
            (hMA : spansDisjoint mData MktOff.size fA PflOff.size) (hAB : spansDisjoint fA PflOff.size fB PflOff.size)
            (hM : memEqOutside s10.mem s9.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
              inSpan (fA + PflOff.capital) 8 x ∨ inSpan (fB + PflOff.capital) 8 x))) =>
          svmPflTotalLockedMmExact_of_memEqOutside hfA hM
            (fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDA (hfA.inSpan_sub (by decide) hx) h)
              (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMA (hfA.inSpan_sub (by decide) hx) h)
                (fun hr => hr.elim (fun h => spanValid_field_disj hfA (by decide) (by decide) (by decide) hx h)
                  (fun h => not_inSpan_of_spansDisjoint hAB (hfB.inSpan_sub (by decide) h) (hfA.inSpan_sub (by decide) hx)))))
            (fun j hj =>
              have hLp := legPtrAt_spanValid hfA hj
              have hHdr : SpanValid fA PflOff.headerSize :=
                ⟨hfA.1, by have := hfA.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
              ⟨fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDA (legPtrAt_inSpan_pfl hfA hj (hLp.inSpan_sub (by decide) hx)) h)
                (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMA (legPtrAt_inSpan_pfl hfA hj (hLp.inSpan_sub (by decide) hx)) h)
                  (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfA hj) (hLp.inSpan_sub (by decide) hx) (hHdr.inSpan_sub (by decide) h))
                    (fun h => not_inSpan_of_spansDisjoint hAB (hfB.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfA hj (hLp.inSpan_sub (by decide) hx))))),
               fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDA (legPtrAt_inSpan_pfl hfA hj (hLp.inSpan_sub (by decide) hx)) h)
                (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMA (legPtrAt_inSpan_pfl hfA hj (hLp.inSpan_sub (by decide) hx)) h)
                  (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfA hj) (hLp.inSpan_sub (by decide) hx) (hHdr.inSpan_sub (by decide) h))
                    (fun h => not_inSpan_of_spansDisjoint hAB (hfB.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfA hj (hLp.inSpan_sub (by decide) hx)))))⟩)
        refine ⟨s10, hDisjCap fLData fSData hfL hfS hDFL hMFL hLS hM910,
          hDisjCap fSData fLData hfS hfL hDFS hMFS (spansDisjoint_symm hLS) (memEqOutside_weaken hM910 fun _ h => h.elim Or.inl fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (h.elim Or.inr Or.inl)))))),
          hM910, ?_, hRest⟩
        have hSpB : ((s9.writeU64 (fLData + PflOff.capital) (s9.readU64 (fLData + PflOff.capital) - fee)).writeU64 (fSData + PflOff.capital) (s9.readU64 (fSData + PflOff.capital) - fee)).stackSp = s9.stackSp := rfl
        unfold StackRoom at hSp9 ⊢; rw [hSpc, hSpB]; exact ⟨by have := hSp9.1; omega, by have := hSp9.2; omega⟩
      · exact ⟨s9, id, id, memEqOutside_refl _ _, hSp9.mono (by omega), hZero⟩
    rcases hFeeBlk _ hM0 with ⟨s10, p10L, p10S, hM910, hSp10, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st1, w1, hM0⟩; rw [storeU64_ok_iff] at w1
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st2, w2, hM0⟩; rw [storeU64_ok_iff] at w2
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st3, w3, hM0⟩; rw [storeU64_ok_iff] at w3
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st4, w4, hM0⟩; rw [storeU64_ok_iff] at w4
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st5, w5, hM0⟩; rw [storeU64_ok_iff] at w5
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11, w6, hM0⟩; rw [storeU64_ok_iff] at w6
    have hM1011 : memEqOutside s11.mem s10.mem (MemStackOr (inSpan mData MktOff.size)) := fun x hx => by
      have hW := fun (st : SvmState) (o v : UInt64) (hf' : o.toNat + 8 ≤ MktOff.size.toNat) =>
        mem_writeU64_outside_span st _ x v (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
          fun hin => hx (Or.inr (hm.inSpan_sub hf' hin))
      rw [w6, w5, w4, w3, w2, w1]
      rw [hW _ MktOff.adlShort _ (by decide), hW _ MktOff.adlLong _ (by decide),
          hW _ MktOff.rawBasisShort _ (by decide), hW _ MktOff.rawBasisLong _ (by decide),
          hW _ MktOff.oiShort _ (by decide), hW _ MktOff.oiLong _ (by decide)]
    have p11L : SvmPflTotalLockedMmExact fLData s10 → SvmPflTotalLockedMmExact fLData s11 :=
      svmPflTotalLockedMmExact_of_disjPfl hfL hM1011 fun x hx hr => not_inSpan_of_spansDisjoint hMFL hx hr
    have p11S : SvmPflTotalLockedMmExact fSData s10 → SvmPflTotalLockedMmExact fSData s11 :=
      svmPflTotalLockedMmExact_of_disjPfl hfS hM1011 fun x hx hr => not_inSpan_of_spansDisjoint hMFS hx hr
    have hActIn : ∀ {fA : Ptr} {slotA : UInt64}, PflPtrValid fA →
        spansDisjoint dData DexOff.size fA PflOff.size → spansDisjoint mData MktOff.size fA PflOff.size →
        (∀ x, inSpan (Program.legPtrAt fA slotA + LegOff.active) 1 x → ¬ inSpan (fLData + PflOff.capital) 8 x) →
        (∀ x, inSpan (Program.legPtrAt fA slotA + LegOff.active) 1 x → ¬ inSpan (fSData + PflOff.capital) 8 x) →
        slotA.toNat < 8 →
        s11.readU8 (Program.legPtrAt fA slotA + LegOff.active) = s4.readU8 (Program.legPtrAt fA slotA + LegOff.active) :=
      fun {fA slotA} hfA hDA hMA hNL hNS hj => by
        have h1 := inSpan_self_one (Program.legPtrAt fA slotA + LegOff.active)
        have hIn := (legPtrAt_spanValid hfA hj).inSpan_sub (off := LegOff.active) (w := 1) (by decide) h1
        have hInF := legPtrAt_inSpan_pfl hfA hj hIn
        have hNotSt : ¬ (Program.legPtrAt fA slotA + LegOff.active).toNat < STACK_MEM_HI.toNat :=
          fun h => legActive_not_in_stack hfA hj h
        have h1011 : s11.readU8 (Program.legPtrAt fA slotA + LegOff.active) = s10.readU8 (Program.legPtrAt fA slotA + LegOff.active) :=
          hM1011 _ fun hr => hr.elim hNotSt (fun h => not_inSpan_of_spansDisjoint hMA hInF h)
        have h910 : s10.readU8 (Program.legPtrAt fA slotA + LegOff.active) = s9.readU8 (Program.legPtrAt fA slotA + LegOff.active) :=
          hM910 _ fun hr => hr.elim hNotSt
            (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDA hInF h)
              (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMA hInF h)
                (fun hr => hr.elim (hNL _ h1) (hNS _ h1))))
        have h59 : s9.readU8 (Program.legPtrAt fA slotA + LegOff.active) = s5.readU8 (Program.legPtrAt fA slotA + LegOff.active) :=
          hAcc59 _ hNotSt
        have h45 : s5.readU8 (Program.legPtrAt fA slotA + LegOff.active) = s4.readU8 (Program.legPtrAt fA slotA + LegOff.active) :=
          hSprMem _ fun hr => hr.elim hNotSt
            (fun hr => hr.elim (fun h => hNL _ h1 h) (fun h => hNS _ h1 h))
        rw [h1011, h910, h59, h45]
    have hHdrL : SpanValid fLData PflOff.headerSize :=
      ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
    have hHdrS : SpanValid fSData PflOff.headerSize :=
      ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
    have hActL11 : s11.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
      rw [hActIn hfL hDFL hMFL
        (fun x hx h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hIdxL) ((legPtrAt_spanValid hfL hIdxL).inSpan_sub (by decide) hx) (hHdrL.inSpan_sub (by decide) h))
        (fun x hx h => not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (by decide) h) (legPtrAt_inSpan_pfl hfL hIdxL ((legPtrAt_spanValid hfL hIdxL).inSpan_sub (by decide) hx)))
        hIdxL]
      exact p4.2.2.2 slotL hIdxL ▸ p3.2.2.1
    have hActS11 : s11.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
      rw [hActIn hfS hDFS hMFS
        (fun x hx h => not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxS ((legPtrAt_spanValid hfS hIdxS).inSpan_sub (by decide) hx)) (hfL.inSpan_sub (by decide) h))
        (fun x hx h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hIdxS) ((legPtrAt_spanValid hfS hIdxS).inSpan_sub (by decide) hx) (hHdrS.inSpan_sub (by decide) h))
        hIdxS]
      exact p4.2.2.1
    have hSp11 : StackRoom s11 472 := by
      have hSpEq : s11.stackSp = s10.stackSp := by rw [w6, w5, w4, w3, w2, w1]; rfl
      unfold StackRoom at hSp10 ⊢; rw [hSpEq]; exact hSp10
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s12, hCrL, hM0⟩
    have p12 := hCredPres hfL hfS hMFL hMFS hLS hIdxL (hSp11.mono (by omega)) hActL11 hCrL
    have ⟨hMCrL, hStCrL, _⟩ := kernel_creditLegRaw_spec mData fLData slotL SIDE_LONG rawAddL curSlot s11 s12
      hm hfL hIdxL hMFL (hSp11.mono (by omega)) hCrL
    have hSp12 : StackRoom s12 432 := hStCrL.room_after (need := 432) hSp11
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s13, hCrS, hM0⟩
    have p13 := hCredPres hfS hfL hMFS hMFL (spansDisjoint_symm hLS) hIdxS (hSp12.mono (by omega)) (by rw [p12.2.2 slotS hIdxS]; exact hActS11) hCrS
    have ⟨hMCrS, hStCrS, _⟩ := kernel_creditLegRaw_spec mData fSData slotS SIDE_SHORT rawAddS curSlot s12 s13
      hm hfS hIdxS hMFS (hSp12.mono (by omega)) hCrS
    have hSp13 : StackRoom s13 392 := hStCrS.room_after (need := 392) hSp12
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s14, hImL, hImS⟩
    have ⟨hAL, hStL, _⟩ := kernel_requirePortfolioIm_spec fLData _ curSlot s13 s14 hfL (hSp13.mono (by omega)) hImL
    have hSp14 : StackRoom s14 192 := hStL.room_after (need := 192) (hSp13.mono (by omega))
    have ⟨hAS, _, _⟩ := kernel_requirePortfolioIm_spec fSData _ curSlot s14 s' hfS (hSp14.mono (by omega)) hImS
    have hAccEnd : AccMemUnchanged s13 s' := hAL.trans hAS
    have p5L : SvmPflTotalLockedMmExact fLData s → SvmPflTotalLockedMmExact fLData s5 :=
      fun h => p5.1 (p4.2.1 (p3.1 (pFS_L (pFL_L (pClk.1 h)))))
    have p5S : SvmPflTotalLockedMmExact fSData s → SvmPflTotalLockedMmExact fSData s5 :=
      fun h => p5.2 (p4.1 (p3.2.1 (pFS_S (pFL_S (pClk.2 h)))))
    have p9L : SvmPflTotalLockedMmExact fLData s5 → SvmPflTotalLockedMmExact fLData s9 :=
      svmPflTotalLockedMmExact_of_accMemUnchanged hfL hAcc59
    have p9S : SvmPflTotalLockedMmExact fSData s5 → SvmPflTotalLockedMmExact fSData s9 :=
      svmPflTotalLockedMmExact_of_accMemUnchanged hfS hAcc59
    exact
      ⟨fun h => svmPflTotalLockedMmExact_of_accMemUnchanged hfL hAccEnd (p13.2.1 (p12.1 (p11L (p10L (p9L (p5L h)))))),
       fun h => svmPflTotalLockedMmExact_of_accMemUnchanged hfS hAccEnd (p13.1 (p12.2.1 (p11S (p10S (p9S (p5S h))))))⟩
  · have hNot0 := hok; simp only [hMode0B, Bool.false_eq_true, ↓reduceIte] at hNot0
    rcases ite_sol_cases hNot0 with hMode1 | hNot01
    · -- Mode 1
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hMode1 with ⟨slotL, hFindL, hMode1⟩
      rcases bind_pureM_ok (findLegLoop_pure fSData _ 0) hMode1 with ⟨slotS, hFindS, hMode1⟩
      have ⟨hSlots, hMode1⟩ := bind_require_ok hMode1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlots
      have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.1
      have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.2
      have hActL0 := (findLegLoop_found fLData _ 0 slotL sClk sClk hFindL hSlots.1).2.1
      have hActS0 := (findLegLoop_found fSData _ 0 slotS sClk sClk hFindS hSlots.2).2.1
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
      have hMode1 := bind_loadU8_ok hMode1; have hMode1 := bind_loadU8_ok hMode1
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfL, s1, hSetL, hMode1⟩
      have c1 := cf_settleAndRefreshLeg hd hm hfL hIdxL (hSpClk.mono (by omega)) hSetL
      have p1 := hSetRefPres hfL hfS hDFL hDFS hMFL hMFS hLS hIdxL (hSpClk.mono (by omega)) hActL0 hSetL
      have hSp1 : StackRoom s1 608 := c1.1.room_after (need := 608) (hSpClk.mono (by omega))
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfS, s2, hSetS, hMode1⟩
      have c2 := cf_settleAndRefreshLeg hd hm hfS hIdxS (hSp1.mono (by omega)) hSetS
      have p2 := hSetRefPres hfS hfL hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) hIdxS (hSp1.mono (by omega))
        (by rw [p1.2.2.2 slotS hIdxS]; exact hActS0) hSetS
      have hSp2 : StackRoom s2 552 := c2.1.room_after (need := 552) hSp1
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s3, hSCL, hMode1⟩
      have ⟨hA3, hSt3, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ _ redL s2 s3 (hSp2.mono (by omega)) hSCL
      have hSp3 : StackRoom s3 536 := hSt3.room_after (need := 536) hSp2
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s4, hSCS, hMode1⟩
      have ⟨hA4, hSt4, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ _ redS s3 s4 (hSp3.mono (by omega)) hSCS
      have hSp4 : StackRoom s4 520 := hSt4.room_after (need := 520) hSp3
      have hAcc24 : AccMemUnchanged s2 s4 := hA3.trans hA4
      have hActL4 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
        rw [(accMem_preserves_leg_fields hfL hIdxL hAcc24).1]
        exact p2.2.2.2 slotL hIdxL ▸ p1.2.2.1
      have hActS4 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
        rw [(accMem_preserves_leg_fields hfS hIdxS hAcc24).1]
        exact p2.2.2.1
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s10, hBR, hMode1⟩
      have c10 := cf_bilateralReduceCore hm hfL hfS hIdxL hIdxS (hSp4.mono (by omega)) hBR
      have p10 := kernel_bilateralReduceCore_preserves_totalLockedMmExact mData fLData fSData slotL slotS _ redL redS curSlot true
        s4 s10 hm hfL hfS hIdxL hIdxS hMFL hMFS hLS (hSp4.mono (by omega)) hActL4 hActS4 hBR
      have hSp10 : StackRoom s10 408 := c10.1.room_after (need := 408) hSp4
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s11, hSpr, hMode1⟩
      have c11 := cf_applyExecSpread hfS hfL (hSp10.mono (by omega)) hSpr
      have p11 := applyExecSpread_preserves_totalLockedMmExact hfS hfL (spansDisjoint_symm hLS) (hSp10.mono (by omega)) hSpr
      have hSp11 : StackRoom s11 392 := c11.1.room_after (need := 392) hSp10
      have hMode1 := bind_loadU64_ok hMode1
      have hOptIm : ∃ s12, (SvmPflTotalLockedMmExact fLData s11 → SvmPflTotalLockedMmExact fLData s12) ∧
          (SvmPflTotalLockedMmExact fSData s11 → SvmPflTotalLockedMmExact fSData s12) ∧
          (Program.freeLegIfEmpty fLData slotL >>= fun _ => Program.freeLegIfEmpty fSData slotS) s12 = .ok () s' := by
        rcases ite_sol_cases hMode1 with hIm | hSkip
        · rcases ite_sol_cases hIm with hImS | hImL
          · rw [bind_ok_iff] at hImS; rcases hImS with ⟨_, s12, hI, hT⟩
            have ⟨hA, _, _⟩ := kernel_requirePortfolioIm_spec fSData _ curSlot s11 s12 hfS (hSp11.mono (by omega)) hI
            exact ⟨s12, svmPflTotalLockedMmExact_of_accMemUnchanged hfL hA, svmPflTotalLockedMmExact_of_accMemUnchanged hfS hA, hT⟩
          · rw [bind_ok_iff] at hImL; rcases hImL with ⟨_, s12, hI, hT⟩
            have ⟨hA, _, _⟩ := kernel_requirePortfolioIm_spec fLData _ curSlot s11 s12 hfL (hSp11.mono (by omega)) hI
            exact ⟨s12, svmPflTotalLockedMmExact_of_accMemUnchanged hfL hA, svmPflTotalLockedMmExact_of_accMemUnchanged hfS hA, hT⟩
        · exact ⟨s11, id, id, hSkip⟩
      rcases hOptIm with ⟨s12, p12L, p12S, hFree⟩
      rw [bind_ok_iff] at hFree; rcases hFree with ⟨_, s13, hFrL, hFrS⟩
      have p13 := hFreePres hfL hfS hLS hIdxL hFrL
      have p14 := hFreePres hfS hfL (spansDisjoint_symm hLS) hIdxS hFrS
      exact
        ⟨fun h => p14.2 (p13.1 (p12L (p11.2 (p10.1 (svmPflTotalLockedMmExact_of_accMemUnchanged hfL hAcc24 (p2.2.1 (p1.1 (pClk.1 h)))))))),
         fun h => p14.1 (p13.2 (p12S (p11.1 (p10.2 (svmPflTotalLockedMmExact_of_accMemUnchanged hfS hAcc24 (p2.1 (p1.2.1 (pClk.2 h))))))))⟩
    · have hNot01' := hNot01
      rcases ite_sol_cases hNot01' with hMode23 | hFail
      · -- Mode 2 or 3
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        have hMode23 : (do
            let oiSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)
            let rMktSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
            SolanaM.require (decide (oiSide > 0) && decide (s.readU64 (argsPtr + 16) ≤ oiSide)) PErr.invalidParams
            let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
            SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
            Program.requireKeyEq (s.readU64 (argsPtr + 0)) (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
            let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
            SolanaM.require (__do_lift == if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let slotBuy ← Program.findOrAllocLegSlot fSData (s.readU64 (argsPtr + 0)) (sClk.readU64 (mData + MktOff.marketId))
            let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
            SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
            let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
            let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
            let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell (s.readU64 (argsPtr + 16))
            let rSell' := rSell - rawXfer
            if rSell' > 0 then do
              let adlSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.adlLong else MktOff.adlShort)
              let __do_lift ← Math.mulDiv64 rSell' adlSide ADL_ONE
              SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
            else pure ()
            Program.debitLegRaw mData fLData slotSell rawXfer curSlot
            if (s.readU8 (argsPtr + 8) == 2) = true then Program.applyExecSpread mData fSData fLData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
            else Program.applyExecSpread mData fLData fSData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
            let markP ← loadU64 mData MktOff.markPrice
            let __do_lift ← loadU64 mData MktOff.tradeFeeBps
            let fee ← Program.computeMarginReq (s.readU64 (argsPtr + 16)) markP __do_lift
            if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
            else pure ()
            Program.creditLegRaw mData fSData slotBuy (if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
            Program.requirePortfolioIm fSData (s.readU64 (argsPtr + 32)) curSlot
            if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != markP) = true then
              if ((s.readU8 (argsPtr + 8) == 2 && decide (s.readU64 (argsPtr + 24) < markP)) || (s.readU8 (argsPtr + 8) == 3 && decide (s.readU64 (argsPtr + 24) > markP))) = true then
                Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot
              else pure ()
            else pure ()
            Program.freeLegIfEmpty fLData slotSell) sClk = .ok () s' := by
          rcases ite_sol_cases hMode23 with hAct | hWd
          · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hAct with ⟨_, _, hT⟩; exact hT
          · exact hWd
        have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hMode23 with ⟨slotSell, hFindSell, hMode23⟩
        have ⟨hSlLt, hMode23⟩ := bind_require_ok hMode23
        have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlLt)
        have hActSell0 := (findLegLoop_found fLData _ 0 slotSell sClk sClk hFindSell (of_decide_eq_true hSlLt)).2.1
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode23 with ⟨_, _, hMode23⟩
        have hMode23 := bind_loadU8_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨slotBuy, s1, hFS, hMode23⟩
        have ⟨hIdxBuy, hActBuy1, _⟩ := findOrAllocLegSlot_leg_props fSData _ _ slotBuy sClk s1 hfS hFS
        have ⟨_, _, hMemFS⟩ := findOrAllocLegSlot_spec fSData _ _ slotBuy sClk s1 hfS hFS
        have pFS_S := kernel_findOrAllocLegSlot_preserves_totalLockedMmExact fSData _ _ slotBuy sClk s1 hfS hFS
        have pFS_L : SvmPflTotalLockedMmExact fLData sClk → SvmPflTotalLockedMmExact fLData s1 :=
          hOtherPfl hfL (spansDisjoint_symm hLS) (memEqOutside_weaken hMemFS fun _ h => Or.inr (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxBuy h)))
        have hActSell1 : s1.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := by
          have hIn := legPtrAt_inSpan_pfl hfL hIdxSell ((legPtrAt_spanValid hfL hIdxSell).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _))
          have hEq := hMemFS _ (fun hs' => not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxBuy hs')) hIn)
          change s1.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) = sClk.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) at hEq
          rw [hEq]; exact hActSell0
        have c1 := cf_findOrAllocLegSlot hfS hFS
        have hSp1 : StackRoom s1 664 := c1.1.1.room_after (need := 664) (hSpClk.mono (by omega))
        have hMode23 := bind_loadU8_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s2, hSetSell, hMode23⟩
        have c2 := cf_settleAndRefreshLeg hd hm hfL hIdxSell (hSp1.mono (by omega)) hSetSell
        have p2 := hSetRefPres hfL hfS hDFL hDFS hMFL hMFS hLS hIdxSell (hSp1.mono (by omega)) hActSell1 hSetSell
        have hSp2 : StackRoom s2 608 := c2.1.room_after (need := 608) hSp1
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s3, hSetBuy, hMode23⟩
        have c3 := cf_settleAndRefreshLeg hd hm hfS hIdxBuy (hSp2.mono (by omega)) hSetBuy
        have p3 := hSetRefPres hfS hfL hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) hIdxBuy (hSp2.mono (by omega))
          (by rw [p2.2.2.2 slotBuy hIdxBuy]; exact hActBuy1) hSetBuy
        have hSp3 : StackRoom s3 552 := c3.1.room_after (need := 552) hSp2
        have hMode23 := bind_loadU64_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s4, hSC, hMode23⟩
        have ⟨hA4, hSt4, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ _ rawXfer s3 s4 (hSp3.mono (by omega)) hSC
        have hSp4 : StackRoom s4 536 := hSt4.room_after (need := 536) hSp3
        have hOptEff : ∀ (rest : SolanaM Unit),
            (if s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer > 0 then do
              let adlSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.adlLong else MktOff.adlShort)
              let __do_lift ← Math.mulDiv64 (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer) adlSide ADL_ONE
              SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
              rest
            else rest) s4 = .ok () s' →
            ∃ s5, AccMemUnchanged s4 s5 ∧ StackRoom s5 528 ∧ rest s5 = .ok () s' := fun rest hE => by
          rcases ite_sol_cases hE with hPos | hZ
          · have hPos := bind_loadU64_ok hPos
            rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s5, hMd, hPos⟩
            have c5 := cf_mulDiv64 (hSp4.mono (by omega)) hMd
            have a5 := accMem_of_mulDiv64 (hSp4.mono (by omega)) hMd
            have ⟨_, hT⟩ := bind_require_ok hPos
            exact ⟨s5, a5, c5.1.room_after (need := 528) hSp4, hT⟩
          · exact ⟨s4, AccMemUnchanged.refl _, hSp4.mono (by omega), hZ⟩
        rcases hOptEff _ hMode23 with ⟨s5, hA5, hSp5, hMode23⟩
        have hAcc35 : AccMemUnchanged s3 s5 := hA4.trans hA5
        have hActSell5 : s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := by
          rw [(accMem_preserves_leg_fields hfL hIdxSell hAcc35).1]
          exact p3.2.2.2 slotSell hIdxSell ▸ p2.2.2.1
        have hActBuy5 : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by
          rw [(accMem_preserves_leg_fields hfS hIdxBuy hAcc35).1]
          exact p3.2.2.1
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s7, hDeb, hMode23⟩
        have p7 := hDebPres hfL hfS hMFL hMFS hLS hIdxSell (hSp5.mono (by omega)) hActSell5 hDeb
        have ⟨hMDeb, hStDeb, _⟩ := kernel_debitLegRaw_spec mData fLData slotSell rawXfer curSlot s5 s7 hm hfL hIdxSell hMFL (hSp5.mono (by omega)) hDeb
        have hSp7 : StackRoom s7 488 := hStDeb.room_after (need := 488) hSp5
        have hAfterSpr : ∀ (rest : SolanaM Unit),
            (if (s.readU8 (argsPtr + 8) == 2) = true then Program.applyExecSpread mData fSData fLData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) >>= fun _ => rest
             else Program.applyExecSpread mData fLData fSData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) >>= fun _ => rest) s7 = .ok () s' →
            ∃ s8, (SvmPflTotalLockedMmExact fLData s7 → SvmPflTotalLockedMmExact fLData s8) ∧
            (SvmPflTotalLockedMmExact fSData s7 → SvmPflTotalLockedMmExact fSData s8) ∧
            (∀ slotB : UInt64, slotB.toNat < 8 →
              s8.readU8 (Program.legPtrAt fSData slotB + LegOff.active) = s7.readU8 (Program.legPtrAt fSData slotB + LegOff.active)) ∧
            StackRoom s8 472 ∧ rest s8 = .ok () s' := fun rest hS => by
          have hHdrS : SpanValid fSData PflOff.headerSize :=
            ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
          rcases ite_sol_cases hS with hS2 | hS3
          · rw [bind_ok_iff] at hS2; rcases hS2 with ⟨_, s8, hSpr, hT⟩
            have c8 := cf_applyExecSpread hfS hfL (hSp7.mono (by omega)) hSpr
            have p8 := applyExecSpread_preserves_totalLockedMmExact hfS hfL (spansDisjoint_symm hLS) (hSp7.mono (by omega)) hSpr
            have ⟨hMem8, _⟩ := kernel_applyExecSpread_spec mData fSData fLData _ _ true s7 s8 hfS hfL (spansDisjoint_symm hLS) (hSp7.mono (by omega)) hSpr
            refine ⟨s8, p8.2, p8.1, fun slotB hj => ?_, c8.1.room_after (need := 472) hSp7, hT⟩
            have hIn := (legPtrAt_spanValid hfS hj).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)
            have hInF := legPtrAt_inSpan_pfl hfS hj hIn
            exact hMem8 _ fun hr => hr.elim (fun h => legActive_not_in_stack hfS hj h)
              (fun hr => by
                rcases hr with h | h
                · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hIn (hHdrS.inSpan_sub (by decide) h)
                · exact not_inSpan_of_spansDisjoint hLS hInF (hfL.inSpan_sub (by decide) h))
          · rw [bind_ok_iff] at hS3; rcases hS3 with ⟨_, s8, hSpr, hT⟩
            have c8 := cf_applyExecSpread hfL hfS (hSp7.mono (by omega)) hSpr
            have p8 := applyExecSpread_preserves_totalLockedMmExact hfL hfS hLS (hSp7.mono (by omega)) hSpr
            have ⟨hMem8, _⟩ := kernel_applyExecSpread_spec mData fLData fSData _ _ true s7 s8 hfL hfS hLS (hSp7.mono (by omega)) hSpr
            refine ⟨s8, p8.1, p8.2, fun slotB hj => ?_, c8.1.room_after (need := 472) hSp7, hT⟩
            have hIn := (legPtrAt_spanValid hfS hj).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)
            have hInF := legPtrAt_inSpan_pfl hfS hj hIn
            exact hMem8 _ fun hr => hr.elim (fun h => legActive_not_in_stack hfS hj h)
              (fun hr => by
                rcases hr with h | h
                · exact not_inSpan_of_spansDisjoint hLS hInF (hfL.inSpan_sub (by decide) h)
                · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hIn (hHdrS.inSpan_sub (by decide) h))
        rcases hAfterSpr _ hMode23 with ⟨s8, p8L, p8S, hActS8, hSp8, hMode23⟩
        have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨fee, s9, hFee, hMode23⟩
        have c9 := cf_computeMarginReq (hSp8.mono (by omega)) hFee
        have a9 := accMem_of_computeMarginReq (hSp8.mono (by omega)) hFee
        have hSp9 : StackRoom s9 456 := c9.1.room_after (need := 456) hSp8
        have hAfterFee : ∀ (rest : SolanaM Unit),
            (if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
              rest
            else rest) s9 = .ok () s' →
            ∃ s10, (SvmPflTotalLockedMmExact fLData s9 → SvmPflTotalLockedMmExact fLData s10) ∧
            (SvmPflTotalLockedMmExact fSData s9 → SvmPflTotalLockedMmExact fSData s10) ∧
            s10.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) = s9.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ∧
            StackRoom s10 424 ∧ rest s10 = .ok () s' := fun rest hF => by
          rcases ite_sol_cases hF with hPos | hZ
          · have hPos := bind_loadU64_ok hPos; have ⟨_, hPos⟩ := bind_require_ok hPos
            rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, wa, hPos⟩; rw [storeU64_ok_iff] at wa; subst sa
            rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s10, hc, hRest⟩
            have ⟨hMc, hSpc, _⟩ := kernel_creditTradeFee_spec dData mData _ _ s10 hd hm hDM hc
            have hM910 : memEqOutside s10.mem s9.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan (fSData + PflOff.capital) 8 x)) := fun x hx => by
              rw [hMc x (fun hr => hx (Or.inr (by
                    rcases hr with h | h | h
                    · exact Or.inl (hd.inSpan_sub (by decide) h)
                    · exact Or.inl (hd.inSpan_sub (by decide) h)
                    · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))))),
                  mem_writeU64_outside_span s9 _ x _ (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
                    (fun h => hx (Or.inr (Or.inr (Or.inr h))))]
            have hHdrS : SpanValid fSData PflOff.headerSize :=
              ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
            have p10L : SvmPflTotalLockedMmExact fLData s9 → SvmPflTotalLockedMmExact fLData s10 :=
              svmPflTotalLockedMmExact_of_disjPfl hfL hM910 fun x hx hr =>
                hr.elim (fun h => not_inSpan_of_spansDisjoint hDFL hx h)
                  (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMFL hx h)
                    (fun h => not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (by decide) h) hx))
            have p10S : SvmPflTotalLockedMmExact fSData s9 → SvmPflTotalLockedMmExact fSData s10 :=
              svmPflTotalLockedMmExact_of_memEqOutside hfS hM910
                (fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDFS (hfS.inSpan_sub (by decide) hx) h)
                  (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) hx) h)
                    (fun h => spanValid_field_disj hfS (by decide) (by decide) (by decide) hx h)))
                (fun j hj =>
                  have hLp := legPtrAt_spanValid hfS hj
                  ⟨fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hj (hLp.inSpan_sub (by decide) hx)) h)
                    (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj (hLp.inSpan_sub (by decide) hx)) h)
                      (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) (hLp.inSpan_sub (by decide) hx) (hHdrS.inSpan_sub (by decide) h))),
                   fun x hx hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDFS (legPtrAt_inSpan_pfl hfS hj (hLp.inSpan_sub (by decide) hx)) h)
                    (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMFS (legPtrAt_inSpan_pfl hfS hj (hLp.inSpan_sub (by decide) hx)) h)
                      (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) (hLp.inSpan_sub (by decide) hx) (hHdrS.inSpan_sub (by decide) h)))⟩)
            have hIn := (legPtrAt_spanValid hfS hIdxBuy).inSpan_sub (off := LegOff.active) (w := 1) (by decide) (inSpan_self_one _)
            have hInF := legPtrAt_inSpan_pfl hfS hIdxBuy hIn
            have hAct10 := hM910 _ fun hr => hr.elim (fun h => legActive_not_in_stack hfS hIdxBuy h)
              (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hDFS hInF h)
                (fun hr => hr.elim (fun h => not_inSpan_of_spansDisjoint hMFS hInF h)
                  (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hIdxBuy) hIn (hHdrS.inSpan_sub (by decide) h))))
            have hSpB : (s9.writeU64 (fSData + PflOff.capital) (s9.readU64 (fSData + PflOff.capital) - fee)).stackSp = s9.stackSp := rfl
            exact ⟨s10, p10L, p10S, hAct10, by unfold StackRoom at hSp9 ⊢; rw [hSpc, hSpB]; exact ⟨by have := hSp9.1; omega, by have := hSp9.2; omega⟩, hRest⟩
          · exact ⟨s9, id, id, rfl, hSp9.mono (by omega), hZ⟩
        rcases hAfterFee _ hMode23 with ⟨s10, p10L, p10S, hAct10, hSp10, hMode23⟩
        have hActBuy10 : s10.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by
          rw [hAct10, (accMem_preserves_leg_fields hfS hIdxBuy a9).1, hActS8 slotBuy hIdxBuy, p7.2.2 slotBuy hIdxBuy]
          exact hActBuy5
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s13, hCrBuy, hMode23⟩
        have p13 := hCredPres hfS hfL hMFS hMFL (spansDisjoint_symm hLS) hIdxBuy (hSp10.mono (by omega)) hActBuy10 hCrBuy
        have ⟨_, hStCr, _⟩ := kernel_creditLegRaw_spec mData fSData slotBuy _ rawXfer curSlot s10 s13 hm hfS hIdxBuy hMFS (hSp10.mono (by omega)) hCrBuy
        have hSp13 : StackRoom s13 384 := hStCr.room_after (need := 384) hSp10
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s14, hImS, hMode23⟩
        have ⟨hAImS, hStImS, _⟩ := kernel_requirePortfolioIm_spec fSData _ curSlot s13 s14 hfS (hSp13.mono (by omega)) hImS
        have hSp14 : StackRoom s14 192 := hStImS.room_after (need := 192) hSp13
        have hOptImL : ∀ (rest : SolanaM Unit),
            (if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != s8.readU64 (mData + MktOff.markPrice)) = true then
              if ((s.readU8 (argsPtr + 8) == 2 && decide (s.readU64 (argsPtr + 24) < s8.readU64 (mData + MktOff.markPrice))) ||
                  (s.readU8 (argsPtr + 8) == 3 && decide (s.readU64 (argsPtr + 24) > s8.readU64 (mData + MktOff.markPrice)))) = true then
                Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot >>= fun _ => rest
              else rest
            else rest) s14 = .ok () s' →
            ∃ s15, AccMemUnchanged s14 s15 ∧ rest s15 = .ok () s' := fun rest hM => by
          rcases ite_sol_cases hM with h1 | h0
          · rcases ite_sol_cases h1 with hI | h0'
            · rw [bind_ok_iff] at hI; rcases hI with ⟨_, s15, hImL, hT⟩
              have ⟨hA, _, _⟩ := kernel_requirePortfolioIm_spec fLData _ curSlot s14 s15 hfL (hSp14.mono (by omega)) hImL
              exact ⟨s15, hA, hT⟩
            · exact ⟨s14, AccMemUnchanged.refl _, h0'⟩
          · exact ⟨s14, AccMemUnchanged.refl _, h0⟩
        rcases hOptImL _ hMode23 with ⟨s15, hA15, hFrL⟩
        have p16 := hFreePres hfL hfS hLS hIdxSell hFrL
        have p9L := svmPflTotalLockedMmExact_of_accMemUnchanged hfL a9
        have p9S := svmPflTotalLockedMmExact_of_accMemUnchanged hfS a9
        have p1415L : SvmPflTotalLockedMmExact fLData s13 → SvmPflTotalLockedMmExact fLData s15 := fun h =>
          svmPflTotalLockedMmExact_of_accMemUnchanged hfL (hAImS.trans hA15) h
        have p1415S : SvmPflTotalLockedMmExact fSData s13 → SvmPflTotalLockedMmExact fSData s15 := fun h =>
          svmPflTotalLockedMmExact_of_accMemUnchanged hfS (hAImS.trans hA15) h
        exact
          ⟨fun h => p16.1 (p1415L (p13.2.1 (p10L (p9L (p8L (p7.1 (svmPflTotalLockedMmExact_of_accMemUnchanged hfL hAcc35 (p3.2.1 (p2.1 (pFS_L (pClk.1 h))))))))))),
           fun h => p16.2 (p1415S (p13.1 (p10S (p9S (p8S (p7.2.1 (svmPflTotalLockedMmExact_of_accMemUnchanged hfS hAcc35 (p3.1 (p2.2.1 (pFS_S (pClk.2 h)))))))))))⟩
      · rw [SolanaM.fail] at hFail; cases hFail

theorem kernel_tradeNettedCore_preserves_totalLockedMmExact
    (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    (SvmPflTotalLockedMmExact fBuyer s → SvmPflTotalLockedMmExact fBuyer s') ∧
    (SvmPflTotalLockedMmExact fSeller s → SvmPflTotalLockedMmExact fSeller s') := by
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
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
  let subArgs := s2.stackSp - 40
  have hSubBound : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    unfold StackRoom at hSp2
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have : subArgs.toNat = s2.stackSp.toNat - 40 := by
      dsimp only [subArgs]; rw [u64_sub_toNat_noWrap (by omega), h40]
    omega
  have hHi := STACK_MEM_HI.toNat_lt
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h9  : (9  : UInt64).toNat = 9  := rfl
  have h8  : (8  : UInt64).toNat = 8  := rfl
  have h1  : (1  : UInt64).toNat = 1  := rfl
  have hSubNat : subArgs.toNat = s2.stackSp.toNat - 40 := by
    dsimp only [subArgs]; rw [u64_sub_toNat_noWrap (by unfold StackRoom at hSp2; omega), h40]
  have hSubOff : ∀ o : UInt64, o.toNat ≤ 40 → (subArgs + o).toNat = subArgs.toNat + o.toNat := fun o hf' =>
    u64_add_toNat_noWrap (by omega)
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, w1, hok⟩; rw [storeU64_ok_iff] at w1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, w2, hok⟩; rw [storeU64_ok_iff] at w2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, w3, hok⟩; rw [storeU64_ok_iff] at w3
  have hA23 : AccMemUnchanged s2 s3 := by
    have ha : AccMemUnchanged s2 s3b := by rw [w1]; exact netted_stackStore64 subArgs 0 _ s2 hSubBound (by decide)
    have hb : AccMemUnchanged s3b s3c := by rw [w2]; exact netted_stackStore64 subArgs 24 _ s3b hSubBound (by decide)
    have hc : AccMemUnchanged s3c s3 := by rw [w3]; exact netted_stackStore64 subArgs 32 _ s3c hSubBound (by decide)
    exact (ha.trans hb).trans hc
  have hSp3Eq : s3.stackSp = subArgs := by rw [w3, w2, w1]; rfl
  have hSt23 : StackStep s2 s3 40 := by
    unfold StackStep; rw [hSp3Eq]; unfold StackRoom at hSp2
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have : subArgs.toNat = s2.stackSp.toNat - 40 := by
      dsimp only [subArgs]; rw [u64_sub_toNat_noWrap (by omega), h40]
    omega
  have hSp3 : StackRoom s3 2176 := hSt23.room_after (need := 2176) hSp2
  have hAcc03 : AccMemUnchanged s s3 := (hA1.trans hA2).trans hA23
  have hNeedLe : ∀ m : UInt8, tradeCoreStackNeed m ≤ 736 := fun m => by
    unfold tradeCoreStackNeed; split <;> omega
  have hRunTC : ∀ (rem2 : UInt64) (st : SvmState), StackRoom st 736 →
      (do storeU64 subArgs 8 0
          storeU64 subArgs 16 rem2
          Program.tradeCore dData mData fBuyer fSeller subArgs) st = .ok () s' →
      (SvmPflTotalLockedMmExact fBuyer st → SvmPflTotalLockedMmExact fBuyer s') ∧
      (SvmPflTotalLockedMmExact fSeller st → SvmPflTotalLockedMmExact fSeller s') := fun rem2 st hSpSt hPos => by
    rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, wa, hPos⟩; rw [storeU64_ok_iff] at wa
    rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sb, wb, hTC⟩; rw [storeU64_ok_iff] at wb
    have hAstb : AccMemUnchanged st sb := by
      have h1 : AccMemUnchanged st sa := by rw [wa]; exact netted_stackStore64 subArgs 8 0 st hSubBound (by decide)
      have h2 : AccMemUnchanged sa sb := by rw [wb]; exact netted_stackStore64 subArgs 16 rem2 sa hSubBound (by decide)
      exact h1.trans h2
    have hStb : StackRoom sb 736 := by unfold StackRoom at hSpSt ⊢; rw [wb, wa]; exact hSpSt
    have pTC := kernel_tradeCore_preserves_totalLockedMmExact dData mData fBuyer fSeller subArgs sb s'
      hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hStb hTC
    exact ⟨fun h => pTC.1 (svmPflTotalLockedMmExact_of_accMemUnchanged hfB hAstb h),
           fun h => pTC.2 (svmPflTotalLockedMmExact_of_accMemUnchanged hfS hAstb h)⟩
  have hPhase3 : ∀ (rem2 : UInt64) (st : SvmState), StackRoom st 736 →
      (if rem2 > 0 then do
         storeU64 subArgs 8 0
         storeU64 subArgs 16 rem2
         Program.tradeCore dData mData fBuyer fSeller subArgs
       else pure ()) st = .ok () s' →
      (SvmPflTotalLockedMmExact fBuyer st → SvmPflTotalLockedMmExact fBuyer s') ∧
      (SvmPflTotalLockedMmExact fSeller st → SvmPflTotalLockedMmExact fSeller s') := fun rem2 st hSpSt h3 => by
    rcases ite_sol_cases h3 with hPos | hZ
    · exact hRunTC rem2 st hSpSt hPos
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact ⟨id, id⟩
  have hPhase23 : ∀ (rem1 : UInt64) (st : SvmState), StackRoom st 1472 →
      (if rem1 > 0 then do
         let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
         let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
         if remS > 0 then do
           storeU64 subArgs 8 2
           storeU64 subArgs 16 (if rem1 < remS then rem1 else remS)
           Program.tradeCore dData mData fSeller fBuyer subArgs
           if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
             storeU64 subArgs 8 0
             storeU64 subArgs 16 (rem1 - (if rem1 < remS then rem1 else remS))
             Program.tradeCore dData mData fBuyer fSeller subArgs
           else pure ()
         else if remB > 0 then do
           storeU64 subArgs 8 3
           storeU64 subArgs 16 (if rem1 < remB then rem1 else remB)
           Program.tradeCore dData mData fBuyer fSeller subArgs
           if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
             storeU64 subArgs 8 0
             storeU64 subArgs 16 (rem1 - (if rem1 < remB then rem1 else remB))
             Program.tradeCore dData mData fBuyer fSeller subArgs
           else pure ()
         else if rem1 > 0 then do
           storeU64 subArgs 8 0
           storeU64 subArgs 16 rem1
           Program.tradeCore dData mData fBuyer fSeller subArgs
         else pure ()
       else if rem1 > 0 then do
         storeU64 subArgs 8 0
         storeU64 subArgs 16 rem1
         Program.tradeCore dData mData fBuyer fSeller subArgs
       else pure ()) st = .ok () s' →
      (SvmPflTotalLockedMmExact fBuyer st → SvmPflTotalLockedMmExact fBuyer s') ∧
      (SvmPflTotalLockedMmExact fSeller st → SvmPflTotalLockedMmExact fSeller s') := fun rem1 st hSpSt h23 => by
    by_cases hPos : rem1 > 0
    · simp only [hPos, ↓reduceIte] at h23
      rw [bind_ok_iff] at h23; rcases h23 with ⟨remS, sa, hRS, h23⟩
      have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sa (hSpSt.mono (by omega)) hRS
      have hSpa : StackRoom sa 1464 := hSta.room_after (need := 1464) hSpSt
      rw [bind_ok_iff] at h23; rcases h23 with ⟨remB, sb, hRB, h23⟩
      have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb (hSpa.mono (by omega)) hRB
      have hSpb : StackRoom sb 1456 := hStb.room_after (need := 1456) hSpa
      have hAstb : AccMemUnchanged st sb := hAa.trans hAb
      by_cases hS : remS > 0
      · simp only [hS, ↓reduceIte] at h23
        rw [bind_ok_iff] at h23; rcases h23 with ⟨_, sc, wc, h23⟩; rw [storeU64_ok_iff] at wc
        rw [bind_ok_iff] at h23; rcases h23 with ⟨_, sd, wd, h23⟩; rw [storeU64_ok_iff] at wd
        rw [bind_ok_iff] at h23; rcases h23 with ⟨_, se, hTC, h3⟩
        have hAw : AccMemUnchanged sb sd := by
          have h1 : AccMemUnchanged sb sc := by rw [wc]; exact netted_stackStore64 subArgs 8 2 sb hSubBound (by decide)
          have h2 : AccMemUnchanged sc sd := by rw [wd]; exact netted_stackStore64 subArgs 16 _ sc hSubBound (by decide)
          exact h1.trans h2
        have hSpd : StackRoom sd 1456 := by unfold StackRoom at hSpb ⊢; rw [wd, wc]; exact hSpb
        have hM8 : sd.readU8 (subArgs + 8) = 2 := by
          have hOut : sd.readU8 (subArgs + 8) = sc.readU8 (subArgs + 8) := by
            rw [wd]; exact mem_writeU64_outside_span sc _ _ _ (by rw [hSubOff 16 (by decide)]; omega) fun h => by
              unfold inSpan at h; rw [hSubOff 16 (by decide), hSubOff 8 (by decide)] at h; omega
          rw [hOut, wc, readU8_writeU64_same _ _ _ (by rw [hSubOff 8 (by decide)]; omega)]; rfl
        have hNeed2 : tradeCoreStackNeed (sd.readU8 (subArgs + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hM8]; rfl
        have hCf := cf_tradeCore hd hm hfS hfB (by rw [hNeed2]; exact hSpd.mono (by omega)) hTC
        rw [hNeed2] at hCf
        have hSpe : StackRoom se 736 := hCf.1.room_after (need := 736) (hSpd.mono (by omega))
        have pTC := kernel_tradeCore_preserves_totalLockedMmExact dData mData fSeller fBuyer subArgs sd se
          hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSpd.mono (by omega)) hTC
        have p3 := hPhase3 _ se hSpe h3
        exact ⟨fun h => p3.1 (pTC.2 (svmPflTotalLockedMmExact_of_accMemUnchanged hfB (hAstb.trans hAw) h)),
               fun h => p3.2 (pTC.1 (svmPflTotalLockedMmExact_of_accMemUnchanged hfS (hAstb.trans hAw) h))⟩
      · simp only [hS, ↓reduceIte] at h23
        by_cases hB : remB > 0
        · simp only [hB, ↓reduceIte] at h23
          rw [bind_ok_iff] at h23; rcases h23 with ⟨_, sc, wc, h23⟩; rw [storeU64_ok_iff] at wc
          rw [bind_ok_iff] at h23; rcases h23 with ⟨_, sd, wd, h23⟩; rw [storeU64_ok_iff] at wd
          rw [bind_ok_iff] at h23; rcases h23 with ⟨_, se, hTC, h3⟩
          have hAw : AccMemUnchanged sb sd := by
            have h1 : AccMemUnchanged sb sc := by rw [wc]; exact netted_stackStore64 subArgs 8 3 sb hSubBound (by decide)
            have h2 : AccMemUnchanged sc sd := by rw [wd]; exact netted_stackStore64 subArgs 16 _ sc hSubBound (by decide)
            exact h1.trans h2
          have hSpd : StackRoom sd 1456 := by unfold StackRoom at hSpb ⊢; rw [wd, wc]; exact hSpb
          have hM8 : sd.readU8 (subArgs + 8) = 3 := by
            have hOut : sd.readU8 (subArgs + 8) = sc.readU8 (subArgs + 8) := by
              rw [wd]; exact mem_writeU64_outside_span sc _ _ _ (by rw [hSubOff 16 (by decide)]; omega) fun h => by
                unfold inSpan at h; rw [hSubOff 16 (by decide), hSubOff 8 (by decide)] at h; omega
            rw [hOut, wc, readU8_writeU64_same _ _ _ (by rw [hSubOff 8 (by decide)]; omega)]; rfl
          have hNeed3 : tradeCoreStackNeed (sd.readU8 (subArgs + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hM8]; rfl
          have hCf := cf_tradeCore hd hm hfB hfS (by rw [hNeed3]; exact hSpd.mono (by omega)) hTC
          rw [hNeed3] at hCf
          have hSpe : StackRoom se 736 := hCf.1.room_after (need := 736) (hSpd.mono (by omega))
          have pTC := kernel_tradeCore_preserves_totalLockedMmExact dData mData fBuyer fSeller subArgs sd se
            hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hSpd.mono (by omega)) hTC
          have p3 := hPhase3 _ se hSpe h3
          exact ⟨fun h => p3.1 (pTC.1 (svmPflTotalLockedMmExact_of_accMemUnchanged hfB (hAstb.trans hAw) h)),
                 fun h => p3.2 (pTC.2 (svmPflTotalLockedMmExact_of_accMemUnchanged hfS (hAstb.trans hAw) h))⟩
        · simp only [hB, ↓reduceIte] at h23
          have p3 := hRunTC rem1 sb (hSpb.mono (by omega)) h23
          exact ⟨fun h => p3.1 (svmPflTotalLockedMmExact_of_accMemUnchanged hfB hAstb h),
                 fun h => p3.2 (svmPflTotalLockedMmExact_of_accMemUnchanged hfS hAstb h)⟩
    · simp only [hPos, ↓reduceIte, pure_ok_iff] at h23; rcases h23 with ⟨_, rfl⟩; exact ⟨id, id⟩
  have p03B : SvmPflTotalLockedMmExact fBuyer s → SvmPflTotalLockedMmExact fBuyer s3 :=
    svmPflTotalLockedMmExact_of_accMemUnchanged hfB hAcc03
  have p03S : SvmPflTotalLockedMmExact fSeller s → SvmPflTotalLockedMmExact fSeller s3 :=
    svmPflTotalLockedMmExact_of_accMemUnchanged hfS hAcc03
  rcases ite_sol_cases hok with hBoth | hNoBoth
  · rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4a, wa, hBoth⟩; rw [storeU64_ok_iff] at wa
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4b, wb, hBoth⟩; rw [storeU8_ok_iff] at wb
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4c, wc, hBoth⟩; rw [storeU64_ok_iff] at wc
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4, hTC1, hTail⟩
    have hAw : AccMemUnchanged s3 s4c := by
      have ha : AccMemUnchanged s3 s4a := by rw [wa]; exact netted_stackStore64 subArgs 8 1 s3 hSubBound (by decide)
      have hb : AccMemUnchanged s4a s4b := by rw [wb]; exact netted_stackStore8 subArgs 9 _ s4a hSubBound (by decide)
      have hc : AccMemUnchanged s4b s4c := by rw [wc]; exact netted_stackStore64 subArgs 16 _ s4b hSubBound (by decide)
      exact (ha.trans hb).trans hc
    have hSp4c : StackRoom s4c 2176 := by unfold StackRoom at hSp3 ⊢; rw [wc, wb, wa]; exact hSp3
    have hM8 : s4c.readU8 (subArgs + 8) = 1 := by
      have hOut16 : s4c.readU8 (subArgs + 8) = s4b.readU8 (subArgs + 8) := by
        rw [wc]; exact mem_writeU64_outside_span _ _ _ _ (by rw [hSubOff 16 (by decide)]; omega) fun h => by
          unfold inSpan at h; rw [hSubOff 16 (by decide), hSubOff 8 (by decide)] at h; omega
      have hOut9 : s4b.readU8 (subArgs + 8) = s4a.readU8 (subArgs + 8) := by
        rw [wb]; exact mem_writeU8_outside _ _ _ _ fun h => by
          unfold inSpan at h; rw [hSubOff 9 (by decide), hSubOff 8 (by decide)] at h; omega
      rw [hOut16, hOut9, wa, readU8_writeU64_same _ _ _ (by rw [hSubOff 8 (by decide)]; omega)]; rfl
    have hNeed1 : tradeCoreStackNeed (s4c.readU8 (subArgs + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hM8]; rfl
    have hCf1 := cf_tradeCore hd hm hfS hfB (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1
    rw [hNeed1] at hCf1
    have hSp4 : StackRoom s4 1472 := hCf1.1.room_after (need := 1472) (hSp4c.mono (by omega))
    have pTC1 := kernel_tradeCore_preserves_totalLockedMmExact dData mData fSeller fBuyer subArgs s4c s4
      hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSp4c.mono (by omega)) hTC1
    have p23 := hPhase23 _ s4 hSp4 hTail
    exact ⟨fun h => p23.1 (pTC1.2 (svmPflTotalLockedMmExact_of_accMemUnchanged hfB hAw (p03B h))),
           fun h => p23.2 (pTC1.1 (svmPflTotalLockedMmExact_of_accMemUnchanged hfS hAw (p03S h)))⟩
  · have p23 := hPhase23 _ s3 (hSp3.mono (by omega)) hNoBoth
    exact ⟨fun h => p23.1 (p03B h), fun h => p23.2 (p03S h)⟩

end Percolator.Verify.KernelSpecs
