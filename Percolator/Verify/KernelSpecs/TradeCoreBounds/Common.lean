/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds.Common
  Shared CallerFramePres, portfolio capital/cleanliness/loss, TradeCoreCapPost, TradeCorePost, and leg helpers.
-/
import Percolator.Verify.KernelSpecs.TradeCore

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal

/-! #### 5A. Caller-Stack Frame Preservation (`CallerFramePres`) -/

/-- Caller-stack frame preservation: `stackSp` decreases by at most `n` bytes and all
    caller-owned stack bytes in `[s.stackSp, STACK_MEM_HI)` are byte-for-byte unchanged. -/
def CallerFramePres (n : Nat) (s s' : SvmState) : Prop :=
  StackStep s s' n ∧
  ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x

theorem CallerFramePres.refl (s : SvmState) (n : Nat) : CallerFramePres n s s :=
  ⟨StackStep.refl s n, fun _ _ _ => rfl⟩

theorem CallerFramePres.mono {n1 n2 : Nat} {s s' : SvmState}
    (h : CallerFramePres n1 s s') (hle : n1 ≤ n2) : CallerFramePres n2 s s' :=
  ⟨stackStep_mono h.1 hle, h.2⟩

theorem CallerFramePres.trans {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : CallerFramePres n1 s s1) (h2 : CallerFramePres n2 s1 s2) :
    CallerFramePres (n1 + n2) s s2 :=
  ⟨h1.1.trans h2.1, fun x hx1 hx2 => (h2.2 x (Nat.le_trans h1.1.2 hx1) hx2).trans (h1.2 x hx1 hx2)⟩

theorem CallerFramePres.readU64_eq {n : Nat} {s s' : SvmState} {p : UInt64}
    (h : CallerFramePres n s s')
    (hLo : s.stackSp.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    s'.readU64 p = s.readU64 p := by
  have hNW : p.toNat + 8 ≤ 2 ^ 64 := Nat.le_trans hHi (Nat.le_of_lt STACK_MEM_HI.toNat_lt)
  exact readU64_eq_of_memEqRange hNW fun x hx => by
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [h8] at hx
    exact h.2 x (by omega) (by omega)

theorem CallerFramePres.readU8_eq {n : Nat} {s s' : SvmState} {p : UInt64}
    (h : CallerFramePres n s s')
    (hLo : s.stackSp.toNat ≤ p.toNat) (hHi : p.toNat < STACK_MEM_HI.toNat) :
    s'.readU8 p = s.readU8 p := h.2 p hLo hHi

theorem CallerFramePres.of_accWrite {s s' : SvmState} {R : UInt64 → Prop}
    (hSp : s'.stackSp = s.stackSp) (hMem : memEqOutside s'.mem s.mem R)
    (hR : ∀ x, R x → STACK_MEM_HI.toNat ≤ x.toNat) : CallerFramePres 0 s s' :=
  ⟨by unfold StackStep; rw [hSp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    fun x _ hx => hMem x (fun hr => absurd (hR x hr) (by omega))⟩

theorem CallerFramePres.of_storeU64 {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : storeU64 b o v s = .ok () s') : CallerFramePres 0 s s' := by
  rw [storeU64_ok_iff] at h; subst s'
  have hNW := (hv.off_noWrap (off := o) (w := 8) hfit (by decide)).2.1
  exact ⟨StackStep.refl s 0, fun x _ hx =>
    mem_writeU64_outside_span s (b + o) x v hNW fun hin =>
      by have := (hv.inSpan_sub hfit hin).1; have := hv.1; omega⟩

theorem CallerFramePres.of_storeU8 {b len o : UInt64} {v : UInt8} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 1 ≤ len.toNat)
    (h : storeU8 b o v s = .ok () s') : CallerFramePres 0 s s' := by
  rw [storeU8_ok_iff] at h; subst s'
  exact ⟨StackStep.refl s 0, fun x _ hx =>
    mem_writeU8_outside s (b + o) x v fun hin =>
      by have := (hv.inSpan_sub (w := 1) hfit hin).1; have := hv.1; omega⟩

theorem CallerFramePres.of_addU64At {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : Program.addU64At b o v s = .ok () s') : CallerFramePres 0 s s' := by
  have ⟨hm, sp, _⟩ := addU64At_step hv hfit h
  exact CallerFramePres.of_accWrite sp hm fun x hx =>
    Nat.le_trans hv.1 (hv.inSpan_sub hfit hx).1

theorem CallerFramePres.of_subU64At {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : Program.subU64At b o v s = .ok () s') : CallerFramePres 0 s s' := by
  have ⟨hm, sp, _⟩ := subU64At_step hv hfit h
  exact CallerFramePres.of_accWrite sp hm fun x hx =>
    Nat.le_trans hv.1 (hv.inSpan_sub hfit hx).1


/-! #### 5B. Svm-Level Portfolio Capital, Leg Cleanliness, & Loss Potential -/

/-- Svm-level total portfolio capital `freeCapital + totalLockedMm` (matches `Spec.acctPflTotalCap`). -/
def svmPflTotalCap (fData : Ptr) (s : SvmState) : Nat :=
  (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat

/-- Svm-level portfolio leg cleanliness invariant (matches `Spec.PflLegsClean`):
    any active leg slot with `rawBasis = 0` has `side = SIDE_FLAT`. -/
def SvmPflLegsClean (fData : Ptr) (s : SvmState) : Prop :=
  ∀ i : UInt64, i.toNat < 8 →
    s.readU8 (Program.legPtrAt fData i + LegOff.active) ≠ 0 →
    s.readU64 (Program.legPtrAt fData i + LegOff.rawBasis) = 0 →
    s.readU8 (Program.legPtrAt fData i + LegOff.side) = SIDE_FLAT

/-- Pre-state settlement loss of slot `i` of `fData` against market `mData` (matches `Spec.acctLegSettleLoss`). -/
def svmLegLossAt (mData fData : Ptr) (i : UInt64) (s : SvmState) : Nat :=
  let lp := Program.legPtrAt fData i
  let side := s.readU8 (lp + LegOff.side)
  let rawB := (s.readU64 (lp + LegOff.rawBasis)).toNat
  let entryK := (s.readU64 (lp + LegOff.entryK)).toNat
  let kSide := (s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat
  if s.readU8 (lp + LegOff.active) ≠ 0 ∧
     s.readU64 (lp + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
     side ≠ SIDE_FLAT ∧ 0 < rawB ∧ kSide < entryK
  then mulDivCeilSatNat rawB (entryK - kSide) (POS_SCALE * K_SCALE).toNat
  else 0

/-- Sum of `svmLegLossAt` across all `MAX_LEGS = 8` slots of `fData` on market `mData`
    (matches `Spec.acctPflMktLossSum`). -/
def svmPflMktLossSum (mData fData : Ptr) (s : SvmState) : Nat :=
  svmLegLossAt mData fData 0 s + svmLegLossAt mData fData 1 s +
  svmLegLossAt mData fData 2 s + svmLegLossAt mData fData 3 s +
  svmLegLossAt mData fData 4 s + svmLegLossAt mData fData 5 s +
  svmLegLossAt mData fData 6 s + svmLegLossAt mData fData 7 s

theorem legPtrAt_disj_slots {fData i j : UInt64} (hf : PflPtrValid fData)
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j) :
    spansDisjoint (Program.legPtrAt fData i) PflOff.legStride (Program.legPtrAt fData j) PflOff.legStride := by
  have hni := legPtrAt_toNat hf hi
  have hnj := legPtrAt_toNat hf hj
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hneN : i.toNat ≠ j.toNat := fun h => hne (UInt64.toNat_inj.mp h)
  unfold spansDisjoint; rw [hni, hnj, hStr]
  by_cases hlt : i.toNat < j.toNat
  · left; omega
  · right; omega

theorem svmLegLossAt_eq_of_fields {mData fData i : UInt64} {s1 s2 : SvmState}
    (hMidM : s2.readU64 (mData + MktOff.marketId) = s1.readU64 (mData + MktOff.marketId))
    (hKL : s2.readU64 (mData + MktOff.kLong) = s1.readU64 (mData + MktOff.kLong))
    (hKS : s2.readU64 (mData + MktOff.kShort) = s1.readU64 (mData + MktOff.kShort))
    (hAct : s2.readU8 (Program.legPtrAt fData i + LegOff.active) = s1.readU8 (Program.legPtrAt fData i + LegOff.active))
    (hSide : s2.readU8 (Program.legPtrAt fData i + LegOff.side) = s1.readU8 (Program.legPtrAt fData i + LegOff.side))
    (hMidL : s2.readU64 (Program.legPtrAt fData i + LegOff.marketId) = s1.readU64 (Program.legPtrAt fData i + LegOff.marketId))
    (hRaw : s2.readU64 (Program.legPtrAt fData i + LegOff.rawBasis) = s1.readU64 (Program.legPtrAt fData i + LegOff.rawBasis))
    (hEK : s2.readU64 (Program.legPtrAt fData i + LegOff.entryK) = s1.readU64 (Program.legPtrAt fData i + LegOff.entryK)) :
    svmLegLossAt mData fData i s2 = svmLegLossAt mData fData i s1 := by
  unfold svmLegLossAt
  dsimp only
  rw [hMidM, hAct, hSide, hMidL, hRaw, hEK]
  by_cases hL : (s1.readU8 (Program.legPtrAt fData i + LegOff.side) == SIDE_LONG) = true
  · simp only [hL, ↓reduceIte, hKL]
  · simp only [hL, Bool.false_eq_true, ↓reduceIte, hKS]

theorem svmLegLossAt_zero_of_side_flat {mData fData i : UInt64} {s : SvmState}
    (h : s.readU8 (Program.legPtrAt fData i + LegOff.side) = SIDE_FLAT) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

theorem svmLegLossAt_zero_of_inactive {mData fData i : UInt64} {s : SvmState}
    (h : s.readU8 (Program.legPtrAt fData i + LegOff.active) = 0) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

theorem svmLegLossAt_zero_of_entryK_eq {mData fData i : UInt64} {s : SvmState}
    (h : s.readU64 (Program.legPtrAt fData i + LegOff.entryK) =
      s.readU64 (mData + if s.readU8 (Program.legPtrAt fData i + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

namespace Internal
theorem u64_lt_8_cases {i : UInt64} (hi : i.toNat < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
         i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
end Internal

theorem svmLegLossAt_le_sum {mData fData idx : UInt64} {s : SvmState} (hIdx : idx.toNat < 8) :
    svmLegLossAt mData fData idx s ≤ svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rcases u64_lt_8_cases hIdx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem svmPflMktLossSum_single_slot_zero {mData fData idx : UInt64} {s s' : SvmState}
    (hIdx : idx.toNat < 8)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ idx → svmLegLossAt mData fData j s' = svmLegLossAt mData fData j s)
    (hZero : svmLegLossAt mData fData idx s' = 0) :
    svmLegLossAt mData fData idx s + svmPflMktLossSum mData fData s' = svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rcases u64_lt_8_cases hIdx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hZero, hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hZero, hOther 2 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hZero, hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide), hZero,
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hZero, hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hZero, hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hZero,
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide),
        hOther 6 (by decide) (by decide), hZero]; omega

theorem svmPflMktLossSum_eq_of_slots {mData fData : UInt64} {s s' : SvmState}
    (hAll : ∀ j : UInt64, j.toNat < 8 → svmLegLossAt mData fData j s' = svmLegLossAt mData fData j s) :
    svmPflMktLossSum mData fData s' = svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rw [hAll 0 (by decide), hAll 1 (by decide), hAll 2 (by decide), hAll 3 (by decide),
      hAll 4 (by decide), hAll 5 (by decide), hAll 6 (by decide), hAll 7 (by decide)]

/-- If `OtherMktLegsPres fData mid s s'` holds, then for ANY other market `mOther`
    whose `marketId ≠ mid` and whose `marketId, kLong, kShort` are unchanged between `s` and `s'`,
    `svmPflMktLossSum mOther fData s' = svmPflMktLossSum mOther fData s`. -/
theorem OtherMktLegsPres.preserves_other_lossSum
    {fData mOther : Ptr} {mid : UInt64} {s s' : SvmState}
    (hOth : OtherMktLegsPres fData mid s s')
    (hNe : s.readU64 (mOther + MktOff.marketId) ≠ mid)
    (hMidEq : s'.readU64 (mOther + MktOff.marketId) = s.readU64 (mOther + MktOff.marketId))
    (hKLEq : s'.readU64 (mOther + MktOff.kLong) = s.readU64 (mOther + MktOff.kLong))
    (hKSEq : s'.readU64 (mOther + MktOff.kShort) = s.readU64 (mOther + MktOff.kShort)) :
    svmPflMktLossSum mOther fData s' = svmPflMktLossSum mOther fData s := by
  apply svmPflMktLossSum_eq_of_slots
  intro j hj
  by_cases hOtherLeg : s.readU8 (Program.legPtrAt fData j + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt fData j + LegOff.marketId) ≠ mid
  · have hBytes := (hOth j hj).1 hOtherLeg
    exact svmLegLossAt_eq_of_fields hMidEq hKLEq hKSEq
      (legBytes_readU8_eq (by decide) hBytes)
      (legBytes_readU8_eq (by decide) hBytes)
      (legBytes_readU64_eq (by decide) hBytes)
      (legBytes_readU64_eq (by decide) hBytes)
      (legBytes_readU64_eq (by decide) hBytes)
  · have hOr : s.readU8 (Program.legPtrAt fData j + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt fData j + LegOff.marketId) = mid := by
      by_cases hA : s.readU8 (Program.legPtrAt fData j + LegOff.active) = 0
      · exact Or.inl hA
      · exact Or.inr (Classical.byContradiction fun hne => hOtherLeg ⟨hA, hne⟩)
    have hOr' := (hOth j hj).2 hOr
    have hZ : svmLegLossAt mOther fData j s = 0 := by
      rcases hOr with h0 | hM
      · exact svmLegLossAt_zero_of_inactive h0
      · unfold svmLegLossAt; dsimp only; rw [hM]; simp [Ne.symm hNe]
    have hZ' : svmLegLossAt mOther fData j s' = 0 := by
      rcases hOr' with h0 | hM
      · exact svmLegLossAt_zero_of_inactive h0
      · unfold svmLegLossAt; dsimp only; rw [hM, hMidEq]; simp [Ne.symm hNe]
    rw [hZ, hZ']

theorem svmPflLegsClean_of_single_slot {fData idx : UInt64} {s s' : SvmState}
    (hClean : SvmPflLegsClean fData s)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      s'.readU8 (Program.legPtrAt fData j + LegOff.active) = s.readU8 (Program.legPtrAt fData j + LegOff.active) ∧
      s'.readU8 (Program.legPtrAt fData j + LegOff.side) = s.readU8 (Program.legPtrAt fData j + LegOff.side) ∧
      s'.readU64 (Program.legPtrAt fData j + LegOff.rawBasis) = s.readU64 (Program.legPtrAt fData j + LegOff.rawBasis))
    (hSlot : s'.readU8 (Program.legPtrAt fData idx + LegOff.active) ≠ 0 →
      s'.readU64 (Program.legPtrAt fData idx + LegOff.rawBasis) = 0 →
      s'.readU8 (Program.legPtrAt fData idx + LegOff.side) = SIDE_FLAT) :
    SvmPflLegsClean fData s' := fun j hj hAct hRaw => by
  by_cases hEq : j = idx
  · subst hEq; exact hSlot hAct hRaw
  · have ⟨hA, hS, hR⟩ := hOther j hj hEq
    rw [hS]; exact hClean j hj (by rw [← hA]; exact hAct) (by rw [← hR]; exact hRaw)


/-! #### 5C. `TradeCoreCapPost` & Unified `TradeCorePost` (Item 2) -/

/-- SVM-level mirror of `Spec.MktTradeNetOpened`: true whenever post-state `s'` holds a non-flat leg
    on `mData.marketId` that was NOT solely a strict same-side position reduction from `s`. -/
def SvmMktTradeNetOpened (mData fData : Ptr) (s s' : SvmState) : Prop :=
  ∃ j : UInt64, j.toNat < 8 ∧
    let lp' := Program.legPtrAt fData j
    s'.readU8 (lp' + LegOff.active) ≠ 0 ∧
    s'.readU64 (lp' + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    s'.readU8 (lp' + LegOff.side) ≠ SIDE_FLAT ∧
    (∀ slot : UInt64, slot.toNat < 8 →
      let lp := Program.legPtrAt fData slot
      s.readU8 (lp + LegOff.active) ≠ 0 →
      s.readU64 (lp + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) →
      (∀ k : UInt64, k.toNat < slot.toNat →
        s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s.readU64 (mData + MktOff.marketId)) →
      (j = slot ∨ s.readU8 (lp' + LegOff.active) = 0 ∨
        s.readU64 (lp' + LegOff.marketId) ≠ s.readU64 (mData + MktOff.marketId)) ∧
      (s.readU8 (lp + LegOff.side) = SIDE_FLAT ∨
       s'.readU8 (lp' + LegOff.side) ≠ s.readU8 (lp + LegOff.side) ∨
       (s.readU64 (lp + LegOff.rawBasis)).toNat ≤ (s'.readU64 (lp' + LegOff.rawBasis)).toNat))

/-- Compositional pure-reduction transition invariant on `fData` w.r.t. market `mData`:
    no new non-flat leg for `mid` is created or un-flattened, and the first active matching
    leg (if it remains active and non-flat) strictly decreases same-side `rawBasis`. -/
def SvmMktPureReduce (mData fData : Ptr) (s s' : SvmState) : Prop :=
  let mid := s.readU64 (mData + MktOff.marketId)
  s'.readU64 (mData + MktOff.marketId) = mid ∧
  (∀ j : UInt64, j.toNat < 8 →
    let lp' := Program.legPtrAt fData j
    s'.readU8 (lp' + LegOff.active) ≠ 0 → s'.readU64 (lp' + LegOff.marketId) = mid →
    s.readU8 (lp' + LegOff.active) ≠ 0 ∧ s.readU64 (lp' + LegOff.marketId) = mid ∧
    (s'.readU8 (lp' + LegOff.side) ≠ SIDE_FLAT →
      s.readU8 (lp' + LegOff.side) = s'.readU8 (lp' + LegOff.side) ∧
      (s'.readU64 (lp' + LegOff.rawBasis)).toNat ≤ (s.readU64 (lp' + LegOff.rawBasis)).toNat)) ∧
  (∀ slot : UInt64, slot.toNat < 8 →
    let lp := Program.legPtrAt fData slot
    s.readU8 (lp + LegOff.active) ≠ 0 → s.readU64 (lp + LegOff.marketId) = mid →
    (∀ k : UInt64, k.toNat < slot.toNat →
      s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ mid) →
    s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
    s'.readU8 (lp + LegOff.active) ≠ 0 → s'.readU64 (lp + LegOff.marketId) = mid →
    s'.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    (s'.readU64 (lp + LegOff.rawBasis)).toNat < (s.readU64 (lp + LegOff.rawBasis)).toNat)

namespace TradeCoreBoundsInternal
theorem memEqOutside_leg_fields_eq {fX j : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX) (hj : j.toNat < 8)
    (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (Program.legPtrAt fX j) PflOff.legStride x → ¬ R x) :
    let lp := Program.legPtrAt fX j
    s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
    s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
    s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
    s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
    s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := by
  have hLpV := legPtrAt_spanValid hf hj
  refine ⟨hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hMem (fun hr =>
            hDisj _ (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide)
              ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩) hr),
          hLpV.memEqOutside_readU8 (off := LegOff.side) (by decide) hMem (fun hr =>
            hDisj _ (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide)
              ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.rawBasis) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.entryK) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr)⟩

theorem memEqOutside_totalCap_eq {fX : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX) (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisjC : ∀ x, inSpan (fX + PflOff.capital) 8 x → ¬ R x)
    (hDisjL : ∀ x, inSpan (fX + PflOff.totalLockedMm) 8 x → ¬ R x) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 := by
  unfold svmPflTotalCap
  rw [hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) hMem hDisjC,
      hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hMem hDisjL]

theorem memEqOutside_acc_readU64_eq {b len o : UInt64} {s1 s2 : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat) (hAcc : AccMemUnchanged s1 s2) :
    s2.readU64 (b + o) = s1.readU64 (b + o) :=
  hv.memEqOutside_readU64 (R := fun _ => False) hfit (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)

theorem memEqOutside_acc_readU8_eq {b len o : UInt64} {s1 s2 : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 1 ≤ len.toNat) (hAcc : AccMemUnchanged s1 s2) :
    s2.readU8 (b + o) = s1.readU8 (b + o) :=
  hv.memEqOutside_readU8 (R := fun _ => False) hfit (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun h => h)

end TradeCoreBoundsInternal

namespace Internal
theorem accMem_preserves_leg_fields {fX j : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hj : j.toNat < 8) (hAcc : AccMemUnchanged s1 s2) :
    let lp := Program.legPtrAt fX j
    s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
    s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
    s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
    s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
    s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) :=
  TradeCoreBoundsInternal.memEqOutside_leg_fields_eq hf hj (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)
end Internal

namespace TradeCoreBoundsInternal
theorem accMem_preserves_totalCap {fX : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 :=
  memEqOutside_totalCap_eq hf (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h) (fun _ _ h => h)

theorem accMem_preserves_clean {fX : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) (h : SvmPflLegsClean fX s1) :
    SvmPflLegsClean fX s2 := fun i hi hAct hRaw => by
  have ⟨hA, hS, _, hR, _⟩ := accMem_preserves_leg_fields hf hi hAcc
  rw [hS]; exact h i hi (by rw [← hA]; exact hAct) (by rw [← hR]; exact hRaw)

theorem accMem_preserves_lossSum {mData fX : UInt64} {s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) :
    svmPflMktLossSum mData fX s2 = svmPflMktLossSum mData fX s1 :=
  svmPflMktLossSum_eq_of_slots fun j hj => by
    have ⟨hA, hS, hM, hR, hE⟩ := accMem_preserves_leg_fields hf hj hAcc
    exact svmLegLossAt_eq_of_fields
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      hA hS hM hR hE

private theorem exists_min_active_leg (fData mid : Ptr) (s : SvmState)
    (hEx : ∃ j : UInt64, j.toNat < 8 ∧
      s.readU8 (Program.legPtrAt fData j + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt fData j + LegOff.marketId) = mid) :
    ∃ slot : UInt64, slot.toNat < 8 ∧
      s.readU8 (Program.legPtrAt fData slot + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt fData slot + LegOff.marketId) = mid ∧
      (∀ k : UInt64, k.toNat < slot.toNat →
        s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ mid) := by
  have hStep : ∀ n : Nat, (∃ j : UInt64, j.toNat ≤ n ∧ j.toNat < 8 ∧
      s.readU8 (Program.legPtrAt fData j + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt fData j + LegOff.marketId) = mid) →
      ∃ slot : UInt64, slot.toNat < 8 ∧
        s.readU8 (Program.legPtrAt fData slot + LegOff.active) ≠ 0 ∧
        s.readU64 (Program.legPtrAt fData slot + LegOff.marketId) = mid ∧
        (∀ k : UInt64, k.toNat < slot.toNat →
          s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
          s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ mid) := by
    intro n
    induction n with
    | zero =>
      rintro ⟨j, hj0, hj8, hA, hM⟩
      refine ⟨j, hj8, hA, hM, fun k hk => by omega⟩
    | succ m ih =>
      rintro ⟨j, hjm, hj8, hA, hM⟩
      by_cases hPrev : ∃ j' : UInt64, j'.toNat ≤ m ∧ j'.toNat < 8 ∧
          s.readU8 (Program.legPtrAt fData j' + LegOff.active) ≠ 0 ∧
          s.readU64 (Program.legPtrAt fData j' + LegOff.marketId) = mid
      · exact ih hPrev
      · refine ⟨j, hj8, hA, hM, fun k hk hAk hMk => hPrev ⟨k, by omega, by omega, hAk, hMk⟩⟩
  rcases hEx with ⟨j, hj, hA, hM⟩
  exact hStep 7 ⟨j, by omega, hj, hA, hM⟩

theorem svmMktPureReduce_trans {mData fData : Ptr} {s0 s1 s2 : SvmState}
    (h01 : SvmMktPureReduce mData fData s0 s1)
    (h12 : SvmMktPureReduce mData fData s1 s2) :
    SvmMktPureReduce mData fData s0 s2 := by
  rcases h01 with ⟨hM1, hJ1, hS1⟩
  rcases h12 with ⟨hM2, hJ2, hS2⟩
  refine ⟨hM2.trans hM1, fun j hj hA hMid => ?_, fun slot hsl hA0 hMid0 hMin0 hSd0 hA2 hMid2 hSd2 => ?_⟩
  · rw [hM1] at hJ2
    obtain ⟨hA1, hMid1, hR1⟩ := hJ2 j hj hA hMid
    obtain ⟨hA0, hMid0, hR0⟩ := hJ1 j hj hA1 hMid1
    refine ⟨hA0, hMid0, fun hSd => ?_⟩
    obtain ⟨hSd1, hLe1⟩ := hR1 hSd
    obtain ⟨hSd0, hLe0⟩ := hR0 (by rw [hSd1]; exact hSd)
    exact ⟨hSd0.trans hSd1, Nat.le_trans hLe1 hLe0⟩
  · rw [hM1] at hJ2 hS2
    obtain ⟨hA1, hMid1, hR1⟩ := hJ2 slot hsl hA2 hMid2
    obtain ⟨hSd1, hLe1⟩ := hR1 hSd2
    have hMin1 : ∀ k : UInt64, k.toNat < slot.toNat →
        s1.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s1.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s0.readU64 (mData + MktOff.marketId) := fun k hk hAk hMk => by
      obtain ⟨hAk0, hMk0, _⟩ := hJ1 k (by omega) hAk hMk
      exact hMin0 k hk hAk0 hMk0
    obtain ⟨hSdEq1, hRLt1⟩ := hS1 slot hsl hA0 hMid0 hMin0 hSd0 hA1 hMid1 (by rw [hSd1]; exact hSd2)
    have hLt2 := Nat.lt_of_le_of_lt hLe1 hRLt1
    exact ⟨hSd1.symm.trans hSdEq1, hLt2⟩

theorem svmMktPureReduce_not_netOpened {mData fData : Ptr} {s s' : SvmState}
    (hRed : SvmMktPureReduce mData fData s s') :
    ¬ SvmMktTradeNetOpened mData fData s s' := fun hNet => by
  rcases hRed with ⟨_, hJ, hS⟩
  rcases hNet with ⟨j, hj, hAj', hMj', hSj', hForAll⟩
  obtain ⟨hAj, hMj, hR⟩ := hJ j hj hAj' hMj'
  obtain ⟨hSjEq, _⟩ := hR hSj'
  obtain ⟨slot, hsl, hAs, hMs, hMin⟩ := exists_min_active_leg fData (s.readU64 (mData + MktOff.marketId)) s ⟨j, hj, hAj, hMj⟩
  obtain ⟨hEq, hBr⟩ := hForAll slot hsl hAs hMs hMin
  have hJS : j = slot := by
    rcases hEq with rfl | h0 | hNe
    · rfl
    · exact absurd h0 hAj
    · exact absurd hMj hNe
  subst hJS
  have hSjNe : s.readU8 (Program.legPtrAt fData j + LegOff.side) ≠ SIDE_FLAT := by rw [hSjEq]; exact hSj'
  obtain ⟨hEqSd, hLtRaw⟩ := hS j hj hAs hMs hMin hSjNe hAj' hMj' hSj'
  rcases hBr with hFl | hNeSd | hLeRaw
  · exact hSjNe hFl
  · exact hNeSd hEqSd
  · omega

theorem svmMktPureReduce_acc_pre {mData fData : Ptr} {s0 s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hAcc : AccMemUnchanged s0 s1)
    (hRed : SvmMktPureReduce mData fData s1 s2) :
    SvmMktPureReduce mData fData s0 s2 := by
  have hMid := memEqOutside_acc_readU64_eq hm (o := MktOff.marketId) (by decide) hAcc
  have hL : ∀ k : UInt64, k.toNat < 8 → _ := fun k hk => accMem_preserves_leg_fields hf hk hAcc
  rcases hRed with ⟨hM, hJ, hS⟩
  refine ⟨by rw [hMid] at hM; exact hM, fun j hj hA' hMid' => ?_, fun slot hsl hA0 hMid0 hMin0 hSd0 hA' hMid' hSd' => ?_⟩
  · rw [hMid] at hJ
    obtain ⟨hA1, hM1, hR⟩ := hJ j hj hA' hMid'
    have p := hL j hj
    exact ⟨by rw [p.1] at hA1; exact hA1, by rw [p.2.2.1] at hM1; exact hM1, fun hSd => by
      have ⟨h1, h2⟩ := hR hSd; exact ⟨(p.2.1).symm.trans h1, by rw [p.2.2.2.1] at h2; exact h2⟩⟩
  · have ps := hL slot hsl
    rw [hMid] at hS
    refine hS slot hsl (by rw [ps.1]; exact hA0) (by rw [ps.2.2.1]; exact hMid0)
      (fun k hk ha hmk => ?_) (by rw [ps.2.1]; exact hSd0) hA' hMid' hSd' |> fun ⟨h1, h2⟩ =>
      ⟨h1.trans ps.2.1, by rw [ps.2.2.2.1] at h2; exact h2⟩
    have pk := hL k (by omega)
    exact hMin0 k hk (by rw [← pk.1]; exact ha) (by rw [← pk.2.2.1]; exact hmk)

theorem svmMktPureReduce_acc_post {mData fData : Ptr} {s0 s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hAcc : AccMemUnchanged s1 s2)
    (hRed : SvmMktPureReduce mData fData s0 s1) :
    SvmMktPureReduce mData fData s0 s2 := by
  have hMid := memEqOutside_acc_readU64_eq hm (o := MktOff.marketId) (by decide) hAcc
  have hL : ∀ k : UInt64, k.toNat < 8 → _ := fun k hk => accMem_preserves_leg_fields hf hk hAcc
  rcases hRed with ⟨hM, hJ, hS⟩
  refine ⟨hMid.trans hM, fun j hj hA' hMid' => ?_, fun slot hsl hA0 hMid0 hMin0 hSd0 hA' hMid' hSd' => ?_⟩
  · have pj := hL j hj
    exact hJ j hj (by rw [← pj.1]; exact hA') (by rw [← pj.2.2.1]; exact hMid') |> fun ⟨hA0, hM0, hR⟩ =>
      ⟨hA0, hM0, fun hSd => by
        obtain ⟨h1, h2⟩ := hR (by rw [← pj.2.1]; exact hSd)
        exact ⟨h1.trans pj.2.1.symm, by rw [pj.2.2.2.1]; exact h2⟩⟩
  · have ps := hL slot hsl
    have ⟨h1, h2⟩ := hS slot hsl hA0 hMid0 hMin0 hSd0 (by rw [← ps.1]; exact hA') (by rw [← ps.2.2.1]; exact hMid') (by rw [← ps.2.1]; exact hSd')
    exact ⟨ps.2.1.trans h1, by rw [ps.2.2.2.1]; exact h2⟩

theorem svmMktTradeNetOpened_acc_pre_iff {mData fData : Ptr} {s0 s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hAcc : AccMemUnchanged s0 s1) :
    SvmMktTradeNetOpened mData fData s0 s2 ↔ SvmMktTradeNetOpened mData fData s1 s2 := by
  have hMid := memEqOutside_acc_readU64_eq hm (o := MktOff.marketId) (by decide) hAcc
  have hL : ∀ k : UInt64, k.toNat < 8 → _ := fun k hk => accMem_preserves_leg_fields hf hk hAcc
  constructor <;> rintro ⟨j, hj, hAj', hMj', hSj', hForAll⟩ <;> refine ⟨j, hj, hAj', ?_, hSj', fun slot hsl hAs hMs hMin => ?_⟩
  · exact hMj'.trans hMid.symm
  · have pj := hL j hj; have ps := hL slot hsl
    have hMin0 : ∀ k : UInt64, k.toNat < slot.toNat → s0.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s0.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s0.readU64 (mData + MktOff.marketId) := fun k hk ha hm' => by
      have pk := hL k (by omega)
      have hm1 : s1.readU64 (Program.legPtrAt fData k + LegOff.marketId) = s1.readU64 (mData + MktOff.marketId) := by
        rw [pk.2.2.1, hm', hMid]
      exact hMin k hk (by rw [pk.1]; exact ha) hm1
    obtain ⟨h1, h2⟩ := hForAll slot hsl (by rw [← ps.1]; exact hAs) (by rw [← ps.2.2.1, ← hMid]; exact hMs) hMin0
    refine ⟨?_, ?_⟩
    · rcases h1 with rfl | h0 | hNe
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by rw [pj.1]; exact h0))
      · exact Or.inr (Or.inr (by rw [pj.2.2.1, hMid]; exact hNe))
    · rcases h2 with hFl | hNeSd | hLeR
      · exact Or.inl (by rw [ps.2.1]; exact hFl)
      · exact Or.inr (Or.inl (by rw [ps.2.1]; exact hNeSd))
      · exact Or.inr (Or.inr (by rw [ps.2.2.2.1]; exact hLeR))
  · exact hMj'.trans hMid
  · have pj := hL j hj; have ps := hL slot hsl
    have hMin1 : ∀ k : UInt64, k.toNat < slot.toNat → s1.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s1.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s1.readU64 (mData + MktOff.marketId) := fun k hk ha hm' => by
      have pk := hL k (by omega)
      have hm0 : s0.readU64 (Program.legPtrAt fData k + LegOff.marketId) = s0.readU64 (mData + MktOff.marketId) := by
        rw [← pk.2.2.1, hm', hMid]
      exact hMin k hk (by rw [← pk.1]; exact ha) hm0
    obtain ⟨h1, h2⟩ := hForAll slot hsl (by rw [ps.1]; exact hAs) (by rw [ps.2.2.1, hMid]; exact hMs) hMin1
    refine ⟨?_, ?_⟩
    · rcases h1 with rfl | h0 | hNe
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by rw [← pj.1]; exact h0))
      · exact Or.inr (Or.inr (by rw [← pj.2.2.1, ← hMid]; exact hNe))
    · rcases h2 with hFl | hNeSd | hLeR
      · exact Or.inl (by rw [← ps.2.1]; exact hFl)
      · exact Or.inr (Or.inl (by rw [← ps.2.1]; exact hNeSd))
      · exact Or.inr (Or.inr (by rw [← ps.2.2.2.1]; exact hLeR))

theorem svmMktPureReduce_of_single_slot {mData fData slotX : Ptr} {s s' : SvmState}
    (hIdx : slotX.toNat < 8)
    (hMidMkt : s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fData j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis))
    (hSlotAct : s.readU8 (Program.legPtrAt fData slotX + LegOff.active) ≠ 0)
    (hSlotMid : s.readU64 (Program.legPtrAt fData slotX + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hSlotMin : ∀ k : UInt64, k.toNat < slotX.toNat →
      s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s.readU64 (mData + MktOff.marketId))
    (hSlotReduce : s'.readU8 (Program.legPtrAt fData slotX + LegOff.active) ≠ 0 →
      s'.readU64 (Program.legPtrAt fData slotX + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) →
      s'.readU8 (Program.legPtrAt fData slotX + LegOff.side) ≠ SIDE_FLAT →
      s'.readU8 (Program.legPtrAt fData slotX + LegOff.side) = s.readU8 (Program.legPtrAt fData slotX + LegOff.side) ∧
      (s'.readU64 (Program.legPtrAt fData slotX + LegOff.rawBasis)).toNat <
        (s.readU64 (Program.legPtrAt fData slotX + LegOff.rawBasis)).toNat) :
    SvmMktPureReduce mData fData s s' := by
  refine ⟨hMidMkt, fun j hj hA' hM' => ?_, fun slot hsl hA0 hM0 hMin0 hSd0 hA' hM' hSd' => ?_⟩
  · by_cases hEq : j = slotX
    · subst hEq
      exact ⟨hSlotAct, hSlotMid, fun hSd' => by
        obtain ⟨h1, h2⟩ := hSlotReduce hA' hM' hSd'; exact ⟨h1.symm, Nat.le_of_lt h2⟩⟩
    · have p := hOth j hj hEq
      exact ⟨p.1 ▸ hA', p.2.2.1 ▸ hM', fun _ => ⟨p.2.1.symm, by rw [p.2.2.2]; exact Nat.le_refl _⟩⟩
  · have hEq : slot = slotX := by
      rcases Nat.lt_trichotomy slot.toNat slotX.toNat with h1 | h2 | h3
      · exact absurd hM0 (hSlotMin slot h1 hA0)
      · exact UInt64.toNat_inj.mp h2
      · exact absurd hSlotMid (hMin0 slotX h3 hSlotAct)
    subst hEq; exact hSlotReduce hA' hM' hSd'

end TradeCoreBoundsInternal

open TradeCoreBoundsInternal

/-- **Item 2 Exact Per-Portfolio Capital, Fee, Spread, & Settlement-Loss Postcondition**:
    Bounds BOTH portfolios' `totalCap = freeCapital + totalLockedMm` loss across `tradeCore`
    (`mode ∈ {0,1,2,3}`) and `tradeNettedCore` (`mode = 4`) by exact byte-linked protocol terms:
    - `feeL, feeS ≤ maxTradeFeeNat mode qty markP feeBps` with `feeL + feeS = ΔrewardAccrued`,
    - `spreadLPaid + spreadSPaid ≤ maxTradeSpreadNat mode qty execPrice markP`,
    - exact `maxMoveBps` spread clamp whenever clamping is active,
    - `svmPflTotalCap fX s ≤ svmPflTotalCap fX s' + settleLossX + feeX + spreadXPaid`,
    - `settleLossX ≤ svmPflMktLossSum mData fX s` (unconditionally for `mode ≠ 4`, and under
      `SvmPflLegsClean` for `mode = 4`), plus exact telescoping
      `settleLossX + svmPflMktLossSum mData fX s' ≤ svmPflMktLossSum mData fX s` under `SvmPflLegsClean`. -/

def TradeCoreCapPost (mData fLData fSData : Ptr)
    (mode : UInt8) (qty execPrice : Nat) (allowWideClose : UInt8) (s s' : SvmState) : Prop :=
  let markP := (s.readU64 (mData + MktOff.markPrice)).toNat
  let feeBps := (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
  let openCapBps := (svmMktOpenSpreadCapBps mData s).toNat
  0 < qty ∧
  (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
  (((mode = 0 ∨ mode = 2 ∨ mode = 3) ∨ ((mode = 1 ∨ mode = 4) ∧ allowWideClose = 0) ∨
      (mode = 4 ∧ (SvmMktTradeNetOpened mData fLData s s' ∨ SvmMktTradeNetOpened mData fSData s s'))) →
    execPrice ≠ 0 →
    natAbsDiff execPrice markP ≤ mulDivNat markP openCapBps BPS_DEN.toNat) ∧
  ((mode = 0 ∨ ((mode = 2 ∨ mode = 3 ∨ mode = 4) ∧ SvmMktTradeNetOpened mData fLData s s')) →
    (s'.readU64 (fLData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fLData s') ∧
  ((mode = 0 ∨ ((mode = 2 ∨ mode = 3 ∨ mode = 4) ∧ SvmMktTradeNetOpened mData fSData s s')) →
    (s'.readU64 (fSData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fSData s') ∧
  ((mode = 1 → SvmMktPureReduce mData fLData s s' ∧ SvmMktPureReduce mData fSData s s') ∧
   ((mode = 2 ∨ mode = 3) →
     ((s'.readU64 (fLData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fLData s' ∨ SvmMktPureReduce mData fLData s s') ∧
     ((s'.readU64 (fSData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fSData s' ∨ SvmMktPureReduce mData fSData s s'))) ∧
  (SvmPflLegsClean fLData s → SvmPflLegsClean fLData s') ∧
  (SvmPflLegsClean fSData s → SvmPflLegsClean fSData s') ∧
  ∃ settleLossL settleLossS feeL feeS spreadLPaid spreadSPaid : Nat,
    feeL ≤ maxTradeFeeNat mode qty markP feeBps ∧
    feeS ≤ maxTradeFeeNat mode qty markP feeBps ∧
    feeL + feeS = (s'.readU64 (mData + MktOff.rewardAccrued)).toNat - (s.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
    spreadLPaid + spreadSPaid ≤ maxTradeSpreadNat mode qty execPrice markP ∧
    svmPflTotalCap fLData s ≤ svmPflTotalCap fLData s' + settleLossL + feeL + spreadLPaid ∧
    svmPflTotalCap fSData s ≤ svmPflTotalCap fSData s' + settleLossS + feeS + spreadSPaid ∧
    ((mode ≠ 4 ∨ SvmPflLegsClean fLData s) → settleLossL ≤ svmPflMktLossSum mData fLData s) ∧
    ((mode ≠ 4 ∨ SvmPflLegsClean fSData s) → settleLossS ≤ svmPflMktLossSum mData fSData s) ∧
    (SvmPflLegsClean fLData s → settleLossL + svmPflMktLossSum mData fLData s' ≤ svmPflMktLossSum mData fLData s) ∧
    (SvmPflLegsClean fSData s → settleLossS + svmPflMktLossSum mData fSData s' ≤ svmPflMktLossSum mData fSData s)

theorem TradeCoreCapPost.symm_pfl {mData fLData fSData : Ptr} {mode : UInt8}
    {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCoreCapPost mData fSData fLData mode qty execPrice allowWideClose s s') :
    TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose s s' := by
  rcases h with ⟨hq, hm, hcl, himS, himL, hRed, hclS, hclL, sS, sL, fS, fL, spS, spL, hfS, hfL, hRew, hSp, hCapS, hCapL, hLeS, hLeL, hTelS, hTelL⟩
  refine ⟨hq, hm, fun hCond => hcl (by rcases hCond with h | h | ⟨h4, hO⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h4, hO.symm⟩)),
    himL, himS, ⟨fun h1 => (hRed.1 h1).symm, fun h23 => (hRed.2 h23).symm⟩,
    hclL, hclS, sL, sS, fL, fS, spL, spS, hfL, hfS, by omega, by omega, hCapL, hCapS, hLeL, hLeS, hTelL, hTelS⟩

/-- Lift `TradeCoreCapPost` across a read-only account prefix (`AccMemUnchanged s sa`). -/
theorem TradeCoreCapPost.pre_accMem {mData fLData fSData : Ptr}
    {mode : UInt8} {qty execPrice : Nat} {allowWideClose : UInt8} {s sa s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hAcc : AccMemUnchanged s sa)
    (h : TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose sa s') :
    TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose s s' := by
  have hM : memEqOutside sa.mem s.mem (MemStackOr (fun _ => False)) := memEqOutside_weaken hAcc fun _ h => Or.inl h
  have hMR64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 ho hM (fun _ _ h => h)
  have hPflCap : ∀ {fX : Ptr}, PflPtrValid fX → svmPflTotalCap fX sa = svmPflTotalCap fX s := fun {fX} hf => by
    unfold svmPflTotalCap
    rw [hf.memEqOutside_readU64 (by decide) hM (fun _ _ h => h),
        hf.memEqOutside_readU64 (by decide) hM (fun _ _ h => h)]
  have hPflCl : ∀ {fX : Ptr}, PflPtrValid fX → (SvmPflLegsClean fX s → SvmPflLegsClean fX sa) := fun {fX} hf hCl j hj hAct hRaw => by
    have p := accMem_preserves_leg_fields hf hj hAcc
    rw [p.2.1]; exact hCl j hj (by rw [← p.1]; exact hAct) (by rw [← p.2.2.2.1]; exact hRaw)
  have hPflLoss : ∀ {fX : Ptr}, PflPtrValid fX → svmPflMktLossSum mData fX sa = svmPflMktLossSum mData fX s := fun {fX} hf => by
    apply svmPflMktLossSum_eq_of_slots; intro j hj
    have p := accMem_preserves_leg_fields hf hj hAcc
    exact svmLegLossAt_eq_of_fields (hMR64 MktOff.marketId (by decide)) (hMR64 MktOff.kLong (by decide)) (hMR64 MktOff.kShort (by decide))
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hCapBps : svmMktOpenSpreadCapBps mData sa = svmMktOpenSpreadCapBps mData s := by
    unfold svmMktOpenSpreadCapBps; rw [hMR64 MktOff.imBps (by decide), hMR64 MktOff.mmBps (by decide)]
  unfold TradeCoreCapPost at h ⊢
  rw [hMR64 MktOff.markPrice (by decide), hMR64 MktOff.tradeFeeBps (by decide), hCapBps,
      hMR64 MktOff.rewardAccrued (by decide), hPflCap hfL, hPflCap hfS, hPflLoss hfL, hPflLoss hfS] at h
  rcases h with ⟨hq, hm', hcl, himL, himS, hRed, hclL, hclS, sL, sS, fL, fS, spL, spS, hfL', hfS', hRew, hSp, hCL, hCS, hLeL, hLeS, hTelL, hTelS⟩
  refine ⟨hq, hm', fun hCond hNe => hcl (by
      rcases hCond with h | h | ⟨h4, hO⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h4, hO.elim (fun h => Or.inl ((TradeCoreBoundsInternal.svmMktTradeNetOpened_acc_pre_iff hm hfL hAcc).mp h))
          (fun h => Or.inr ((TradeCoreBoundsInternal.svmMktTradeNetOpened_acc_pre_iff hm hfS hAcc).mp h))⟩)) hNe,
    fun hCond => himL (hCond.elim Or.inl (fun ⟨hM, hO⟩ => Or.inr ⟨hM, (TradeCoreBoundsInternal.svmMktTradeNetOpened_acc_pre_iff hm hfL hAcc).mp hO⟩)),
    fun hCond => himS (hCond.elim Or.inl (fun ⟨hM, hO⟩ => Or.inr ⟨hM, (TradeCoreBoundsInternal.svmMktTradeNetOpened_acc_pre_iff hm hfS hAcc).mp hO⟩)),
    ⟨fun h1 => let ⟨rL, rS⟩ := hRed.1 h1; ⟨svmMktPureReduce_acc_pre hm hfL hAcc rL, svmMktPureReduce_acc_pre hm hfS hAcc rS⟩,
     fun h23 => let ⟨rL, rS⟩ := hRed.2 h23
       ⟨rL.elim Or.inl (fun r => Or.inr (TradeCoreBoundsInternal.svmMktPureReduce_acc_pre hm hfL hAcc r)),
        rS.elim Or.inl (fun r => Or.inr (TradeCoreBoundsInternal.svmMktPureReduce_acc_pre hm hfS hAcc r))⟩⟩,
    fun hCl => hclL (hPflCl hfL hCl), fun hCl => hclS (hPflCl hfS hCl),
    sL, sS, fL, fS, spL, spS, hfL', hfS', hRew, hSp, hCL, hCS,
    fun hOr => hLeL (hOr.elim Or.inl (fun hC => Or.inr (hPflCl hfL hC))),
    fun hOr => hLeS (hOr.elim Or.inl (fun hC => Or.inr (hPflCl hfS hC))),
    fun hCl => hTelL (hPflCl hfL hCl), fun hCl => hTelS (hPflCl hfS hCl)⟩

/-- **`ActiveLegMarginPositive` / Positive Effective Quantity (`TradeCoreEffQtyPost`)** for
    `Program.tradeCore` (`mode ∈ {0, 1, 2, 3}`):
    - `mode = 0`: both touched legs (`slotL`, `slotS`) have strictly positive `rawBasis'` AND
      strictly positive effective quantity `0 < mulDivNat rawBasis' adlSide' ADL_ONE.toNat`,
      and `SvmPflMktEffQtyPos` is preserved on BOTH portfolios whenever ADL scales do not decrease;
    - `mode = 1`: both touched legs (`slotL`, `slotS`) satisfy `0 < rawBasis' → 0 < mulDivNat rawBasis' adlSide' ADL_ONE.toNat`,
      and `SvmPflMktEffQtyPos` is preserved on BOTH portfolios whenever ADL scales do not decrease;
    - `mode = 2 ∨ mode = 3`: the touched seller leg (`slotSell` in `fLData`) satisfies
      `0 < rawBasis' → 0 < mulDivNat rawBasis' adlSide' ADL_ONE.toNat`,
      and `SvmPflMktEffQtyPos` is preserved on seller `fLData` whenever ADL scales do not decrease. -/
def TradeCoreEffQtyPost (mData fLData fSData : Ptr) (mode : UInt8) (s s' : SvmState) : Prop :=
  let adlL' := (s'.readU64 (mData + MktOff.adlLong)).toNat
  let adlS' := (s'.readU64 (mData + MktOff.adlShort)).toNat
  let adlMono :=
    (s.readU64 (mData + MktOff.adlLong)).toNat ≤ adlL' ∧
    (s.readU64 (mData + MktOff.adlShort)).toNat ≤ adlS'
  (mode = 0 →
    (∃ slotL slotS : UInt64, slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
      let rL' := (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
      let rS' := (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
      s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG ∧
      s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT ∧
      0 < rL' ∧ 0 < mulDivNat rL' adlL' ADL_ONE.toNat ∧
      0 < rS' ∧ 0 < mulDivNat rS' adlS' ADL_ONE.toNat) ∧
    (adlMono →
      (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∧
      (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))) ∧
  (mode = 1 →
    (∃ slotL slotS : UInt64, slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
      let rL' := (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
      let rS' := (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
      (s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 → 0 < rL' →
        s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG ∧
        0 < mulDivNat rL' adlL' ADL_ONE.toNat) ∧
      (s'.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 → 0 < rS' →
        s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT ∧
        0 < mulDivNat rS' adlS' ADL_ONE.toNat)) ∧
    (adlMono →
      (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∧
      (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))) ∧
  ((mode = 2 ∨ mode = 3) →
    let adlSide' := if mode = 2 then adlL' else adlS'
    (∃ slotSell : UInt64, slotSell.toNat < 8 ∧
      let rSell' := (s'.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat
      s'.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 → 0 < rSell' →
        0 < mulDivNat rSell' adlSide' ADL_ONE.toNat) ∧
    (adlMono → SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s'))

/-- Symmetric `ActiveLegMarginPositive` / positive-effective-quantity bundle for `TradeCorePost`
    (invariant under `TradeCorePost.symm_pfl`, covering all `mode ∈ {0, 1, 2, 3, 4}`). -/
def TradeCoreEffQtyPostSym (mData fLData fSData : Ptr) (mode : UInt8) (s s' : SvmState) : Prop :=
  let adlL' := (s'.readU64 (mData + MktOff.adlLong)).toNat
  let adlS' := (s'.readU64 (mData + MktOff.adlShort)).toNat
  let adlMono :=
    (s.readU64 (mData + MktOff.adlLong)).toNat ≤ adlL' ∧
    (s.readU64 (mData + MktOff.adlShort)).toNat ≤ adlS'
  (mode = 0 →
    (∃ slotL slotS : UInt64, slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
      let rL' := (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
      let rS' := (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
      let aL := if s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG then adlL' else adlS'
      let aS := if s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_LONG then adlL' else adlS'
      0 < rL' ∧ 0 < mulDivNat rL' aL ADL_ONE.toNat ∧
      0 < rS' ∧ 0 < mulDivNat rS' aS ADL_ONE.toNat) ∧
    (adlMono →
      (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∧
      (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))) ∧
  (mode = 1 →
    (∃ slotL slotS : UInt64, slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
      let rL' := (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
      let rS' := (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
      let aL := if s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG then adlL' else adlS'
      let aS := if s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_LONG then adlL' else adlS'
      (s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 → 0 < rL' → 0 < mulDivNat rL' aL ADL_ONE.toNat) ∧
      (s'.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 → 0 < rS' → 0 < mulDivNat rS' aS ADL_ONE.toNat)) ∧
    (adlMono →
      (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∧
      (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))) ∧
  ((mode = 2 ∨ mode = 3) →
    adlMono →
    (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∨
    (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))

theorem TradeCoreEffQtyPost.toSym {mData fLData fSData : Ptr} {mode : UInt8} {s s' : SvmState}
    (h : TradeCoreEffQtyPost mData fLData fSData mode s s') :
    TradeCoreEffQtyPostSym mData fLData fSData mode s s' := by
  have hSNeL : SIDE_SHORT ≠ SIDE_LONG := by decide
  refine ⟨fun hm0 => ?_, fun hm1 => ?_, fun hm23 hMono => Or.inl ((h.2.2 hm23).2 hMono)⟩
  · rcases h.1 hm0 with ⟨⟨sL, sS, hL, hS, hSideL, hSideS, hRL, hEL, hRS, hES⟩, hPres⟩
    exact ⟨⟨sL, sS, hL, hS, hRL, by rw [hSideL]; simp [hEL], hRS, by rw [hSideS]; simp [hSNeL, hES]⟩, hPres⟩
  · rcases h.2.1 hm1 with ⟨⟨sL, sS, hL, hS, hFL, hFS⟩, hPres⟩
    refine ⟨⟨sL, sS, hL, hS, fun hA hPos => ?_, fun hA hPos => ?_⟩, hPres⟩
    · have ⟨hSideL, hEL⟩ := hFL hA hPos; rw [hSideL]; simp [hEL]
    · have ⟨hSideS, hES⟩ := hFS hA hPos; rw [hSideS]; simp [hSNeL, hES]

theorem TradeCoreEffQtyPostSym.symm_pfl {mData fLData fSData : Ptr} {mode : UInt8} {s s' : SvmState}
    (h : TradeCoreEffQtyPostSym mData fSData fLData mode s s') :
    TradeCoreEffQtyPostSym mData fLData fSData mode s s' :=
  ⟨fun hm0 =>
    let ⟨⟨sS, sL, hS, hL, hRS, hES, hRL, hEL⟩, hP⟩ := h.1 hm0
    ⟨⟨sL, sS, hL, hS, hRL, hEL, hRS, hES⟩, fun hM => ⟨(hP hM).2, (hP hM).1⟩⟩,
   fun hm1 =>
    let ⟨⟨sS, sL, hS, hL, hFS, hFL⟩, hP⟩ := h.2.1 hm1
    ⟨⟨sL, sS, hL, hS, hFL, hFS⟩, fun hM => ⟨(hP hM).2, (hP hM).1⟩⟩,
   fun hm23 hM => (h.2.2 hm23 hM).elim Or.inr Or.inl⟩

namespace TradeCoreBoundsInternal
theorem svmPflMktEffQtyPos_of_single_slot {mData fX slotX : Ptr} {s s' : SvmState}
    (hMid : s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hAdlL : (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.adlLong)).toNat)
    (hAdlS : (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.adlShort)).toNat)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis))
    (hSlot :
      let lp := Program.legPtrAt fX slotX
      s'.readU8 (lp + LegOff.active) ≠ 0 →
      s'.readU64 (lp + LegOff.marketId) = s'.readU64 (mData + MktOff.marketId) →
      0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat →
      let adlSide := if s'.readU8 (lp + LegOff.side) = SIDE_LONG
        then s'.readU64 (mData + MktOff.adlLong) else s'.readU64 (mData + MktOff.adlShort)
      0 < mulDivNat (s'.readU64 (lp + LegOff.rawBasis)).toNat adlSide.toNat ADL_ONE.toNat)
    (hPre : SvmPflMktEffQtyPos mData fX s) :
    SvmPflMktEffQtyPos mData fX s' := by
  dsimp only [SvmPflMktEffQtyPos] at hPre ⊢
  intro j hj hAct hMidJ hRawPos
  by_cases hEq : j = slotX
  · subst hEq; exact hSlot hAct hMidJ hRawPos
  · have ⟨hA, hS, hM, hR⟩ := hOther j hj hEq
    have hOld := hPre j hj (hA ▸ hAct) (by rw [← hM, hMidJ, hMid]) (hR ▸ hRawPos)
    rw [hS, hR]
    unfold mulDivNat at hOld ⊢
    by_cases hSide : s.readU8 (Program.legPtrAt fX j + LegOff.side) = SIDE_LONG
    · simp only [hSide, ↓reduceIte] at hOld ⊢
      exact Nat.lt_of_lt_of_le hOld (Nat.div_le_div_right (Nat.mul_le_mul_left _ hAdlL))
    · simp only [hSide, ↓reduceIte] at hOld ⊢
      exact Nat.lt_of_lt_of_le hOld (Nat.div_le_div_right (Nat.mul_le_mul_left _ hAdlS))

end TradeCoreBoundsInternal

/-- **Unified `TradeCorePost`**: single unconditional postcondition bundle consumed directly by
    BOTH Op 11 (`HandlerFramesB`) AND Op 23 (`HandlerFramesC`). Combines:
    - `core`: `TradeCoreCorePost` (4-bucket conservation, `SvmMktMaxFrontValid` + origination-cap
      disjunction, implication-form `SvmMktAdlProRataInv`,
      `SvmAdlScaleBound` + `adlMono` (`NoNonBankruptcyAdlDilution`), P4 value conservation,
      and `OtherMktLegsPres` for both portfolios);
    - `cap`: `TradeCoreCapPost` (exact fee, spread, settlement-loss, `svmPflTotalCap`, and
      `SvmPflLegsClean` bounds);
    - `cf`: `CallerFramePres` (stack-frame preservation for caller buffers such as `argsPtr`/`ctxBuf`);
    - `effQty`: `TradeCoreEffQtyPostSym` (`ActiveLegMarginPositive` / positive-effective-quantity
      enforcement on trade opens, partials, and closes). -/
structure TradeCorePost (dData mData fLData fSData : Ptr) (nStack : Nat)
    (mode : UInt8) (qty execPrice : Nat) (allowWideClose : UInt8) (s s' : SvmState) : Prop where
  core   : TradeCoreCorePost dData mData fLData fSData nStack s s'
  cap    : TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose s s'
  cf     : CallerFramePres nStack s s'
  effQty : TradeCoreEffQtyPostSym mData fLData fSData mode s s'

theorem TradeCorePost.mono {dData mData fLData fSData : Ptr} {n1 n2 : Nat}
    {mode : UInt8} {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCorePost dData mData fLData fSData n1 mode qty execPrice allowWideClose s s')
    (hle : n1 ≤ n2) :
    TradeCorePost dData mData fLData fSData n2 mode qty execPrice allowWideClose s s' :=
  ⟨h.core.mono hle, h.cap, h.cf.mono hle, h.effQty⟩

theorem TradeCorePost.symm_pfl {dData mData fLData fSData : Ptr} {n : Nat}
    {mode : UInt8} {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCorePost dData mData fSData fLData n mode qty execPrice allowWideClose s s') :
    TradeCorePost dData mData fLData fSData n mode qty execPrice allowWideClose s s' :=
  ⟨h.core.symm_pfl, h.cap.symm_pfl, h.cf, h.effQty.symm_pfl⟩


/-! #### 5D. Shared Helpers & Exact Proofs -/

namespace TradeCoreBoundsInternal
/-- Helper: if `memEqOutside s2.mem s1.mem (MemStackOr R)` where `R` is disjoint from `fX`'s
    entire `PflOff.size` span AND from `mData.{marketId, kLong, kShort}`, then `fX`'s
    `totalCap`, `SvmPflLegsClean`, and `svmPflMktLossSum` are all preserved. -/
theorem spansDisj_contra {b1 l1 b2 l2 x : UInt64}
    (hd : spansDisjoint b1 l1 b2 l2) (h1 : inSpan b1 l1 x) (h2 : inSpan b2 l2 x) : False :=
  not_inSpan_of_spansDisjoint hd h2 h1

theorem disj_pfl_preserves_all {mData fX : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX)
    (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisjF : ∀ x, inSpan fX PflOff.size x → ¬ R x)
    (hMidM : s2.readU64 (mData + MktOff.marketId) = s1.readU64 (mData + MktOff.marketId))
    (hKL : s2.readU64 (mData + MktOff.kLong) = s1.readU64 (mData + MktOff.kLong))
    (hKS : s2.readU64 (mData + MktOff.kShort) = s1.readU64 (mData + MktOff.kShort)) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 ∧
    (SvmPflLegsClean fX s1 → SvmPflLegsClean fX s2) ∧
    svmPflMktLossSum mData fX s2 = svmPflMktLossSum mData fX s1 ∧
    (∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fX j
      s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK)) := by
  have hLeg : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fX j
      s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hf hj hMem (fun x hx =>
      hDisjF x (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hj hx)))
  refine ⟨memEqOutside_totalCap_eq hf hMem
            (fun x hx => hDisjF x (hf.inSpan_sub (by decide) hx))
            (fun x hx => hDisjF x (hf.inSpan_sub (by decide) hx)),
          fun hCl j hj hA hR => by
            have ⟨ha, hs, _, hr, _⟩ := hLeg j hj
            rw [hs]; exact hCl j hj (by rw [← ha]; exact hA) (by rw [← hr]; exact hR),
          svmPflMktLossSum_eq_of_slots fun j hj => by
            have ⟨ha, hs, hm', hr, he⟩ := hLeg j hj
            exact svmLegLossAt_eq_of_fields hMidM hKL hKS ha hs hm' hr he,
          hLeg⟩

/-- Helper for `findOrAllocLegSlot`: preserves `totalCap`, `SvmPflLegsClean`, `svmPflMktLossSum`,
    all other slots `j ≠ slot`, and guarantees `active' ≠ 0 ∧ marketId' = mid`. -/
theorem findOrAllocLegSlot_cap_pres {mData fX mktKey mid slot : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hok : Program.findOrAllocLegSlot fX mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧
    s'.readU8 (Program.legPtrAt fX slot + LegOff.active) ≠ 0 ∧
    s'.readU64 (Program.legPtrAt fX slot + LegOff.marketId) = mid ∧
    svmPflTotalCap fX s' = svmPflTotalCap fX s ∧
    (SvmPflLegsClean fX s → SvmPflLegsClean fX s') ∧
    svmPflMktLossSum mData fX s' = svmPflMktLossSum mData fX s ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) := by
  have ⟨hIdx, _, hMem⟩ := findOrAllocLegSlot_spec fX mktKey mid slot s s' hf hok
  have ⟨_, hAct, hMid, hCase⟩ := findOrAllocLegSlot_leg_props fX mktKey mid slot s s' hf hok
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan (Program.legPtrAt fX slot) PflOff.legStride x)) :=
    memEqOutside_weaken hMem (fun _ h => Or.inr h)
  have hMemF : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem (fun _ h2 => Or.inr (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2)))
  have hMkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMemF fun x hx hr => not_inSpan_of_spansDisjoint hMF hr (hm.inSpan_sub hf' hx)
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdr := legPtrAt_disj_hdr hf hIdx
  have hCap : svmPflTotalCap fX s' = svmPflTotalCap fX s :=
    memEqOutside_totalCap_eq hf hMemW
      (fun x hx h => not_inSpan_of_spansDisjoint hDisjHdr h (hHdrV.inSpan_sub (by decide) hx))
      (fun x hx h => not_inSpan_of_spansDisjoint hDisjHdr h (hHdrV.inSpan_sub (by decide) hx))
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMemW fun _ hx hs =>
      not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) hs hx
  refine ⟨hIdx, hAct, hMid, hCap, fun hCl => ?_, ?_, hOther, hMkt, hMemF⟩
  · rcases hCase with rfl | ⟨_, hSFl, _⟩
    · exact hCl
    · exact svmPflLegsClean_of_single_slot hCl
        (fun j hj hne => by have ⟨ha, hs, _, hr, _⟩ := hOther j hj hne; exact ⟨ha, hs, hr⟩)
        (fun _ _ => hSFl)
  · rcases hCase with rfl | ⟨hA0, hSFl, _⟩
    · rfl
    · refine svmPflMktLossSum_eq_of_slots fun j hj => ?_
      by_cases hEq : j = slot
      · subst hEq
        rw [svmLegLossAt_zero_of_side_flat hSFl, svmLegLossAt_zero_of_inactive hA0]
      · have ⟨ha, hs, hm', hr, he⟩ := hOther j hj hEq
        exact svmLegLossAt_eq_of_fields (hMkt MktOff.marketId (by decide))
          (hMkt MktOff.kLong (by decide)) (hMkt MktOff.kShort (by decide)) ha hs hm' hr he

/-- Helper for `settleAndRefreshLeg` on `fX` slot `slotX`: packages the exact `totalCap` bound,
    `entryK = kSide`, preservation of `other slots`, preservation of `mData.{marketId, kLong, kShort,
    markPrice, tradeFeeBps, maxMoveBps, rewardAccrued}`, and `MemStackOr` containment. -/
theorem settleAndRefreshLeg_cap_helper {dData mData fX slotX curSlot sf : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fX PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hSp : StackRoom s 56)
    (hAct : s.readU8 (Program.legPtrAt fX slotX + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hok : Program.settleAndRefreshLeg dData mData fX slotX curSlot false s = .ok sf s') :
    let lp := Program.legPtrAt fX slotX
    svmPflTotalCap fX s ≤ svmPflTotalCap fX s' + svmLegLossAt mData fX slotX s ∧
    (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) ∧
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lpj := Program.legPtrAt fX j
      s'.readU8 (lpj + LegOff.active) = s.readU8 (lpj + LegOff.active) ∧
      s'.readU8 (lpj + LegOff.side) = s.readU8 (lpj + LegOff.side) ∧
      s'.readU64 (lpj + LegOff.marketId) = s.readU64 (lpj + LegOff.marketId) ∧
      s'.readU64 (lpj + LegOff.rawBasis) = s.readU64 (lpj + LegOff.rawBasis) ∧
      s'.readU64 (lpj + LegOff.entryK) = s.readU64 (lpj + LegOff.entryK)) ∧
    (s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
     s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧
     s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
     s'.readU64 (mData + MktOff.markPrice) = s.readU64 (mData + MktOff.markPrice) ∧
     s'.readU64 (mData + MktOff.tradeFeeBps) = s.readU64 (mData + MktOff.tradeFeeBps) ∧
     svmMktOpenSpreadCapBps mData s' = svmMktOpenSpreadCapBps mData s ∧
     s'.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fX PflOff.size x)) ∧
    StackStep s s' 56 := by
  have ⟨hCap, hEK, hA, hS, hM, hR⟩ :=
    kernel_settleAndRefreshLeg_cap_and_entryK dData mData fX slotX curSlot sf false s s'
      hd hm hf hIdx hDM hDF hMF hSp hok
  have ⟨hMem, hSt, _⟩ :=
    kernel_settleAndRefreshLeg_spec dData mData fX slotX curSlot sf false s s'
      hd hm hf hIdx hDM hDF hMF hSp hok
  have hLossEq :
      (if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat ∧
          (s.readU64 (mData + if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
            (s.readU64 (Program.legPtrAt fX slotX + LegOff.entryK)).toNat
       then mulDivCeilSatNat (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat
         ((s.readU64 (Program.legPtrAt fX slotX + LegOff.entryK)).toNat -
          (s.readU64 (mData + if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat)
         (POS_SCALE * K_SCALE).toNat else 0) = svmLegLossAt mData fX slotX s := by
    unfold svmLegLossAt; dsimp only; simp [hAct, hMid]
  rw [hLossEq] at hCap
  have hMktField : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumRepaid, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 =>
    hm.memEqOutside_readU64 hf' hMem fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
      · exact Bool.noConfusion hcF
      · exact not_inSpan_of_spansDisjoint hMF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf) (hm.inSpan_sub hf' hx)
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lpj := Program.legPtrAt fX j
      s'.readU8 (lpj + LegOff.active) = s.readU8 (lpj + LegOff.active) ∧
      s'.readU8 (lpj + LegOff.side) = s.readU8 (lpj + LegOff.side) ∧
      s'.readU64 (lpj + LegOff.marketId) = s.readU64 (lpj + LegOff.marketId) ∧
      s'.readU64 (lpj + LegOff.rawBasis) = s.readU64 (lpj + LegOff.rawBasis) ∧
      s'.readU64 (lpj + LegOff.entryK) = s.readU64 (lpj + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMem fun x hx hr => by
      have hxF : inSpan fX PflOff.size x := hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hj hx)
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact Bool.noConfusion hcF
      · rcases h with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) h hx
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem fun _ hx => hx.elim Or.inl fun hr => Or.inr (by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Bool.noConfusion hcF
      · exact Or.inr (Or.inr ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf)))
  exact ⟨hCap, hEK, hA, hS, hM, hR, hOther,
    ⟨hMktField MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.tradeFeeBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     by unfold svmMktOpenSpreadCapBps
        rw [hMktField MktOff.imBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hMktField MktOff.mmBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
     hMktField MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hMemW, hSt⟩

/-- Helper for `freeLegIfEmpty`: preserves `totalCap`, preserves `SvmPflLegsClean` and
    `svmLegLossAt slotX = 0`, preserves all other slots `j ≠ slotX` and all `mData` fields. -/
theorem freeLegIfEmpty_cap_helper {mData fX slotX : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hok : Program.freeLegIfEmpty fX slotX s = .ok () s') :
    svmPflTotalCap fX s' = svmPflTotalCap fX s ∧
    (SvmPflLegsClean fX s → SvmPflLegsClean fX s') ∧
    (svmLegLossAt mData fX slotX s = 0 → svmLegLossAt mData fX slotX s' = 0) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) := by
  have ⟨hMem, _, hC, hL⟩ := kernel_freeLegIfEmpty_spec fX slotX s s' hf hIdx hok
  have hSt := kernel_freeLegIfEmpty_state fX slotX s s' hf hIdx hok
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (FreeLegFootprint fX slotX)) :=
    memEqOutside_weaken hMem (fun _ h => Or.inr h)
  have hMemF : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem fun _ h2 => Or.inr (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2))
  have hMkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMemF fun x hx hr => not_inSpan_of_spansDisjoint hMF hr (hm.inSpan_sub hf' hx)
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMemW fun _ hx hs =>
      not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) hs hx
  refine ⟨by unfold svmPflTotalCap; rw [hC, hL], fun hCl => ?_, fun hZ => ?_, hOther, hMkt, hMemF⟩
  · rcases hSt with rfl | ⟨_, _, hA0⟩
    · exact hCl
    · exact svmPflLegsClean_of_single_slot hCl
        (fun j hj hne => by have ⟨ha, hs, _, hr, _⟩ := hOther j hj hne; exact ⟨ha, hs, hr⟩)
        (fun hAct _ => absurd hA0 hAct)
  · rcases hSt with rfl | ⟨_, _, hA0⟩
    · exact hZ
    · exact svmLegLossAt_zero_of_inactive hA0

/-- Shared preservation helper for `LegRawFootprint mData fX slotX` (`creditLegRaw` & `debitLegRaw`). -/
theorem legRawFootprint_preserves {mData fX slotX : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fX slotX))) :
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan mData MktOff.size x ∨ inSpan fX PflOff.size x)) := by
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  refine ⟨fun o hf' hDisj => hm.memEqOutside_readU64 hf' hMem fun x hx hr =>
      hr.elim (spanValid_field_disj hm hf' (by decide) hDisj hx)
        (fun h => not_inSpan_of_spansDisjoint hMF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf) (hm.inSpan_sub hf' hx)),
    fun j hj hne => memEqOutside_leg_fields_eq hf hj hMem fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hMF (hm.inSpan_sub (by decide) h) (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hj hx)))
        (fun h => by
          rcases h with h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) h hx),
    memEqOutside_weaken hMem fun _ hx => hx.elim Or.inl fun hr => Or.inr
      (hr.elim (fun h => Or.inl (hm.inSpan_sub (by decide) h))
        (fun h => Or.inr ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf)))⟩

/-- Shared spread bound lift from `applyExecSpread` output to `maxTradeSpreadNat` without `ite` unification. -/
theorem spread_le_maxTradeSpreadNat {m : UInt8} {sp1 sp2 q ep mp : Nat}
    (h : sp1 + sp2 ≤ if ep = 0 ∨ ep = mp then 0 else mulDivCeilNat q (natAbsDiff ep mp) POS_SCALE.toNat) :
    sp1 + sp2 ≤ maxTradeSpreadNat m q ep mp := by
  refine Nat.le_trans h ?_
  unfold maxTradeSpreadNat
  split
  · exact Nat.le_refl 0
  · exact Nat.le_add_right _ _

end TradeCoreBoundsInternal

end Percolator.Verify.KernelSpecs
