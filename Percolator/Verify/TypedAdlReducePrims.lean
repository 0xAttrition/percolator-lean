import Percolator.Verify.TypedAdlReduceMath

/-!
Forward executable lemmas for post-ADL (`oi ≤ rawBasis`) Core reduction primitives:
`deriveAdlU64`, `legCloseCap`, `sideCapAndRedU64`, and `legCloseCapU64`.
Each carries exact `StackStep`, `MemStackOr`, `Below`, and `slot` preservation.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedAdlReducePrims

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedWindDownAndLiveness (bind_step guard fieldRun)

private theorem ne0_of_pos {x : UInt64} (h : 0 < x.toNat) : x ≠ 0 := fun e =>
  Nat.ne_of_gt h (congrArg UInt64.toNat e)

private theorem word_eq_of_toNat {q : UInt64} {n : Nat} (h : q.toNat = n) : q = UInt64.ofNat n := by
  rw [← h]
  exact UInt64.ofNat_toNat.symm

private theorem mulDiv64_below {a b d q : UInt64} {s t : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64 a b d s = .ok q t) : Below s t (fun _ => False) := by
  have sf := SymExec.SymFrame.of_mulDiv64 hsp h
  exact ⟨sf.mem, sf.spLe⟩

private theorem mulDiv64Ceil_below {a b d q : UInt64} {s t : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64Ceil a b d s = .ok q t) : Below s t (fun _ => False) := by
  obtain ⟨_, _, hsp', hmem⟩ := Math.mulDiv64Ceil_ok_spec a b d q s t hsp h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨fun x hx => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr ?_)), ?_⟩
  · exact Nat.le_of_not_lt fun hl => hx (Or.inl hl)
  · rcases hsp' with hEq | hEq
    · rw [hEq]
      exact Nat.le_refl _
    · rw [hEq, u64_sub_toNat_noWrap (by
        rw [h8]
        exact hsp)]
      omega

private theorem mulDiv64_exec {a b d : UInt64} {s : SvmState} (hd : d ≠ 0)
    (fit : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ t, Math.mulDiv64 a b d s = .ok (UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat)) t ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) ∧ Below s t (fun _ => False) ∧
      t.slot = s.slot ∧ t.stackSp.toNat % 8 = s.stackSp.toNat % 8 := by
  obtain ⟨q, t, run, val, _, step, frame, hslot⟩ := mulDiv64_succeeds_full a b d s hd fit room
  have hq := word_eq_of_toNat val
  rw [hq] at run
  have hMod : t.stackSp.toNat % 8 = s.stackSp.toNat % 8 := by
    obtain ⟨_, _, hsp, _⟩ := Math.mulDiv64_ok_spec a b d _ s t room.1 run
    rcases hsp with hEq | hEq
    · rw [hEq]
    · have h8 : (8 : UInt64).toNat = 8 := rfl
      have hr := room.1
      rw [hEq, u64_sub_toNat_noWrap (by omega), h8]
      omega
  exact ⟨t, run, step, fun x hx => frame x fun h => hx (Or.inl h),
    mulDiv64_below room.1 run, hslot, hMod⟩

private theorem mulDiv64Ceil_exec_adl {a b d : UInt64} {s : SvmState} (hd : d ≠ 0)
    (fit : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ t, Math.mulDiv64Ceil a b d s = .ok (UInt64.ofNat (ceilMulDiv a.toNat b.toNat d.toNat)) t ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) ∧ Below s t (fun _ => False) ∧
      t.slot = s.slot := by
  obtain ⟨q, t, run, val, _, step, frame, hslot⟩ := mulDiv64Ceil_succeeds_full a b d s hd fit room
  have hq := word_eq_of_toNat val
  rw [hq] at run
  exact ⟨t, run, step, fun x hx => frame x fun h => hx (Or.inl h),
    mulDiv64Ceil_below room.1 run, hslot⟩

private theorem step_refl {s : SvmState} {k : Nat} : StackStep s s k :=
  ⟨Nat.sub_le _ _, Nat.le_refl _⟩

/-- Post-ADL `deriveAdlU64` succeeds for any `oi ≤ raw`. -/
theorem deriveAdlU64_adl_ok (oi raw : UInt64) (s : SvmState) (hadl : oi ≤ raw)
    (room : StackRoom s 8) :
    ∃ t, deriveAdlU64 oi raw s = .ok (deriveAdlVal oi raw) t ∧ StackStep s t 8 ∧
      MemStackOr s t (fun _ => False) ∧ Below s t (fun _ => False) ∧ t.slot = s.slot := by
  unfold deriveAdlU64 deriveAdlVal
  by_cases hc : (raw == 0 || decide (oi ≥ raw)) = true
  · simp only [hc, ↓reduceIte]
    exact ⟨s, rfl, step_refl, MemStackOr.refl _ _, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hRawNe : raw ≠ 0 := fun e => hc (by simp [e])
    have hRawPos : 0 < raw.toNat := Nat.pos_of_ne_zero fun e => hRawNe (UInt64.toNat_inj.mp e)
    have hFit : floorMulDiv ADL_ONE.toNat oi.toNat raw.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (floorMulDiv_le_left (UInt64.le_iff_toNat_le.mp hadl) hRawPos)
        ADL_ONE.toNat_lt
    obtain ⟨t, r, st, m, b, sl, _⟩ := mulDiv64_exec hRawNe hFit room
    exact ⟨t, r, st, m, b, sl⟩

/-- Post-ADL `legCloseCap` succeeds for any `rLeg ≤ raw` and `oi ≤ raw`. -/
theorem legCloseCap_adl_ok (rLeg oi raw : UInt64) (s : SvmState) (hadl : oi ≤ raw)
    (room : StackRoom s 8) :
    ∃ t, legCloseCap rLeg oi raw s = .ok (legCloseCapVal rLeg oi raw) t ∧ StackStep s t 8 ∧
      MemStackOr s t (fun _ => False) ∧ Below s t (fun _ => False) ∧ t.slot = s.slot := by
  unfold legCloseCap legCloseCapVal
  by_cases h0 : (raw == 0) = true
  · simp only [h0, ↓reduceIte]
    exact ⟨s, rfl, step_refl, MemStackOr.refl _ _, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hge : oi ≥ raw
    · simp only [hge, ↓reduceIte]
      exact ⟨s, rfl, step_refl, MemStackOr.refl _ _, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, rfl⟩
    · simp only [hge, ↓reduceIte]
      have hRawNe : raw ≠ 0 := fun e => h0 (by simp [e])
      have hRawPos : 0 < raw.toNat := Nat.pos_of_ne_zero fun e => hRawNe (UInt64.toNat_inj.mp e)
      have hFit : floorMulDiv rLeg.toNat oi.toNat raw.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (floorMulDiv_le_left (UInt64.le_iff_toNat_le.mp hadl) hRawPos)
          rLeg.toNat_lt
      obtain ⟨t, r, st, m, b, sl, _⟩ := mulDiv64_exec hRawNe hFit room
      exact ⟨t, r, st, m, b, sl⟩

/-- Post-ADL `sideCapAndRedU64` succeeds for any `0 < oi ≤ raw`, `rLeg ≤ raw`, `0 < qty ≤ cap`. -/
theorem sideCapAndRedU64_adl_ok (oi raw rLeg qty : UInt64) (s : SvmState)
    (hoi : 0 < oi.toNat) (hadl : oi ≤ raw) (hmkt : rLeg ≤ raw)
    (hqPos : 0 < qty.toNat) (hqCap : qty ≤ sideCapVal oi raw rLeg) (room : StackRoom s 16) :
    ∃ t, sideCapAndRedU64 oi raw rLeg qty s = .ok (sideRedVal oi raw rLeg qty) t ∧
      StackStep s t 16 ∧ MemStackOr s t (fun _ => False) ∧ Below s t (fun _ => False) ∧
      t.slot = s.slot := by
  have hrawPos : 0 < raw.toNat := Nat.lt_of_lt_of_le hoi (UInt64.le_iff_toNat_le.mp hadl)
  have hrawNe : raw ≠ 0 := fun e => by
    rw [e] at hrawPos
    simp at hrawPos
  have hoiNe : oi ≠ 0 := fun e => by
    rw [e] at hoi
    simp at hoi
  obtain ⟨hRedPos, hRedLeg, hRedRaw, _⟩ := sideRedVal_props hoi hadl hmkt hqPos hqCap
  have hCap := sideCapVal_toNat hoi hadl hmkt
  have hqOi : qty ≤ oi := UInt64.le_trans hqCap hCap.2
  have hLegPos : 0 < rLeg.toNat := Nat.lt_of_lt_of_le hRedPos (UInt64.le_iff_toNat_le.mp hRedLeg)
  have hReq1 : (decide (qty ≤ oi) && decide (rLeg > 0) && decide (raw > 0)) = true := by
    simp [hqOi, UInt64.lt_iff_toNat_lt, hLegPos, hrawPos]
  have hReq2 : decide (qty ≤ sideCapVal oi raw rLeg) = true := decide_eq_true hqCap
  have hReq3 : (decide (sideRedVal oi raw rLeg qty > 0) &&
      decide (rLeg ≥ sideRedVal oi raw rLeg qty) &&
      decide (raw ≥ sideRedVal oi raw rLeg qty)) = true := by
    simp [UInt64.lt_iff_toNat_lt, hRedPos, hRedLeg, hRedRaw]
  have hNz : (oi == 0 || raw == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hoiNe, beq_eq_false_iff_ne.mpr hrawNe]
  by_cases heq : oi = raw
  · subst heq
    have hqLeL : qty ≤ rLeg := by
      rwa [sideCapVal_noAdl hmkt] at hqCap
    have hCapS : (if rLeg < oi then rLeg else oi) = rLeg := by
      split
      · rfl
      · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hmkt
    have hPropS : (if qty < rLeg then qty else rLeg) = qty := by
      split
      · rfl
      · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hqLeL
    refine ⟨s, ?_, step_refl, MemStackOr.refl _ _,
      ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, rfl⟩
    unfold sideCapAndRedU64
    refine bind_step (guard hReq1) ?_
    simp only [beq_self_eq_true, ↓reduceIte, hCapS, pure_bind]
    refine bind_step (guard (decide_eq_true hqLeL)) ?_
    have hProp : proportionalRawRedU64 qty rLeg oi oi s = .ok qty s := by
      unfold proportionalRawRedU64
      simp [beq_eq_false_iff_ne.mpr hoiNe, hPropS]
    refine bind_step hProp ?_
    rw [sideRedVal_noAdl hqLeL hmkt] at hReq3 ⊢
    have hSnap : (if qty == rLeg then rLeg else qty) = qty := by
      split
      · exact (beq_iff_eq.mp ‹_›).symm
      · rfl
    rw [hSnap]
    exact bind_step (guard hReq3) rfl
  · have hbe : (oi == raw) = false := beq_eq_false_iff_ne.mpr heq
    have hFit1 : floorMulDiv rLeg.toNat oi.toNat raw.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (floorMulDiv_le_right (UInt64.le_iff_toNat_le.mp hmkt) hrawPos) oi.toNat_lt
    obtain ⟨s1, hmul1, hSt1, hMem1, hBel1, hSl1, _⟩ :=
      mulDiv64_exec hrawNe hFit1 (room.mono (by omega))
    have room1 : StackRoom s1 8 := hSt1.room_after room
    have hFit2 : ceilMulDiv qty.toNat raw.toNat oi.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (ceilMulDiv_qty_le_leg hoi hadl hmkt hqCap) rLeg.toNat_lt
    obtain ⟨s2, hmul2, hSt2, hMem2, hBel2, hSl2⟩ := mulDiv64Ceil_exec_adl hoiNe hFit2 room1
    refine ⟨s2, ?_, hSt1.trans hSt2, hMem1.trans_same hMem2, hBel1.trans hBel2, hSl2.trans hSl1⟩
    unfold sideCapAndRedU64
    refine bind_step (guard hReq1) ?_
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    refine bind_step hmul1 ?_
    simp only [pure_bind]
    have hCapEq : (if UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat) < oi
        then UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat) else oi) =
        sideCapVal oi raw rLeg := by
      simp [sideCapVal, hbe]
    rw [hCapEq]
    refine bind_step (guard hReq2) ?_
    have hProp : proportionalRawRedU64 qty rLeg raw oi s1 =
        .ok (let c := UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat)
             let r1 := if c == 0 then 1 else c
             if r1 < rLeg then r1 else rLeg) s2 := by
      unfold proportionalRawRedU64
      simp only [hNz, hbe, Bool.false_eq_true, ↓reduceIte]
      exact bind_step hmul2 rfl
    refine bind_step hProp ?_
    have hEqRed : (if qty == sideCapVal oi raw rLeg then rLeg
        else let c := UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat)
             let r1 := if c == 0 then 1 else c
             if r1 < rLeg then r1 else rLeg) = sideRedVal oi raw rLeg qty := by
      unfold sideRedVal
      simp [hbe]
    rw [hEqRed]
    exact bind_step (guard hReq3) rfl

/-- Post-ADL `legCloseCapU64` succeeds for any `0 < oiSide ≤ rawSide` and `0 < L.rawBasis ≤ rawSide`. -/
theorem legCloseCapU64_adl_ok {d m p : Ptr} {slot : UInt64} (hi : slot.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p slot) D M H L) (targetSide : UInt8)
    (hFind : findLegLoop p M.marketId 0 s = .ok slot s)
    (hSide : L.side = targetSide) (hRawPos : 0 < L.rawBasis.toNat)
    (hoi : 0 < (if targetSide == SIDE_LONG then M.oiLong else M.oiShort).toNat)
    (hadl : (if targetSide == SIDE_LONG then M.oiLong else M.oiShort) ≤
      (if targetSide == SIDE_LONG then M.rawBasisLong else M.rawBasisShort))
    (hmkt : L.rawBasis ≤ (if targetSide == SIDE_LONG then M.rawBasisLong else M.rawBasisShort))
    (room : StackRoom s 8) :
    let oiS := if targetSide == SIDE_LONG then M.oiLong else M.oiShort
    let rawS := if targetSide == SIDE_LONG then M.rawBasisLong else M.rawBasisShort
    ∃ t, legCloseCapU64 m p M.marketId targetSide s = .ok (sideCapVal oiS rawS L.rawBasis) t ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) ∧ Below s t (fun _ => False) ∧
      t.slot = s.slot ∧ t.stackSp.toNat % 8 = s.stackSp.toNat % 8 := by
  dsimp only
  let oiS := if targetSide == SIDE_LONG then M.oiLong else M.oiShort
  let rawS := if targetSide == SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  change 0 < oiS.toNat at hoi
  change oiS ≤ rawS at hadl
  change L.rawBasis ≤ rawS at hmkt
  have hrawPos : 0 < rawS.toNat := Nat.lt_of_lt_of_le hoi (UInt64.le_iff_toNat_le.mp hadl)
  have hrawNe : rawS ≠ 0 := ne0_of_pos hrawPos
  have hoiNe : oiS ≠ 0 := ne0_of_pos hoi
  have hSlotLt : ¬ (slot ≥ MAX_LEGS) := UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr hi)
  have hRbNe0 : (L.rawBasis == 0) = false := beq_eq_false_iff_ne.mpr (ne0_of_pos hRawPos)
  have hLoadOi : loadU64 m (if targetSide == SIDE_LONG then Market.oiLongOff else Market.oiShortOff) s =
      .ok oiS s := by
    by_cases hL : targetSide = SIDE_LONG
    · subst hL
      simpa only [oiS, beq_self_eq_true, ↓reduceIte] using fieldRun Market.oiLong c.rm
    · have hb : (targetSide == SIDE_LONG) = false := beq_eq_false_iff_ne.mpr hL
      simpa only [oiS, hb, Bool.false_eq_true, ↓reduceIte] using fieldRun Market.oiShort c.rm
  have hLoadRaw : loadU64 m (if targetSide == SIDE_LONG then Market.rawBasisLongOff
        else Market.rawBasisShortOff) s = .ok rawS s := by
    by_cases hL : targetSide = SIDE_LONG
    · subst hL
      simpa only [rawS, beq_self_eq_true, ↓reduceIte] using fieldRun Market.rawBasisLong c.rm
    · have hb : (targetSide == SIDE_LONG) = false := beq_eq_false_iff_ne.mpr hL
      simpa only [rawS, hb, Bool.false_eq_true, ↓reduceIte] using fieldRun Market.rawBasisShort c.rm
  have hNz : (oiS == 0 || rawS == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hoiNe, beq_eq_false_iff_ne.mpr hrawNe]
  by_cases heq : oiS = rawS
  · refine ⟨s, ?_, step_refl, MemStackOr.refl _ _,
      ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, rfl, rfl⟩
    change legCloseCapU64 m p M.marketId targetSide s = .ok (sideCapVal oiS rawS L.rawBasis) s
    unfold legCloseCapU64
    refine bind_step hFind ?_
    simp only [hSlotLt, ↓reduceIte]
    refine bind_step (fieldRun Leg.side c.rl) ?_
    simp only [hSide, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
    simp only [hRbNe0, Bool.false_eq_true, ↓reduceIte]
    refine bind_step hLoadOi ?_
    refine bind_step hLoadRaw ?_
    simp only [hNz, Bool.false_eq_true, ↓reduceIte]
    simp only [heq, beq_self_eq_true, ↓reduceIte, sideCapVal]
    rfl
  · have hbe : (oiS == rawS) = false := beq_eq_false_iff_ne.mpr heq
    have hFit : floorMulDiv L.rawBasis.toNat oiS.toNat rawS.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (floorMulDiv_le_right (UInt64.le_iff_toNat_le.mp hmkt) hrawPos) oiS.toNat_lt
    obtain ⟨t, hmul, hst, hmem, hbel, hsl, hmod⟩ := mulDiv64_exec hrawNe hFit room
    refine ⟨t, ?_, hst, hmem, hbel, hsl, hmod⟩
    change legCloseCapU64 m p M.marketId targetSide s = .ok (sideCapVal oiS rawS L.rawBasis) t
    unfold legCloseCapU64
    refine bind_step hFind ?_
    simp only [hSlotLt, ↓reduceIte]
    refine bind_step (fieldRun Leg.side c.rl) ?_
    simp only [hSide, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
    simp only [hRbNe0, Bool.false_eq_true, ↓reduceIte]
    refine bind_step hLoadOi ?_
    refine bind_step hLoadRaw ?_
    simp only [hNz, hbe, Bool.false_eq_true, ↓reduceIte]
    refine bind_step hmul ?_
    simp only [sideCapVal, hbe, Bool.false_eq_true, ↓reduceIte]
    rfl

end Percolator.Verify.TypedAdlReducePrims

#print axioms Percolator.Verify.TypedAdlReducePrims.deriveAdlU64_adl_ok
#print axioms Percolator.Verify.TypedAdlReducePrims.legCloseCap_adl_ok
#print axioms Percolator.Verify.TypedAdlReducePrims.sideCapAndRedU64_adl_ok
#print axioms Percolator.Verify.TypedAdlReducePrims.legCloseCapU64_adl_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAdlReducePrims."
