/-
  Percolator.Verify.CoreKernelClose
  Shared compiled kernel specs for `Program.proportionalOiForRawU64` (`Program.lean:466-473`)
  and `Program.closeSingleLegSide` (`Program.lean:1637-1654`), reusing verified Wave 5
  arithmetic leaves and serving all downstream Op 12 / Op 13 / Wind-Down consumers.
  Imports only `Percolator.Verify.Spec` (lightweight, zero `KernelSpecs` import bloat).

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings.
-/
import Percolator.Verify.Spec

namespace Percolator.Verify.CoreKernelClose

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify Percolator.Verify.Spec

/-! ### Wave 5 Verified Arithmetic Leaves (`closeSingleLegSide` & `proportionalOiForRawU64`) -/

theorem k_close_single_leg_active_dec (activeLegs : Nat) (hPos : 0 < activeLegs) :
    activeLegs - 1 < activeLegs ∧ (activeLegs - 1 = 0 ↔ activeLegs = 1) := by omega

theorem k_close_single_leg_raw_sum_dec (rawB totalRaw : Nat) (hPos : 0 < rawB) (hLe : rawB ≤ totalRaw) :
    totalRaw - rawB < totalRaw := by omega

theorem k_prop_oi_full_close_exact (rawClose oiSide rawSide : Nat) (hEq : rawClose = rawSide) :
    oiSide - oiSide = 0 ∧ rawSide - rawClose = 0 := by omega

theorem k_prop_oi_le_oi (rawClose oiSide rawSide : Nat) (hClose : rawClose ≤ rawSide) (hOi : oiSide ≤ rawSide) :
    let oiRed := if rawSide = 0 then 0 else if rawClose = rawSide then oiSide else min oiSide ((rawClose * oiSide) / rawSide)
    oiRed ≤ oiSide := by
  let _ := hClose; let _ := hOi
  by_cases h1 : rawSide = 0 <;> simp [h1] <;> (try omega) <;>
    (try { by_cases h2 : rawClose = rawSide <;> simp [h2] <;> (try omega) <;> (try exact Nat.min_le_left _ _) })

theorem k_prop_oi_preserves_oi_le_raw (rawClose oiSide rawSide : Nat)
    (hClose : rawClose ≤ rawSide) (hOi : oiSide ≤ rawSide) (hLt : rawClose < rawSide) :
    let oiRed := min oiSide ((rawClose * oiSide) / rawSide)
    oiSide - oiRed ≤ rawSide - rawClose := by
  let _ := hClose; have hRawPos : 0 < rawSide := by omega
  have hq : (rawClose * oiSide) / rawSide ≤ oiSide :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_right oiSide (by omega : rawClose ≤ rawSide)) (by rw [Nat.mul_comm]; exact Nat.le_refl _))
  intro oiRed; rw [show oiRed = (rawClose * oiSide) / rawSide from Nat.min_eq_right hq]
  have hdiv := Nat.div_add_mod (rawClose * oiSide) rawSide; rw [Nat.mul_comm rawSide ((rawClose * oiSide) / rawSide)] at hdiv
  have hmod := Nat.mod_lt (rawClose * oiSide) hRawPos
  have hmul : (rawSide - rawClose) * oiSide ≤ (rawSide - rawClose) * rawSide := Nat.mul_le_mul_left _ hOi
  rw [Nat.sub_mul, Nat.sub_mul] at hmul
  have e1 : (oiSide - (rawClose * oiSide) / rawSide) * rawSide = rawSide * oiSide - (rawClose * oiSide) / rawSide * rawSide := by rw [Nat.sub_mul, Nat.mul_comm]
  have e2 : (rawSide - rawClose + 1) * rawSide = (rawSide - rawClose) * rawSide + rawSide := by rw [Nat.add_mul, Nat.one_mul]
  have e3 : (rawSide - rawClose) * rawSide = rawSide * rawSide - rawClose * rawSide := Nat.sub_mul ..
  have key : (oiSide - (rawClose * oiSide) / rawSide) * rawSide < (rawSide - rawClose + 1) * rawSide := by rw [e1, e2, e3]; omega
  have hcancel : oiSide - (rawClose * oiSide) / rawSide < rawSide - rawClose + 1 := Nat.lt_of_mul_lt_mul_right key
  omega

/-! ### `Program.proportionalOiForRawU64` Compiled Spec -/

/-- Pure `Nat` specification of `Program.proportionalOiForRawU64`. -/
def proportionalOiForRawNat (rawClose oiSide rawSide : Nat) : Nat :=
  if oiSide = 0 ∨ rawSide = 0 then 0 else if oiSide = rawSide then min rawClose oiSide else min (max 1 (mulDivCeilNat rawClose oiSide rawSide)) oiSide

theorem proportionalOiForRawNat_le_oi (rawClose oiSide rawSide : Nat) :
    proportionalOiForRawNat rawClose oiSide rawSide ≤ oiSide := by
  unfold proportionalOiForRawNat; split; exact Nat.zero_le _; split <;> exact Nat.min_le_right _ _

theorem proportionalOiForRawNat_preserves_oi_le_raw
    {rawClose oiSide rawSide : Nat} (hClose : rawClose ≤ rawSide) (hOi : oiSide ≤ rawSide) :
    oiSide - proportionalOiForRawNat rawClose oiSide rawSide ≤ rawSide - rawClose := by
  unfold proportionalOiForRawNat; split
  · next h0 => rcases h0 with rfl | rfl <;> omega
  · next hNZ =>
    have hRawPos : 0 < rawSide := by omega
    have hOiPos : 0 < oiSide := by omega
    split
    · next hEq => subst hEq; omega
    · next hNe =>
      by_cases hFull : rawClose = rawSide
      · subst hFull
        have hCeil : mulDivCeilNat rawClose oiSide rawClose = oiSide := by
          unfold mulDivCeilNat; rw [Nat.mul_add_div hRawPos, Nat.div_eq_of_lt (by omega)]; omega
        rw [hCeil, Nat.max_eq_right hOiPos, Nat.min_self]; omega
      · have hLt : rawClose < rawSide := Nat.lt_of_le_of_ne hClose hFull
        have hFl : (rawClose * oiSide) / rawSide ≤ max 1 (mulDivCeilNat rawClose oiSide rawSide) := by
          have := mulDivNat_le_ceil rawClose oiSide rawSide; unfold mulDivNat at this; omega
        have hBase := k_prop_oi_preserves_oi_le_raw rawClose oiSide rawSide hClose hOi hLt; dsimp only at hBase; omega

theorem proportionalOiForRawNat_full_close
    {rawClose oiSide rawSide : Nat} (hEq : rawClose = rawSide) (hOi : oiSide ≤ rawSide) :
    oiSide - proportionalOiForRawNat rawClose oiSide rawSide = 0 ∧ rawSide - rawClose = 0 := by
  have h1 := proportionalOiForRawNat_preserves_oi_le_raw (by omega : rawClose ≤ rawSide) hOi
  have h2 := k_prop_oi_full_close_exact rawClose oiSide rawSide hEq; omega

/-- Compiled SVM specification for `Program.proportionalOiForRawU64`. -/
theorem kernel_proportionalOiForRawU64_spec
    (rawClose oiSide rawSide r : UInt64) (s s' : SvmState) (hSp : StackRoom s 8)
    (hok : Program.proportionalOiForRawU64 rawClose oiSide rawSide s = .ok r s') :
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧ StackStep s s' 8 ∧
    r.toNat = proportionalOiForRawNat rawClose.toNat oiSide.toNat rawSide.toNat ∧
    r.toNat ≤ oiSide.toNat ∧
    (rawClose.toNat ≤ rawSide.toNat → oiSide.toNat ≤ rawSide.toNat → oiSide.toNat - r.toNat ≤ rawSide.toNat - rawClose.toNat) ∧
    (rawClose.toNat = rawSide.toNat → oiSide.toNat ≤ rawSide.toNat → oiSide.toNat - r.toNat = 0 ∧ rawSide.toNat - rawClose.toNat = 0) := by
  have hNat : ∀ eqVal : Nat, eqVal = proportionalOiForRawNat rawClose.toNat oiSide.toNat rawSide.toNat →
      eqVal ≤ oiSide.toNat ∧ (rawClose.toNat ≤ rawSide.toNat → oiSide.toNat ≤ rawSide.toNat → oiSide.toNat - eqVal ≤ rawSide.toNat - rawClose.toNat) ∧
      (rawClose.toNat = rawSide.toNat → oiSide.toNat ≤ rawSide.toNat → oiSide.toNat - eqVal = 0 ∧ rawSide.toNat - rawClose.toNat = 0) := by
    rintro eqVal rfl; exact ⟨proportionalOiForRawNat_le_oi .., fun hc ho => proportionalOiForRawNat_preserves_oi_le_raw hc ho, fun he ho => proportionalOiForRawNat_full_close he ho⟩
  unfold Program.proportionalOiForRawU64 at hok
  by_cases h0 : (oiSide == 0 || rawSide == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs⟩
    have hOr0 : oiSide.toNat = 0 ∨ rawSide.toNat = 0 := (Bool.or_eq_true _ _).mp h0 |>.elim (fun h => Or.inl (congrArg UInt64.toNat (beq_iff_eq.mp h))) (fun h => Or.inr (congrArg UInt64.toNat (beq_iff_eq.mp h)))
    have hEqN : (0 : UInt64).toNat = proportionalOiForRawNat rawClose.toNat oiSide.toNat rawSide.toNat := by unfold proportionalOiForRawNat; simp [hOr0]
    rw [hs]; exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, hEqN, hNat _ hEqN⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    have hNot0 : ¬ (oiSide.toNat = 0 ∨ rawSide.toNat = 0) := fun h => h0 (Bool.or_eq_true _ _ |>.mpr <| h.elim (fun h1 => Or.inl (beq_iff_eq.mpr (UInt64.toNat_inj.mp h1))) (fun h2 => Or.inr (beq_iff_eq.mpr (UInt64.toNat_inj.mp h2))))
    by_cases hEq : (oiSide == rawSide) = true
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs⟩
      have hEqN : oiSide.toNat = rawSide.toNat := congrArg UInt64.toNat (beq_iff_eq.mp hEq)
      have hVal : (if rawClose < oiSide then rawClose else oiSide).toNat = proportionalOiForRawNat rawClose.toNat oiSide.toNat rawSide.toNat := by
        unfold proportionalOiForRawNat; rw [ite_eq_right hNot0, ite_eq_left hEqN]
        by_cases hlt : rawClose < oiSide
        · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
        · simp only [hlt, ↓reduceIte]; have : ¬ rawClose.toNat < oiSide.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega
      rw [hs]; exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, hVal, hNat _ hVal⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hok
      rcases hok with ⟨c, s1, hCeil, rfl, hs⟩; have hNeN : oiSide.toNat ≠ rawSide.toNat := fun h => hEq (beq_iff_eq.mpr (UInt64.toNat_inj.mp h)); have hRawPos : 0 < rawSide.toNat := by omega
      have ⟨_, hcNat, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec rawClose oiSide rawSide c s s1 hSp hCeil
      have hVal : (if (if c == 0 then (1 : UInt64) else c) < oiSide then (if c == 0 then 1 else c) else oiSide).toNat = proportionalOiForRawNat rawClose.toNat oiSide.toNat rawSide.toNat := by
        unfold proportionalOiForRawNat; rw [ite_eq_right hNot0, ite_eq_right hNeN, ceilMulDiv_eq_mulDivCeilNat _ _ _ hRawPos] at *; rw [← hcNat]
        have hc1 : (if c == 0 then (1 : UInt64) else c).toNat = max 1 c.toNat := by
          by_cases hc0 : c = 0
          · subst hc0; simp only [beq_self_eq_true, ↓reduceIte]; rfl
          · have hbf : (c == 0) = false := beq_false_of_ne hc0; have hcPos : 0 < c.toNat := Nat.pos_of_ne_zero fun h => hc0 (UInt64.toNat_inj.mp h); simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
        by_cases hlt : (if c == 0 then (1 : UInt64) else c) < oiSide
        · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
        · simp only [hlt, ↓reduceIte]; have : ¬ (if c == 0 then (1 : UInt64) else c).toNat < oiSide.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega
      rw [hs]; exact ⟨hAcc, hSt, hVal, hNat _ hVal⟩

/-! ### `Program.closeSingleLegSide` Compiled Specs -/

private theorem step_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s s1 s' : SvmState}
    (hm : m s = .ok a s1) (hf : f a s1 = .ok b s') : (m >>= f) s = .ok b s' := (do_bind_ok_iff ..).mpr ⟨a, s1, hm, hf⟩

private theorem step_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' := step_ok ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

private theorem bind_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (h : (loadU64 p o >>= f) s = .ok b s') : f (s.readU64 (p + o)) s = .ok b s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, hl, hf⟩; rcases (loadU64_ok_iff ..).mp hl with ⟨rfl, rfl⟩; exact hf

private theorem bind_req_ok {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (h : (SolanaM.require c e >>= f) s = .ok b s') : c = true ∧ f () s = .ok b s' :=
  (do_require_bind_ok ..).mp h

private theorem step_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' := step_ok ((storeU64_ok_iff ..).mpr rfl) hf

private theorem mkt_off_nw {mData o : UInt64} (hm : STACK_MEM_HI.toNat ≤ mData.toNat ∧ mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (ho : o.toNat + 8 ≤ MktOff.size.toNat) : (mData + o).toNat = mData.toNat + o.toNat ∧ (mData + o).toNat + 8 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ (mData + o).toNat :=
  ⟨u64_add_toNat_noWrap (by omega), by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩

private theorem mkt_read64_eq {s s' : SvmState} {R : UInt64 → Prop} {mData o : UInt64}
    (hm : STACK_MEM_HI.toNat ≤ mData.toNat ∧ mData.toNat + MktOff.size.toNat < 2 ^ 64) (ho : o.toNat + 8 ≤ MktOff.size.toNat)
    (hOut : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨ R x)) (hD : ∀ x, inSpan (mData + o) 8 x → ¬ R x) :
    s'.readU64 (mData + o) = s.readU64 (mData + o) :=
  readU64_eq_of_mem_eq_outside (mkt_off_nw hm ho).2.1 hOut fun x hx hr => hr.elim (fun hlt => by unfold inSpan at hx; have := (mkt_off_nw hm ho).2.2; omega) (hD x hx)

private theorem mkt_disj {mData o1 o2 x : UInt64} (hm : STACK_MEM_HI.toNat ≤ mData.toNat ∧ mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (h1 : o1.toNat + 8 ≤ MktOff.size.toNat) (h2 : o2.toNat + 8 ≤ MktOff.size.toNat) (hd : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat)
    (hx : inSpan (mData + o1) 8 x) : ¬ inSpan (mData + o2) 8 x := fun hx2 => by
  have n1 := (mkt_off_nw hm h1).1; have n2 := (mkt_off_nw hm h2).1; have c8 : (8 : UInt64).toNat = 8 := rfl
  have a1 := hx.1; have b1 := hx.2; have a2 := hx2.1; have b2 := hx2.2; rw [n1] at a1; rw [n1, c8] at b1; rw [n2] at a2; rw [n2, c8] at b2; omega

private theorem deriveAdlU64_spec_core (oi rawB r : UInt64) (s s' : SvmState) (hSp : StackRoom s 8)
    (hok : Program.deriveAdlU64 oi rawB s = .ok r s') :
    r.toNat = deriveAdlNat oi.toNat rawB.toNat ∧ memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧ StackStep s s' 8 := by
  unfold Program.deriveAdlU64 at hok
  by_cases hC : (rawB == 0 || oi >= rawB) = true
  · simp only [hC, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs⟩; rw [hs]
    have hD : rawB.toNat = 0 ∨ rawB.toNat ≤ oi.toNat := (Bool.or_eq_true _ _).mp hC |>.elim (fun h0 => Or.inl (congrArg UInt64.toNat (beq_iff_eq.mp h0))) (fun hge => Or.inr (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hge)))
    exact ⟨by unfold deriveAdlNat; simp [hD], memEqOutside_refl _ _, StackStep.refl s 8⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hr, _, _, hSt, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec ADL_ONE oi rawB r s s' hSp hok
    have hNot : ¬ (rawB.toNat = 0 ∨ rawB.toNat ≤ oi.toNat) := fun h => hC (Bool.or_eq_true _ _ |>.mpr <| h.elim (fun h0 => Or.inl (beq_iff_eq.mpr (UInt64.toNat_inj.mp h0))) (fun hge => Or.inr (decide_eq_true (UInt64.le_iff_toNat_le.mpr hge))))
    exact ⟨by unfold deriveAdlNat; simp [hNot, hr, floorMulDiv_eq_mulDivNat], hMem, hSt⟩

/-- Pure `Nat` OI reduction computed by `Program.closeSingleLegSide` in wind-down mode. -/
def closeSideOiRedNat (rawB oi r : Nat) : Nat :=
  if oi = 0 ∨ r = 0 then 0 else if rawB = r then oi else mulDivNat rawB oi r

/-- Unified compiled SVM specification for `Program.closeSingleLegSide` (`isWindDown = false` and `true`). -/
theorem kernel_closeSingleLegSide_spec
    (mData oiOff rawOff adlOff rawB : UInt64) (isWindDown : Bool) (s s' : SvmState)
    (hm : STACK_MEM_HI.toNat ≤ mData.toNat ∧ mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hOiFit : oiOff.toNat + 8 ≤ MktOff.size.toNat) (hRawFit : rawOff.toNat + 8 ≤ MktOff.size.toNat) (hAdlFit : adlOff.toNat + 8 ≤ MktOff.size.toNat)
    (hDisjOR : oiOff.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjOA : oiOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjRA : rawOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ rawOff.toNat)
    (hSp : StackRoom s 16)
    (hok : Program.closeSingleLegSide mData oiOff rawOff adlOff rawB isWindDown s = .ok () s') :
    let oi0 := s.readU64 (mData + oiOff); let r0 := s.readU64 (mData + rawOff)
    let oi' := s'.readU64 (mData + oiOff); let r' := s'.readU64 (mData + rawOff); let adl' := s'.readU64 (mData + adlOff)
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      (inSpan (mData + oiOff) 8 x ∨ inSpan (mData + rawOff) 8 x ∨ inSpan (mData + adlOff) 8 x)) ∧
    StackStep s s' 16 ∧ rawB.toNat ≤ r0.toNat ∧ r' = r0 - rawB ∧
    adl'.toNat = deriveAdlNat oi'.toNat r'.toNat ∧
    (isWindDown = false → oi0 = 0 ∧ oi' = 0) ∧
    (isWindDown = true → oi'.toNat = oi0.toNat - closeSideOiRedNat rawB.toNat oi0.toNat r0.toNat ∧
      (0 < rawB.toNat → oi0.toNat ≤ r0.toNat → oi'.toNat ≤ r'.toNat) ∧ (rawB = r0 → oi0.toNat ≤ r0.toNat → oi'.toNat = 0 ∧ r'.toNat = 0)) := by
  have hNW_O := (mkt_off_nw hm hOiFit).2.1; have hNW_R := (mkt_off_nw hm hRawFit).2.1; have hNW_A := (mkt_off_nw hm hAdlFit).2.1
  have hO_R := fun x hx => mkt_disj hm hOiFit hRawFit hDisjOR (x := x) hx
  have hO_A := fun x hx => mkt_disj hm hOiFit hAdlFit hDisjOA (x := x) hx
  have hR_A := fun x hx => mkt_disj hm hRawFit hAdlFit hDisjRA (x := x) hx
  unfold Program.closeSingleLegSide at hok
  have hok := bind_ld64 hok; dsimp only at hok
  have hok := bind_ld64 hok
  let oi := s.readU64 (mData + oiOff); let r := s.readU64 (mData + rawOff)
  cases isWindDown
  · simp only [Bool.not_false, ↓reduceIte] at hok; rcases bind_req_ok hok with ⟨hOi0B, hok⟩
    have hOi0 : oi = 0 := beq_iff_eq.mp hOi0B
    rcases (do_bind_ok_iff ..).mp hok with ⟨r', sSub, hSub, hok⟩
    rcases (checkedSub64_ok_iff ..).mp hSub with ⟨hLeR, hREq, _, hsSub⟩; rw [hsSub] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hStR, hok⟩; rw [storeU64_ok_iff] at hStR; subst s1
    rw [bind_ok_iff] at hok; rcases hok with ⟨adl', s2, hAdl, hStA⟩; rw [storeU64_ok_iff] at hStA; subst s'
    have ⟨hAdlNat, hAdlAcc, hAdlSt⟩ := deriveAdlU64_spec_core oi r' adl' _ s2
      ⟨by simp only [writeU64_stackSp]; exact (hSp.mono (n1 := 8) (by decide)).1, by simp only [writeU64_stackSp]; exact (hSp.mono (n1 := 8) (by decide)).2⟩ hAdl
    have hAdlAcc' : memEqOutside s2.mem (s.writeU64 (mData + rawOff) r').mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨ False) :=
      memEqOutside_weaken hAdlAcc fun _ h => Or.inl h
    have hOiPost : (s2.writeU64 (mData + adlOff) adl').readU64 (mData + oiOff) = 0 := by
      rw [readU64_eq_of_memEqRange hNW_O (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_A (hO_A x hx)),
          mkt_read64_eq hm hOiFit hAdlAcc' (fun _ _ h => h),
          readU64_eq_of_memEqRange hNW_O (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_R (hO_R x hx))]; exact hOi0
    have hRPost : (s2.writeU64 (mData + adlOff) adl').readU64 (mData + rawOff) = r' := by
      rw [readU64_eq_of_memEqRange hNW_R (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_A (hR_A x hx)),
          mkt_read64_eq hm hRawFit hAdlAcc' (fun _ _ h => h), SvmState.readU64_writeU64_same]
    refine ⟨fun x hx => by rw [mem_writeU64_outside_span _ _ x _ hNW_A (fun h => hx (Or.inr (Or.inr (Or.inr h)))), hAdlAcc x (fun h => hx (Or.inl h)), mem_writeU64_outside_span _ _ x _ hNW_R (fun h => hx (Or.inr (Or.inr (Or.inl h))))],
      ⟨by simp only [writeU64_stackSp]; have := hAdlSt.1; simp only [writeU64_stackSp] at this; omega, by simp only [writeU64_stackSp]; exact hAdlSt.2⟩,
      hLeR, by rw [hRPost, hREq], by rw [SvmState.readU64_writeU64_same, hAdlNat, hRPost, hOiPost, hOi0],
      fun _ => ⟨hOi0, hOiPost⟩, fun hT => absurd hT (by decide)⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    rcases (do_bind_ok_iff ..).mp hok with ⟨r', _, hSubR, hok⟩
    rcases (checkedSub64_ok_iff ..).mp hSubR with ⟨hLeR, hREq, hR'Nat, hsSub⟩; rw [hsSub] at hok
    have hRedJp : ∃ oiRed s1, memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧ StackStep s s1 8 ∧
        oiRed.toNat = closeSideOiRedNat rawB.toNat oi.toNat r.toNat ∧
        ((do let oi' ← checkedSub64 oi oiRed; storeU64 mData oiOff oi'; storeU64 mData rawOff r'; storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () s') := by
      by_cases hZ : (oi == 0 || r == 0) = true
      · simp only [show (s.readU64 (mData + oiOff) == 0 || s.readU64 (mData + rawOff) == 0) = true from hZ, ↓reduceIte] at hok
        rcases (bind_ok_iff ..).mp hok with ⟨v, s1, hP, hCont⟩; rcases (pure_ok_iff ..).mp hP with ⟨hv, hs1⟩; rw [hv, hs1] at hCont
        have hOr0 : oi.toNat = 0 ∨ r.toNat = 0 := (Bool.or_eq_true _ _).mp hZ |>.elim (fun h => Or.inl (congrArg UInt64.toNat (beq_iff_eq.mp h))) (fun h => Or.inr (congrArg UInt64.toNat (beq_iff_eq.mp h)))
        exact ⟨0, s, memEqOutside_refl _ _, StackStep.refl s 8, by unfold closeSideOiRedNat; simp [hOr0], hCont⟩
      · have hZF : (s.readU64 (mData + oiOff) == 0 || s.readU64 (mData + rawOff) == 0) = false := Bool.eq_false_iff.mpr hZ
        have hNot0 : ¬ (oi.toNat = 0 ∨ r.toNat = 0) := fun h => hZ (Bool.or_eq_true _ _ |>.mpr <| h.elim (fun h1 => Or.inl (beq_iff_eq.mpr (UInt64.toNat_inj.mp h1))) (fun h2 => Or.inr (beq_iff_eq.mpr (UInt64.toNat_inj.mp h2))))
        by_cases hEq : (rawB == r) = true
        · simp only [hZF, Bool.false_eq_true, ↓reduceIte, show (rawB == s.readU64 (mData + rawOff)) = true from hEq] at hok
          rcases (bind_ok_iff ..).mp hok with ⟨v, s1, hP, hCont⟩; rcases (pure_ok_iff ..).mp hP with ⟨hv, hs1⟩; rw [hv, hs1] at hCont
          exact ⟨oi, s, memEqOutside_refl _ _, StackStep.refl s 8, by unfold closeSideOiRedNat; simp [hNot0, congrArg UInt64.toNat (beq_iff_eq.mp hEq)], hCont⟩
        · have hEqF : (rawB == s.readU64 (mData + rawOff)) = false := Bool.eq_false_iff.mpr hEq
          have hNeN : rawB.toNat ≠ r.toNat := fun h => hEq (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
          simp only [hZF, hEqF, Bool.false_eq_true, ↓reduceIte] at hok; rcases (bind_ok_iff ..).mp hok with ⟨oiRed, s1, hMd, hCont⟩
          have ⟨_, hMdNat, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec rawB oi r oiRed s s1 (hSp.mono (by omega)) hMd
          exact ⟨oiRed, s1, hAcc1, hSt1, by unfold closeSideOiRedNat; simp [hNot0, hNeN, hMdNat, floorMulDiv_eq_mulDivNat], hCont⟩
    rcases hRedJp with ⟨oiRed, s1, hAcc1, hSt1, hRedNat, hok⟩; have hSp1 := hSt1.room_after hSp
    rcases (do_bind_ok_iff ..).mp hok with ⟨oi', _, hSubO, hok⟩
    rcases (checkedSub64_ok_iff ..).mp hSubO with ⟨_, _, hOi'Nat, hsSub⟩; rw [hsSub] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hStO, hok⟩; rw [storeU64_ok_iff] at hStO; subst s2
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStR, hok⟩; rw [storeU64_ok_iff] at hStR; subst s3
    rw [bind_ok_iff] at hok; rcases hok with ⟨adl', s4, hAdl, hStA⟩; rw [storeU64_ok_iff] at hStA; subst s'
    have ⟨hAdlNat, hAdlAcc, hAdlSt⟩ := deriveAdlU64_spec_core oi' r' adl' _ s4 ⟨by simp only [writeU64_stackSp]; exact hSp1.1, by simp only [writeU64_stackSp]; exact hSp1.2⟩ hAdl
    have hAdlAcc' : memEqOutside s4.mem ((s1.writeU64 (mData + oiOff) oi').writeU64 (mData + rawOff) r').mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨ False) :=
      memEqOutside_weaken hAdlAcc fun _ h => Or.inl h
    have hRPost : (s4.writeU64 (mData + adlOff) adl').readU64 (mData + rawOff) = r' := by
      rw [readU64_eq_of_memEqRange hNW_R (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_A (hR_A x hx)),
          mkt_read64_eq hm hRawFit hAdlAcc' (fun _ _ h => h), SvmState.readU64_writeU64_same]
    have hOPost : (s4.writeU64 (mData + adlOff) adl').readU64 (mData + oiOff) = oi' := by
      rw [readU64_eq_of_memEqRange hNW_O (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_A (hO_A x hx)),
          mkt_read64_eq hm hOiFit hAdlAcc' (fun _ _ h => h),
          readU64_eq_of_memEqRange hNW_O (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_R (hO_R x hx)), SvmState.readU64_writeU64_same]
    have hDivEq : 0 < r.toNat → closeSideOiRedNat rawB.toNat oi.toNat r.toNat = (rawB.toNat * oi.toNat) / r.toNat := fun hrp => by
      unfold closeSideOiRedNat; by_cases ho0 : oi.toNat = 0; simp [ho0]
      · have hNot0 : ¬ (oi.toNat = 0 ∨ r.toNat = 0) := by omega
        by_cases heq : rawB.toNat = r.toNat; simp only [hNot0, ↓reduceIte, heq]; rw [Nat.mul_comm, Nat.mul_div_cancel _ hrp]; simp only [hNot0, heq, ↓reduceIte]; rfl
    refine ⟨fun x hx => by rw [mem_writeU64_outside_span _ _ x _ hNW_A (fun h => hx (Or.inr (Or.inr (Or.inr h)))), hAdlAcc x (fun h => hx (Or.inl h)), mem_writeU64_outside_span _ _ x _ hNW_R (fun h => hx (Or.inr (Or.inr (Or.inl h)))), mem_writeU64_outside_span _ _ x _ hNW_O (fun h => hx (Or.inr (Or.inl h))), hAcc1 x (fun h => hx (Or.inl h))],
      hSt1.trans ⟨by have := hAdlSt.1; simp only [writeU64_stackSp] at this ⊢; exact this, by have := hAdlSt.2; simp only [writeU64_stackSp] at this ⊢; exact this⟩,
      hLeR, by rw [hRPost, hREq], by rw [SvmState.readU64_writeU64_same, hAdlNat, hOPost, hRPost], fun hF => absurd hF (by decide), fun _ => ?_⟩
    rw [hOPost, hRPost, hOi'Nat, hR'Nat, hRedNat]; refine ⟨rfl, fun hPos hOiLe => ?_, fun hEq hOiLe => ?_⟩
    · dsimp only [oi, r] at hDivEq hLeR hOiLe ⊢; rw [hDivEq (by omega)]; exact singleLegClose_oi_le_raw _ rawB.toNat _ hPos hLeR hOiLe
    · dsimp only [oi, r] at hDivEq hLeR hOiLe ⊢; rw [hEq, Nat.sub_self]
      by_cases hR0 : (s.readU64 (mData + rawOff)).toNat = 0
      · have hOi0 : (s.readU64 (mData + oiOff)).toNat = 0 := by omega
        rw [hOi0]; simp
      · have hRPos : 0 < (s.readU64 (mData + rawOff)).toNat := Nat.pos_of_ne_zero hR0
        have hD := hDivEq hRPos; rw [hEq] at hD; rw [hD, Nat.mul_comm, Nat.mul_div_cancel _ hRPos, Nat.sub_self]; exact ⟨rfl, rfl⟩

/-- Constructive existence + full post-state spec for wind-down `Program.closeSingleLegSide` (`isWindDown = true`). -/
theorem kernel_closeSingleLegSide_winddown_succeeds
    (mData oiOff rawOff adlOff rawB : UInt64) (s : SvmState)
    (hm : STACK_MEM_HI.toNat ≤ mData.toNat ∧ mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hOiFit : oiOff.toNat + 8 ≤ MktOff.size.toNat) (hRawFit : rawOff.toNat + 8 ≤ MktOff.size.toNat) (hAdlFit : adlOff.toNat + 8 ≤ MktOff.size.toNat)
    (hDisjOR : oiOff.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ oiOff.toNat) (hDisjOA : oiOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ oiOff.toNat) (hDisjRA : rawOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ rawOff.toNat)
    (hSp : StackRoom s 16) (hRawPos : 0 < rawB.toNat) (hRawLe : rawB.toNat ≤ (s.readU64 (mData + rawOff)).toNat) (hOiLe : (s.readU64 (mData + oiOff)).toNat ≤ (s.readU64 (mData + rawOff)).toNat) :
    let oi0 := s.readU64 (mData + oiOff); let r0 := s.readU64 (mData + rawOff)
    ∃ s', Program.closeSingleLegSide mData oiOff rawOff adlOff rawB true s = .ok () s' ∧
      memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨ (inSpan (mData + oiOff) 8 x ∨ inSpan (mData + rawOff) 8 x ∨ inSpan (mData + adlOff) 8 x)) ∧
      StackStep s s' 16 ∧ s'.readU64 (mData + rawOff) = r0 - rawB ∧
      (s'.readU64 (mData + oiOff)).toNat = oi0.toNat - closeSideOiRedNat rawB.toNat oi0.toNat r0.toNat ∧
      (s'.readU64 (mData + oiOff)).toNat ≤ (s'.readU64 (mData + rawOff)).toNat ∧
      (s'.readU64 (mData + adlOff)).toNat ≤ ADL_ONE.toNat ∧ (rawB = r0 → (s'.readU64 (mData + oiOff)).toNat = 0 ∧ (s'.readU64 (mData + rawOff)).toNat = 0) := by
  let oi0 := s.readU64 (mData + oiOff); let r0 := s.readU64 (mData + rawOff)
  have hRPos : 0 < r0.toNat := Nat.lt_of_lt_of_le hRawPos hRawLe
  have hSubR : (checkedSub64 r0 rawB) s = .ok (r0 - rawB) s := (checkedSub64_ok_iff ..).mpr ⟨hRawLe, rfl, u64_sub_toNat_noWrap hRawLe, rfl⟩
  have hRedStep : ∃ oiRed s1, (if oi0 == 0 || r0 == 0 then pure (0 : UInt64) else if rawB == r0 then pure oi0 else Math.mulDiv64 rawB oi0 r0) s = .ok oiRed s1 ∧ oiRed.toNat ≤ oi0.toNat ∧ StackRoom s1 8 := by
    by_cases hZ : (oi0 == 0 || r0 == 0) = true
    · exact ⟨0, s, by simp [hZ], Nat.zero_le _, hSp.mono (by omega)⟩
    · have hZF := Bool.eq_false_iff.mpr hZ; have hRNe : r0 ≠ 0 := fun h => hZ (by simp [h])
      by_cases hEq : (rawB == r0) = true
      · exact ⟨oi0, s, by simp [hZF, hEq], Nat.le_refl _, hSp.mono (by omega)⟩
      · have hMdLe : (rawB.toNat * oi0.toNat) / r0.toNat ≤ oi0.toNat := singleLegClose_cap_le_oi oi0.toNat rawB.toNat r0.toNat hRawLe
        obtain ⟨oiRed, s1, hMd, hRedN, hSp1, _⟩ := Math.mulDiv64_succeeds rawB oi0 r0 s hRNe (Nat.lt_of_le_of_lt hMdLe oi0.toNat_lt) (hSp.mono (by omega)).1
        exact ⟨oiRed, s1, by simp [hZF, Bool.eq_false_iff.mpr hEq]; exact hMd, by rw [hRedN]; exact hMdLe, (StackStep.of_mulDiv (hSp.mono (by omega)) hSp1).room_after (need := 8) hSp⟩
  obtain ⟨oiRed, s1, hRedOk, hRedLe, hSp1⟩ := hRedStep
  let oi' := oi0 - oiRed; let r' := r0 - rawB
  have hSubO : (checkedSub64 oi0 oiRed) s1 = .ok oi' s1 := (checkedSub64_ok_iff ..).mpr ⟨hRedLe, rfl, u64_sub_toNat_noWrap hRedLe, rfl⟩
  have hAdlEx : ∃ adl' sAd, Program.deriveAdlU64 oi' r' ((s1.writeU64 (mData + oiOff) oi').writeU64 (mData + rawOff) r') = .ok adl' sAd := by
    unfold Program.deriveAdlU64; by_cases hC : (r' == 0 || oi' >= r') = true
    · exact ⟨ADL_ONE, _, by simp [hC]; rfl⟩
    · have hCF := Bool.eq_false_iff.mpr hC; have hRNe : r' ≠ 0 := fun h => by rw [h] at hCF; simp at hCF
      have hLt : oi'.toNat < r'.toNat := Nat.lt_of_not_ge fun h => by
        have hT : (r' == 0 || decide (oi' ≥ r')) = true := Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true (UInt64.le_iff_toNat_le.mpr h)))
        rw [hT] at hCF; cases hCF
      obtain ⟨a, sa, hM, _⟩ := Math.mulDiv64_succeeds ADL_ONE oi' r' ((s1.writeU64 (mData + oiOff) oi').writeU64 (mData + rawOff) r') hRNe (Nat.lt_of_le_of_lt (floorMulDiv_le_left _ _ _ (Nat.le_of_lt hLt)) ADL_ONE.toNat_lt) hSp1.1
      exact ⟨a, sa, by simp [hCF]; exact hM⟩
  obtain ⟨adl', sAd, hAdOk⟩ := hAdlEx; let s' := sAd.writeU64 (mData + adlOff) adl'
  have hTail : (do storeU64 mData oiOff oi'; storeU64 mData rawOff r'; storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () s' :=
    step_st64 (step_st64 (step_ok hAdOk ((storeU64_ok_iff ..).mpr rfl)))
  have hOk : Program.closeSingleLegSide mData oiOff rawOff adlOff rawB true s = .ok () s' := by
    unfold Program.closeSingleLegSide; refine step_ld64 (step_ld64 ?_); simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine step_ok hSubR ?_; dsimp only [oi0, r0] at hRedOk hSubO ⊢
    by_cases hZ : (s.readU64 (mData + oiOff) == 0 || s.readU64 (mData + rawOff) == 0) = true
    · simp only [hZ, ↓reduceIte] at hRedOk ⊢; exact step_ok hRedOk (step_ok hSubO hTail)
    · have hZF := Bool.eq_false_iff.mpr hZ; simp only [hZF, Bool.false_eq_true, ↓reduceIte] at hRedOk ⊢
      by_cases hEq : (rawB == s.readU64 (mData + rawOff)) = true
      · simp only [hEq, ↓reduceIte] at hRedOk ⊢; exact step_ok hRedOk (step_ok hSubO hTail)
      · have hEqF := Bool.eq_false_iff.mpr hEq; simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hRedOk ⊢; exact step_ok hRedOk (step_ok hSubO hTail)
  obtain ⟨hOut, hSt, _, hR, hAdl, _, hWD⟩ := kernel_closeSingleLegSide_spec mData oiOff rawOff adlOff rawB true s s' hm hOiFit hRawFit hAdlFit hDisjOR hDisjOA hDisjRA hSp hOk
  obtain ⟨hOi, hLe, hFull⟩ := hWD rfl
  exact ⟨s', hOk, hOut, hSt, hR, hOi, hLe hRawPos hOiLe, by rw [hAdl]; exact deriveAdlNat_le_adlOne _ _, fun hEq => hFull hEq hOiLe⟩

end Percolator.Verify.CoreKernelClose
