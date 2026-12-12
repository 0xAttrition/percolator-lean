import Percolator.Verify.TypedRewardClaimTail
import Percolator.Verify.TypedRewardModuleSpecs
import LeanSVM.Verify.SplTransferAuto

/-!
Permissionless compiled `SettleEpoch` existence, exact accounting, and memory framing.
The trace invariant is developed separately. The runtime routes SettleEpoch at opcode 3.
-/
namespace Percolator.Verify.TypedRewardSettleAndTrace

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyForwardStep Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardClaimTail
open LeanSVM.Verify.ConstructiveAuto

/-- `getSlot` succeeds at the current slot under stack room, and is stack confined. -/
theorem getSlot_succeeds (s : SvmState) (hSp : StackRoom s 41)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ t, getSlot s = .ok s.slot t ∧ Fr s t 40 ∧ TailMeta s t ∧ t.slot = s.slot := by
  have h40' : ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := by decide
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40Le : (40 : UInt64).toNat ≤ s.stackSp.toNat := by
      rw [h40n]
      exact Nat.le_trans (by decide) hSp.1
    rw [u64_sub_toNat_noWrap h40Le, h40n]
  have hNe : s.stackSp - 40 ≠ 0 := fun hz => by
    have hh := congrArg UInt64.toNat hz
    rw [hSub] at hh
    change s.stackSp.toNat - 40 = 0 at hh
    have h1 := hSp.1
    omega
  have hAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp2 := hSp.2
  have hLtAcc : (s.stackSp - 40).toNat < ACC_MEM_LO.toNat := by
    have hSp1 := hSp.1
    rw [hSub]
    omega
  have hAl : (s.stackSp - 40).toNat % 8 = 0 := by
    have hSp1 := hSp.1
    rw [hSub]
    omega
  obtain ⟨t, hClk, hRd, -, -, -, -⟩ :=
    (sysGetClock_spec (s.stackSp - 40) { s with stackSp := s.stackSp - 40 }).2 hNe hLtAcc hAl
  have hFull : getSlot s = .ok s.slot t := by
    unfold getSlot stackAlloc rawStackAlloc
    dsimp only
    rw [h40', bind_ok_iff]
    refine ⟨s.stackSp - 40, { s with stackSp := s.stackSp - 40 }, rfl, ?_⟩
    rw [bind_ok_iff]
    refine ⟨0, t, hClk, ?_⟩
    rw [bind_ok_iff]
    refine ⟨(), t, rfl, ?_⟩
    unfold loadU64 rawLoadU64
    rw [UInt64.add_zero, hRd]
  have hSlot : t.slot = s.slot := by
    have hh := hClk
    unfold sysGetClock at hh
    rw [beq_false_of_ne hNe] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    have hcond : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
        ((s.stackSp - 40).toNat % 8 != 0)) = false := by
      simp [decide_eq_false (Nat.not_le.mpr hLtAcc), hAl]
    rw [hcond] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    cases hh
    rfl
  refine ⟨t, hFull, ?_, ?_, hSlot⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · have e1 : t.stackSp = s.stackSp - 40 := by
        have hh := hClk
        unfold sysGetClock at hh
        rw [beq_false_of_ne hNe] at hh
        simp only [Bool.false_eq_true, ↓reduceIte] at hh
        have hcond : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
            ((s.stackSp - 40).toNat % 8 != 0)) = false := by
          simp [decide_eq_false (Nat.not_le.mpr hLtAcc), hAl]
        rw [hcond] at hh
        simp only [Bool.false_eq_true, ↓reduceIte] at hh
        cases hh
        rfl
      rw [e1, hSub]
      omega
    · have e1 : t.stackSp = s.stackSp - 40 := by
        have hh := hClk
        unfold sysGetClock at hh
        rw [beq_false_of_ne hNe] at hh
        simp only [Bool.false_eq_true, ↓reduceIte] at hh
        have hcond : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
            ((s.stackSp - 40).toNat % 8 != 0)) = false := by
          simp [decide_eq_false (Nat.not_le.mpr hLtAcc), hAl]
        rw [hcond] at hh
        simp only [Bool.false_eq_true, ↓reduceIte] at hh
        cases hh
        rfl
      rw [e1, hSub]
      omega
    · intro x hx
      have hh := hClk
      unfold sysGetClock at hh
      rw [beq_false_of_ne hNe] at hh
      simp only [Bool.false_eq_true, ↓reduceIte] at hh
      have hcond : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
          ((s.stackSp - 40).toNat % 8 != 0)) = false := by
        simp [decide_eq_false (Nat.not_le.mpr hLtAcc), hAl]
      rw [hcond] at hh
      simp only [Bool.false_eq_true, ↓reduceIte] at hh
      cases hh
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h24 : (24 : UInt64).toNat = 24 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hb := s.stackSp.toNat_lt
      have hOff : ∀ c : UInt64, c.toNat ≤ 32 →
          (s.stackSp - 40 + c).toNat = (s.stackSp - 40).toNat + c.toNat :=
        fun c hc => u64_add_toNat_noWrap (by omega)
      have hSp1 := hSp.1
      have hxGe : STACK_MEM_HI.toNat ≤ x.toNat :=
        Nat.le_of_not_gt (fun h => hx (Or.inl h))
      have hk32 : (s.stackSp - 40 + 32).toNat + 8 < 2 ^ 64 := by
        rw [hOff 32 (by decide)]
        omega
      have hk32' : (s.stackSp - 40 + 32).toNat + 8 ≤ x.toNat := by
        rw [hOff 32 (by decide)]
        omega
      have hk24 : (s.stackSp - 40 + 24).toNat + 8 < 2 ^ 64 := by
        rw [hOff 24 (by decide)]
        omega
      have hk24' : (s.stackSp - 40 + 24).toNat + 8 ≤ x.toNat := by
        rw [hOff 24 (by decide)]
        omega
      have hk16 : (s.stackSp - 40 + 16).toNat + 8 < 2 ^ 64 := by
        rw [hOff 16 (by decide)]
        omega
      have hk16' : (s.stackSp - 40 + 16).toNat + 8 ≤ x.toNat := by
        rw [hOff 16 (by decide)]
        omega
      have hk8 : (s.stackSp - 40 + 8).toNat + 8 < 2 ^ 64 := by
        rw [hOff 8 (by decide)]
        omega
      have hk8' : (s.stackSp - 40 + 8).toNat + 8 ≤ x.toNat := by
        rw [hOff 8 (by decide)]
        omega
      rw [CPI.mem_writeU64_outside_nat _ _ _ _ hk32 (Or.inr hk32'),
        CPI.mem_writeU64_outside_nat _ _ _ _ hk24 (Or.inr hk24'),
        CPI.mem_writeU64_outside_nat _ _ _ _ hk16 (Or.inr hk16'),
        CPI.mem_writeU64_outside_nat _ _ _ _ hk8 (Or.inr hk8'),
        CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (Or.inr (by omega))]
  · have hh := hClk
    unfold sysGetClock at hh
    rw [beq_false_of_ne hNe] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    have hcond : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
        ((s.stackSp - 40).toNat % 8 != 0)) = false := by
      simp [decide_eq_false (Nat.not_le.mpr hLtAcc), hAl]
    rw [hcond] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    cases hh
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The compiled reserve-rate update succeeds under 8 bytes of stack room and its value is
exactly `nextReserveRateNat`, with a stack-confined frame. -/
theorem nextReserveRate_succeeds (prevRate Q B Bvirt : UInt64) (s : SvmState)
    (hSp : StackRoom s 8) (hBv3 : Bvirt.toNat + 3 < 2 ^ 64) :
    ∃ r t, nextReserveRateU64 prevRate Q B Bvirt s = .ok r t ∧
      r.toNat = nextReserveRateNat prevRate.toNat Q.toNat B.toNat Bvirt.toNat ∧
      Fr s t 8 ∧ TailMeta s t := by
  have hMin : MIN_RATE_E6.toNat = 1_000 := rfl
  have hMax : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
  have hPos : POS_SCALE.toNat = 1_000_000 := rfl
  have hUpNat : (if prevRate ≥ (MAX_RATE_E6 >>> 1) then MAX_RATE_E6 else prevRate <<< 1).toNat =
      min 1_000_000_000_000 (prevRate.toNat * 2) := by
    by_cases hp : prevRate ≥ (MAX_RATE_E6 >>> 1)
    · rw [ite_eq_left hp, hMax]
      have hge : 500_000_000_000 ≤ prevRate.toNat := by
        have hh := UInt64.le_iff_toNat_le.mp hp
        have e1 : (MAX_RATE_E6 >>> 1).toNat = 500_000_000_000 := by decide
        rw [e1] at hh
        exact hh
      omega
    · rw [ite_eq_right hp]
      have hlt : prevRate.toNat < 500_000_000_000 := by
        have hh := mt UInt64.le_iff_toNat_le.mpr hp
        have e1 : (MAX_RATE_E6 >>> 1).toNat = 500_000_000_000 := by decide
        rw [e1] at hh
        exact Nat.lt_of_not_ge hh
      have hsh : (prevRate <<< 1).toNat = prevRate.toNat * 2 := by
        change (prevRate <<< (1 : UInt64)).toNat = _
        rw [UInt64.toNat_shiftLeft]
        simp only [show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftLeft_eq, Nat.pow_one]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsh]
      omega
  have hFrPure : ∀ t : SvmState, t = s → Fr s t 8 ∧ TailMeta s t := fun t ht => by
    cases ht
    exact ⟨Fr.refl s 8, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  unfold nextReserveRateU64
  by_cases hc : (B ≥ Bvirt && B > 0 && Q > 0) = true
  · rw [ite_eq_left hc]
    have hBv : Bvirt.toNat ≤ B.toNat := by
      have hh := Bool.and_eq_true_iff.mp hc
      have hh2 := Bool.and_eq_true_iff.mp hh.1
      exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hh2.1)
    have hB : 0 < B.toNat := by
      have hh := Bool.and_eq_true_iff.mp hc
      have hh2 := Bool.and_eq_true_iff.mp hh.1
      exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hh2.2)
    have hQ : 0 < Q.toNat := by
      have hh := Bool.and_eq_true_iff.mp hc
      exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hh.2)
    have hQne : Q ≠ 0 := fun hz => by simp [hz] at hQ
    by_cases hq : B / Q ≥ 1_000_000
    · rw [ite_eq_left hq]
      refine ⟨_, s, rfl, ?_, hFrPure s rfl⟩
      have hBdiv : 1_000_000 ≤ B.toNat / Q.toNat := by
        have hh := UInt64.le_iff_toNat_le.mp hq
        rw [UInt64.toNat_div] at hh
        have e1 : (1_000_000 : UInt64).toNat = 1_000_000 := rfl
        rw [e1] at hh
        exact hh
      unfold nextReserveRateNat
      rw [ite_eq_left (show B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0 from ⟨hBv, hB, hQ⟩)]
      have hCleared : 1_000_000_000_000 ≤ B.toNat * 1_000_000 / Q.toNat := by
        rw [Nat.le_div_iff_mul_le hQ]
        have h1 : 1_000_000 * Q.toNat ≤ B.toNat :=
          (Nat.le_div_iff_mul_le hQ).mp hBdiv
        have h3 : 1_000_000_000_000 * Q.toNat = (1_000_000 * Q.toNat) * 1_000_000 := by omega
        rw [h3]
        exact Nat.mul_le_mul_right 1_000_000 h1
      have hUpLe : min 1_000_000_000_000 (prevRate.toNat * 2) ≤
          max 1_000 ((B.toNat * 1_000_000) / Q.toNat) := by omega
      rw [hUpNat]
      dsimp only
      omega
    · rw [ite_eq_right hq]
      have hBdiv : B.toNat / Q.toNat < 1_000_000 := by
        have hh := mt UInt64.le_iff_toNat_le.mpr hq
        rw [UInt64.toNat_div] at hh
        have e1 : (1_000_000 : UInt64).toNat = 1_000_000 := rfl
        rw [e1] at hh
        exact Nat.lt_of_not_ge hh
      have hBound : floorMulDiv B.toNat POS_SCALE.toNat Q.toNat < 2 ^ 64 := by
        have hd := Nat.div_add_mod B.toNat Q.toNat
        have hm := Nat.mod_lt B.toNat hQ
        have hle1 : Q.toNat * (B.toNat / Q.toNat) ≤ Q.toNat * 999_999 :=
          Nat.mul_le_mul_left Q.toNat (by omega)
        have hBmul : B.toNat < 1_000_000 * Q.toNat := by omega
        have hmul3 : B.toNat * 1_000_000 < 1_000_000_000_000 * Q.toNat := by
          have h2 : B.toNat * 1_000_000 < (1_000_000 * Q.toNat) * 1_000_000 :=
            Nat.mul_lt_mul_of_pos_right hBmul (by decide)
          have h3 : (1_000_000 * Q.toNat) * 1_000_000 = 1_000_000_000_000 * Q.toNat := by omega
          omega
        have hdiv2 : B.toNat * 1_000_000 / Q.toNat < 1_000_000_000_000 :=
          (Nat.div_lt_iff_lt_mul hQ).mpr hmul3
        unfold floorMulDiv
        rw [hPos]
        omega
      obtain ⟨cr, t, hcr, hval, -, step, frame, -⟩ :=
        mulDiv64_succeeds_full B POS_SCALE Q s hQne hBound hSp
      refine ⟨_, t, (bind_ok_iff ..).mpr ⟨cr, t, hcr, rfl⟩, ?_, ?_, ?_⟩
      · unfold nextReserveRateNat
        rw [ite_eq_left (show B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0 from ⟨hBv, hB, hQ⟩)]
        dsimp only
        have hcrNat : cr.toNat = B.toNat * 1_000_000 / Q.toNat := by
          rw [hval, hPos]
          rfl
        by_cases h1 : cr < MIN_RATE_E6
        · rw [ite_eq_left h1]
          have hlt : cr.toNat < 1_000 := by
            have hh := UInt64.lt_iff_toNat_lt.mp h1
            rw [hMin] at hh
            exact hh
          by_cases h2 : MIN_RATE_E6 > (if prevRate ≥ MAX_RATE_E6 >>> 1 then MAX_RATE_E6
              else prevRate <<< 1)
          · have h2n : min 1_000_000_000_000 (prevRate.toNat * 2) < 1_000 := by
              have hh := UInt64.lt_iff_toNat_lt.mp h2
              rw [hUpNat, hMin] at hh
              exact hh
            rw [ite_eq_left h2, hUpNat]
            omega
          · have h2n : 1_000 ≤ min 1_000_000_000_000 (prevRate.toNat * 2) := by
              have hh := mt UInt64.lt_iff_toNat_lt.mpr h2
              rw [hUpNat, hMin] at hh
              omega
            rw [ite_eq_right h2, hMin]
            omega
        · rw [ite_eq_right h1]
          have hge : 1_000 ≤ cr.toNat := by
            have hh := mt UInt64.lt_iff_toNat_lt.mpr h1
            rw [hMin] at hh
            omega
          by_cases h2 : cr > (if prevRate ≥ MAX_RATE_E6 >>> 1 then MAX_RATE_E6
              else prevRate <<< 1)
          · have h2n : min 1_000_000_000_000 (prevRate.toNat * 2) < cr.toNat := by
              have hh := UInt64.lt_iff_toNat_lt.mp h2
              rw [hUpNat] at hh
              exact hh
            rw [ite_eq_left h2, hUpNat]
            omega
          · have h2n : cr.toNat ≤ min 1_000_000_000_000 (prevRate.toNat * 2) := by
              have hh := mt UInt64.lt_iff_toNat_lt.mpr h2
              rw [hUpNat] at hh
              omega
            rw [ite_eq_right h2]
            omega
      · exact ⟨step, fun x hx => frame x (fun h => hx (Or.inl h))⟩
      · rcases mulDiv64_state_eq B POS_SCALE Q cr s t hcr with e1 | e1
        · rw [e1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [e1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hHalf : (prevRate >>> 1).toNat = prevRate.toNat / 2 := by
      change (prevRate >>> (1 : UInt64)).toNat = _
      rw [UInt64.toNat_shiftRight]
      simp only [show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftRight_eq_div_pow,
        Nat.pow_one]
    have hGeIff : (B ≥ (Bvirt + 3) >>> 2) = decide ((Bvirt.toNat + 3) / 4 ≤ B.toNat) := by
      have e2 : (Bvirt + 3).toNat = Bvirt.toNat + 3 := by
        rw [u64_add_toNat_noWrap (by
          have hlt := Bvirt.toNat_lt
          show Bvirt.toNat + 3 < 2 ^ 64
          omega)]
        rfl
      have e1 : ((Bvirt + 3) >>> 2).toNat = (Bvirt.toNat + 3) / 4 := by
        change ((Bvirt + 3) >>> (2 : UInt64)).toNat = _
        rw [UInt64.toNat_shiftRight, e2]
        simp only [show (2 : UInt64).toNat % 64 = 2 by decide,
          Nat.shiftRight_eq_div_pow]
      by_cases hh : (Bvirt.toNat + 3) / 4 ≤ B.toNat
      · have hle : (Bvirt + 3) >>> 2 ≤ B := by
          rw [UInt64.le_iff_toNat_le, e1]
          exact hh
        simp [hle, hh]
      · have hle : ¬ (Bvirt + 3) >>> 2 ≤ B := by
          rw [UInt64.le_iff_toNat_le, e1]
          exact hh
        simp [hle, hh]
    by_cases hc2 : B.toNat > 0 ∧ (Bvirt.toNat + 3) / 4 ≤ B.toNat
    · have hc2b : (decide (B > 0) && decide (B ≥ (Bvirt + 3) >>> 2)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hc2.1, by
          rw [hGeIff]
          exact decide_eq_true hc2.2⟩
      have hNot1' : ¬ (B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0) := by
        intro hh
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩
      by_cases h1 : prevRate < MIN_RATE_E6
      · refine ⟨MIN_RATE_E6, s, ?_, ?_, hFrPure s rfl⟩
        · rw [ite_eq_right hc, ite_eq_left hc2b, ite_eq_left h1]
          rfl
        · unfold nextReserveRateNat
          rw [ite_eq_right hNot1', ite_eq_left (by omega : B.toNat > 0 ∧
            B.toNat * 4 ≥ Bvirt.toNat), hMin]
          have hh : prevRate.toNat < 1_000 := by
            have hhh := UInt64.lt_iff_toNat_lt.mp h1
            rw [hMin] at hhh
            exact hhh
          omega
      · by_cases h2 : prevRate > MAX_RATE_E6
        · refine ⟨MAX_RATE_E6, s, ?_, ?_, hFrPure s rfl⟩
          · rw [ite_eq_right hc, ite_eq_left hc2b, ite_eq_right h1, ite_eq_left h2]
            rfl
          · unfold nextReserveRateNat
            rw [ite_eq_right hNot1', ite_eq_left (by omega : B.toNat > 0 ∧
              B.toNat * 4 ≥ Bvirt.toNat), hMax]
            have hh := mt UInt64.lt_iff_toNat_lt.mpr h1
            rw [hMin] at hh
            have hge : 1_000 ≤ prevRate.toNat := by omega
            have hgt : 1_000_000_000_000 < prevRate.toNat := by
              have hhh := UInt64.lt_iff_toNat_lt.mp h2
              rw [hMax] at hhh
              exact hhh
            omega
        · refine ⟨prevRate, s, ?_, ?_, hFrPure s rfl⟩
          · rw [ite_eq_right hc, ite_eq_left hc2b, ite_eq_right h1, ite_eq_right h2]
            rfl
          · unfold nextReserveRateNat
            rw [ite_eq_right hNot1', ite_eq_left (by omega : B.toNat > 0 ∧
              B.toNat * 4 ≥ Bvirt.toNat)]
            have hh1 := mt UInt64.lt_iff_toNat_lt.mpr h1
            have hh2 : prevRate ≤ MAX_RATE_E6 := UInt64.not_lt.mp h2
            rw [hMin] at hh1
            have hh2n : prevRate.toNat ≤ 1_000_000_000_000 := by
              have hhh := UInt64.le_iff_toNat_le.mp hh2
              rw [hMax] at hhh
              exact hhh
            have hge : 1_000 ≤ prevRate.toNat := by omega
            omega
    · have hc2b : (decide (B > 0) && decide (B ≥ (Bvirt + 3) >>> 2)) = false := by
        rw [Bool.eq_false_iff]
        intro hh
        apply hc2
        have hh2 := Bool.and_eq_true_iff.mp hh
        refine ⟨of_decide_eq_true hh2.1, ?_⟩
        have hge := of_decide_eq_true hh2.2
        rw [hGeIff] at hge
        exact of_decide_eq_true hge
      have hc2b' : ¬ ((decide (B > 0) && decide (B ≥ (Bvirt + 3) >>> 2)) = true) := by
        simp [hc2b]
      have hNot1' : ¬ (B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0) := by
        intro hh
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩
      have hNot2 : ¬ (B.toNat > 0 ∧ B.toNat * 4 ≥ Bvirt.toNat) := by
        intro hh
        apply hc2
        refine ⟨hh.1, by omega⟩
      by_cases h1 : prevRate >>> 1 < MIN_RATE_E6
      · refine ⟨MIN_RATE_E6, s, ?_, ?_, hFrPure s rfl⟩
        · rw [ite_eq_right hc, ite_eq_right hc2b', ite_eq_left h1]
          rfl
        · unfold nextReserveRateNat
          rw [ite_eq_right hNot1', ite_eq_right hNot2, hMin]
          have hh := UInt64.lt_iff_toNat_lt.mp h1
          rw [hHalf, hMin] at hh
          omega
      · refine ⟨prevRate >>> 1, s, ?_, ?_, hFrPure s rfl⟩
        · rw [ite_eq_right hc, ite_eq_right hc2b', ite_eq_right h1]
          rfl
        · unfold nextReserveRateNat
          rw [ite_eq_right hNot1', ite_eq_right hNot2, hHalf]
          have hh := mt UInt64.lt_iff_toNat_lt.mpr h1
          rw [hMin] at hh
          have hge : 1_000 ≤ prevRate.toNat / 2 := by
            rw [hHalf] at hh
            omega
          omega

/-- `storeU8` sequential composition, mirroring `seq_w64`. -/
theorem seq_w8 {p o : UInt64} {v : UInt8} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU8 (p + o) v) = .ok () u ∧ P u) :
    ∃ u, (storeU8 p o v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU8 (p + o) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k

/-- Sequential composition for `getSlot`: the slot is the entry slot and the frame plus
CPI metadata are kept, with only stack writes. -/
theorem seq_getSlot {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (hSp : StackRoom s 41) (hAlign : s.stackSp.toNat % 8 = 0)
    (k : ∀ t, Fr s t 40 → TailMeta s t → t.slot = s.slot →
      ∃ u, f s.slot t = .ok () u ∧ P u) :
    ∃ u, (getSlot >>= f) s = .ok () u ∧ P u := by
  obtain ⟨t, run, fr, mt, hs⟩ := getSlot_succeeds s hSp hAlign
  exact seq (Q := fun r t' => r = s.slot ∧ Fr s t' 40 ∧ TailMeta s t' ∧ t'.slot = s.slot)
    ⟨s.slot, t, run, rfl, fr, mt, hs⟩ fun _ t' q => q.1.symm ▸ k t' q.2.1 q.2.2.1 q.2.2.2

/-- Sequential composition for the pure reserve-rate update, keeping frame and metadata. -/
theorem seq_nextRate {prev Q B Bv : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit}
    {P : SvmState → Prop} (room : StackRoom s 8) (hBv3 : Bv.toNat + 3 < 2 ^ 64)
    (h : ∀ r t, Fr s t 8 → TailMeta s t →
      r.toNat = nextReserveRateNat prev.toNat Q.toNat B.toNat Bv.toNat →
      ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (nextReserveRateU64 prev Q B Bv >>= K) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, val, fr, mt⟩ := nextReserveRate_succeeds prev Q B Bv s room hBv3
  exact seq (Q := fun r t' => r.toNat = nextReserveRateNat prev.toNat Q.toNat B.toNat Bv.toNat ∧
      Fr s t' 8 ∧ TailMeta s t')
    ⟨r, t, run, val, fr, mt⟩ fun r t' q => h r t' q.2.1 q.2.2 q.1

/-- Memory frame relative to an entry state, outside an explicit write predicate. -/
def FrW (t z : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x, ¬ W x → z.mem x = t.mem x

theorem FrW.mono {t z : SvmState} {W V : Ptr → Prop} (h : FrW t z W) (sub : ∀ x, W x → V x) :
    FrW t z V :=
  fun x hx => h x fun hw => hx (sub x hw)

theorem FrW.trans {t z u : SvmState} {W : Ptr → Prop} (a : FrW t z W) (b : FrW z u W) :
    FrW t u W :=
  fun x hx => (b x hx).trans (a x hx)

/-- A stack-confined step is a `FrW` outside stack memory. -/
theorem FrW.ofFr {s t : SvmState} {n : Nat} (h : Fr s t n) :
    FrW s t (fun x => x.toNat < STACK_MEM_HI.toNat) :=
  fun x hx => h.2 x fun hh => hh.elim hx id

theorem FrW.w64 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a v : UInt64)
    (nw : a.toNat + 8 < 2 ^ 64) (_hw : ∀ x, Sp a 8 x → W x ∨ Sp a 8 x) :
    FrW t (z.writeU64 a v) (fun x => W x ∨ Sp a 8 x) := by
  intro x hx
  have hxW : ¬ W x := fun hw2 => hx (Or.inl hw2)
  have hxS : ¬ Sp a 8 x := fun hs => hx (Or.inr hs)
  exact (CPI.mem_writeU64_outside_nat z a x v nw (by
    by_cases hs : Sp a 8 x
    · exact absurd hs hxS
    · unfold Sp at hs
      omega)).trans (h x hxW)

theorem FrW.w8 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64) (v : UInt8)
    (_hw : ∀ x, Sp a 1 x → W x ∨ Sp a 1 x) :
    FrW t (z.writeU8 a v) (fun x => W x ∨ Sp a 1 x) := by
  intro x hx
  have hxW : ¬ W x := fun hw2 => hx (Or.inl hw2)
  have hxS : ¬ Sp a 1 x := fun hs => hx (Or.inr hs)
  exact (mem_writeU8_outside z a x v hxS).trans (h x hxW)

theorem FrW.rd64 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64)
    (nw : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, Sp a 8 x → ¬ W x) : z.readU64 a = t.readU64 a :=
  readU64_eq_of_mem_agree nw fun x hx => h x (hd x hx)

theorem FrW.rd8 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64)
    (hd : ∀ x, Sp a 1 x → ¬ W x) : z.readU8 a = t.readU8 a :=
  h a (hd a ⟨Nat.le_refl _, by omega⟩)

theorem FrW.rdPk {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64)
    (nw : a.toNat + 32 ≤ 2 ^ 64) (hd : ∀ x, Sp a 32 x → ¬ W x) :
    readPubkey z a = readPubkey t a :=
  readPubkey_eq_of_mem_agree nw fun x hx => h x (hd x hx)

/-- Saturated addition on naturals: the high-water mark caps at `2 ^ 64 - 1`. -/
theorem satAdd64_toNat (a b : UInt64) :
    (RewardModule.satAdd64 a b).toNat = min (2 ^ 64 - 1) (a.toNat + b.toNat) := by
  unfold RewardModule.satAdd64
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  by_cases hsum : a.toNat + b.toNat < 2 ^ 64
  · have hle : ¬ (a + b < a) := by
      intro hlt
      have hh := UInt64.lt_iff_toNat_lt.mp hlt
      rw [u64_add_toNat_noWrap hsum] at hh
      omega
    rw [ite_eq_right hle, u64_add_toNat_noWrap hsum]
    omega
  · have hlt : a + b < a := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
      omega
    have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
    rw [ite_eq_left hlt, h1]
    omega

/-- `nextCursor` transport across states agreeing on the account header bytes. -/
theorem nextCursor_congr {z1 z2 : SvmState} {tp : AccountView} {v : Ptr}
    (h : AccountView.nextCursor tp z1 = .ok v z1)
    (h8 : z2.readU8 tp = z1.readU8 tp)
    (h64 : z2.readU64 (tp + ABI.accDataLenOffset) = z1.readU64 (tp + ABI.accDataLenOffset)) :
    AccountView.nextCursor tp z2 = .ok v z2 := by
  obtain ⟨-, hv⟩ := (nextCursor_ok_iff tp v z1 z1).mp h
  exact (nextCursor_ok_iff tp v z2 z2).mpr ⟨rfl, by rw [hv, h8, h64]⟩

/-- Serialized geometry of the seven settle accounts, in order. -/
structure GeoS (cfg ep au esc tm tp sink : AccountView) : Prop where
  o0 : cfg.toNat + 488 ≤ ep.toNat
  o1 : ep.toNat + 200 ≤ au.toNat
  o2 : au.toNat + 88 ≤ esc.toNat
  o3 : esc.toNat + 253 ≤ tm.toNat
  o4 : tm.toNat + 170 ≤ tp.toNat
  o5 : tp.toNat + 88 ≤ sink.toNat
  hi : STACK_MEM_HI.toNat ≤ cfg.toNat
  nw : sink.toNat + 152 < 2 ^ 64

/-- Every byte the settle tail may write: stack, the cfg and epoch spans, and the
target escrow, mint, and burn sink token spans touched by the burn CPI. -/
def Wsettle (cfg ep esc tm sink : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ Sp cfg.dataPtr 400 x ∨ Sp ep.dataPtr 112 x ∨
    Sp esc.dataPtr 165 x ∨ Sp tm.dataPtr 82 x ∨ Sp sink.dataPtr 165 x

/-- The handler remainder of `handleSettleEpoch` from the active-quote guard onward,
exactly as compiled, including the in-branch sink guards of the `burnMode != 0` arm. -/
def settleTail (n : UInt64) (cfg ep esc tm tp au : AccountView) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr ep
  SolanaM.require ((← loadU64 cData RewOff.activeQuote) > 0) RErr.epochClosed
  SolanaM.require (← pubkeyEq (AccountView.keyPtr ep) (cData + RewOff.activeEpochAcc))
    RErr.epochMismatch
  SolanaM.require ((← loadU8 eData EpochOff.settled) == 0) RErr.epochClosed
  let curSlot ← getSlot
  let endSlot ← loadU64 eData EpochOff.endSlot
  SolanaM.require (curSlot >= endSlot) RErr.epochNotEnded
  SolanaM.require (← pubkeyEq (AccountView.keyPtr esc) (cData + RewOff.targetEscrow))
    RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tm) (cData + RewOff.targetMint))
    RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tp) (cData + RewOff.targetTokProg))
    Err.incorrectProgramId
  let qPot ← loadU64 eData EpochOff.quotePot
  let virtBids ← loadU64 eData EpochOff.virtBids
  let totBids ← loadU64 eData EpochOff.totalBids
  let epId ← loadU64 eData EpochOff.epochId
  let bump ← loadU8 cData RewOff.pdaBump
  let burnMode ← loadU8 cData RewOff.burnMode
  let mut quotePaid : UInt64 := 0
  if totBids > 0 then
    let denom ← checkedAdd64 totBids virtBids
    quotePaid ← LeanSVM.Math.mulDiv64 qPot totBids denom
    if burnMode == 0 then
      tokenBurnSigned tp esc tm au totBids (AccountView.keyPtr cfg) bump
    else
      SolanaM.require (n >= 7) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor tp
      RewardModule.requireNonDup burnSinkTok
      SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cData + RewOff.burnSinkTok))
        RErr.sinkMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
        PErr.aliasedAccounts
      let tDec ← loadU8 cData RewOff.targetDecimals
      CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au totBids tDec TAG_REW_AUTH
        (AccountView.keyPtr cfg) bump
  let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
  let prevRate ← loadU64 cData RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
  storeU8 eData EpochOff.settled 1
  storeU64 eData EpochOff.quotePaid quotePaid
  storeU64 cData RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
  let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
  let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
  storeU64 cData RewOff.rolloverQuote newRoll
  storeU64 cData RewOff.pendingClaims newPend
  storeU64 cData RewOff.totalQuoteSpent newTotQ
  storeU64 cData RewOff.totalTargetBurned newTotB
  storeU64 cData RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate


/-- The remainder of `settleTail` from the escrow-key guard onward. -/
def settleMid (n : UInt64) (cfg ep esc tm tp au : AccountView) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr ep
  SolanaM.require (← pubkeyEq (AccountView.keyPtr esc) (cData + RewOff.targetEscrow))
    RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tm) (cData + RewOff.targetMint))
    RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tp) (cData + RewOff.targetTokProg))
    Err.incorrectProgramId
  let qPot ← loadU64 eData EpochOff.quotePot
  let virtBids ← loadU64 eData EpochOff.virtBids
  let totBids ← loadU64 eData EpochOff.totalBids
  let epId ← loadU64 eData EpochOff.epochId
  let bump ← loadU8 cData RewOff.pdaBump
  let burnMode ← loadU8 cData RewOff.burnMode
  let mut quotePaid : UInt64 := 0
  if totBids > 0 then
    let denom ← checkedAdd64 totBids virtBids
    quotePaid ← LeanSVM.Math.mulDiv64 qPot totBids denom
    if burnMode == 0 then
      tokenBurnSigned tp esc tm au totBids (AccountView.keyPtr cfg) bump
    else
      SolanaM.require (n >= 7) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor tp
      RewardModule.requireNonDup burnSinkTok
      SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cData + RewOff.burnSinkTok))
        RErr.sinkMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
        PErr.aliasedAccounts
      let tDec ← loadU8 cData RewOff.targetDecimals
      CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au totBids tDec TAG_REW_AUTH
        (AccountView.keyPtr cfg) bump
  let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
  let prevRate ← loadU64 cData RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
  storeU8 eData EpochOff.settled 1
  storeU64 eData EpochOff.quotePaid quotePaid
  storeU64 cData RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
  let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
  let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
  storeU64 cData RewOff.rolloverQuote newRoll
  storeU64 cData RewOff.pendingClaims newPend
  storeU64 cData RewOff.totalQuoteSpent newTotQ
  storeU64 cData RewOff.totalTargetBurned newTotB
  storeU64 cData RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate


/-- Exact post-state of a successful settle tail: the epoch is settled at the exact
`epochQuotePaidNat`, the active bucket empties into rollover (`Q - quotePaid`) and
pending claims (`quotePaid`), the reserve rate updates exactly, epoch claim counters
are untouched, and memory changes only inside `Wsettle`. -/
def SettlePost (cfg ep esc tm sink : AccountView) (t u : SvmState) : Prop :=
  u.readU8 (ep.dataPtr + EpochOff.settled) = 1 ∧
  (u.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat =
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat = 0 ∧
  (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat =
    nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = t.readU64 (ep.dataPtr + EpochOff.claimedQuote) ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedBids) = t.readU64 (ep.dataPtr + EpochOff.claimedBids) ∧
  (∀ x, ¬ Wsettle cfg ep esc tm sink x → u.mem x = t.mem x)

/-- Appending log lines does not disturb any settle post-condition. -/
theorem SettlePost.logs {cfg ep esc tm sink : AccountView} {t u : SvmState} {l : List String}
    (h : SettlePost cfg ep esc tm sink t u) :
    SettlePost cfg ep esc tm sink t { u with logs := l } :=
  h

/-- Inputs of the sink-transfer arm, at the tail entry state. The final field is the
post-CPI stack-room fact the generic CPI certificate does not export. -/
structure SinkIn (t : SvmState) (cfg esc tm tp au sink : AccountView) (tot : UInt64) : Prop where
  base : t.cpiBaselineMem = none
  linked : t.linkedCalleeProgs = []
  callerLen : t.callerProgramId.length = 32
  spl : TransferInputsGeneral t tp esc tm sink au tot
    (t.readU8 (cfg.dataPtr + RewOff.targetDecimals))
  pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey t cfg.keyPtr)
      (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) t.callerProgramId = pubkeyToBytes (accKey t au)
  off : ConcreteIsOffCurvePda (accKey t au)
  sinkCursor : AccountView.nextCursor tp t = .ok sink t
  sinkNonDup : (t.readU8 sink == ABI.nonDupMarker) = true
  sinkKey : decide (readPubkey t sink.keyPtr = readPubkey t (cfg.dataPtr + RewOff.burnSinkTok)) =
    true
  escNeSink : (!decide (readPubkey t esc.keyPtr = readPubkey t sink.keyPtr)) = true
  roomAfter : ∀ z w : SvmState, StackRoom z 457 →
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) → TailMeta t z →
    CPI.tokenTransferCheckedSigned tp esc tm sink au tot
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) TAG_REW_AUTH (cfg.keyPtr)
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () w →
    StackRoom w 8

/-- Inputs of the settle tail at its entry state. The burn arm is quantified over
framed states because no generic burn-CPI certificate exists, the sink arm is the
`SinkIn` contract above. -/
structure SettleIn (t : SvmState) (n : UInt64) (cfg ep esc tm tp au sink : AccountView) : Prop where
  activePos : 0 < (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey t ep.keyPtr =
      readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  settled0 : t.readU8 (ep.dataPtr + EpochOff.settled) = 0
  slotGe : (t.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ t.slot.toNat
  escKey : decide (readPubkey t esc.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetEscrow)) =
    true
  tmKey : decide (readPubkey t tm.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey t tp.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetTokProg)) =
    true
  room : StackRoom t 520
  align : t.stackSp.toNat % 8 = 0
  virt3 : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
    ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) < 2 ^ 64
  pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  burn : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0 →
    ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) → TailMeta t z →
      ∃ w, tokenBurnSigned tp esc tm au (t.readU64 (ep.dataPtr + EpochOff.totalBids)) cfg.keyPtr
            (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () w ∧
          StackRoom w 8 ∧ TailMeta z w ∧
          (∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨
            Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) → w.mem x = z.mem x)
  sink : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0 →
    SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) ∧ n ≥ 7

/-- The second half of the settle tail: rollover subtraction, reserve-rate update, the
settled-flag and counter stores, and the settle log, exactly as compiled. -/
def settleTail2 (cfg ep : AccountView) (epId qPot tot virt qp : UInt64) : SolanaM Unit := do
  let rollover ← checkedSub64 qPot qp Err.arithmeticOverflow
  let prevRate ← loadU64 cfg.dataPtr RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot tot virt
  storeU8 ep.dataPtr EpochOff.settled 1
  storeU64 ep.dataPtr EpochOff.quotePaid qp
  storeU64 cfg.dataPtr RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) qp
  let newTotQ := RewardModule.satAdd64 (← loadU64 cfg.dataPtr RewOff.totalQuoteSpent) qp
  let newTotB := RewardModule.satAdd64 (← loadU64 cfg.dataPtr RewOff.totalTargetBurned) tot
  storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
  storeU64 cfg.dataPtr RewOff.pendingClaims newPend
  storeU64 cfg.dataPtr RewOff.totalQuoteSpent newTotQ
  storeU64 cfg.dataPtr RewOff.totalTargetBurned newTotB
  storeU64 cfg.dataPtr RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId qp tot nextRate

/-- The sink-burn remainder of the settle midsection plus the second half:
the permissionless sink guards, the checked transfer, then the exact stores. -/
def settleSinkProg (n : UInt64) (cfg ep esc tm tp au _sink : AccountView)
    (epId qPot tot virt qp : UInt64) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let burnSinkTok ← AccountView.nextCursor tp
  RewardModule.requireNonDup burnSinkTok
  SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cfg.dataPtr + RewOff.burnSinkTok))
    RErr.sinkMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
    PErr.aliasedAccounts
  let tDec ← loadU8 cfg.dataPtr RewOff.targetDecimals
  CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au tot tDec TAG_REW_AUTH
    (AccountView.keyPtr cfg) bump
  settleTail2 cfg ep epId qPot tot virt qp




/-- The exact nested store sequence of the settle tail's second half. -/
def settleWrites (cfg ep : AccountView) (t z1 : SvmState) (qPot qp tot r : UInt64) : SvmState :=
  (((((((z1.writeU8 (ep.dataPtr + EpochOff.settled) 1).writeU64
    (ep.dataPtr + EpochOff.quotePaid) qp).writeU64
    (cfg.dataPtr + RewOff.activeQuote) 0).writeU64
    (cfg.dataPtr + RewOff.rolloverQuote)
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp))).writeU64
    (cfg.dataPtr + RewOff.pendingClaims)
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp)).writeU64
    (cfg.dataPtr + RewOff.totalQuoteSpent)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp)).writeU64
    (cfg.dataPtr + RewOff.totalTargetBurned)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot)).writeU64
    (cfg.dataPtr + RewOff.reserveRateE6) r

/-- Serialized address facts for the seven settle accounts, proved once in a
minimal context so each consumer proof keeps its own heartbeat budget. -/
structure SettleDp (cfg ep au esc tm tp sink : AccountView) : Prop where
  dEp : ep.dataPtr.toNat = ep.toNat + 88
  dCfg : cfg.dataPtr.toNat = cfg.toNat + 88
  dEsc : esc.dataPtr.toNat = esc.toNat + 88
  dTm : tm.dataPtr.toNat = tm.toNat + 88
  dTp : tp.dataPtr.toNat = tp.toNat + 88
  dSink : sink.dataPtr.toNat = sink.toNat + 88
  dAu : au.dataPtr.toNat = au.toNat + 88
  dAct : (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.toNat + 88 + RewOff.activeQuote.toNat
  dEpAcc : (cfg.dataPtr + RewOff.activeEpochAcc).toNat = cfg.toNat + 88 + RewOff.activeEpochAcc.toNat
  dSet : (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + EpochOff.settled.toNat
  dEnd : (ep.dataPtr + EpochOff.endSlot).toNat = ep.toNat + 88 + EpochOff.endSlot.toNat
  dPot : (ep.dataPtr + EpochOff.quotePot).toNat = ep.toNat + 88 + EpochOff.quotePot.toNat
  dVirt : (ep.dataPtr + EpochOff.virtBids).toNat = ep.toNat + 88 + EpochOff.virtBids.toNat
  dTot : (ep.dataPtr + EpochOff.totalBids).toNat = ep.toNat + 88 + EpochOff.totalBids.toNat
  dEpId : (ep.dataPtr + EpochOff.epochId).toNat = ep.toNat + 88 + EpochOff.epochId.toNat
  dBump : (cfg.dataPtr + RewOff.pdaBump).toNat = cfg.toNat + 88 + RewOff.pdaBump.toNat
  dBurn : (cfg.dataPtr + RewOff.burnMode).toNat = cfg.toNat + 88 + RewOff.burnMode.toNat
  dEscPk : (cfg.dataPtr + RewOff.targetEscrow).toNat = cfg.toNat + 88 + RewOff.targetEscrow.toNat
  dMintPk : (cfg.dataPtr + RewOff.targetMint).toNat = cfg.toNat + 88 + RewOff.targetMint.toNat
  dTokPk : (cfg.dataPtr + RewOff.targetTokProg).toNat = cfg.toNat + 88 + RewOff.targetTokProg.toNat
  dSinkPk : (cfg.dataPtr + RewOff.burnSinkTok).toNat = cfg.toNat + 88 + RewOff.burnSinkTok.toNat
  dDec : (cfg.dataPtr + RewOff.targetDecimals).toNat = cfg.toNat + 88 + RewOff.targetDecimals.toNat
  dEsc64 : (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat = esc.toNat + 88 + SPL_TOKEN_AMOUNT_OFF.toNat
  dEscB : (esc.dataPtr + 64).toNat = esc.toNat + 88 + (64 : UInt64).toNat
  dSinkB : (sink.dataPtr + 64).toNat = sink.toNat + 88 + (64 : UInt64).toNat
  dQp : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + EpochOff.quotePaid.toNat
  dCQ : (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.toNat + 88 + EpochOff.claimedQuote.toNat
  dCB : (ep.dataPtr + EpochOff.claimedBids).toNat = ep.toNat + 88 + EpochOff.claimedBids.toNat
  dRate : (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.toNat + 88 + RewOff.reserveRateE6.toNat
  dRoll : (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 88 + RewOff.rolloverQuote.toNat
  dPend : (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 88 + RewOff.pendingClaims.toNat
  dTotQ : (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.toNat + 88 + RewOff.totalQuoteSpent.toNat
  dTotB : (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.toNat + 88 + RewOff.totalTargetBurned.toNat
  kCfg : cfg.keyPtr.toNat = cfg.toNat + 8
  kEp : ep.keyPtr.toNat = ep.toNat + 8
  kEsc : esc.keyPtr.toNat = esc.toNat + 8
  kTm : tm.keyPtr.toNat = tm.toNat + 8
  kTp : tp.keyPtr.toNat = tp.toNat + 8
  kSink : sink.keyPtr.toNat = sink.toNat + 8
  kAu : au.keyPtr.toNat = au.toNat + 8

/-- Chunk of the settle address facts: dEp onward. -/
theorem settleDpNat (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    ep.dataPtr.toNat = ep.toNat + 88 ∧
      cfg.dataPtr.toNat = cfg.toNat + 88 ∧
      esc.dataPtr.toNat = esc.toNat + 88 ∧
      tm.dataPtr.toNat = tm.toNat + 88 ∧
      tp.dataPtr.toNat = tp.toNat + 88 ∧
      sink.dataPtr.toNat = sink.toNat + 88 ∧
      au.dataPtr.toNat = au.toNat + 88 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dEp : ep.dataPtr.toNat = ep.toNat + 88 := dp_nat ep (by omega)
  have dCfg : cfg.dataPtr.toNat = cfg.toNat + 88 := dp_nat cfg (by omega)
  have dEsc : esc.dataPtr.toNat = esc.toNat + 88 := dp_nat esc (by omega)
  have dTm : tm.dataPtr.toNat = tm.toNat + 88 := dp_nat tm (by omega)
  have dTp : tp.dataPtr.toNat = tp.toNat + 88 := dp_nat tp (by omega)
  have dSink : sink.dataPtr.toNat = sink.toNat + 88 := dp_nat sink (by omega)
  have dAu : au.dataPtr.toNat = au.toNat + 88 := dp_nat au (by omega)
  exact ⟨dEp, dCfg, dEsc, dTm, dTp, dSink, dAu⟩

/-- Chunk of the settle address facts: dAct onward. -/
theorem settleDpCfgA (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.toNat + 88 + RewOff.activeQuote.toNat ∧
      (cfg.dataPtr + RewOff.activeEpochAcc).toNat = cfg.toNat + 88 + RewOff.activeEpochAcc.toNat ∧
      (cfg.dataPtr + RewOff.pdaBump).toNat = cfg.toNat + 88 + RewOff.pdaBump.toNat ∧
      (cfg.dataPtr + RewOff.burnMode).toNat = cfg.toNat + 88 + RewOff.burnMode.toNat ∧
      (cfg.dataPtr + RewOff.targetEscrow).toNat = cfg.toNat + 88 + RewOff.targetEscrow.toNat ∧
      (cfg.dataPtr + RewOff.targetMint).toNat = cfg.toNat + 88 + RewOff.targetMint.toNat ∧
      (cfg.dataPtr + RewOff.targetTokProg).toNat = cfg.toNat + 88 + RewOff.targetTokProg.toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cactiveQuote : RewOff.activeQuote.toNat = 360 := rfl
  have cactiveEpochAcc : RewOff.activeEpochAcc.toNat = 296 := rfl
  have cpdaBump : RewOff.pdaBump.toNat = 4 := rfl
  have cburnMode : RewOff.burnMode.toNat = 5 := rfl
  have ctargetEscrow : RewOff.targetEscrow.toNat = 200 := rfl
  have ctargetMint : RewOff.targetMint.toNat = 168 := rfl
  have ctargetTokProg : RewOff.targetTokProg.toNat = 232 := rfl
  have dAct :
      (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.toNat + 88 + RewOff.activeQuote.toNat :=
    dp_add cfg RewOff.activeQuote (by omega)
  have dEpAcc :
      (cfg.dataPtr + RewOff.activeEpochAcc).toNat = cfg.toNat + 88 + RewOff.activeEpochAcc.toNat :=
    dp_add cfg RewOff.activeEpochAcc (by omega)
  have dBump :
      (cfg.dataPtr + RewOff.pdaBump).toNat = cfg.toNat + 88 + RewOff.pdaBump.toNat :=
    dp_add cfg RewOff.pdaBump (by omega)
  have dBurn :
      (cfg.dataPtr + RewOff.burnMode).toNat = cfg.toNat + 88 + RewOff.burnMode.toNat :=
    dp_add cfg RewOff.burnMode (by omega)
  have dEscPk :
      (cfg.dataPtr + RewOff.targetEscrow).toNat = cfg.toNat + 88 + RewOff.targetEscrow.toNat :=
    dp_add cfg RewOff.targetEscrow (by omega)
  have dMintPk :
      (cfg.dataPtr + RewOff.targetMint).toNat = cfg.toNat + 88 + RewOff.targetMint.toNat :=
    dp_add cfg RewOff.targetMint (by omega)
  have dTokPk :
      (cfg.dataPtr + RewOff.targetTokProg).toNat = cfg.toNat + 88 + RewOff.targetTokProg.toNat :=
    dp_add cfg RewOff.targetTokProg (by omega)
  exact ⟨dAct, dEpAcc, dBump, dBurn, dEscPk, dMintPk, dTokPk⟩

/-- Chunk of the settle address facts: dSinkPk onward. -/
theorem settleDpCfgB (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    (cfg.dataPtr + RewOff.burnSinkTok).toNat = cfg.toNat + 88 + RewOff.burnSinkTok.toNat ∧
      (cfg.dataPtr + RewOff.targetDecimals).toNat = cfg.toNat + 88 + RewOff.targetDecimals.toNat ∧
      (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.toNat + 88 + RewOff.reserveRateE6.toNat ∧
      (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 88 + RewOff.rolloverQuote.toNat ∧
      (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 88 + RewOff.pendingClaims.toNat ∧
      (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.toNat + 88 + RewOff.totalQuoteSpent.toNat ∧
      (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.toNat + 88 + RewOff.totalTargetBurned.toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cburnSinkTok : RewOff.burnSinkTok.toNat = 264 := rfl
  have ctargetDecimals : RewOff.targetDecimals.toNat = 7 := rfl
  have creserveRateE6 : RewOff.reserveRateE6.toNat = 344 := rfl
  have crolloverQuote : RewOff.rolloverQuote.toNat = 368 := rfl
  have cpendingClaims : RewOff.pendingClaims.toNat = 376 := rfl
  have ctotalQuoteSpent : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have ctotalTargetBurned : RewOff.totalTargetBurned.toNat = 392 := rfl
  have dSinkPk :
      (cfg.dataPtr + RewOff.burnSinkTok).toNat = cfg.toNat + 88 + RewOff.burnSinkTok.toNat :=
    dp_add cfg RewOff.burnSinkTok (by omega)
  have dDec :
      (cfg.dataPtr + RewOff.targetDecimals).toNat = cfg.toNat + 88 + RewOff.targetDecimals.toNat :=
    dp_add cfg RewOff.targetDecimals (by omega)
  have dRate :
      (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.toNat + 88 + RewOff.reserveRateE6.toNat :=
    dp_add cfg RewOff.reserveRateE6 (by omega)
  have dRoll :
      (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 88 + RewOff.rolloverQuote.toNat :=
    dp_add cfg RewOff.rolloverQuote (by omega)
  have dPend :
      (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 88 + RewOff.pendingClaims.toNat :=
    dp_add cfg RewOff.pendingClaims (by omega)
  have dTotQ :
      (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.toNat + 88 + RewOff.totalQuoteSpent.toNat :=
    dp_add cfg RewOff.totalQuoteSpent (by omega)
  have dTotB :
      (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.toNat + 88 + RewOff.totalTargetBurned.toNat :=
    dp_add cfg RewOff.totalTargetBurned (by omega)
  exact ⟨dSinkPk, dDec, dRate, dRoll, dPend, dTotQ, dTotB⟩

/-- Chunk of the settle address facts: dSet onward. -/
theorem settleDpEp (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + EpochOff.settled.toNat ∧
      (ep.dataPtr + EpochOff.endSlot).toNat = ep.toNat + 88 + EpochOff.endSlot.toNat ∧
      (ep.dataPtr + EpochOff.quotePot).toNat = ep.toNat + 88 + EpochOff.quotePot.toNat ∧
      (ep.dataPtr + EpochOff.virtBids).toNat = ep.toNat + 88 + EpochOff.virtBids.toNat ∧
      (ep.dataPtr + EpochOff.totalBids).toNat = ep.toNat + 88 + EpochOff.totalBids.toNat ∧
      (ep.dataPtr + EpochOff.epochId).toNat = ep.toNat + 88 + EpochOff.epochId.toNat ∧
      (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + EpochOff.quotePaid.toNat ∧
      (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.toNat + 88 + EpochOff.claimedQuote.toNat ∧
      (ep.dataPtr + EpochOff.claimedBids).toNat = ep.toNat + 88 + EpochOff.claimedBids.toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have csettled : EpochOff.settled.toNat = 4 := rfl
  have cendSlot : EpochOff.endSlot.toNat = 88 := rfl
  have cquotePot : EpochOff.quotePot.toNat = 48 := rfl
  have cvirtBids : EpochOff.virtBids.toNat = 56 := rfl
  have ctotalBids : EpochOff.totalBids.toNat = 64 := rfl
  have cepochId : EpochOff.epochId.toNat = 40 := rfl
  have cquotePaid : EpochOff.quotePaid.toNat = 72 := rfl
  have cclaimedQuote : EpochOff.claimedQuote.toNat = 96 := rfl
  have cclaimedBids : EpochOff.claimedBids.toNat = 104 := rfl
  have dSet :
      (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + EpochOff.settled.toNat :=
    dp_add ep EpochOff.settled (by omega)
  have dEnd :
      (ep.dataPtr + EpochOff.endSlot).toNat = ep.toNat + 88 + EpochOff.endSlot.toNat :=
    dp_add ep EpochOff.endSlot (by omega)
  have dPot :
      (ep.dataPtr + EpochOff.quotePot).toNat = ep.toNat + 88 + EpochOff.quotePot.toNat :=
    dp_add ep EpochOff.quotePot (by omega)
  have dVirt :
      (ep.dataPtr + EpochOff.virtBids).toNat = ep.toNat + 88 + EpochOff.virtBids.toNat :=
    dp_add ep EpochOff.virtBids (by omega)
  have dTot :
      (ep.dataPtr + EpochOff.totalBids).toNat = ep.toNat + 88 + EpochOff.totalBids.toNat :=
    dp_add ep EpochOff.totalBids (by omega)
  have dEpId :
      (ep.dataPtr + EpochOff.epochId).toNat = ep.toNat + 88 + EpochOff.epochId.toNat :=
    dp_add ep EpochOff.epochId (by omega)
  have dQp :
      (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + EpochOff.quotePaid.toNat :=
    dp_add ep EpochOff.quotePaid (by omega)
  have dCQ :
      (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.toNat + 88 + EpochOff.claimedQuote.toNat :=
    dp_add ep EpochOff.claimedQuote (by omega)
  have dCB :
      (ep.dataPtr + EpochOff.claimedBids).toNat = ep.toNat + 88 + EpochOff.claimedBids.toNat :=
    dp_add ep EpochOff.claimedBids (by omega)
  exact ⟨dSet, dEnd, dPot, dVirt, dTot, dEpId, dQp, dCQ, dCB⟩

/-- Chunk of the settle address facts: dEsc64 onward. -/
theorem settleDpTok (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat = esc.toNat + 88 + SPL_TOKEN_AMOUNT_OFF.toNat ∧
      (esc.dataPtr + 64).toNat = esc.toNat + 88 + (64 : UInt64).toNat ∧
      (sink.dataPtr + 64).toNat = sink.toNat + 88 + (64 : UInt64).toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSPL_TOKEN_AMOUNT_OFF : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have dEsc64 :
      (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat = esc.toNat + 88 + SPL_TOKEN_AMOUNT_OFF.toNat :=
    dp_add esc SPL_TOKEN_AMOUNT_OFF (by omega)
  have dEscB : (esc.dataPtr + 64).toNat = esc.toNat + 88 + (64 : UInt64).toNat := dp_add esc 64 (by omega)
  have dSinkB : (sink.dataPtr + 64).toNat = sink.toNat + 88 + (64 : UInt64).toNat := dp_add sink 64 (by omega)
  exact ⟨dEsc64, dEscB, dSinkB⟩

/-- Chunk of the settle address facts: kCfg onward. -/
theorem settleKeyFacts (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    cfg.keyPtr.toNat = cfg.toNat + 8 ∧
      ep.keyPtr.toNat = ep.toNat + 8 ∧
      esc.keyPtr.toNat = esc.toNat + 8 ∧
      tm.keyPtr.toNat = tm.toNat + 8 ∧
      tp.keyPtr.toNat = tp.toNat + 8 ∧
      sink.keyPtr.toNat = sink.toNat + 8 ∧
      au.keyPtr.toNat = au.toNat + 8 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have h8acc : ABI.accKeyOffset.toNat = 8 := rfl
  have kCfg : cfg.keyPtr.toNat = cfg.toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8acc]
  have kEp : ep.keyPtr.toNat = ep.toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8acc]
  have kEsc : esc.keyPtr.toNat = esc.toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8acc]
  have kTm : tm.keyPtr.toNat = tm.toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8acc]
  have kTp : tp.keyPtr.toNat = tp.toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8acc]
  have kSink : sink.keyPtr.toNat = sink.toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8acc]
  have kAu : au.keyPtr.toNat = au.toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8acc]
  exact ⟨kCfg, kEp, kEsc, kTm, kTp, kSink, kAu⟩

/-- All serialized address facts of the settle geometry, assembled from chunks. -/
theorem settleDpFacts (cfg ep au esc tm tp sink : AccountView) (G : GeoS cfg ep au esc tm tp sink) :
    SettleDp cfg ep au esc tm tp sink := by
  obtain ⟨dEp, dCfg, dEsc, dTm, dTp, dSink, dAu⟩ :=
    settleDpNat cfg ep au esc tm tp sink G
  obtain ⟨dAct, dEpAcc, dBump, dBurn, dEscPk, dMintPk, dTokPk⟩ :=
    settleDpCfgA cfg ep au esc tm tp sink G
  obtain ⟨dSinkPk, dDec, dRate, dRoll, dPend, dTotQ, dTotB⟩ :=
    settleDpCfgB cfg ep au esc tm tp sink G
  obtain ⟨dSet, dEnd, dPot, dVirt, dTot, dEpId, dQp, dCQ, dCB⟩ :=
    settleDpEp cfg ep au esc tm tp sink G
  obtain ⟨dEsc64, dEscB, dSinkB⟩ :=
    settleDpTok cfg ep au esc tm tp sink G
  obtain ⟨kCfg, kEp, kEsc, kTm, kTp, kSink, kAu⟩ :=
    settleKeyFacts cfg ep au esc tm tp sink G
  exact ⟨dEp, dCfg, dEsc, dTm, dTp, dSink, dAu, dAct,
    dEpAcc, dSet, dEnd, dPot, dVirt, dTot, dEpId, dBump,
    dBurn, dEscPk, dMintPk, dTokPk, dSinkPk, dDec, dEsc64, dEscB,
    dSinkB, dQp, dCQ, dCB, dRate, dRoll, dPend, dTotQ,
    dTotB, kCfg, kEp, kEsc, kTm, kTp, kSink, kAu⟩

/-- Component 1 of `settlePost_of_writes`. -/
theorem settlePostSettled (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU8 (ep.dataPtr + EpochOff.settled) = 1 := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  rw [readU8_eq_of_mem_agree (fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _
      (by omega) (by
        unfold inSpanNat at hx
        omega)),
    readU8_eq_of_mem_agree (fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _
      (by omega) (by
        unfold inSpanNat at hx
        omega)),
    readU8_eq_of_mem_agree (fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _
      (by omega) (by
        unfold inSpanNat at hx
        omega)),
    readU8_eq_of_mem_agree (fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _
      (by omega) (by
        unfold inSpanNat at hx
        omega)),
    readU8_eq_of_mem_agree (fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _
      (by omega) (by
        unfold inSpanNat at hx
        omega)),
    readU8_eq_of_mem_agree (fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _
      (by omega) (by
        unfold inSpanNat at hx
        omega)),
    readU8_eq_of_mem_agree (fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _
      (by omega) (by
        unfold inSpanNat at hx
        omega)),
    readU8_writeU8_same]

/-- Component 2 of `settlePost_of_writes`. -/
theorem settlePostQuotePaid (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat =
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_same']
  exact hqp

/-- Component 3 of `settlePost_of_writes`. -/
theorem settlePostActive (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat = 0 := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_same']
  rfl

/-- Component 4 of `settlePost_of_writes`. -/
theorem settlePostRollover (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hRollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot - qp).toNat < 2 ^ 64) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_same', u64_add_toNat_noWrap hRollFit, u64_sub_toNat_noWrap hLe,
    hQN, hqp]

/-- Component 5 of `settlePost_of_writes`. -/
theorem settlePostPending (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_same', u64_add_toNat_noWrap pendFit, hqp]

/-- Component 6 of `settlePost_of_writes`. -/
theorem settlePostTotQ (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_same', satAdd64_toNat, hqp]

/-- Component 7 of `settlePost_of_writes`. -/
theorem settlePostTotB (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_same', satAdd64_toNat, hTN]

/-- Component 8 of `settlePost_of_writes`. -/
theorem settlePostRate (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot virt r : UInt64)
    (hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hVN : virt.toNat = (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hrNat : r.toNat = nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      qPot.toNat tot.toNat virt.toNat) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat =
    nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  rw [readU64_writeU64_same', hrNat, hQN, hTN, hVN]

/-- Component 9 of `settlePost_of_writes`. -/
theorem settlePostClaimedQ (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot _virt r : UInt64)
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + EpochOff.claimedQuote) =
    t.readU64 (ep.dataPtr + EpochOff.claimedQuote) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  have h8eq : (z1.writeU8 (ep.dataPtr + EpochOff.settled) 1).readU64
      (ep.dataPtr + EpochOff.claimedQuote) =
      z1.readU64 (ep.dataPtr + EpochOff.claimedQuote) :=
    readU64_eq_of_mem_agree (by omega) fun x hx =>
      mem_writeU8_outside _ _ _ _ (by
        unfold inSpanNat at hx
        unfold inSpan
        omega)
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    h8eq]
  exact hFrW1.rd64 _ (by omega) (by
    intro x hx h
    rcases h with h | h
    · exact hWep x (by unfold Sp at hx ⊢
                       omega) h
    · unfold Sp at hx
      omega)

/-- Component 10 of `settlePost_of_writes`. -/
theorem settlePostClaimedB (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot _virt r : UInt64)
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + EpochOff.claimedBids) =
    t.readU64 (ep.dataPtr + EpochOff.claimedBids) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  have h8eq : (z1.writeU8 (ep.dataPtr + EpochOff.settled) 1).readU64
      (ep.dataPtr + EpochOff.claimedBids) =
      z1.readU64 (ep.dataPtr + EpochOff.claimedBids) :=
    readU64_eq_of_mem_agree (by omega) fun x hx =>
      mem_writeU8_outside _ _ _ _ (by
        unfold inSpanNat at hx
        unfold inSpan
        omega)
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega),
    h8eq]
  exact hFrW1.rd64 _ (by omega) (by
    intro x hx h
    rcases h with h | h
    · exact hWep x (by unfold Sp at hx ⊢
                       omega) h
    · unfold Sp at hx
      omega)

/-- Component 11 of `settlePost_of_writes`. -/
theorem settlePostFrame (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hFrFin : ∀ x, ¬ Wsettle cfg ep esc tm sink x →
      (settleWrites cfg ep t z1 qPot qp tot r).mem x = t.mem x) :
    ∀ x, ¬ Wsettle cfg ep esc tm sink x → (settleWrites cfg ep t z1 qPot qp tot r).mem x = t.mem x := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  unfold settleWrites
  exact hFrFin

/-- The exact `SettlePost` holds at the explicit settle store sequence. -/
theorem settlePost_of_writes (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot virt r : UInt64)
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hVN : virt.toNat = (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hrNat : r.toNat = nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      qPot.toNat tot.toNat virt.toNat)
    (hRollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot - qp).toNat < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64)
    (hFrFin : ∀ x, ¬ Wsettle cfg ep esc tm sink x →
      (settleWrites cfg ep t z1 qPot qp tot r).mem x = t.mem x) :
    SettlePost cfg ep esc tm sink t (settleWrites cfg ep t z1 qPot qp tot r) := by
  exact ⟨settlePostSettled cfg ep esc tm tp au sink G t z1 qPot qp tot virt r,
    settlePostQuotePaid cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hqp,
    settlePostActive cfg ep esc tm tp au sink G t z1 qPot qp tot virt r,
    settlePostRollover cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hLe hqp hQN hRollFit,
    settlePostPending cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hqp pendFit,
    settlePostTotQ cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hqp,
    settlePostTotB cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hTN,
    settlePostRate cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hQN hTN hVN hrNat,
    settlePostClaimedQ cfg ep esc tm tp au sink G t z1 W qPot qp tot virt r hFrW1 hWep,
    settlePostClaimedB cfg ep esc tm tp au sink G t z1 W qPot qp tot virt r hFrW1 hWep,
    settlePostFrame cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hFrFin⟩

/-- The explicit nested store sequence equals the generalized final state. -/
theorem settleWrites_eq {cfg ep : AccountView} {t z1 z2 z3 z4 z5 z6 z7 z8 z9 : SvmState}
    {qPot qp tot r : UInt64}
    (hz2 : z1.writeU8 (ep.dataPtr + EpochOff.settled) 1 = z2)
    (hz3 : z2.writeU64 (ep.dataPtr + EpochOff.quotePaid) qp = z3)
    (hz4 : z3.writeU64 (cfg.dataPtr + RewOff.activeQuote) 0 = z4)
    (hz5 : z4.writeU64 (cfg.dataPtr + RewOff.rolloverQuote)
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp)) = z5)
    (hz6 : z5.writeU64 (cfg.dataPtr + RewOff.pendingClaims)
      (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp) = z6)
    (hz7 : z6.writeU64 (cfg.dataPtr + RewOff.totalQuoteSpent)
      (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp) = z7)
    (hz8 : z7.writeU64 (cfg.dataPtr + RewOff.totalTargetBurned)
      (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot) = z8)
    (hz9 : z8.writeU64 (cfg.dataPtr + RewOff.reserveRateE6) r = z9) :
    settleWrites cfg ep t z1 qPot qp tot r = z9 := by
  simp only [settleWrites, ← hz9, ← hz8, ← hz7, ← hz6, ← hz5, ← hz4, ← hz3, ← hz2]

/-- After the first three settle stores, the four cfg counters the remaining
stores read still hold their entry values. -/
theorem settleRdFacts {cfg ep au esc tm tp sink : AccountView} {t z4 : SvmState} {W : Ptr → Prop}
    (G : GeoS cfg ep au esc tm tp sink)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (I3 : FrW t z4 (fun x => ((((W x ∨ x.toNat < STACK_MEM_HI.toNat) ∨
      Sp (ep.dataPtr + EpochOff.settled) 1 x) ∨
      Sp (ep.dataPtr + EpochOff.quotePaid) 8 x) ∨
      Sp (cfg.dataPtr + RewOff.activeQuote) 8 x))) :
    z4.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
        t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) ∧
      z4.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
        t.readU64 (cfg.dataPtr + RewOff.pendingClaims) ∧
      z4.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) =
        t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) ∧
      z4.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) =
        t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  have hRdRoll :
      z4.readU64
      (cfg.dataPtr + RewOff.rolloverQuote) =
      t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) :=
    I3.rd64 _ (by omega) (by
      intro x hx hWx
      rcases hWx with ((((h | h) | h) | h) | h)
      · exact hWcfg x (by unfold Sp at hx ⊢
                          omega) h
      · unfold Sp at hx
        omega
      · unfold Sp at hx h
        omega
      · unfold Sp at hx h
        omega
      · unfold Sp at hx h
        omega)
  have hRdPend :
      z4.readU64
      (cfg.dataPtr + RewOff.pendingClaims) =
      t.readU64 (cfg.dataPtr + RewOff.pendingClaims) :=
    I3.rd64 _ (by omega) (by
      intro x hx hWx
      rcases hWx with ((((h | h) | h) | h) | h)
      · exact hWcfg x (by unfold Sp at hx ⊢
                          omega) h
      · unfold Sp at hx
        omega
      · unfold Sp at hx h
        omega
      · unfold Sp at hx h
        omega
      · unfold Sp at hx h
        omega)
  have hRdTotQ :
      z4.readU64
      (cfg.dataPtr + RewOff.totalQuoteSpent) =
      t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) :=
    I3.rd64 _ (by omega) (by
      intro x hx hWx
      rcases hWx with ((((h | h) | h) | h) | h)
      · exact hWcfg x (by unfold Sp at hx ⊢
                          omega) h
      · unfold Sp at hx
        omega
      · unfold Sp at hx h
        omega
      · unfold Sp at hx h
        omega
      · unfold Sp at hx h
        omega)
  have hRdTotB :
      z4.readU64
      (cfg.dataPtr + RewOff.totalTargetBurned) =
      t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) :=
    I3.rd64 _ (by omega) (by
      intro x hx hWx
      rcases hWx with ((((h | h) | h) | h) | h)
      · exact hWcfg x (by unfold Sp at hx ⊢
                          omega) h
      · unfold Sp at hx
        omega
      · unfold Sp at hx h
        omega
      · unfold Sp at hx h
        omega
      · unfold Sp at hx h
        omega)
  exact ⟨hRdRoll, hRdPend, hRdTotQ, hRdTotB⟩

/-- The eight settle stores touch only the settle write footprint: outside
`Wsettle` the final state agrees with the entry state. -/
theorem settleFinalFrame {cfg ep au esc tm tp sink : AccountView} {t z9 : SvmState} {W : Ptr → Prop}
    (G : GeoS cfg ep au esc tm tp sink)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (I8 : FrW t z9 (fun x => (((((((((W x ∨ x.toNat < STACK_MEM_HI.toNat)
      ∨ Sp (ep.dataPtr + EpochOff.settled) 1 x)
      ∨ Sp (ep.dataPtr + EpochOff.quotePaid) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.activeQuote) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.totalQuoteSpent) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.totalTargetBurned) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.reserveRateE6) 8 x))) :
    ∀ x, ¬ Wsettle cfg ep esc tm sink x → z9.mem x = t.mem x := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  intro x hx
  refine I8.mono (fun x hx => ?_) x hx
  rcases hx with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hWsub x h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl (by
      unfold Sp at h ⊢
      omega)))
  · exact Or.inr (Or.inr (Or.inl (by
      unfold Sp at h ⊢
      omega)))
  · exact Or.inr (Or.inl (by
      unfold Sp at h ⊢
      omega))
  · exact Or.inr (Or.inl (by
      unfold Sp at h ⊢
      omega))
  · exact Or.inr (Or.inl (by
      unfold Sp at h ⊢
      omega))
  · exact Or.inr (Or.inl (by
      unfold Sp at h ⊢
      omega))
  · exact Or.inr (Or.inl (by
      unfold Sp at h ⊢
      omega))
  · exact Or.inr (Or.inl (by
      unfold Sp at h ⊢
      omega))

/-- The second half of the settle tail runs to the explicit `settleWrites` state
with the exact reserve-rate value and frame. -/
theorem settleTail2_run (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (_hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      ∃ r z1, u = { settleWrites cfg ep t z1 qPot qp tot r with
        logs := (settleWrites cfg ep t z1 qPot qp tot r).logs ++
          [s!"{EVT_SETTLE_EPOCH} {epId} {qp} {tot} {r}"] } ∧
        r.toNat = nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
          qPot.toNat tot.toNat virt.toNat ∧
        FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat) ∧
        (∀ x, ¬ Wsettle cfg ep esc tm sink x → u.mem x = t.mem x) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have cCQ : EpochOff.claimedQuote.toNat = 96 := rfl
  have cCB : EpochOff.claimedBids.toNat = 104 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dCQ := hdp.dCQ
  have dCB := hdp.dCB
  have dRate := hdp.dRate
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  have hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat :=
    congrArg UInt64.toNat hQp
  have hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat :=
    congrArg UInt64.toNat hTot
  have hVN : virt.toNat = (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat :=
    congrArg UInt64.toNat hVirt
  have hRollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot - qp).toNat < 2 ^ 64 := by
    rw [u64_sub_toNat_noWrap hLe]
    exact rollFit
  have hRdPrev : z.readU64 (cfg.dataPtr + RewOff.reserveRateE6) =
      t.readU64 (cfg.dataPtr + RewOff.reserveRateE6) := by
    apply hFr.rd64
    · omega
    · intro x hx hWx
      have hsp : Sp cfg.dataPtr 400 x := by
        unfold Sp at hx ⊢
        omega
      exact hWcfg x hsp hWx
  refine seq_sub hLe ?_
  refine seq_ld rfl ?_
  rw [hRdPrev]
  refine seq_nextRate room8 hVirt3 ?_
  intro r z1 hFr1 _hMeta1 hrNat
  have hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat) := by
    intro x hx
    have hxW : ¬ W x := fun h => hx (Or.inl h)
    have hxS : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inr h)
    exact (hFr1.2 x fun h => h.elim hxS id).trans (hFr x hxW)
  refine seq_w8 ?_
  generalize hz2 : z1.writeU8 (ep.dataPtr + EpochOff.settled) 1 = z2
  have I1 := hFrW1.w8 (ep.dataPtr + EpochOff.settled) 1 fun _ hx => Or.inr hx
  rw [hz2] at I1
  refine seq_w64 ?_
  generalize hz3 : z2.writeU64 (ep.dataPtr + EpochOff.quotePaid) qp = z3
  have I2 := I1.w64 (ep.dataPtr + EpochOff.quotePaid) qp (by omega) fun _ hx => Or.inr hx
  rw [hz3] at I2
  refine seq_w64 ?_
  generalize hz4 : z3.writeU64 (cfg.dataPtr + RewOff.activeQuote) 0 = z4
  have I3 := I2.w64 (cfg.dataPtr + RewOff.activeQuote) 0 (by omega) fun _ hx => Or.inr hx
  rw [hz4] at I3
  obtain ⟨hRdRoll, hRdPend, hRdTotQ, hRdTotB⟩ :=
    settleRdFacts ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ hWcfg I3
  refine seq_ld rfl ?_
  rw [hRdRoll]
  refine seq_add hRollFit ?_
  refine seq_ld rfl ?_
  rw [hRdPend]
  refine seq_add pendFit ?_
  refine seq_ld rfl ?_
  rw [hRdTotQ]
  refine seq_ld rfl ?_
  rw [hRdTotB]
  refine seq_w64 ?_
  generalize hz5 : z4.writeU64 (cfg.dataPtr + RewOff.rolloverQuote)
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp)) = z5
  have I4 := I3.w64 (cfg.dataPtr + RewOff.rolloverQuote)
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp)) (by omega)
    fun _ hx => Or.inr hx
  rw [hz5] at I4
  refine seq_w64 ?_
  generalize hz6 : z5.writeU64 (cfg.dataPtr + RewOff.pendingClaims)
      (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp) = z6
  have I5 := I4.w64 (cfg.dataPtr + RewOff.pendingClaims)
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp) (by omega)
    fun _ hx => Or.inr hx
  rw [hz6] at I5
  refine seq_w64 ?_
  generalize hz7 : z6.writeU64 (cfg.dataPtr + RewOff.totalQuoteSpent)
      (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp) = z7
  have I6 := I5.w64 (cfg.dataPtr + RewOff.totalQuoteSpent)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp) (by omega)
    fun _ hx => Or.inr hx
  rw [hz7] at I6
  refine seq_w64 ?_
  generalize hz8 : z7.writeU64 (cfg.dataPtr + RewOff.totalTargetBurned)
      (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot) = z8
  have I7 := I6.w64 (cfg.dataPtr + RewOff.totalTargetBurned)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot) (by omega)
    fun _ hx => Or.inr hx
  rw [hz8] at I7
  refine seq_w64 ?_
  generalize hz9 : z8.writeU64 (cfg.dataPtr + RewOff.reserveRateE6) r = z9
  have I8 := I7.w64 (cfg.dataPtr + RewOff.reserveRateE6) r (by omega)
    fun _ hx => Or.inr hx
  rw [hz9] at I8
  refine ⟨{ z9 with logs := z9.logs ++ [s!"{EVT_SETTLE_EPOCH} {epId} {qp} {tot} {r}"] },
    ?_, r, z1, ?_, hrNat, hFrW1, ?_⟩
  · unfold log64 sysLog64
    rfl
  · simp only [settleWrites, ← hz9, ← hz8, ← hz7, ← hz6, ← hz5, ← hz4, ← hz3, ← hz2]
  · exact settleFinalFrame ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ hWsub I8

/-- The second half of the settle tail succeeds from a framed state whose cfg and epoch
spans are untouched by the frame, producing the exact `SettlePost`. -/
theorem settleTail2_succeeds (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      SettlePost cfg ep esc tm sink t u := by
  obtain ⟨u, hrun, r, z1, rfl, hrNat, hFrW1, hFrFin⟩ :=
    settleTail2_run cfg ep esc tm tp au sink epId qPot tot virt qp t z W G hFr hWsub hWcfg
      room8 hQp hTot hVirt hqp hLe hVirt3 rollFit pendFit
  have hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat :=
    congrArg UInt64.toNat hQp
  have hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat :=
    congrArg UInt64.toNat hTot
  have hVN : virt.toNat = (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat :=
    congrArg UInt64.toNat hVirt
  have hRollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot - qp).toNat < 2 ^ 64 := by
    rw [u64_sub_toNat_noWrap hLe]
    exact rollFit
  exact ⟨_, hrun, (settlePost_of_writes cfg ep esc tm tp au sink G t z1 W qPot qp tot virt r
    hFrW1 hWep hLe hqp hQN hTN hVN hrNat hRollFit pendFit hFrFin).logs⟩

/-- The framed read facts the sink arm guards and transfer consume, extracted
from the sink proof: the cursor reads on `tp`, the sink-token and escrow key
reads, the decimals read, the cfg-key, bump and authority-key reads the signed
transfer needs, the five account-span facts the transfer transport needs, and
the seed-span facts, bundled with the `SinkIn` contract itself. -/
theorem settleSink_loads (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hbN : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) :
    SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) ∧
      (n ≥ 7) ∧
      z2.readU8 tp = t.readU8 tp ∧
      z2.readU64 (tp + ABI.accDataLenOffset) = t.readU64 (tp + ABI.accDataLenOffset) ∧
      z2.readU8 sink = t.readU8 sink ∧
      readPubkey z2 sink.keyPtr = readPubkey t sink.keyPtr ∧
      readPubkey z2 (cfg.dataPtr + RewOff.burnSinkTok) =
        readPubkey t (cfg.dataPtr + RewOff.burnSinkTok) ∧
      readPubkey z2 esc.keyPtr = readPubkey t esc.keyPtr ∧
      z2.readU8 (cfg.dataPtr + RewOff.targetDecimals) =
        t.readU8 (cfg.dataPtr + RewOff.targetDecimals) ∧
      readPubkey z2 cfg.keyPtr = readPubkey t cfg.keyPtr ∧
      z2.readU8 (cfg.dataPtr + RewOff.pdaBump) =
        t.readU8 (cfg.dataPtr + RewOff.pdaBump) ∧
      accKey z2 au = accKey t au ∧
      STACK_MEM_HI.toNat ≤ tp.toNat ∧
      STACK_MEM_HI.toNat ≤ esc.toNat ∧
      STACK_MEM_HI.toNat ≤ tm.toNat ∧
      STACK_MEM_HI.toNat ≤ sink.toNat ∧
      STACK_MEM_HI.toNat ≤ au.toNat ∧
      STACK_MEM_HI.toNat ≤ cfg.keyPtr.toNat ∧
      cfg.keyPtr.toNat + 32 < 2 ^ 64 := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSinkTok : RewOff.burnSinkTok.toNat = 264 := rfl
  have cDec : RewOff.targetDecimals.toNat = 7 := rfl
  have cBump : RewOff.pdaBump.toNat = 4 := rfl
  have dTp := hdp.dTp
  have dSink := hdp.dSink
  have dDec := hdp.dDec
  have dBump := hdp.dBump
  have dSinkPk := hdp.dSinkPk
  have hKcfg := hdp.kCfg
  have hKesc := hdp.kEsc
  have hKau := hdp.kAu
  have hKsink := hdp.kSink
  have hRdTp8 : z2.readU8 tp = t.readU8 tp :=
    hFrW2.rd8 _ (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdTp64 : z2.readU64 (tp + ABI.accDataLenOffset) =
      t.readU64 (tp + ABI.accDataLenOffset) :=
    hFrW2.rd64 _ (by
      have h72 : ABI.accDataLenOffset.toNat = 80 := rfl
      have e72 : (tp + ABI.accDataLenOffset).toNat = tp.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      omega) (by
      have h72 : ABI.accDataLenOffset.toNat = 80 := rfl
      have e72 : (tp + ABI.accDataLenOffset).toNat = tp.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdSink8 : z2.readU8 sink = t.readU8 sink :=
    hFrW2.rd8 sink (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdSinkPk : readPubkey z2 sink.keyPtr = readPubkey t sink.keyPtr :=
    hFrW2.rdPk sink.keyPtr (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdBurnPk : readPubkey z2 (cfg.dataPtr + RewOff.burnSinkTok) =
      readPubkey t (cfg.dataPtr + RewOff.burnSinkTok) :=
    hFrW2.rdPk (cfg.dataPtr + RewOff.burnSinkTok) (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdEscPk : readPubkey z2 esc.keyPtr = readPubkey t esc.keyPtr :=
    hFrW2.rdPk esc.keyPtr (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdDec : z2.readU8 (cfg.dataPtr + RewOff.targetDecimals) =
      t.readU8 (cfg.dataPtr + RewOff.targetDecimals) :=
    hFrW2.rd8 _ (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdCfgKey : readPubkey z2 cfg.keyPtr = readPubkey t cfg.keyPtr :=
    hFrW2.rdPk cfg.keyPtr (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdBump : z2.readU8 (cfg.dataPtr + RewOff.pdaBump) =
      t.readU8 (cfg.dataPtr + RewOff.pdaBump) :=
    hFrW2.rd8 _ (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  have hRdAuKey : accKey z2 au = accKey t au :=
    hFrW2.rdPk au.keyPtr (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega)
  obtain ⟨SI, hn7⟩ := I.sink htotN hbN
  exact ⟨SI, hn7, hRdTp8, hRdTp64, hRdSink8, hRdSinkPk, hRdBurnPk, hRdEscPk, hRdDec,
    hRdCfgKey, hRdBump, hRdAuKey, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- The SPL transfer contract and the PDA derivation for the sink arm,
transported from the entry-state `SinkIn` contract to the framed post-guard
state. -/
theorem settleSink_transport (cfg ep esc tm tp au sink : AccountView) (t z2 : SvmState)
    (SI : SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)))
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2)
    (hRdCfgKey : readPubkey z2 cfg.keyPtr = readPubkey t cfg.keyPtr)
    (_hRdBump : z2.readU8 (cfg.dataPtr + RewOff.pdaBump) =
      t.readU8 (cfg.dataPtr + RewOff.pdaBump))
    (hRdAuKey : accKey z2 au = accKey t au)
    (hTpS : STACK_MEM_HI.toNat ≤ tp.toNat) (hEscS : STACK_MEM_HI.toNat ≤ esc.toNat)
    (hTmS : STACK_MEM_HI.toNat ≤ tm.toNat) (hSinkS : STACK_MEM_HI.toNat ≤ sink.toNat)
    (hAuS : STACK_MEM_HI.toNat ≤ au.toNat) :
    TransferInputsGeneral z2 tp esc tm sink au
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) ∧
      pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey z2 cfg.keyPtr)
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) z2.callerProgramId =
        pubkeyToBytes (accKey z2 au) := by
  have memS : ∀ (a : Ptr) (sz : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      memEqRange z2.mem t.mem a sz := by
    intro a sz ha x hx
    exact hFrW2 x (by
      unfold inSpan at hx
      omega)
  have splT := LeanSVM.Verify.SplTransport.transfer_transport SI.spl hMetaT2 SI.base
    SI.linked (memS tp 88 (by omega)) (memS esc 253 (by omega)) (memS tm 170 (by omega))
    (memS sink 253 (by omega)) (memS au 88 (by omega))
  have hpdaT : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey z2 cfg.keyPtr)
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) z2.callerProgramId =
      pubkeyToBytes (accKey z2 au) := by
    rw [hRdCfgKey, hMetaT2.2.1, hRdAuKey]
    exact SI.pda
  exact ⟨splT, hpdaT⟩

/-- The checked signed transfer execution certificate for the sink arm, from
the transported transfer contract at the framed post-guard state. -/
theorem settleSink_exec (cfg ep esc tm tp au sink : AccountView) (t z2 : SvmState)
    (SI : SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (hRdAuKey : accKey z2 au = accKey t au)
    (hSeedLo : STACK_MEM_HI.toNat ≤ cfg.keyPtr.toNat)
    (hSeedHi : cfg.keyPtr.toNat + 32 < 2 ^ 64)
    (splT : TransferInputsGeneral z2 tp esc tm sink au
      (t.readU64 (ep.dataPtr + EpochOff.totalBids))
      (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)))
    (hpdaT : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey z2 cfg.keyPtr)
      (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) z2.callerProgramId =
        pubkeyToBytes (accKey z2 au)) :
    ∃ w, CPI.tokenTransferCheckedSigned tp esc tm sink au
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) TAG_REW_AUTH
        cfg.keyPtr (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () w ∧
      TransferPost esc sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) z2 w := by
  have hCaller : z2.callerProgramId.length = 32 := by
    rw [hMetaT2.2.1]
    exact SI.callerLen
  have hOff : ConcreteIsOffCurvePda (accKey z2 au) := by
    rw [hRdAuKey]
    exact SI.off
  obtain ⟨w, hrun, post⟩ := tokenTransferCheckedSigned_exec_ok_general
    (seed := cfg.keyPtr) (tag := TAG_REW_AUTH)
    (bump := t.readU8 (cfg.dataPtr + RewOff.pdaBump)) splT (hRoom2.mono (by decide))
    ⟨by omega, by omega⟩ hCaller hpdaT hOff
  exact ⟨w, hrun, post⟩

/-- The checked signed transfer of the sink arm succeeds from the framed
post-guard state, with the transfer frame and post-transfer stack room. -/
theorem settleSink_transfer (cfg ep esc tm tp au sink : AccountView) (t z2 : SvmState)
    (SI : SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)))
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (hRdCfgKey : readPubkey z2 cfg.keyPtr = readPubkey t cfg.keyPtr)
    (hRdBump : z2.readU8 (cfg.dataPtr + RewOff.pdaBump) =
      t.readU8 (cfg.dataPtr + RewOff.pdaBump))
    (hRdAuKey : accKey z2 au = accKey t au)
    (hTpS : STACK_MEM_HI.toNat ≤ tp.toNat) (hEscS : STACK_MEM_HI.toNat ≤ esc.toNat)
    (hTmS : STACK_MEM_HI.toNat ≤ tm.toNat) (hSinkS : STACK_MEM_HI.toNat ≤ sink.toNat)
    (hAuS : STACK_MEM_HI.toNat ≤ au.toNat)
    (hSeedLo : STACK_MEM_HI.toNat ≤ cfg.keyPtr.toNat)
    (hSeedHi : cfg.keyPtr.toNat + 32 < 2 ^ 64) :
    ∃ w, CPI.tokenTransferCheckedSigned tp esc tm sink au
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) TAG_REW_AUTH
        (AccountView.keyPtr cfg) (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 =
        .ok () w ∧
      FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        transferBalanceWrites esc sink x) ∧
      StackRoom w 8 := by
  obtain ⟨splT, hpdaT⟩ := settleSink_transport cfg ep esc tm tp au sink t z2 SI hFrW2
    hMetaT2 hRdCfgKey hRdBump hRdAuKey hTpS hEscS hTmS hSinkS hAuS
  obtain ⟨w, hrun, post⟩ := settleSink_exec cfg ep esc tm tp au sink t z2 SI hMetaT2
    hRoom2 hRdAuKey hSeedLo hSeedHi splT hpdaT
  refine ⟨w, hrun, ?_, ?_⟩
  · intro x hx
    have hxS : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hxT : ¬ transferBalanceWrites esc sink x := fun h => hx (Or.inr h)
    exact (post.memory x fun h => h.elim hxS hxT).trans
      (hFrW2 x fun h => hx (Or.inl h))
  · exact SI.roomAfter z2 w hRoom2 (fun x hx => hFrW2 x (by omega)) hMetaT2 hrun

/-- Finish the sink arm in a small context, independently of the CPI transport certificate. -/
theorem settleSink_finish (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t w : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink) (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hw : FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      transferBalanceWrites esc sink x) ∧ StackRoom w 8) :
    ∃ u, settleTail2 cfg ep (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r w = .ok () u ∧
      SettlePost cfg ep esc tm sink t u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have c64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have dCfg := hdp.dCfg
  have dEp := hdp.dEp
  have dEsc := hdp.dEsc
  have dSink := hdp.dSink
  have dEsc64 := hdp.dEsc64
  have dEscB := hdp.dEscB
  have dSinkB := hdp.dSinkB
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  refine settleTail2_succeeds cfg ep esc tm tp au sink _ _ _ _ _ t w _ hG hw.1 ?_ ?_ ?_
    hw.2 rfl rfl rfl hrNat ?_ I.virt3 ?_ ?_
  · intro x hx
    rcases hx with h | h
    · exact Or.inl h
    · simp only [transferBalanceWrites, inSpan] at h
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by
          unfold Sp at ⊢
          omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          unfold Sp at ⊢
          omega)))))
  · intro x hx h
    rcases h with h | h
    · unfold Sp at hx
      omega
    · simp only [transferBalanceWrites, inSpan] at h
      unfold Sp at hx
      rcases h with h | h
      · omega
      · omega
  · intro x hx h
    rcases h with h | h
    · unfold Sp at hx
      omega
    · simp only [transferBalanceWrites, inSpan] at h
      unfold Sp at hx
      rcases h with h | h
      · omega
      · omega
  · rw [hrNat]
    exact (epochQuotePaid_le_pot _ _ _).1
  · rw [hrNat]
    exact I.rollFit
  · rw [hrNat]
    exact I.pendFit

/-- The sink-burn arm of the settle midsection succeeds from the framed
post-payout state, producing the exact `SettlePost`. -/
theorem settleSink_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hbN : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      SettlePost cfg ep esc tm sink t u := by
  obtain ⟨SI, hn7, hRdTp8, hRdTp64, hRdSink8, hRdSinkPk, hRdBurnPk, hRdEscPk, hRdDec,
    hRdCfgKey, hRdBump, hRdAuKey, hTpS, hEscS, hTmS, hSinkS, hAuS, hSeedLo, hSeedHi⟩ :=
    settleSink_loads n cfg ep esc tm tp au sink t z2 G I hFrW2 htotN hbN
  unfold settleSinkProg
  refine seq_req (decide_eq_true hn7) ?_
  refine seq_ld (nextCursor_congr SI.sinkCursor hRdTp8 hRdTp64) ?_
  have hMem : z2.mem sink = ABI.nonDupMarker := by
    have h1 : (z2.readU8 sink == ABI.nonDupMarker) = true := by
      rw [hRdSink8]
      exact SI.sinkNonDup
    exact beq_iff_eq.mp h1
  refine seq_u (Q := fun w => w = z2) ⟨z2, ?_, rfl⟩ fun w hw => ?_
  · exact (AccountView.requireNonDup_ok_iff sink PErr.aliasedAccounts z2 z2).mpr
      ⟨hMem, rfl⟩
  rw [hw]
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hRdSinkPk, hRdBurnPk]
  refine seq_req SI.sinkKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hRdEscPk, hRdSinkPk]
  refine seq_req SI.escNeSink ?_
  refine seq_ld rfl ?_
  rw [hRdDec]
  refine seq_u (Q := fun w => FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      transferBalanceWrites esc sink x) ∧ StackRoom w 8)
    (settleSink_transfer cfg ep esc tm tp au sink t z2 SI hFrW2 hMetaT2 hRoom2
      hRdCfgKey hRdBump hRdAuKey hTpS hEscS hTmS hSinkS hAuS hSeedLo hSeedHi)
    fun w hw => ?_
  exact settleSink_finish n cfg ep esc tm tp au sink t w G I r hrNat hw

/-- The burn remainder of the settle midsection plus the second half. -/
def settleBurnProg (cfg ep esc tm tp au : AccountView)
    (epId qPot tot virt qp : UInt64) (bump : UInt8) : SolanaM Unit := do
  tokenBurnSigned tp esc tm au tot (AccountView.keyPtr cfg) bump
  settleTail2 cfg ep epId qPot tot virt qp

/-- The six pubkey reads the settle midsection performs on its framed entry
state still hold their entry values. -/
theorem settleMid_loadsPk (cfg ep esc tm tp au sink : AccountView) (t z1 : SvmState)
    (G : GeoS cfg ep au esc tm tp sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    readPubkey z1 esc.keyPtr = readPubkey t esc.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetEscrow) =
        readPubkey t (cfg.dataPtr + RewOff.targetEscrow) ∧
      readPubkey z1 tm.keyPtr = readPubkey t tm.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetMint) =
        readPubkey t (cfg.dataPtr + RewOff.targetMint) ∧
      readPubkey z1 tp.keyPtr = readPubkey t tp.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetTokProg) =
        readPubkey t (cfg.dataPtr + RewOff.targetTokProg) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cEsc : RewOff.targetEscrow.toNat = 200 := rfl
  have cMint : RewOff.targetMint.toNat = 168 := rfl
  have cTok : RewOff.targetTokProg.toNat = 232 := rfl
  have dCfg := hdp.dCfg
  have dEsc := hdp.dEsc
  have dTm := hdp.dTm
  have dTp := hdp.dTp
  have dEscPk := hdp.dEscPk
  have dMintPk := hdp.dMintPk
  have dTokPk := hdp.dTokPk
  have hKesc := hdp.kEsc
  have hKtm := hdp.kTm
  have hKtp := hdp.kTp
  exact ⟨hFrW1.rdPk esc.keyPtr (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rdPk (cfg.dataPtr + RewOff.targetEscrow) (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rdPk tm.keyPtr (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rdPk (cfg.dataPtr + RewOff.targetMint) (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rdPk tp.keyPtr (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rdPk (cfg.dataPtr + RewOff.targetTokProg) (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega)⟩

/-- The six field reads the settle midsection performs on its framed entry
state still hold their entry values. -/
theorem settleMid_loadsRd (cfg ep esc tm tp au sink : AccountView) (t z1 : SvmState)
    (G : GeoS cfg ep au esc tm tp sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    z1.readU64 (ep.dataPtr + EpochOff.quotePot) =
        t.readU64 (ep.dataPtr + EpochOff.quotePot) ∧
      z1.readU64 (ep.dataPtr + EpochOff.virtBids) =
        t.readU64 (ep.dataPtr + EpochOff.virtBids) ∧
      z1.readU64 (ep.dataPtr + EpochOff.totalBids) =
        t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
      z1.readU64 (ep.dataPtr + EpochOff.epochId) =
        t.readU64 (ep.dataPtr + EpochOff.epochId) ∧
      z1.readU8 (cfg.dataPtr + RewOff.pdaBump) =
        t.readU8 (cfg.dataPtr + RewOff.pdaBump) ∧
      z1.readU8 (cfg.dataPtr + RewOff.burnMode) =
        t.readU8 (cfg.dataPtr + RewOff.burnMode) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cPot : EpochOff.quotePot.toNat = 48 := rfl
  have cVirt : EpochOff.virtBids.toNat = 56 := rfl
  have cTot : EpochOff.totalBids.toNat = 64 := rfl
  have cEpId : EpochOff.epochId.toNat = 40 := rfl
  have cBump : RewOff.pdaBump.toNat = 4 := rfl
  have cBurn : RewOff.burnMode.toNat = 5 := rfl
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dPot := hdp.dPot
  have dVirt := hdp.dVirt
  have dTot := hdp.dTot
  have dEpId := hdp.dEpId
  have dBump := hdp.dBump
  have dBurn := hdp.dBurn
  exact ⟨hFrW1.rd64 (ep.dataPtr + EpochOff.quotePot) (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rd64 (ep.dataPtr + EpochOff.virtBids) (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rd64 (ep.dataPtr + EpochOff.totalBids) (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rd64 (ep.dataPtr + EpochOff.epochId) (by omega) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rd8 (cfg.dataPtr + RewOff.pdaBump) (by
      intro x hx hWx
      unfold Sp at hx
      omega), hFrW1.rd8 (cfg.dataPtr + RewOff.burnMode) (by
      intro x hx hWx
      unfold Sp at hx
      omega)⟩

/-- The burn arm of the settle midsection succeeds from the framed
post-payout state, producing the exact `SettlePost`. -/
theorem settleBurn_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleBurnProg cfg ep esc tm tp au
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      SettlePost cfg ep esc tm sink t u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have c64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have dCfg := hdp.dCfg
  have dEsc := hdp.dEsc
  have dEsc64 := hdp.dEsc64
  have dTm := hdp.dTm
  have c36 : (36 : UInt64).toNat = 36 := rfl
  have dTm36 : (tm.dataPtr + 36).toNat = tm.toNat + 88 + 36 := by
    rw [u64_add_toNat_noWrap (by omega), dTm]
    rfl
  have dEp := hdp.dEp
  unfold settleBurnProg
  obtain ⟨w, hrun, hroomw, hmetaw, hframew⟩ := I.burn htotN hb z2 hRoom2
    (fun x hx => hFrW2 x (by omega)) hMetaT2
  refine seq_u (Q := fun w => StackRoom w 8 ∧ TailMeta z2 w ∧
    (∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨
      Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) → w.mem x = z2.mem x))
    ⟨w, hrun, hroomw, hmetaw, hframew⟩ fun w hw => ?_
  have hFrW3 : FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) :=
    fun x hx => (hw.2.2 x hx).trans (hFrW2 x fun h => hx (Or.inl h))
  refine settleTail2_succeeds cfg ep esc tm tp au sink _ _ _ _ _ t w _ hG hFrW3 ?_ ?_ ?_
    hw.1 rfl rfl rfl hrNat ?_ I.virt3 ?_ ?_
  · intro x hx
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by
        unfold Sp at h ⊢
        omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        unfold Sp at h ⊢
        omega)))))
  · intro x hx h
    rcases h with h | h | h
    · unfold Sp at hx
      omega
    · unfold Sp at hx h
      omega
    · unfold Sp at hx h
      omega
  · intro x hx h
    rcases h with h | h | h
    · unfold Sp at hx
      omega
    · unfold Sp at hx h
      omega
    · unfold Sp at hx h
      omega
  · rw [hrNat]
    exact (epochQuotePaid_le_pot _ _ _).1
  · rw [hrNat]
    exact I.rollFit
  · rw [hrNat]
    exact I.pendFit

/-- The zero-bid arm of the settle midsection succeeds from the framed entry
state, producing the exact `SettlePost` at zero quote paid. -/
theorem settleZero_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hRoom1 : StackRoom z1 8)
    (htot0 : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat = 0) :
    ∃ u, settleTail2 cfg ep
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) 0 z1 = .ok () u ∧
      SettlePost cfg ep esc tm sink t u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dCfg := hdp.dCfg
  have dEp := hdp.dEp
  have hqp0 : epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = 0 := by
    rw [htot0]
    unfold epochQuotePaidNat batchPayoutNat
    simp
  refine settleTail2_succeeds cfg ep esc tm tp au sink _ _ _ _ _ t z1 _ hG hFrW1 ?_ ?_ ?_
    hRoom1 rfl rfl rfl ?_ ?_ I.virt3 ?_ ?_
  · intro x hx
    exact Or.inl hx
  · intro x hx hWx
    unfold Sp at hx
    omega
  · intro x hx hWx
    unfold Sp at hx
    omega
  · show (0 : UInt64).toNat = _
    rw [hqp0]
    rfl
  · exact Nat.zero_le _
  · have hh := I.rollFit
    rw [hqp0] at hh
    simpa using hh
  · have hh := I.pendFit
    rw [hqp0] at hh
    simpa using hh

/-- The settle remainder succeeds from the framed post-prefix state, producing
the exact `SettlePost`, in both burn arms and in the zero-bid arm. -/
theorem settleMid_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMeta1 : TailMeta t z1) (hRoom1 : StackRoom z1 8) (hRoom465 : StackRoom z1 465) :
    ∃ u, settleMid n cfg ep esc tm tp au z1 = .ok () u ∧
      SettlePost cfg ep esc tm sink t u := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ :=
    settleMid_loadsPk cfg ep esc tm tp au sink t z1 G hFrW1
  obtain ⟨hl7, hl8, hl9, hl10, hl11, hl12⟩ :=
    settleMid_loadsRd cfg ep esc tm tp au sink t z1 G hFrW1
  unfold settleMid
  dsimp only
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl1, hl2]
  refine seq_req I.escKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl3, hl4]
  refine seq_req I.tmKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl5, hl6]
  refine seq_req I.tpKey ?_
  refine seq_ld rfl ?_
  rw [hl7]
  refine seq_ld rfl ?_
  rw [hl8]
  refine seq_ld rfl ?_
  rw [hl9]
  refine seq_ld rfl ?_
  rw [hl10]
  refine seq_ld rfl ?_
  rw [hl11]
  refine seq_ld rfl ?_
  rw [hl12]
  by_cases htot : (t.readU64 (ep.dataPtr + EpochOff.totalBids)) > 0
  · have htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat :=
      UInt64.lt_iff_toNat_lt.mp htot
    rw [ite_eq_left htot]
    have hDenomN : (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
        t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat :=
      u64_add_toNat_noWrap I.denomFit
    have hFloorEq : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
            t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
      rw [hDenomN]
      unfold epochQuotePaidNat batchPayoutNat floorMulDiv
      rw [ite_eq_right (by omega : ¬ ((t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = 0))]
    have hBound : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
            t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 := by
      rw [hFloorEq]
      exact Nat.lt_of_le_of_lt ((epochQuotePaid_le_pot _ _ _).1)
        (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat_lt
    have hNz : (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
        t.readU64 (ep.dataPtr + EpochOff.virtBids)) ≠ 0 := by
      intro hzh
      have hh := congrArg UInt64.toNat hzh
      rw [hDenomN] at hh
      simp only [UInt64.toNat_zero] at hh
      omega
    refine seq_add I.denomFit ?_
    refine seq_mul_meta hNz hBound hRoom1 ?_
    intro r z2 hFr2 hMeta2 hrNat
    rw [hFloorEq] at hrNat
    have hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat) :=
      hFrW1.trans (FrW.ofFr hFr2)
    have hMetaT2 : TailMeta t z2 := hMeta1.trans hMeta2
    have hRoom2 : StackRoom z2 457 :=
      ⟨by have a1 := hFr2.1.1
          have a2 := hRoom465.1
          omega, Nat.le_trans hFr2.1.2 hRoom465.2⟩
    by_cases hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hb)]
      exact settleBurn_succeeds n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2 hRoom2
        htotN hb r hrNat
    · rw [ite_eq_right (by simp [beq_iff_eq, hb])]
      exact settleSink_succeeds n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2
        hRoom2 htotN hb r hrNat
  · have htotN0 : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat = 0 := by
      have hh : ¬ 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat :=
        fun h => htot (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [ite_eq_right htot]
    exact settleZero_succeeds n cfg ep esc tm tp au sink t z1 G I hFrW1 hRoom1 htotN0

/-- The settle tail succeeds from any entry state satisfying `SettleIn` under the
serialized geometry: permissionless, at `slot >= endSlot`, with the exact
`SettlePost`. The ended-epoch prefix runs inline, then the midsection. -/
theorem settleTail_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView) (t : SvmState)
    (G : GeoS cfg ep au esc tm tp sink) (I : SettleIn t n cfg ep esc tm tp au sink) :
    ∃ u, settleTail n cfg ep esc tm tp au t = .ok () u ∧ SettlePost cfg ep esc tm sink t u := by
  have hG : GeoS cfg ep au esc tm tp sink := G
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cEnd : EpochOff.endSlot.toNat = 88 := rfl
  have dEp := hdp.dEp
  have dEnd := hdp.dEnd
  unfold settleTail
  refine seq_ld rfl ?_
  refine seq_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr I.activePos)) ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  refine seq_req I.epKey ?_
  refine seq_ld rfl ?_
  have hSet : ((t.readU8 (ep.dataPtr + EpochOff.settled)) == 0) = true := by
    rw [I.settled0]
    decide
  refine seq_req hSet ?_
  refine seq_getSlot (I.room.mono (by omega)) I.align ?_
  intro z1 hFr1 hMeta1 _hSlot1
  have hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat) := FrW.ofFr hFr1
  have hRoom1 : StackRoom z1 8 :=
    ⟨by have a1 := hFr1.1.1
        have a2 := I.room.1
        omega, Nat.le_trans hFr1.1.2 I.room.2⟩
  have hRoom465 : StackRoom z1 465 :=
    ⟨by have a1 := hFr1.1.1
        have a2 := I.room.1
        omega, Nat.le_trans hFr1.1.2 I.room.2⟩
  refine seq_ld rfl ?_
  rw [hFrW1.rd64 _ (by omega) (by
    intro x hx hWx
    unfold Sp at hx
    omega)]
  refine seq_req (decide_eq_true (UInt64.le_iff_toNat_le.mpr I.slotGe)) ?_
  exact settleMid_succeeds n cfg ep esc tm tp au sink t z1 hG I hFrW1 hMeta1 hRoom1 hRoom465

/-- Permissionless account validation before the settle tail. No signer guard is needed. -/
structure SettleGuards (s : SvmState) (n : UInt64) (cfg ep au esc tm tp : AccountView)
    (pid : Ptr) : Prop where
  six : (n ≥ 6) = true
  nd0 : (s.readU8 cfg == ABI.nonDupMarker) = true
  nd1 : (s.readU8 ep == ABI.nonDupMarker) = true
  nd2 : (s.readU8 au == ABI.nonDupMarker) = true
  nd3 : (s.readU8 esc == ABI.nonDupMarker) = true
  nd4 : (s.readU8 tm == ABI.nonDupMarker) = true
  nd5 : (s.readU8 tp == ABI.nonDupMarker) = true
  wCfg : (s.readU8 (cfg + ABI.accIsWritableOffset) != 0) = true
  wEp : (s.readU8 (ep + ABI.accIsWritableOffset) != 0) = true
  cfgOwn : decide (readPubkey s cfg.ownerPtr = readPubkey s pid) = true
  cfgLen : (s.readU64 (cfg + ABI.accDataLenOffset) == RewOff.size) = true
  cfgMagic : (s.readU32 (cfg.dataPtr + RewOff.magic) == MAGIC_REWARD) = true
  epOwn : decide (readPubkey s ep.ownerPtr = readPubkey s pid) = true
  epLen : (s.readU64 (ep + ABI.accDataLenOffset) == EpochOff.size) = true
  epMagic : (s.readU32 (ep.dataPtr + EpochOff.magic) == MAGIC_EPOCH) = true
  epCfg : decide (readPubkey s (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr) = true

/-- The `WritesWithin` predicate specialized to a fixed, validated entry state.
Its universal closure is exactly the library's `WritesWithin`, without changing the runtime program. -/
def WritesWithinAt (W : Ptr → Prop) (m : SolanaM Unit) (s : SvmState) : Prop :=
  ∀ a u, m s = .ok a u → memEqOutside u.mem s.mem W

/-- State-indexed footprints are precisely the pointwise form of `WritesWithin`. -/
theorem writesWithin_iff_at (W : Ptr → Prop) (m : SolanaM Unit) :
    WritesWithin W m ↔ ∀ s, WritesWithinAt W m s := Iff.rfl

/-- Determinism turns the settle postcondition into the exact entry-state write certificate. -/
theorem SettlePost.writesWithinAt {cfg ep esc tm sink : AccountView} {s u : SvmState}
    {m : SolanaM Unit} (post : SettlePost cfg ep esc tm sink s u) (run : m s = .ok () u) :
    WritesWithinAt (Wsettle cfg ep esc tm sink) m s := by
  intro a v hv
  cases a
  rw [run] at hv
  cases hv
  exact post.2.2.2.2.2.2.2.2.2.2

/-- Constructive permissionless settlement at or after the end slot, with exact accounting and frame. -/
theorem handleSettleEpoch_exists {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink) :
    ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧ SettlePost cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.handleSettleEpoch input) s := by
  have existsPost : ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧
      SettlePost cfg ep esc tm sink s u := by
    obtain ⟨hn, n0, n1, n2, n3, n4, n5, w0, w1, o0, l0, m0, o1, l1, m1, k1⟩ := guards
    unfold RewardModule.handleSettleEpoch
    iterate 19 svm_fwd_step using [fwd_of_eq parse, fwd_of_eq c1, fwd_of_eq c2,
      fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5]
    exact settleTail_succeeds n cfg ep esc tm tp au sink s geo inputs

  obtain ⟨u, run, post⟩ := existsPost
  exact ⟨u, run, post, post.writesWithinAt run⟩

/-- Direct lift through the runtime dispatcher. Its SettleEpoch opcode is 3 (4 is ClaimQuote). -/
theorem reward_settleEpoch_dispatch_exists {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3) :
    ∃ u, RewardModule.dispatch input s = .ok () u ∧ SettlePost cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.dispatch input) s := by
  have existsPost : ∃ u, RewardModule.dispatch input s = .ok () u ∧
      SettlePost cfg ep esc tm sink s u := by
    unfold RewardModule.dispatch
    refine seq_ld parse ?_
    refine seq_req len ?_
    refine seq_ld rfl ?_
    simp only [UInt64.add_zero, op]
    change ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧
      SettlePost cfg ep esc tm sink s u
    obtain ⟨u, run, post, _⟩ := handleSettleEpoch_exists parse c1 c2 c3 c4 c5 guards geo inputs
    exact ⟨u, run, post⟩

  obtain ⟨u, run, post⟩ := existsPost
  exact ⟨u, run, post, post.writesWithinAt run⟩

/-- Concrete six-account ABI layout, with no signer bytes set. -/
def settleWitnessAccount (i : Nat) : AccountView :=
  ACC_MEM_LO + UInt64.ofNat ([8, 10744, 21192, 31528, 42032, 52456, 62792][i]!)

/-- Sparse words of an open epoch with ten quote units and zero bids, ending at slot zero. -/
def settleWitnessWords : List (Ptr × UInt64) :=
  [(ACC_MEM_LO, 6),
    (settleWitnessAccount 0, 65791), (settleWitnessAccount 0 + 80, 400),
    (settleWitnessAccount 0 + 88, MAGIC_REWARD.toUInt64),
    (settleWitnessAccount 0 + 88 + RewOff.activeQuote, 10),
    (settleWitnessAccount 1, 65791), (settleWitnessAccount 1 + 80, 112),
    (settleWitnessAccount 1 + 88, MAGIC_EPOCH.toUInt64),
    (settleWitnessAccount 1 + 88 + EpochOff.quotePot, 10),
    (settleWitnessAccount 2, 255),
    (settleWitnessAccount 3, 255), (settleWitnessAccount 3 + 80, 165),
    (settleWitnessAccount 4, 255), (settleWitnessAccount 4 + 80, 82),
    (settleWitnessAccount 5, 255),
    ((settleWitnessAccount 0).keyPtr, 1), ((settleWitnessAccount 1).keyPtr, 2),
    ((settleWitnessAccount 2).keyPtr, 3), ((settleWitnessAccount 3).keyPtr, 4),
    ((settleWitnessAccount 4).keyPtr, 5), ((settleWitnessAccount 5).keyPtr, 6),
    ((settleWitnessAccount 0).dataPtr + RewOff.activeEpochAcc, 2),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetEscrow, 4),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetMint, 5),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetTokProg, 6),
    ((settleWitnessAccount 1).dataPtr + EpochOff.cfg, 1),
    (settleWitnessAccount 6, 1), (settleWitnessAccount 6 + 8, 3)]

/-- A real runtime state with sparse, byte-addressed serialized account memory. -/
def settleWitnessState : SvmState :=
  { mem := fun x =>
      match settleWitnessWords.find? (fun w => w.1 ≤ x && x < w.1 + 8) with
      | none => 0
      | some w => (w.2 >>> ((x - w.1) * 8)).toUInt8 }

/-- Every signer byte in the concrete ABI input is zero. -/
theorem settleWitness_no_signers :
    ([0, 1, 2, 3, 4, 5] : List Nat).all (fun i =>
      settleWitnessState.readU8 (settleWitnessAccount i + ABI.accIsSignerOffset) == 0) = true := by
  decide +kernel

private theorem settleWitness_skip_step {a b c : Ptr} {n : UInt64}
    (nz : n ≠ 0) (next : AccountView.nextCursor a settleWitnessState = .ok b settleWitnessState)
    (rest : skipAccounts b (n - 1) settleWitnessState = .ok c settleWitnessState) :
    skipAccounts a n settleWitnessState = .ok c settleWitnessState := by
  rw [skipAccounts, dite_eq_right nz, bind_ok_iff]
  exact ⟨b, settleWitnessState, next, rest⟩

private theorem settleWitness_skip :
    skipAccounts (settleWitnessAccount 0) 6 settleWitnessState =
      .ok (settleWitnessAccount 6) settleWitnessState := by
  apply settleWitness_skip_step (b := settleWitnessAccount 1) (by decide +kernel) (by rfl)
  apply settleWitness_skip_step (b := settleWitnessAccount 2) (by decide +kernel) (by rfl)
  apply settleWitness_skip_step (b := settleWitnessAccount 3) (by decide +kernel) (by rfl)
  apply settleWitness_skip_step (b := settleWitnessAccount 4) (by decide +kernel) (by rfl)
  apply settleWitness_skip_step (b := settleWitnessAccount 5) (by decide +kernel) (by rfl)
  apply settleWitness_skip_step (b := settleWitnessAccount 6) (by decide +kernel) (by rfl)
  rw [skipAccounts, dite_eq_left (by decide +kernel)]
  rfl

private theorem settleWitness_parse :
    parseIxOnly ACC_MEM_LO settleWitnessState =
      .ok (6, settleWitnessAccount 0, ⟨settleWitnessAccount 6 + 8, 1⟩,
        settleWitnessAccount 6 + 9) settleWitnessState := by
  unfold parseIxOnly
  rw [bind_ok_iff]
  refine ⟨6, settleWitnessState, rfl, ?_⟩
  rw [bind_ok_iff]
  refine ⟨settleWitnessAccount 6, settleWitnessState, settleWitness_skip, ?_⟩
  rfl

private theorem settleWitness_guards :
    SettleGuards settleWitnessState 6 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 2) (settleWitnessAccount 3) (settleWitnessAccount 4)
      (settleWitnessAccount 5) (settleWitnessAccount 6 + 9) := by
  constructor
  all_goals decide +kernel

private theorem settleWitness_geo :
    GeoS (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 2)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 6) := by
  constructor
  all_goals decide +kernel

private theorem settleWitness_inputs :
    SettleIn settleWitnessState 6 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
  have zero : (settleWitnessState.readU64
      ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 0 := by decide +kernel
  constructor
  all_goals first
    | decide +kernel
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | intro pos
      rw [zero] at pos
      exact (Nat.lt_irrefl 0 pos).elim

/-- Kernel-checked non-vacuity: real permissionless dispatch settles the concrete open epoch. -/
theorem reward_settleEpoch_dispatch_nonvacuity :
    ∃ u, RewardModule.dispatch ACC_MEM_LO settleWitnessState = .ok () u ∧
      SettlePost (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 3)
        (settleWitnessAccount 4) (settleWitnessAccount 6) settleWitnessState u ∧
      WritesWithinAt (Wsettle (settleWitnessAccount 0) (settleWitnessAccount 1)
        (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 6))
        (RewardModule.dispatch ACC_MEM_LO) settleWitnessState := by
  apply reward_settleEpoch_dispatch_exists settleWitness_parse
    (show AccountView.nextCursor (settleWitnessAccount 0) settleWitnessState =
      .ok (settleWitnessAccount 1) settleWitnessState from rfl)
    (show AccountView.nextCursor (settleWitnessAccount 1) settleWitnessState =
      .ok (settleWitnessAccount 2) settleWitnessState from rfl)
    (show AccountView.nextCursor (settleWitnessAccount 2) settleWitnessState =
      .ok (settleWitnessAccount 3) settleWitnessState from rfl)
    (show AccountView.nextCursor (settleWitnessAccount 3) settleWitnessState =
      .ok (settleWitnessAccount 4) settleWitnessState from rfl)
    (show AccountView.nextCursor (settleWitnessAccount 4) settleWitnessState =
      .ok (settleWitnessAccount 5) settleWitnessState from rfl)
    settleWitness_guards settleWitness_geo settleWitness_inputs
  · decide +kernel
  · decide +kernel

/-- An off-curve reward authority for cfg key 1, caller key zero, and bump 2. -/
def settlePositiveAuthority : Pubkey :=
  ⟨9068377242622758682, 11448869613565208533, 15477386028161981081, 13254376870828923399⟩

private theorem settlePositive_pda :
    pdaDerive (pda3SeedsBytes TAG_REW_AUTH ⟨1, 0, 0, 0⟩ 2) (List.replicate 32 0) =
      pubkeyToBytes settlePositiveAuthority := by
  decide +kernel

private theorem settlePositive_off : ConcreteIsOffCurvePda settlePositiveAuthority := by
  change ed25519IsOffCurve settlePositiveAuthority = true
  decide +kernel

/-- Seven serialized accounts followed by the one-byte SettleEpoch instruction. -/
def settlePositiveIx : Ptr := settleWitnessAccount 6 + 10504

/-- Positive bids use the real SPL checked transfer to a distinct dead sink.
Ten quote units, two bids and two virtual bids pay five and roll five forward. -/
def settlePositiveWords : List (Ptr × UInt64) :=
  [(ACC_MEM_LO, 7),
    ((settleWitnessAccount 0).dataPtr + RewOff.pdaBump, 258),
    ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids, 2),
    ((settleWitnessAccount 1).dataPtr + EpochOff.virtBids, 2),
    (settleWitnessAccount 3, 65791),
    ((settleWitnessAccount 3).dataPtr + 64, 2),
    ((settleWitnessAccount 3).dataPtr + 108, 1),
    ((settleWitnessAccount 4).dataPtr + 44, 256),
    (settleWitnessAccount 6, 65791), (settleWitnessAccount 6 + 80, 165),
    ((settleWitnessAccount 6).keyPtr, 7),
    ((settleWitnessAccount 6).dataPtr, 5),
    ((settleWitnessAccount 6).dataPtr + 108, 1),
    ((settleWitnessAccount 3).dataPtr, 5),
    ((settleWitnessAccount 0).dataPtr + RewOff.burnSinkTok, 7),
    (settlePositiveIx, 1), (settlePositiveIx + 8, 3)] ++
  ([((settleWitnessAccount 5).keyPtr),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetTokProg),
    ((settleWitnessAccount 3).ownerPtr), ((settleWitnessAccount 4).ownerPtr),
    ((settleWitnessAccount 6).ownerPtr)].flatMap fun p =>
      [(p, splTokenProgId.w0), (p + 8, splTokenProgId.w1),
        (p + 16, splTokenProgId.w2), (p + 24, splTokenProgId.w3)]) ++
  ([((settleWitnessAccount 2).keyPtr), ((settleWitnessAccount 3).dataPtr + 32)].flatMap fun p =>
      [(p, settlePositiveAuthority.w0), (p + 8, settlePositiveAuthority.w1),
        (p + 16, settlePositiveAuthority.w2), (p + 24, settlePositiveAuthority.w3)]) ++
  settleWitnessWords

/-- Byte-addressed positive-bid state using the built-in SPL handler and no transaction signers. -/
def settlePositiveState : SvmState :=
  { mem := fun x =>
      match settlePositiveWords.find? (fun w => w.1 ≤ x && x < w.1 + 8) with
      | none => 0
      | some w => (w.2 >>> ((x - w.1) * 8)).toUInt8 }

private theorem settlePositive_spl :
    TransferInputsGeneral settlePositiveState (settleWitnessAccount 5) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 6) (settleWitnessAccount 2) 2 0 := by
  constructor
  all_goals first
    | rfl
    | decide +kernel
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | unfold spansDisjoint
      decide +kernel
    | intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      all_goals exact ⟨by decide +kernel, by decide +kernel, rfl⟩

private theorem settlePositive_roomAfter (z w : SvmState) (room : StackRoom z 457)
    (mem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = settlePositiveState.mem x)
    (mt : TailMeta settlePositiveState z)
    (run : CPI.tokenTransferCheckedSigned (settleWitnessAccount 5) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 6) (settleWitnessAccount 2) 2 0 TAG_REW_AUTH
      (settleWitnessAccount 0).keyPtr 2 z = .ok () w) : StackRoom w 8 := by
  have fr : FrW settlePositiveState z (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    fun x hx => mem x (Nat.le_of_not_gt hx)
  have src : z.readU64 (settleWitnessAccount 3 + 80) = 165 := by
    rw [fr.rd64 _ (by decide +kernel) (by
      intro x hx hs
      unfold Sp at hx
      have lo : STACK_MEM_HI.toNat ≤ (settleWitnessAccount 3 + 80).toNat := by decide +kernel
      omega)]
    decide +kernel
  have dst : z.readU64 (settleWitnessAccount 6 + 80) = 165 := by
    rw [fr.rd64 _ (by decide +kernel) (by
      intro x hx hs
      unfold Sp at hx
      have lo : STACK_MEM_HI.toNat ≤ (settleWitnessAccount 6 + 80).toNat := by decide +kernel
      omega)]
    decide +kernel
  have key : accKey z (settleWitnessAccount 5) = splTokenProgId := by
    rw [show accKey z (settleWitnessAccount 5) = accKey settlePositiveState (settleWitnessAccount 5)
      from fr.rdPk _ (by decide +kernel) (by
        intro x hx hs
        unfold Sp at hx
        have lo : STACK_MEM_HI.toNat ≤ (settleWitnessAccount 5).keyPtr.toNat := by decide +kernel
        omega)]
    decide +kernel
  have geo : SplTransferAuto.TransferGeometry z (settleWitnessAccount 5) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 6) (settleWitnessAccount 2) := by
    constructor
    all_goals first
      | exact key
      | decide +kernel
      | change (settleWitnessAccount 3).toNat + 88 +
          (z.readU64 (settleWitnessAccount 3 + 80)).toNat + 10240 < 2 ^ 64
        rw [src]
        decide +kernel
      | change (settleWitnessAccount 6).toNat + 88 +
          (z.readU64 (settleWitnessAccount 6 + 80)).toNat + 10240 < 2 ^ 64
        rw [dst]
        decide +kernel
  have policy : CpiPolicyAgave (bytesToPubkey z.callerProgramId) z.cpiHandler := by
    rw [mt.1]
    exact defaultCpiHandler_satisfies_cpiPolicyAgave _
  obtain ⟨-, -, -, sp, -⟩ := SplTransferAuto.spl_transfer_checked_signed_full_spec policy
    (room.mono (by decide)) geo (by decide +kernel) (by decide +kernel)
    (fun _ => by
      unfold spansDisjoint
      decide +kernel) run
  have nsp : w.stackSp.toNat = z.stackSp.toNat - 448 := by
    rw [sp, u64_sub_toNat_noWrap (by
      change 448 ≤ z.stackSp.toNat
      have := room.1
      omega)]
    rfl
  have lower := room.1
  have upper := room.2
  exact ⟨by omega, by omega⟩

private theorem settlePositive_sink :
    SinkIn settlePositiveState (settleWitnessAccount 0) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 5) (settleWitnessAccount 2)
      (settleWitnessAccount 6) 2 := by
  constructor
  · rfl
  · rfl
  · decide +kernel
  · exact settlePositive_spl
  · exact settlePositive_pda
  · exact settlePositive_off
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact settlePositive_roomAfter

/-- Every field of the positive-bid settle contract is inhabited, including the quantified CPI contract. -/
theorem settlePositive_inputs :
    SettleIn settlePositiveState 7 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
  constructor
  all_goals first
    | decide +kernel
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | intro _ mode
      have one : settlePositiveState.readU8
          ((settleWitnessAccount 0).dataPtr + RewOff.burnMode) = 1 := by decide +kernel
      rw [one] at mode
      exact ((by decide : (1 : UInt8) ≠ 0) mode).elim
    | intro _ _
      exact ⟨settlePositive_sink, by decide +kernel⟩

private theorem settlePositive_skip_step {a b c : Ptr} {n : UInt64}
    (nz : n ≠ 0) (next : AccountView.nextCursor a settlePositiveState = .ok b settlePositiveState)
    (rest : skipAccounts b (n - 1) settlePositiveState = .ok c settlePositiveState) :
    skipAccounts a n settlePositiveState = .ok c settlePositiveState := by
  rw [skipAccounts, dite_eq_right nz, bind_ok_iff]
  exact ⟨b, settlePositiveState, next, rest⟩

private theorem settlePositive_skip :
    skipAccounts (settleWitnessAccount 0) 7 settlePositiveState =
      .ok settlePositiveIx settlePositiveState := by
  apply settlePositive_skip_step (b := settleWitnessAccount 1) (by decide +kernel) (by rfl)
  apply settlePositive_skip_step (b := settleWitnessAccount 2) (by decide +kernel) (by rfl)
  apply settlePositive_skip_step (b := settleWitnessAccount 3) (by decide +kernel) (by rfl)
  apply settlePositive_skip_step (b := settleWitnessAccount 4) (by decide +kernel) (by rfl)
  apply settlePositive_skip_step (b := settleWitnessAccount 5) (by decide +kernel) (by rfl)
  apply settlePositive_skip_step (b := settleWitnessAccount 6) (by decide +kernel) (by rfl)
  apply settlePositive_skip_step (b := settlePositiveIx) (by decide +kernel) (by rfl)
  rw [skipAccounts, dite_eq_left (by decide +kernel)]
  rfl

private theorem settlePositive_parse :
    parseIxOnly ACC_MEM_LO settlePositiveState =
      .ok (7, settleWitnessAccount 0, ⟨settlePositiveIx + 8, 1⟩,
        settlePositiveIx + 9) settlePositiveState := by
  unfold parseIxOnly
  rw [bind_ok_iff]
  refine ⟨7, settlePositiveState, rfl, ?_⟩
  rw [bind_ok_iff]
  refine ⟨settlePositiveIx, settlePositiveState, settlePositive_skip, ?_⟩
  rfl

private theorem settlePositive_guards :
    SettleGuards settlePositiveState 7 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 2) (settleWitnessAccount 3) (settleWitnessAccount 4)
      (settleWitnessAccount 5) (settlePositiveIx + 9) := by
  constructor
  all_goals decide +kernel

/-- Both permissionless entry points have a concrete positive-bid execution with exact accounting. -/
theorem settlePositive_entrypoints :
    ∃ h u, RewardModule.handleSettleEpoch ACC_MEM_LO settlePositiveState = .ok () h ∧
      RewardModule.dispatch ACC_MEM_LO settlePositiveState = .ok () u ∧
      SettlePost (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 3)
        (settleWitnessAccount 4) (settleWitnessAccount 6) settlePositiveState u := by
  have c0 : AccountView.nextCursor (settleWitnessAccount 0) settlePositiveState =
      .ok (settleWitnessAccount 1) settlePositiveState := rfl
  have c1 : AccountView.nextCursor (settleWitnessAccount 1) settlePositiveState =
      .ok (settleWitnessAccount 2) settlePositiveState := rfl
  have c2 : AccountView.nextCursor (settleWitnessAccount 2) settlePositiveState =
      .ok (settleWitnessAccount 3) settlePositiveState := rfl
  have c3 : AccountView.nextCursor (settleWitnessAccount 3) settlePositiveState =
      .ok (settleWitnessAccount 4) settlePositiveState := rfl
  have c4 : AccountView.nextCursor (settleWitnessAccount 4) settlePositiveState =
      .ok (settleWitnessAccount 5) settlePositiveState := rfl
  obtain ⟨h, hr, -, -⟩ := handleSettleEpoch_exists settlePositive_parse c0 c1 c2 c3 c4
    settlePositive_guards settleWitness_geo settlePositive_inputs
  obtain ⟨u, ur, post, -⟩ := reward_settleEpoch_dispatch_exists settlePositive_parse c0 c1 c2 c3 c4
    settlePositive_guards settleWitness_geo settlePositive_inputs (by decide +kernel) (by decide +kernel)
  exact ⟨h, u, hr, ur, post⟩

/-- Kernel-checked positive bids, positive exact payout, and nonzero rollover, without transaction signers. -/
theorem reward_settleEpoch_dispatch_positive_nonvacuity :
    (settlePositiveState.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 2 ∧
    settlePositiveState.readU8 ((settleWitnessAccount 0).dataPtr + RewOff.burnMode) = 1 ∧
    ([0, 1, 2, 3, 4, 5, 6] : List Nat).all (fun i =>
      settlePositiveState.readU8 (settleWitnessAccount i + ABI.accIsSignerOffset) == 0) = true ∧
    ∃ u, RewardModule.dispatch ACC_MEM_LO settlePositiveState = .ok () u ∧
      (u.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.quotePaid)).toNat =
        epochQuotePaidNat 10 2 2 ∧
      0 < (u.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.quotePaid)).toNat ∧
      (u.readU64 ((settleWitnessAccount 0).dataPtr + RewOff.rolloverQuote)).toNat = 5 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨h, u, _, run, post⟩ := settlePositive_entrypoints
  have paid : (u.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.quotePaid)).toNat =
      epochQuotePaidNat 10 2 2 := post.2.1
  have roll : (u.readU64 ((settleWitnessAccount 0).dataPtr + RewOff.rolloverQuote)).toNat = 5 :=
    post.2.2.2.1
  refine ⟨u, run, paid, ?_, roll⟩
  rw [paid]
  decide +kernel

end Percolator.Verify.TypedRewardSettleAndTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSettleAndTrace."
