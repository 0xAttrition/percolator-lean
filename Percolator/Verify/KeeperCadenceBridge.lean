/-
  Percolator.Verify.KeeperCadenceBridge (Closes Issue #33)
  Bridges keeper cadence + `Op 2 CreateMarket` rules (`k5MoveBps + liqAtP5 ≤ mmBps`) +
  per-leg `lockedMm` firewall to `loss ≤ lockedMm ≤ posPnl + lockedMm` (`shortfall = 0`)
  on compiled `Program.settleAndRefreshLeg` and `KeeperTraceAlgebra.StepHonestKeeper`.
  Pure Lean 4 kernel ONLY (`[propext, Classical.choice, Quot.sound]`).
-/
import Percolator.Verify.KernelSpecs
import Percolator.Verify.KeeperTraceAlgebra

namespace Percolator.Verify.KeeperCadenceBridge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs Percolator.Verify.KeeperTraceAlgebra

/-! SECTION 1: `k5MoveBps` / `liqAtP5` ARITHMETIC & `k5_compound_move_bound` -/

/-- Exact pure-`Nat` formula matching `Program.handleCreateMarket` (`Percolator/Program.lean:835`). -/
def k5MoveBpsNat (maxMoveBps : Nat) : Nat :=
  5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000

/-- Exact pure-`Nat` post-jump liquidation fee formula matching `Program.handleCreateMarket`. -/
def liqAtP5Nat (liqFeeBps maxMoveBps : Nat) : Nat :=
  liqFeeBps + (liqFeeBps * k5MoveBpsNat maxMoveBps + 9999) / 10000

/-- Sum of `natAbsDiff (P (i + 1)) (P i) + F i` over `i = 0, ..., n - 1`. -/
def sumStepMoves (P F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumStepMoves P F k + (natAbsDiff (P (k + 1)) (P k) + F k)

/-- Sum of `f i` over `i = 0, ..., n - 1`. -/
def sumFun (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumFun f k + f k

private theorem sumFun_mono {f g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i ≤ g i) : sumFun f n ≤ sumFun g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

private theorem sumStepMoves_eq_sumFun (P F : Nat → Nat) (n : Nat) :
    sumStepMoves P F n = sumFun (fun i => natAbsDiff (P (i + 1)) (P i) + F i) n := by
  induction n with | zero => rfl | succ k ih => unfold sumStepMoves sumFun; rw [ih]

private theorem sumFun_mul_right (f : Nat → Nat) (c n : Nat) : sumFun (fun i => f i * c) n = sumFun f n * c := by
  induction n with | zero => simp [sumFun] | succ k ih => unfold sumFun; rw [ih, Nat.add_mul]

private theorem mulDivCeilNat_le_of_mul_le {a b M d : Nat} (hd : 0 < d) (h : a * b ≤ M * d) : mulDivCeilNat a b d ≤ M := by
  unfold mulDivCeilNat; apply Nat.le_of_lt_succ; apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm d (M + 1), Nat.add_mul, Nat.one_mul]; omega

private theorem natAbsDiff_le_sumStepMoves (P F : Nat → Nat) (n : Nat) : natAbsDiff (P n) (P 0) ≤ sumStepMoves P F n := by
  induction n with
  | zero => simp [natAbsDiff_self, sumStepMoves]
  | succ k ih =>
    unfold sumStepMoves
    have hTri : natAbsDiff (P (k + 1)) (P 0) ≤ natAbsDiff (P k) (P 0) + natAbsDiff (P (k + 1)) (P k) := by
      unfold natAbsDiff; split <;> split <;> split <;> omega
    omega

private theorem sub_le_sumFun_diff (K : Nat → Nat) (n : Nat) : K 0 - K n ≤ sumFun (fun i => K i - K (i + 1)) n := by
  induction n with | zero => simp [sumFun] | succ k ih => unfold sumFun; omega

private theorem bernoulli_sub_pow (D m : Nat) : ∀ n : Nat, n * m ≤ D → D ^ n * (D - n * m) ≤ D * (D - m) ^ n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm
    have hkm' : k * m ≤ D := by rw [Nat.succ_mul] at hkm; omega
    have hQuad : D * (D - (k + 1) * m) ≤ (D - k * m) * (D - m) := by
      have := Nat.mul_le_mul_right D hkm'; have := Nat.mul_le_mul_right m hkm'
      have : k * m * D + D * m ≤ D * D := by
        have hkmD := Nat.mul_le_mul_right D hkm; rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm m D] at hkmD; exact hkmD
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul,
        show D * ((k + 1) * m) = k * m * D + D * m by rw [Nat.succ_mul, Nat.mul_add, Nat.mul_comm D (k * m)]]; omega
    calc D ^ (k + 1) * (D - (k + 1) * m) = D ^ k * (D * (D - (k + 1) * m)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ D ^ k * ((D - k * m) * (D - m)) := Nat.mul_le_mul_left _ hQuad
      _ = (D ^ k * (D - k * m)) * (D - m) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (D * (D - m) ^ k) * (D - m) := Nat.mul_le_mul_right _ (ih hkm')
      _ = D * (D - m) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem pow5_k5_up_bound {m : Nat} (hmLe : m ≤ 1500) :
    (10000 + m) ^ 5 ≤ 10000 ^ 4 * (10000 + k5MoveBpsNat m) := by
  have h1 : ∀ a b : Nat, (a + b) ^ 5 = a ^ 5 + 5 * a ^ 4 * b + 10 * a ^ 3 * (b * b) +
      10 * a ^ 2 * (b * b * b) + 5 * a * (b * b * b * b) + b * b * b * b * b := fun a b => by
    have h2 : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]; omega
    have h3 : (a + b) ^ 3 = a * a * a + 3 * (a * a * b) + 3 * (a * b * b) + b * b * b := by
      rw [Nat.pow_succ, h2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        show 2 * (a * b) * a = 2 * (a * a * b) by ac_rfl, show 2 * (a * b) * b = 2 * (a * b * b) by ac_rfl,
        show b * b * a = a * b * b by ac_rfl]; omega
    have h4 : (a + b) ^ 4 = a * a * a * a + 4 * (a * a * a * b) + 6 * (a * a * b * b) + 4 * (a * b * b * b) + b * b * b * b := by
      rw [Nat.pow_succ, h3, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        show 3 * (a * a * b) * a = 3 * (a * a * a * b) by ac_rfl, show 3 * (a * a * b) * b = 3 * (a * a * b * b) by ac_rfl,
        show 3 * (a * b * b) * a = 3 * (a * a * b * b) by ac_rfl, show 3 * (a * b * b) * b = 3 * (a * b * b * b) by ac_rfl,
        show b * b * b * a = a * b * b * b by ac_rfl]; omega
    rw [Nat.pow_succ, h4, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      show a * a * a * a * a = a ^ 5 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul],
      show a * a * a * a * b = a ^ 4 * b by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul],
      show 4 * (a * a * a * b) * a = 4 * (a ^ 4 * b) by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl,
      show 5 * a ^ 4 * b = 5 * (a ^ 4 * b) from Nat.mul_assoc _ _ _,
      show 4 * (a * a * a * b) * b = 4 * (a ^ 3 * (b * b)) by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl,
      show 6 * (a * a * b * b) * a = 6 * (a ^ 3 * (b * b)) by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl,
      show 10 * a ^ 3 * (b * b) = 10 * (a ^ 3 * (b * b)) from Nat.mul_assoc _ _ _,
      show 6 * (a * a * b * b) * b = 6 * (a ^ 2 * (b * b * b)) by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl,
      show 4 * (a * b * b * b) * a = 4 * (a ^ 2 * (b * b * b)) by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl,
      show 10 * a ^ 2 * (b * b * b) = 10 * (a ^ 2 * (b * b * b)) from Nat.mul_assoc _ _ _,
      show 4 * (a * b * b * b) * b = 4 * (a * (b * b * b * b)) by ac_rfl,
      show b * b * b * b * a = a * (b * b * b * b) by ac_rfl,
      show 5 * a * (b * b * b * b) = 5 * (a * (b * b * b * b)) from Nat.mul_assoc _ _ _]; omega
  have hM3 : m * m * m ≤ 1500 * (m * m) := by rw [Nat.mul_comm 1500]; exact Nat.mul_le_mul_left _ hmLe
  have hM4 : m * m * m * m ≤ 2250000 * (m * m) :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl : m * m * m * m = (m * m) * (m * m))) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hmLe hmLe))
  have hM5 : m * m * m * m * m ≤ 3375000000 * (m * m) :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl : m * m * m * m * m = (m * m * m) * (m * m)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hmLe hmLe) hmLe))
  have hCeilScaled : 12 * 10000 ^ 3 * (m * m) ≤ 10000 ^ 4 * ((m * m * 12 + 9999) / 10000) := by
    calc 12 * 10000 ^ 3 * (m * m) = 10000 ^ 3 * (m * m * 12) := by ac_rfl
      _ ≤ 10000 ^ 3 * (10000 * ((m * m * 12 + 9999) / 10000)) := Nat.mul_le_mul_left _ (by omega)
      _ = 10000 ^ 4 * ((m * m * 12 + 9999) / 10000) := by rw [← Nat.mul_assoc]
  have := Nat.mul_le_mul_left (10 * 10000 ^ 2) hM3
  have := Nat.mul_le_mul_left (5 * 10000) hM4
  rw [h1 10000 m]; unfold k5MoveBpsNat; rw [Nat.mul_add, Nat.mul_add, show (10000 : Nat) ^ 4 * (5 * m) = 5 * 10000 ^ 4 * m by ac_rfl]
  omega

private theorem price_prefix_up (P F : Nat → Nat) (m n : Nat)
    (hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * m) :
    ∀ k ≤ n, P k * BPS_DEN.toNat ^ k ≤ P 0 * (BPS_DEN.toNat + m) ^ k := by
  intro k hk; induction k with
  | zero => simp
  | succ j ih =>
    have hUpJ : P (j + 1) * BPS_DEN.toNat ≤ P j * (BPS_DEN.toNat + m) := by
      have hStepJ := hStep j (by omega)
      have hDiff : P (j + 1) - P j ≤ natAbsDiff (P (j + 1)) (P j) := by unfold natAbsDiff; split <;> omega
      have hSub := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : P (j + 1) - P j ≤ natAbsDiff (P (j + 1)) (P j) + F j)) hStepJ
      rw [Nat.sub_mul] at hSub; rw [Nat.mul_add]; omega
    calc P (j + 1) * BPS_DEN.toNat ^ (j + 1) = (P (j + 1) * BPS_DEN.toNat) * BPS_DEN.toNat ^ j := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (P j * (BPS_DEN.toNat + m)) * BPS_DEN.toNat ^ j := Nat.mul_le_mul_right _ hUpJ
      _ = (P j * BPS_DEN.toNat ^ j) * (BPS_DEN.toNat + m) := by ac_rfl
      _ ≤ (P 0 * (BPS_DEN.toNat + m) ^ j) * (BPS_DEN.toNat + m) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = P 0 * (BPS_DEN.toNat + m) ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem price_prefix_dn (P F : Nat → Nat) (m n : Nat)
    (hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * m) :
    ∀ k ≤ n, P 0 * (BPS_DEN.toNat - m) ^ k ≤ P k * BPS_DEN.toNat ^ k := by
  intro k hk; induction k with
  | zero => simp
  | succ j ih =>
    have hDnJ : P j * (BPS_DEN.toNat - m) ≤ P (j + 1) * BPS_DEN.toNat := by
      have hStepJ := hStep j (by omega)
      have hDiff : P j - P (j + 1) ≤ natAbsDiff (P (j + 1)) (P j) := by unfold natAbsDiff; split <;> omega
      have hSub := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : P j - P (j + 1) ≤ natAbsDiff (P (j + 1)) (P j) + F j)) hStepJ
      rw [Nat.sub_mul] at hSub; rw [Nat.mul_sub_left_distrib]; omega
    calc P 0 * (BPS_DEN.toNat - m) ^ (j + 1) = (P 0 * (BPS_DEN.toNat - m) ^ j) * (BPS_DEN.toNat - m) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (P j * BPS_DEN.toNat ^ j) * (BPS_DEN.toNat - m) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = (P j * (BPS_DEN.toNat - m)) * BPS_DEN.toNat ^ j := by ac_rfl
      _ ≤ (P (j + 1) * BPS_DEN.toNat) * BPS_DEN.toNat ^ j := Nat.mul_le_mul_right _ hDnJ
      _ = P (j + 1) * BPS_DEN.toNat ^ (j + 1) := by rw [Nat.pow_succ]; ac_rfl

private theorem sumFun_geom_bound (P F g : Nat → Nat) (m S n : Nat)
    (hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * m)
    (hg : ∀ i < n, g i * BPS_DEN.toNat ≤ P i * m * S) :
    ∀ k ≤ n, sumFun g k * BPS_DEN.toNat ^ k ≤ P 0 * S * ((BPS_DEN.toNat + m) ^ k - BPS_DEN.toNat ^ k) := by
  intro k hk; induction k with
  | zero => simp [sumFun]
  | succ j ih =>
    have hIH := Nat.mul_le_mul_right BPS_DEN.toNat (ih (by omega))
    have hPj := price_prefix_up P F m n hStep j (by omega)
    have hPowLe : BPS_DEN.toNat ^ j ≤ (BPS_DEN.toNat + m) ^ j := Nat.pow_le_pow_left (Nat.le_add_right _ _) j
    have hTerm : g j * BPS_DEN.toNat * BPS_DEN.toNat ^ j ≤ P 0 * S * ((BPS_DEN.toNat + m) ^ j * m) := by
      calc g j * BPS_DEN.toNat * BPS_DEN.toNat ^ j ≤ (P j * m * S) * BPS_DEN.toNat ^ j := Nat.mul_le_mul_right _ (hg j (by omega))
        _ = (P j * BPS_DEN.toNat ^ j) * m * S := by ac_rfl
        _ ≤ (P 0 * (BPS_DEN.toNat + m) ^ j) * m * S := Nat.mul_le_mul_right S (Nat.mul_le_mul_right m hPj)
        _ = P 0 * S * ((BPS_DEN.toNat + m) ^ j * m) := by ac_rfl
    have hPowEq : (BPS_DEN.toNat + m) ^ (j + 1) = (BPS_DEN.toNat + m) ^ j * BPS_DEN.toNat + (BPS_DEN.toNat + m) ^ j * m := by
      rw [Nat.pow_succ, Nat.mul_add]
    have hSub1 : (BPS_DEN.toNat + m) ^ j * BPS_DEN.toNat - BPS_DEN.toNat ^ (j + 1) =
        ((BPS_DEN.toNat + m) ^ j - BPS_DEN.toNat ^ j) * BPS_DEN.toNat := by rw [Nat.sub_mul, Nat.pow_succ]
    have hLePow : BPS_DEN.toNat ^ (j + 1) ≤ (BPS_DEN.toNat + m) ^ j * BPS_DEN.toNat := by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ hPowLe
    have hLhs : sumFun g (j + 1) * BPS_DEN.toNat ^ (j + 1) =
        sumFun g j * BPS_DEN.toNat ^ j * BPS_DEN.toNat + g j * BPS_DEN.toNat * BPS_DEN.toNat ^ j := by
      change (sumFun g j + g j) * BPS_DEN.toNat ^ (j + 1) = _; rw [Nat.add_mul, Nat.pow_succ]; ac_rfl
    rw [hLhs]
    calc sumFun g j * BPS_DEN.toNat ^ j * BPS_DEN.toNat + g j * BPS_DEN.toNat * BPS_DEN.toNat ^ j
        ≤ P 0 * S * ((BPS_DEN.toNat + m) ^ j - BPS_DEN.toNat ^ j) * BPS_DEN.toNat + P 0 * S * ((BPS_DEN.toNat + m) ^ j * m) :=
          Nat.add_le_add hIH hTerm
      _ = P 0 * S * (((BPS_DEN.toNat + m) ^ j - BPS_DEN.toNat ^ j) * BPS_DEN.toNat + (BPS_DEN.toNat + m) ^ j * m) := by
          rw [Nat.mul_assoc, ← Nat.mul_add]
      _ = P 0 * S * ((BPS_DEN.toNat + m) ^ (j + 1) - BPS_DEN.toNat ^ (j + 1)) := by congr 1; omega

private theorem geom_to_k5_bound {P F g : Nat → Nat} {m n S : Nat}
    (hm : m ≤ 1500) (hn : n ≤ 5)
    (hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * m)
    (hg : ∀ i < n, g i * BPS_DEN.toNat ≤ P i * m * S) :
    sumFun g n * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat m * S := by
  have hDVal : BPS_DEN.toNat = 10000 := rfl
  have hPow4Pos : 0 < BPS_DEN.toNat ^ 4 := by decide
  have hSub5 : n + (5 - n) = 5 := by omega
  have hPowEq5 : BPS_DEN.toNat ^ n * BPS_DEN.toNat ^ (5 - n) = BPS_DEN.toNat ^ 5 := by rw [← Nat.pow_add, hSub5]
  have hGeom := sumFun_geom_bound P F g m S n hStep hg n (Nat.le_refl n)
  have hPow5Up : (BPS_DEN.toNat + m) ^ 5 ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat + k5MoveBpsNat m) := by
    rw [hDVal]; exact pow5_k5_up_bound hm
  have hMonoPow : (BPS_DEN.toNat + m) ^ n * BPS_DEN.toNat ^ (5 - n) ≤ (BPS_DEN.toNat + m) ^ 5 := by
    calc (BPS_DEN.toNat + m) ^ n * BPS_DEN.toNat ^ (5 - n)
        ≤ (BPS_DEN.toNat + m) ^ n * (BPS_DEN.toNat + m) ^ (5 - n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      _ = (BPS_DEN.toNat + m) ^ 5 := by rw [← Nat.pow_add, hSub5]
  have hBase5 : BPS_DEN.toNat ^ 5 ≤ (BPS_DEN.toNat + m) ^ 5 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 5
  have hExp5 : BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat + k5MoveBpsNat m) = BPS_DEN.toNat ^ 5 + BPS_DEN.toNat ^ 4 * k5MoveBpsNat m := by
    rw [Nat.mul_add, ← Nat.pow_succ]
  have hDiff5 : (BPS_DEN.toNat + m) ^ n * BPS_DEN.toNat ^ (5 - n) - BPS_DEN.toNat ^ 5 ≤ BPS_DEN.toNat ^ 4 * k5MoveBpsNat m := by omega
  have hScaled : sumFun g n * BPS_DEN.toNat * BPS_DEN.toNat ^ 4 ≤ P 0 * k5MoveBpsNat m * S * BPS_DEN.toNat ^ 4 := by
    calc sumFun g n * BPS_DEN.toNat * BPS_DEN.toNat ^ 4 = sumFun g n * BPS_DEN.toNat ^ 5 := by rw [Nat.mul_assoc, ← Nat.pow_succ']
      _ = (sumFun g n * BPS_DEN.toNat ^ n) * BPS_DEN.toNat ^ (5 - n) := by rw [Nat.mul_assoc, hPowEq5]
      _ ≤ (P 0 * S * ((BPS_DEN.toNat + m) ^ n - BPS_DEN.toNat ^ n)) * BPS_DEN.toNat ^ (5 - n) := Nat.mul_le_mul_right _ hGeom
      _ = P 0 * S * ((BPS_DEN.toNat + m) ^ n * BPS_DEN.toNat ^ (5 - n) - BPS_DEN.toNat ^ 5) := by rw [Nat.mul_assoc, Nat.sub_mul, hPowEq5]
      _ ≤ P 0 * S * (BPS_DEN.toNat ^ 4 * k5MoveBpsNat m) := Nat.mul_le_mul_left _ hDiff5
      _ = P 0 * k5MoveBpsNat m * S * BPS_DEN.toNat ^ 4 := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hScaled hPow4Pos

/-- **`k5_compound_move_bound`**:
    For ANY `n ≤ 5` moves `P : Nat → Nat` with funding `F : Nat → Nat` clamped by `m ≤ 1500`,
    upward move, downward move, cumulative `sumStepMoves`, and clamped `K`-drift stay within `k5MoveBps m` of `P 0`. -/
theorem k5_compound_move_bound
    (P F : Nat → Nat) (m n : Nat) (hm : m ≤ 1500) (hn : n ≤ 5)
    (hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * m) :
    P n * BPS_DEN.toNat ^ 5 ≤ P 0 * (BPS_DEN.toNat + m) ^ 5 ∧
    P 0 * (BPS_DEN.toNat - m) ^ 5 ≤ P n * BPS_DEN.toNat ^ 5 ∧
    sumStepMoves P F n * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat m ∧
    (P n - P 0) * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat m ∧
    (P 0 - P n) * BPS_DEN.toNat ≤ P 0 * (5 * m) ∧
    (P 0 - P n) * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat m ∧
    (∀ K : Nat → Nat, (∀ i < n, (K i - K (i + 1)) * BPS_DEN.toNat ≤ P i * m * K_SCALE.toNat) →
      (K 0 - K n) * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat m * K_SCALE.toNat) := by
  have hDVal : BPS_DEN.toNat = 10000 := rfl; have hDPos : 0 < BPS_DEN.toNat := by decide
  have hPow4Pos : 0 < BPS_DEN.toNat ^ 4 := by decide
  have hSub5 : n + (5 - n) = 5 := by omega
  have hPowEq5 : BPS_DEN.toNat ^ n * BPS_DEN.toNat ^ (5 - n) = BPS_DEN.toNat ^ 5 := by rw [← Nat.pow_add, hSub5]
  have hUp5 : P n * BPS_DEN.toNat ^ 5 ≤ P 0 * (BPS_DEN.toNat + m) ^ 5 := by
    calc P n * BPS_DEN.toNat ^ 5 = (P n * BPS_DEN.toNat ^ n) * BPS_DEN.toNat ^ (5 - n) := by rw [Nat.mul_assoc, hPowEq5]
      _ ≤ (P 0 * (BPS_DEN.toNat + m) ^ n) * BPS_DEN.toNat ^ (5 - n) := Nat.mul_le_mul_right _ (price_prefix_up P F m n hStep n (Nat.le_refl n))
      _ ≤ (P 0 * (BPS_DEN.toNat + m) ^ n) * (BPS_DEN.toNat + m) ^ (5 - n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      _ = P 0 * (BPS_DEN.toNat + m) ^ 5 := by rw [Nat.mul_assoc, ← Nat.pow_add, hSub5]
  have hDn5 : P 0 * (BPS_DEN.toNat - m) ^ 5 ≤ P n * BPS_DEN.toNat ^ 5 := by
    calc P 0 * (BPS_DEN.toNat - m) ^ 5 = (P 0 * (BPS_DEN.toNat - m) ^ n) * (BPS_DEN.toNat - m) ^ (5 - n) := by rw [Nat.mul_assoc, ← Nat.pow_add, hSub5]
      _ ≤ (P n * BPS_DEN.toNat ^ n) * (BPS_DEN.toNat - m) ^ (5 - n) := Nat.mul_le_mul_right _ (price_prefix_dn P F m n hStep n (Nat.le_refl n))
      _ ≤ (P n * BPS_DEN.toNat ^ n) * BPS_DEN.toNat ^ (5 - n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = P n * BPS_DEN.toNat ^ 5 := by rw [Nat.mul_assoc, hPowEq5]
  have hCum : sumStepMoves P F n * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat m := by
    rw [sumStepMoves_eq_sumFun]
    simpa [Nat.mul_one] using geom_to_k5_bound hm hn hStep (S := 1) (fun i hi => by rw [Nat.mul_one]; exact hStep i hi)
  have hUpSub : (P n - P 0) * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat m := by
    have hDiff : P n - P 0 ≤ natAbsDiff (P n) (P 0) := by unfold natAbsDiff; split <;> omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hDiff (natAbsDiff_le_sumStepMoves P F n))) hCum
  have hDn5m : (P 0 - P n) * BPS_DEN.toNat ≤ P 0 * (5 * m) := by
    have hBern : BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m) ≤ (BPS_DEN.toNat - m) ^ 5 := by
      apply Nat.le_of_mul_le_mul_left _ hDPos
      calc BPS_DEN.toNat * (BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m)) = BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - 5 * m) := by rw [← Nat.mul_assoc, ← Nat.pow_succ']
        _ ≤ BPS_DEN.toNat * (BPS_DEN.toNat - m) ^ 5 := bernoulli_sub_pow BPS_DEN.toNat m 5 (by rw [hDVal]; omega)
    have hLow : P 0 * (BPS_DEN.toNat - 5 * m) * BPS_DEN.toNat ^ 4 ≤ P n * BPS_DEN.toNat * BPS_DEN.toNat ^ 4 := by
      calc P 0 * (BPS_DEN.toNat - 5 * m) * BPS_DEN.toNat ^ 4 = P 0 * (BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m)) := by ac_rfl
        _ ≤ P 0 * (BPS_DEN.toNat - m) ^ 5 := Nat.mul_le_mul_left _ hBern
        _ ≤ P n * BPS_DEN.toNat ^ 5 := hDn5
        _ = P n * BPS_DEN.toNat * BPS_DEN.toNat ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_succ']
    have hLow1 := Nat.le_of_mul_le_mul_right hLow hPow4Pos
    rw [Nat.mul_sub_left_distrib] at hLow1; rw [Nat.sub_mul]; omega
  have hDnK5 : (P 0 - P n) * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat m :=
    Nat.le_trans hDn5m (Nat.mul_le_mul_left _ (by unfold k5MoveBpsNat; omega))
  refine ⟨hUp5, hDn5, hCum, hUpSub, hDn5m, hDnK5, fun K hK => ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (sub_le_sumFun_diff K n)) (geom_to_k5_bound hm hn hStep hK)

/-! SECTION 2: COMPILED `Program.applySidePay` 5-STEP TRACE BOUND -/

private theorem applySidePay_reduced_mul_le (oiL deltaK rL adlBound : Nat)
    (hrPos : 0 < rL) (hAdlLt : ADL_ONE.toNat * oiL < (adlBound + 1) * rL) :
    mulDivCeilNat oiL deltaK rL * ADL_ONE.toNat ≤ (adlBound + 1) * deltaK + (ADL_ONE.toNat - 1) := by
  have hSand := MathSpecs.ceilMulDiv_exact_sandwich oiL deltaK rL hrPos
  rw [show mulDivCeilNat oiL deltaK rL = MathSpecs.ceilMulDiv oiL deltaK rL by
    unfold mulDivCeilNat MathSpecs.ceilMulDiv MathSpecs.ceilDiv; rw [show oiL * deltaK + rL - 1 = oiL * deltaK + (rL - 1) by omega]]
  have hCeilLe : MathSpecs.ceilMulDiv oiL deltaK rL * rL ≤ oiL * deltaK + (rL - 1) := by omega
  have hOiMul : oiL * deltaK * ADL_ONE.toNat ≤ (adlBound + 1) * deltaK * rL :=
    calc oiL * deltaK * ADL_ONE.toNat = (ADL_ONE.toNat * oiL) * deltaK := by ac_rfl
      _ ≤ ((adlBound + 1) * rL) * deltaK := Nat.mul_le_mul_right _ (Nat.le_of_lt hAdlLt)
      _ = (adlBound + 1) * deltaK * rL := by ac_rfl
  have hRem : (rL - 1) * ADL_ONE.toNat < ADL_ONE.toNat * rL :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (by omega : rL - 1 < rL) (by decide : 0 < ADL_ONE.toNat)) (Nat.mul_comm _ _)
  have hScaled : MathSpecs.ceilMulDiv oiL deltaK rL * ADL_ONE.toNat * rL < ((adlBound + 1) * deltaK + ADL_ONE.toNat) * rL := by
    calc MathSpecs.ceilMulDiv oiL deltaK rL * ADL_ONE.toNat * rL = MathSpecs.ceilMulDiv oiL deltaK rL * rL * ADL_ONE.toNat := by ac_rfl
      _ ≤ (oiL * deltaK + (rL - 1)) * ADL_ONE.toNat := Nat.mul_le_mul_right _ hCeilLe
      _ < ((adlBound + 1) * deltaK + ADL_ONE.toNat) * rL := by rw [Nat.add_mul, Nat.add_mul]; omega
  have hLt := Nat.lt_of_mul_lt_mul_right hScaled; omega

/-- Single compiled `Program.applySidePay` step drop bound (general and 1-ULP reduced-ADL). -/
theorem applySidePay_step_drop_bound
    (mData : Ptr) (winLong : Bool) (delta : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hSp : StackRoom s 16)
    (hok : Program.applySidePay mData winLong delta s = .ok () s')
    (hOiL : (s.readU64 (mData + if winLong then MktOff.oiShort else MktOff.oiLong)).toNat ≤
            (s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong)).toNat)
    (hAdlW : (s.readU64 (mData + if winLong then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat) :
    (s.readU64 (mData + MktOff.kLong)).toNat - (s'.readU64 (mData + MktOff.kLong)).toNat ≤ delta.toNat * K_SCALE.toNat ∧
    (s.readU64 (mData + MktOff.kShort)).toNat - (s'.readU64 (mData + MktOff.kShort)).toNat ≤ delta.toNat * K_SCALE.toNat ∧
    (∀ adlBound : Nat,
      let rL := (s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong)).toNat
      let oiL := (s.readU64 (mData + if winLong then MktOff.oiShort else MktOff.oiLong)).toNat
      0 < rL → ADL_ONE.toNat * oiL < (adlBound + 1) * rL →
      let loseOff := if winLong then MktOff.kShort else MktOff.kLong
      ((s.readU64 (mData + loseOff)).toNat - (s'.readU64 (mData + loseOff)).toNat) * ADL_ONE.toNat ≤
        (adlBound + 1) * (delta.toNat * K_SCALE.toNat) + (if delta = 0 then 0 else ADL_ONE.toNat - 1)) := by
  have ⟨_, _, hW, hF, hAbs⟩ := kernel_applySidePay_spec mData winLong delta s s' hm hSp hok
  have ⟨hAbsL, hAbsS⟩ := hAbs hOiL hAdlW
  have hDropL : (s.readU64 (mData + MktOff.kLong)).toNat - (s'.readU64 (mData + MktOff.kLong)).toNat ≤ delta.toNat * K_SCALE.toNat := by
    unfold natAbsDiff at hAbsL; split at hAbsL <;> omega
  have hDropS : (s.readU64 (mData + MktOff.kShort)).toNat - (s'.readU64 (mData + MktOff.kShort)).toNat ≤ delta.toNat * K_SCALE.toNat := by
    unfold natAbsDiff at hAbsS; split at hAbsS <;> omega
  refine ⟨hDropL, hDropS, fun adlBound => ?_⟩
  dsimp only; intro hrPos hAdlLt
  by_cases hd0 : delta = 0
  · subst hd0; have h0 : (0 : UInt64).toNat = 0 := rfl
    cases winLong
    · have := (hF rfl).2; simp only [↓reduceIte, Bool.false_eq_true] at this ⊢
      have hSub0 : (s.readU64 (mData + MktOff.kLong)).toNat - (s'.readU64 (mData + MktOff.kLong)).toNat = 0 := by omega
      rw [hSub0, Nat.zero_mul]; exact Nat.zero_le _
    · have := (hW rfl).2; simp only [↓reduceIte] at this ⊢
      have hSub0 : (s.readU64 (mData + MktOff.kShort)).toNat - (s'.readU64 (mData + MktOff.kShort)).toNat = 0 := by omega
      rw [hSub0, Nat.zero_mul]; exact Nat.zero_le _
  · simp only [hd0, ↓reduceIte]
    cases winLong
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrPos hAdlLt ⊢
      have hrNe : s.readU64 (mData + MktOff.rawBasisLong) ≠ 0 := fun h0 => by rw [h0] at hrPos; exact Nat.lt_irrefl 0 hrPos
      have hLose := (hF rfl).2; simp only [hd0, ↓reduceIte, Bool.false_eq_true, hrNe] at hLose
      rw [show (s.readU64 (mData + MktOff.kLong)).toNat - (s'.readU64 (mData + MktOff.kLong)).toNat =
          mulDivCeilNat (s.readU64 (mData + MktOff.oiLong)).toNat (delta.toNat * K_SCALE.toNat)
            (s.readU64 (mData + MktOff.rawBasisLong)).toNat by omega]
      exact applySidePay_reduced_mul_le _ _ _ adlBound hrPos hAdlLt
    · simp only [↓reduceIte] at hrPos hAdlLt ⊢
      have hrNe : s.readU64 (mData + MktOff.rawBasisShort) ≠ 0 := fun h0 => by rw [h0] at hrPos; exact Nat.lt_irrefl 0 hrPos
      have hLose := (hW rfl).2; simp only [hd0, ↓reduceIte, hrNe] at hLose
      rw [show (s.readU64 (mData + MktOff.kShort)).toNat - (s'.readU64 (mData + MktOff.kShort)).toNat =
          mulDivCeilNat (s.readU64 (mData + MktOff.oiShort)).toNat (delta.toNat * K_SCALE.toNat)
            (s.readU64 (mData + MktOff.rawBasisShort)).toNat by omega]
      exact applySidePay_reduced_mul_le _ _ _ adlBound hrPos hAdlLt

/-- Multi-step `applySidePay` / `k`-accumulator 5-move window bound (`n ≤ 5`, `maxMoveBps ≤ 1500`). -/
theorem k5_applySidePay_trace_bound
    (P F K : Nat → Nat) (maxMoveBps n : Nat) (hm : maxMoveBps ≤ 1500) (hn : n ≤ 5)
    (hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * maxMoveBps)
    (hKDrop : ∀ i < n, K i - K (i + 1) ≤ (natAbsDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat) :
    K 0 - K n ≤ sumStepMoves P F n * K_SCALE.toNat ∧
    (K 0 - K n) * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat := by
  have hBound := k5_compound_move_bound P F maxMoveBps n hm hn hStep
  have hDropSum : K 0 - K n ≤ sumStepMoves P F n * K_SCALE.toNat := by
    have h1 := sub_le_sumFun_diff K n; have h2 := sumFun_mono n hKDrop
    rw [sumFun_mul_right, ← sumStepMoves_eq_sumFun] at h2; omega
  have hScaled : (K 0 - K n) * BPS_DEN.toNat ≤ P 0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat := by
    calc (K 0 - K n) * BPS_DEN.toNat ≤ (sumStepMoves P F n * K_SCALE.toNat) * BPS_DEN.toNat := Nat.mul_le_mul_right _ hDropSum
      _ = (sumStepMoves P F n * BPS_DEN.toNat) * K_SCALE.toNat := Nat.mul_right_comm _ _ _
      _ ≤ (P 0 * k5MoveBpsNat maxMoveBps) * K_SCALE.toNat := Nat.mul_le_mul_right _ hBound.2.2.1
  exact ⟨hDropSum, hScaled⟩

/-! SECTION 3: FIREWALL LOSS BOUNDS (`_unreduced` & `_reduced_adl`) -/

private theorem marginWithFloorActiveNat_ge_marginReq (side : UInt8) (rawB effQty p0 mmBps minMm : Nat) :
    marginReqNat effQty p0 mmBps ≤ marginWithFloorActiveNat side rawB effQty p0 mmBps minMm := by
  have hFloor : marginReqNat effQty p0 mmBps ≤ marginWithFloorNat effQty p0 mmBps minMm := by
    unfold marginWithFloorNat; by_cases h0 : effQty = 0
    · simp [h0, marginReqNat]
    · simp only [h0, ↓reduceIte]; exact Nat.le_max_left _ _
  unfold marginWithFloorActiveNat; split; exact Nat.le_trans hFloor (Nat.le_max_left _ _); exact hFloor

private theorem effQty_mul_k5_le_marginReq_denom (effQty p0 k5Bps : Nat) :
    effQty * (p0 * k5Bps * K_SCALE.toNat) ≤ marginReqNat effQty p0 k5Bps * (POS_SCALE * K_SCALE).toNat * BPS_DEN.toNat := by
  by_cases h0 : effQty = 0
  · subst h0; simp
  · have hPosS : 0 < POS_SCALE.toNat := by decide
    have hBpsS : 0 < BPS_DEN.toNat := by decide
    have hDenEq : (POS_SCALE * K_SCALE).toNat = POS_SCALE.toNat * K_SCALE.toNat := by decide
    let X := mulDivCeilNat effQty p0 POS_SCALE.toNat
    have hX := mulDivCeilNat_mul_ge effQty p0 POS_SCALE.toNat hPosS
    have hM : X * k5Bps ≤ marginReqNat effQty p0 k5Bps * BPS_DEN.toNat := by
      unfold marginReqNat; simp only [h0, ↓reduceIte]; exact mulDivCeilNat_mul_ge X k5Bps BPS_DEN.toNat hBpsS
    calc effQty * (p0 * k5Bps * K_SCALE.toNat) = (effQty * p0) * k5Bps * K_SCALE.toNat := by ac_rfl
      _ ≤ (X * POS_SCALE.toNat) * k5Bps * K_SCALE.toNat := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hX)
      _ = (X * k5Bps) * (POS_SCALE.toNat * K_SCALE.toNat) := by ac_rfl
      _ ≤ (marginReqNat effQty p0 k5Bps * BPS_DEN.toNat) * (POS_SCALE.toNat * K_SCALE.toNat) := Nat.mul_le_mul_right _ hM
      _ = marginReqNat effQty p0 k5Bps * (POS_SCALE * K_SCALE).toNat * BPS_DEN.toNat := by rw [hDenEq]; ac_rfl

private theorem marginReqNat_mono_bps (effQty p0 b1 b2 : Nat) (hb : b1 ≤ b2) :
    marginReqNat effQty p0 b1 ≤ marginReqNat effQty p0 b2 := by
  unfold marginReqNat; by_cases h0 : effQty = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]; have hBpsPos : 0 < BPS_DEN.toNat := by decide
    exact mulDivCeilNat_le_of_mul_le hBpsPos
      (Nat.le_trans (Nat.mul_le_mul_left _ hb) (mulDivCeilNat_mul_ge _ b2 BPS_DEN.toNat hBpsPos))

private theorem raw_mul_adl_succ_le (rawB adl0 : Nat) :
    rawB * (adl0 + 1) ≤ mulDivNat rawB adl0 ADL_ONE.toNat * ADL_ONE.toNat + (rawB + ADL_ONE.toNat - 1) := by
  have hAdlPos : 0 < ADL_ONE.toNat := by decide
  have hLt := Nat.lt_mul_div_succ (rawB * adl0) hAdlPos
  change rawB * adl0 < ADL_ONE.toNat * (mulDivNat rawB adl0 ADL_ONE.toNat + 1) at hLt
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ADL_ONE.toNat] at hLt
  rw [Nat.mul_add, Nat.mul_one]; omega

/-- **`adverse_loss_le_lockedMm_unreduced`**:
    For ANY unreduced active leg (`rawB`, `p0`, `mmBps`, `minMm`, `lockedMm`, `posPnl`)
    under `Op 2 CreateMarket` rules (`k5MoveBps + liqAtP5 ≤ mmBps`):
    if `lockedMm ≥ marginWithFloorActiveNat side rawB rawB p0 mmBps minMm` and `dk * BPS_DEN ≤ p0 * k5MoveBps * K_SCALE`,
    then `Program.settleAndRefreshLeg`'s exact `loss` satisfies `loss ≤ marginReqNat rawB p0 mmBps ≤ lockedMm ≤ posPnl + lockedMm`. -/
theorem adverse_loss_le_lockedMm_unreduced
    (side : UInt8) (rawB p0 mmBps liqFeeBps maxMoveBps minMm lockedMm posPnl dk : Nat)
    (hRules : k5MoveBpsNat maxMoveBps + liqAtP5Nat liqFeeBps maxMoveBps ≤ mmBps)
    (hLock : marginWithFloorActiveNat side rawB rawB p0 mmBps minMm ≤ lockedMm)
    (hDrift : dk * BPS_DEN.toNat ≤ p0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat) :
    let loss := mulDivCeilSatNat rawB dk (POS_SCALE * K_SCALE).toNat
    loss ≤ marginReqNat rawB p0 mmBps ∧ loss ≤ lockedMm ∧ loss ≤ posPnl + lockedMm := by
  intro loss
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hDenPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  have hMReqLe := marginReqNat_mono_bps rawB p0 (k5MoveBpsNat maxMoveBps) mmBps (by omega)
  have hProd : rawB * dk * BPS_DEN.toNat ≤
      marginReqNat rawB p0 (k5MoveBpsNat maxMoveBps) * (POS_SCALE * K_SCALE).toNat * BPS_DEN.toNat := by
    calc rawB * dk * BPS_DEN.toNat = rawB * (dk * BPS_DEN.toNat) := Nat.mul_assoc _ _ _
      _ ≤ rawB * (p0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat) := Nat.mul_le_mul_left _ hDrift
      _ ≤ marginReqNat rawB p0 (k5MoveBpsNat maxMoveBps) * (POS_SCALE * K_SCALE).toNat * BPS_DEN.toNat :=
          effQty_mul_k5_le_marginReq_denom rawB p0 (k5MoveBpsNat maxMoveBps)
  have hCeilLe := mulDivCeilNat_le_of_mul_le hDenPos (Nat.le_of_mul_le_mul_right hProd hBpsPos)
  have hLossLe := Nat.le_trans (mulDivCeilSatNat_le_ceil _ _ _) (Nat.le_trans hCeilLe hMReqLe)
  have hMmLock := Nat.le_trans (marginWithFloorActiveNat_ge_marginReq side rawB rawB p0 mmBps minMm) hLock
  exact ⟨hLossLe, Nat.le_trans hLossLe hMmLock, by omega⟩

private theorem reduced_adl_raw_dk_bound (rawB adl0 cumDelta dk numCeilSteps : Nat)
    (hDk : dk * ADL_ONE.toNat ≤ (adl0 + 1) * (cumDelta * K_SCALE.toNat) + numCeilSteps * (ADL_ONE.toNat - 1)) :
    rawB * dk * ADL_ONE.toNat ≤
      mulDivNat rawB adl0 ADL_ONE.toNat * (cumDelta * K_SCALE.toNat) * ADL_ONE.toNat +
      (rawB + ADL_ONE.toNat - 1) * (cumDelta * K_SCALE.toNat) + rawB * numCeilSteps * ADL_ONE.toNat := by
  calc rawB * dk * ADL_ONE.toNat = rawB * (dk * ADL_ONE.toNat) := Nat.mul_assoc _ _ _
    _ ≤ rawB * ((adl0 + 1) * (cumDelta * K_SCALE.toNat) + numCeilSteps * (ADL_ONE.toNat - 1)) := Nat.mul_le_mul_left _ hDk
    _ = rawB * (adl0 + 1) * (cumDelta * K_SCALE.toNat) + rawB * numCeilSteps * (ADL_ONE.toNat - 1) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    _ ≤ (mulDivNat rawB adl0 ADL_ONE.toNat * ADL_ONE.toNat + (rawB + ADL_ONE.toNat - 1)) * (cumDelta * K_SCALE.toNat) +
          rawB * numCeilSteps * ADL_ONE.toNat :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (raw_mul_adl_succ_le rawB adl0)) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = mulDivNat rawB adl0 ADL_ONE.toNat * (cumDelta * K_SCALE.toNat) * ADL_ONE.toNat +
          (rawB + ADL_ONE.toNat - 1) * (cumDelta * K_SCALE.toNat) + rawB * numCeilSteps * ADL_ONE.toNat := by
        rw [Nat.add_mul]; ac_rfl

/-- Exact rounding slack for a reduced-ADL side (`adl0 < ADL_ONE`). -/
def reducedAdlSlack (rawB cumDelta numCeilSteps : Nat) : Nat :=
  T7T8.ceilDiv ((rawB + ADL_ONE.toNat - 1) * cumDelta) (POS_SCALE.toNat * ADL_ONE.toNat) +
  T7T8.ceilDiv (rawB * numCeilSteps) (POS_SCALE.toNat * K_SCALE.toNat)

/-- **`adverse_loss_le_lockedMm_reduced_adl`**:
    Exact reduced-ADL theorem (`eff = mulDivNat rawB adl0 ADL_ONE`):
    bounds `loss ≤ marginReqNat eff p0 k5MoveBps + reducedAdlSlack`, and whenever
    `reducedAdlSlack ≤ lockedMm - marginReqNat eff p0 k5MoveBps`, proves `loss ≤ lockedMm ≤ posPnl + lockedMm`. -/
theorem adverse_loss_le_lockedMm_reduced_adl
    (side : UInt8) (rawB adl0 p0 mmBps liqFeeBps maxMoveBps minMm lockedMm posPnl cumDelta dk numCeilSteps : Nat)
    (hRules : k5MoveBpsNat maxMoveBps + liqAtP5Nat liqFeeBps maxMoveBps ≤ mmBps)
    (hLock : marginWithFloorActiveNat side rawB (mulDivNat rawB adl0 ADL_ONE.toNat) p0 mmBps minMm ≤ lockedMm)
    (hCum : cumDelta * BPS_DEN.toNat ≤ p0 * k5MoveBpsNat maxMoveBps)
    (hDk : dk * ADL_ONE.toNat ≤ (adl0 + 1) * (cumDelta * K_SCALE.toNat) + numCeilSteps * (ADL_ONE.toNat - 1)) :
    let eff := mulDivNat rawB adl0 ADL_ONE.toNat
    let loss := mulDivCeilSatNat rawB dk (POS_SCALE * K_SCALE).toNat
    let slack := reducedAdlSlack rawB cumDelta numCeilSteps
    loss ≤ marginReqNat eff p0 (k5MoveBpsNat maxMoveBps) + slack ∧
    marginReqNat eff p0 (k5MoveBpsNat maxMoveBps) ≤ marginReqNat eff p0 mmBps ∧
    marginReqNat eff p0 mmBps ≤ lockedMm ∧
    (slack ≤ lockedMm - marginReqNat eff p0 (k5MoveBpsNat maxMoveBps) → loss ≤ lockedMm ∧ loss ≤ posPnl + lockedMm) := by
  intro eff loss slack
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hDenPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  have hAdlPos : 0 < ADL_ONE.toNat := by decide
  have hDenEq : (POS_SCALE * K_SCALE).toNat = POS_SCALE.toNat * K_SCALE.toNat := by decide
  let M := marginReqNat eff p0 (k5MoveBpsNat maxMoveBps)
  have hEffK5 : eff * (cumDelta * K_SCALE.toNat) ≤ M * (POS_SCALE * K_SCALE).toNat := by
    apply Nat.le_of_mul_le_mul_right _ hBpsPos
    calc eff * (cumDelta * K_SCALE.toNat) * BPS_DEN.toNat = eff * (cumDelta * BPS_DEN.toNat * K_SCALE.toNat) := by ac_rfl
      _ ≤ eff * (p0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCum)
      _ ≤ M * (POS_SCALE * K_SCALE).toNat * BPS_DEN.toNat := effQty_mul_k5_le_marginReq_denom eff p0 (k5MoveBpsNat maxMoveBps)
  let Q1 := T7T8.ceilDiv ((rawB + ADL_ONE.toNat - 1) * cumDelta) (POS_SCALE.toNat * ADL_ONE.toNat)
  let Q2 := T7T8.ceilDiv (rawB * numCeilSteps) (POS_SCALE.toNat * K_SCALE.toNat)
  have hQ1 : (rawB + ADL_ONE.toNat - 1) * (cumDelta * K_SCALE.toNat) ≤ Q1 * (POS_SCALE * K_SCALE).toNat * ADL_ONE.toNat := by
    have hG := MathSpecs.ceilDiv_mul_ge ((rawB + ADL_ONE.toNat - 1) * cumDelta) (POS_SCALE.toNat * ADL_ONE.toNat) (by decide)
    calc (rawB + ADL_ONE.toNat - 1) * (cumDelta * K_SCALE.toNat) = (rawB + ADL_ONE.toNat - 1) * cumDelta * K_SCALE.toNat := (Nat.mul_assoc _ _ _).symm
      _ ≤ Q1 * (POS_SCALE.toNat * ADL_ONE.toNat) * K_SCALE.toNat := Nat.mul_le_mul_right _ hG
      _ = Q1 * (POS_SCALE * K_SCALE).toNat * ADL_ONE.toNat := by rw [hDenEq]; ac_rfl
  have hQ2 : rawB * numCeilSteps * ADL_ONE.toNat ≤ Q2 * (POS_SCALE * K_SCALE).toNat * ADL_ONE.toNat := by
    have hG := MathSpecs.ceilDiv_mul_ge (rawB * numCeilSteps) (POS_SCALE.toNat * K_SCALE.toNat) (by decide)
    rw [hDenEq]; exact Nat.mul_le_mul_right _ hG
  have hProdA : rawB * dk * ADL_ONE.toNat ≤ (M + Q1 + Q2) * (POS_SCALE * K_SCALE).toNat * ADL_ONE.toNat := by
    calc rawB * dk * ADL_ONE.toNat
        ≤ eff * (cumDelta * K_SCALE.toNat) * ADL_ONE.toNat +
            (rawB + ADL_ONE.toNat - 1) * (cumDelta * K_SCALE.toNat) + rawB * numCeilSteps * ADL_ONE.toNat :=
          reduced_adl_raw_dk_bound rawB adl0 cumDelta dk numCeilSteps hDk
      _ ≤ M * (POS_SCALE * K_SCALE).toNat * ADL_ONE.toNat + Q1 * (POS_SCALE * K_SCALE).toNat * ADL_ONE.toNat +
            Q2 * (POS_SCALE * K_SCALE).toNat * ADL_ONE.toNat := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hEffK5) hQ1) hQ2
      _ = (M + Q1 + Q2) * (POS_SCALE * K_SCALE).toNat * ADL_ONE.toNat := by simp only [Nat.add_mul]
  have hMulLe : rawB * dk ≤ (M + slack) * (POS_SCALE * K_SCALE).toNat := by
    change rawB * dk ≤ (M + (Q1 + Q2)) * (POS_SCALE * K_SCALE).toNat
    rw [← Nat.add_assoc]; exact Nat.le_of_mul_le_mul_right hProdA hAdlPos
  have hLossLe := Nat.le_trans (mulDivCeilSatNat_le_ceil _ _ _) (mulDivCeilNat_le_of_mul_le hDenPos hMulLe)
  have hMReqLe := marginReqNat_mono_bps eff p0 (k5MoveBpsNat maxMoveBps) mmBps (by omega)
  have hMmLock := Nat.le_trans (marginWithFloorActiveNat_ge_marginReq side rawB eff p0 mmBps minMm) hLock
  refine ⟨hLossLe, hMReqLe, hMmLock, fun hSlack => ?_⟩
  exact ⟨by omega, by omega⟩

/-- **Reduced-ADL Zero-Slack Cushion Theorem**:
    when `eff`'s `liqAtP5` margin cushion absorbs the 1-ULP reduced-ADL rounding slack,
    `loss ≤ marginReqNat eff p0 mmBps ≤ lockedMm ≤ posPnl + lockedMm` holds with **ZERO slack**. -/
theorem adverse_loss_le_lockedMm_reduced_adl_of_liq_cushion
    (side : UInt8) (rawB adl0 p0 mmBps liqFeeBps maxMoveBps minMm lockedMm posPnl cumDelta dk numCeilSteps : Nat)
    (hRules : k5MoveBpsNat maxMoveBps + liqAtP5Nat liqFeeBps maxMoveBps ≤ mmBps)
    (hLock : marginWithFloorActiveNat side rawB (mulDivNat rawB adl0 ADL_ONE.toNat) p0 mmBps minMm ≤ lockedMm)
    (hCum : cumDelta * BPS_DEN.toNat ≤ p0 * k5MoveBpsNat maxMoveBps)
    (hDk : dk * ADL_ONE.toNat ≤ (adl0 + 1) * (cumDelta * K_SCALE.toNat) + numCeilSteps * (ADL_ONE.toNat - 1))
    (hCushion :
      (rawB + ADL_ONE.toNat - 1) * p0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat +
        rawB * numCeilSteps * ADL_ONE.toNat * BPS_DEN.toNat ≤
      mulDivNat rawB adl0 ADL_ONE.toNat * ADL_ONE.toNat * p0 * liqAtP5Nat liqFeeBps maxMoveBps * K_SCALE.toNat) :
    let eff := mulDivNat rawB adl0 ADL_ONE.toNat
    let loss := mulDivCeilSatNat rawB dk (POS_SCALE * K_SCALE).toNat
    loss ≤ marginReqNat eff p0 mmBps ∧ loss ≤ lockedMm ∧ loss ≤ posPnl + lockedMm := by
  intro eff loss
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hDenPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  have hAdlPos : 0 < ADL_ONE.toNat := by decide
  have hBound : rawB * dk * ADL_ONE.toNat * BPS_DEN.toNat ≤ eff * (p0 * mmBps * K_SCALE.toNat) * ADL_ONE.toNat := by
    calc rawB * dk * ADL_ONE.toNat * BPS_DEN.toNat
        ≤ (eff * (cumDelta * K_SCALE.toNat) * ADL_ONE.toNat +
            (rawB + ADL_ONE.toNat - 1) * (cumDelta * K_SCALE.toNat) + rawB * numCeilSteps * ADL_ONE.toNat) * BPS_DEN.toNat :=
          Nat.mul_le_mul_right _ (reduced_adl_raw_dk_bound rawB adl0 cumDelta dk numCeilSteps hDk)
      _ = eff * ADL_ONE.toNat * (cumDelta * BPS_DEN.toNat) * K_SCALE.toNat +
            ((rawB + ADL_ONE.toNat - 1) * (cumDelta * BPS_DEN.toNat) * K_SCALE.toNat +
              rawB * numCeilSteps * ADL_ONE.toNat * BPS_DEN.toNat) := by simp only [Nat.add_mul]; ac_rfl
      _ ≤ eff * ADL_ONE.toNat * (p0 * k5MoveBpsNat maxMoveBps) * K_SCALE.toNat +
            ((rawB + ADL_ONE.toNat - 1) * (p0 * k5MoveBpsNat maxMoveBps) * K_SCALE.toNat +
              rawB * numCeilSteps * ADL_ONE.toNat * BPS_DEN.toNat) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCum))
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCum)) _)
      _ = eff * ADL_ONE.toNat * p0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat +
            ((rawB + ADL_ONE.toNat - 1) * p0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat +
              rawB * numCeilSteps * ADL_ONE.toNat * BPS_DEN.toNat) := by ac_rfl
      _ ≤ eff * ADL_ONE.toNat * p0 * k5MoveBpsNat maxMoveBps * K_SCALE.toNat +
            eff * ADL_ONE.toNat * p0 * liqAtP5Nat liqFeeBps maxMoveBps * K_SCALE.toNat := Nat.add_le_add_left hCushion _
      _ = eff * ADL_ONE.toNat * p0 * (k5MoveBpsNat maxMoveBps + liqAtP5Nat liqFeeBps maxMoveBps) * K_SCALE.toNat := by rw [Nat.mul_add, Nat.add_mul]
      _ ≤ eff * ADL_ONE.toNat * p0 * mmBps * K_SCALE.toNat := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRules)
      _ = eff * (p0 * mmBps * K_SCALE.toNat) * ADL_ONE.toNat := by ac_rfl
  have h1 : rawB * dk * BPS_DEN.toNat * ADL_ONE.toNat ≤ eff * (p0 * mmBps * K_SCALE.toNat) * ADL_ONE.toNat := by
    simpa [Nat.mul_right_comm] using hBound
  have hProd := Nat.le_trans (Nat.le_of_mul_le_mul_right h1 hAdlPos) (effQty_mul_k5_le_marginReq_denom eff p0 mmBps)
  have hLossLe : loss ≤ marginReqNat eff p0 mmBps :=
    Nat.le_trans (mulDivCeilSatNat_le_ceil _ _ _) (mulDivCeilNat_le_of_mul_le hDenPos (Nat.le_of_mul_le_mul_right hProd hBpsPos))
  have hMmLock := Nat.le_trans (marginWithFloorActiveNat_ge_marginReq side rawB eff p0 mmBps minMm) hLock
  exact ⟨hLossLe, Nat.le_trans hLossLe hMmLock, by omega⟩

/-! SECTION 4: COMPILED `Program.settleAndRefreshLeg` ZERO-SHORTFALL BRIDGE -/

/-- **`compiled_settleAndRefreshLeg_zero_shortfall_of_keeper_cadence`**:
    Directly on compiled **`Program.settleAndRefreshLeg`**: proves **`sf = 0`**,
    `loss ≤ posPnl1 + legLock1`, zero buffer charge, market `status` unchanged,
    insurance equity conserved, and other 7 legs' `lockedMm` untouched. -/
theorem compiled_settleAndRefreshLeg_zero_shortfall_of_keeper_cadence
    (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s')
    (p0 : Nat)
    (hRules :
      k5MoveBpsNat (s.readU64 (mData + MktOff.maxMoveBps)).toNat +
        liqAtP5Nat (s.readU64 (mData + MktOff.liqFeeBps)).toNat
          (s.readU64 (mData + MktOff.maxMoveBps)).toNat ≤ (s.readU64 (mData + MktOff.mmBps)).toNat)
    (hLock :
      let lp := Program.legPtrAt fData slotIdx
      marginWithFloorNat (s.readU64 (lp + LegOff.rawBasis)).toNat p0
        (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat ≤
        (s.readU64 (lp + LegOff.lockedMm)).toNat)
    (hDrift :
      let lp := Program.legPtrAt fData slotIdx
      let side := s.readU8 (lp + LegOff.side)
      let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
      ((s.readU64 (lp + LegOff.entryK)).toNat - kSide.toNat) * BPS_DEN.toNat ≤
        p0 * k5MoveBpsNat (s.readU64 (mData + MktOff.maxMoveBps)).toNat * K_SCALE.toNat) :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0
    sf = 0 ∧ loss ≤ legLock1 ∧ loss ≤ posPnl1 + legLock1 ∧
    (s'.readU64 (mData + MktOff.buffer)).toNat = (s.readU64 (mData + MktOff.buffer)).toNat ∧
    (s'.readU64 (dData + DexOff.totalBuffer)).toNat = (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
    s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∧
    (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
      (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
    memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) := by
  intro lp side rawB entryK kSide posPnl1 legLock1 loss
  have hSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf allowBankrupt s s'
    hd hm hf hIdx hDM hDF hMF hSp hok
  rcases hSpec with ⟨hMemOut, _, _, hInsEq, hSfLe, _, hBufM, hBufD, _, _, hStatusDisj, _, _⟩
  have hLossLeLock : loss ≤ legLock1 := by
    dsimp only [loss]; split
    · next hAct =>
      have hLockAct : marginWithFloorActiveNat side rawB.toNat rawB.toNat p0
          (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat ≤ legLock1 := by
        unfold marginWithFloorActiveNat
        have hAct' : side ≠ SIDE_FLAT ∧ 0 < rawB.toNat := ⟨hAct.1, hAct.2.1⟩
        simp only [hAct', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hRawNe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ≠ 0 := by change rawB.toNat ≠ 0; omega
        have hL := hLock; unfold marginWithFloorNat at hL; simp only [hRawNe, ↓reduceIte] at hL
        exact Nat.max_le.mpr ⟨hLock, Nat.le_trans (Nat.le_max_right _ _) hL⟩
      exact (adverse_loss_le_lockedMm_unreduced side rawB.toNat p0
        (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.liqFeeBps)).toNat
        (s.readU64 (mData + MktOff.maxMoveBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat
        legLock1 posPnl1 (entryK.toNat - kSide.toNat) hRules hLockAct hDrift).2.1
    · exact Nat.zero_le _
  have hSfZeroNat : sf.toNat = 0 := by
    have hSfLe' : sf.toNat ≤ loss - posPnl1 - legLock1 := hSfLe
    have hLL := hLossLeLock
    dsimp only [loss, posPnl1, legLock1] at hSfLe' hLL
    dsimp only [rawB, side, entryK, kSide] at hSfLe' hLL
    dsimp only [lp] at hSfLe' hLL
    omega
  have hSfZero : sf = 0 := UInt64.toNat_inj.mp hSfZeroNat
  have hBufCharge0 : min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat = 0 := by rw [hSfZeroNat]; exact Nat.zero_min _
  rw [hBufCharge0] at hBufM hBufD
  have hStatusEq : s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
    rcases hStatusDisj with hEq | ⟨hNe, _⟩; exact hEq; exact absurd hSfZero hNe
  exact ⟨hSfZero, hLossLeLock, Nat.le_trans hLossLeLock (Nat.le_add_left _ _), by omega, by omega, hStatusEq, hInsEq.1, hMemOut⟩

/-- Companion theorem connecting **compiled `Program.computeMarginWithFloor`** + **`n ≤ 5` clamped
    oracle steps** directly to `compiled_settleAndRefreshLeg_zero_shortfall_of_keeper_cadence`. -/
theorem compiled_settleAndRefreshLeg_zero_shortfall_from_marginWithFloor_and_k5Steps
    (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s')
    (p0U mmReq : UInt64) (s0 s0' : SvmState) (hSp0 : StackRoom s0 16)
    (hCmf : Program.computeMarginWithFloor
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)) p0U
      (s.readU64 (mData + MktOff.mmBps)) (s.readU64 (mData + MktOff.minMm)) s0 = .ok mmReq s0')
    (hLockMm : mmReq.toNat ≤ (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat)
    (hRules :
      k5MoveBpsNat (s.readU64 (mData + MktOff.maxMoveBps)).toNat +
        liqAtP5Nat (s.readU64 (mData + MktOff.liqFeeBps)).toNat
          (s.readU64 (mData + MktOff.maxMoveBps)).toNat ≤ (s.readU64 (mData + MktOff.mmBps)).toNat ∧
      (s.readU64 (mData + MktOff.maxMoveBps)).toNat ≤ 1500)
    (P F K : Nat → Nat) (n : Nat) (hn : n ≤ 5) (hP0 : P 0 = p0U.toNat)
    (hK0 : K 0 = (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat)
    (hKn : let side := s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side)
           K n = (s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat)
    (hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * (s.readU64 (mData + MktOff.maxMoveBps)).toNat)
    (hKDrop : ∀ i < n, K i - K (i + 1) ≤ (natAbsDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat) :
    sf = 0 ∧
    (s'.readU64 (mData + MktOff.buffer)).toNat = (s.readU64 (mData + MktOff.buffer)).toNat ∧
    (s'.readU64 (dData + DexOff.totalBuffer)).toNat = (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
    s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
  have ⟨hMmEq, _, _⟩ := computeMarginWithFloor_spec _ p0U _ _ mmReq s0 s0' hSp0 hCmf
  have hLock : marginWithFloorNat
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat p0U.toNat
      (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat ≤
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat := by rw [← hMmEq]; exact hLockMm
  have hKBound := (k5_applySidePay_trace_bound P F K (s.readU64 (mData + MktOff.maxMoveBps)).toNat n hRules.2 hn hStep hKDrop).2
  rw [hP0, hK0, hKn] at hKBound
  have hRes := compiled_settleAndRefreshLeg_zero_shortfall_of_keeper_cadence
    dData mData fData slotIdx curSlot sf allowBankrupt s s' hd hm hf hIdx hDM hDF hMF hSp hok p0U.toNat hRules.1 hLock hKBound
  exact ⟨hRes.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.1⟩

/-! SECTION 5: BRIDGE TO `KeeperTraceAlgebra.StepHonestKeeper` & `ChainStepSummary` -/

/-- Exact birth-frozen creation margin rules enforced by `Op 2 CreateMarket` (`Program.handleCreateMarket`),
    strengthening `KeeperTraceAlgebra.ChainMktCreationRules` with `k5MoveBps + liqAtP5 ≤ mmBps`. -/
def ChainMktExactCreationRules (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) : Prop :=
  ∃ m : ChainAcct, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
    k5MoveBpsNat (acctMktMaxMoveBps m).toNat +
      liqAtP5Nat (acctMktLiqFeeBps m).toNat (acctMktMaxMoveBps m).toNat ≤ (acctMktMmBps m).toNat ∧
    (acctMktMmBps m).toNat + (acctMktMaxMoveBps m).toNat ≤ (acctMktImBps m).toNat ∧
    (acctMktMaxMoveBps m).toNat ≤ 1500 ∧ (acctMktMmBps m).toNat ≤ BPS_DEN.toNat

/-- `ChainMktExactCreationRules` implies `KeeperTraceAlgebra.ChainMktCreationRules`. -/
theorem chainMktExactCreationRules_to_creationRules {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey}
    (h : ChainMktExactCreationRules df c mktKey) : ChainMktCreationRules df c mktKey := by
  rcases h with ⟨m, hm, hLive, hK5, hGap, hCap, _⟩
  have h5 : 5 * (acctMktMaxMoveBps m).toNat ≤ k5MoveBpsNat (acctMktMaxMoveBps m).toNat := by unfold k5MoveBpsNat; omega
  exact ⟨m, hm, hLive, by omega, hGap, hCap⟩

/-- `ChainMktExactCreationRules` is preserved across any `Spec.ChainStepSummary` whenever `mktKey` stays live. -/
theorem exactCreationRules_preserved_by_step
    {df : DeploymentFacts} {c1 c2 : Chain} {signers : List Pubkey} {mktKey : Pubkey}
    (w : Spec.ChainStepSummary df c1 c2 signers) (hRules1 : ChainMktExactCreationRules df c1 mktKey)
    {m2 : ChainAcct} (h2 : c2.accts mktKey = some m2) (hLive2 : isLiveMktAcct df.percProgId m2) :
    ChainMktExactCreationRules df c2 mktKey := by
  rcases hRules1 with ⟨m1, h1, hLive1, hK5, hGap, hCap, hMmLe⟩
  rcases mktBirthFrozen_preserves_fields (w.mktBirthFrozen mktKey m1 m2 h1 h2 hLive1 hLive2) with
    ⟨_, _, _, _, _, _, hIm, hMm, hLf, _, hMv, _, _, _, _, _, _, _⟩
  refine ⟨m2, h2, hLive2, ?_, ?_, ?_, ?_⟩
  · rw [hMv, hLf, hMm]; exact hK5
  · rw [hMm, hMv, hIm]; exact hGap
  · rw [hMv]; exact hCap
  · rw [hMm]; exact hMmLe

/-- Per-leg keeper cadence coverage: no adverse loss OR adverse `k`-drift within `k5MoveBps` of `p0` under `lockedMm` firewall. -/
def StepLegCadenceCovered (m1 : ChainAcct) (r : SettleRecord) : Prop :=
  (r.side = SIDE_FLAT ∨ r.rawB = 0 ∨ r.entryK ≤ r.kSide) ∨
  (∃ p0 : Nat,
    marginWithFloorActiveNat r.side r.rawB r.rawB p0 (acctMktMmBps m1).toNat (acctMktMinMm m1).toNat ≤ r.lockedMm ∧
    (r.entryK - r.kSide) * BPS_DEN.toNat ≤ p0 * k5MoveBpsNat (acctMktMaxMoveBps m1).toNat * K_SCALE.toNat)

/-- Construct `StepLegCadenceCovered` from ANY `n ≤ 5` clamped oracle steps `(P, F, K)`. -/
theorem stepLegCadenceCovered_of_k5_steps
    {m1 : ChainAcct} {r : SettleRecord} (hMax : (acctMktMaxMoveBps m1).toNat ≤ 1500) (p0 : Nat)
    (hLock : marginWithFloorActiveNat r.side r.rawB r.rawB p0 (acctMktMmBps m1).toNat (acctMktMinMm m1).toNat ≤ r.lockedMm)
    (P F K : Nat → Nat) (n : Nat) (hn : n ≤ 5) (hP0 : P 0 = p0) (hK0 : K 0 = r.entryK) (hKn : K n = r.kSide)
    (hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * (acctMktMaxMoveBps m1).toNat)
    (hKDrop : ∀ i < n, K i - K (i + 1) ≤ (natAbsDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat) :
    StepLegCadenceCovered m1 r := by
  right; refine ⟨p0, hLock, ?_⟩
  have hB := (k5_applySidePay_trace_bound P F K (acctMktMaxMoveBps m1).toNat n hMax hn hStep hKDrop).2
  rwa [hP0, hK0, hKn] at hB

/-- Construct `StepLegCadenceCovered` directly from `n ≤ 5` real `Spec.ChainStepSummary` steps on `mktKey`. -/
theorem stepLegCadenceCovered_of_chain_oracle_steps
    {df : DeploymentFacts} {mktKey : Pubkey} {m1 : ChainAcct} {r : SettleRecord}
    (hMax : (acctMktMaxMoveBps m1).toNat ≤ 1500)
    (C : Nat → Chain) (S : Nat → List Pubkey) (n : Nat) (hn : n ≤ 5)
    (W : ∀ i < n, Spec.ChainStepSummary df (C i) (C (i + 1)) (S i)) (M : Nat → ChainAcct)
    (hMAcct : ∀ i ≤ n, (C i).accts mktKey = some (M i)) (hMLive : ∀ i ≤ n, isLiveMktAcct df.percProgId (M i))
    (hMAdl : ∀ i < n, ChainMktAdlProRataInv df.percProgId (M i))
    (hMNonEmp : ∀ i < n, acctMktOiLong (M i) ≠ 0 ∨ acctMktOiShort (M i) ≠ 0 ∨
      acctMktRawBasisLong (M i) ≠ 0 ∨ acctMktRawBasisShort (M i) ≠ 0)
    (hSameBps : ∀ i < n, acctMktMaxMoveBps (M i) = acctMktMaxMoveBps m1)
    (hEntryK : r.entryK = (if r.side = SIDE_LONG then acctMktKLong (M 0) else acctMktKShort (M 0)).toNat)
    (hKSide : r.kSide = (if r.side = SIDE_LONG then acctMktKLong (M n) else acctMktKShort (M n)).toNat)
    (hLock : marginWithFloorActiveNat r.side r.rawB r.rawB (acctMktMarkPrice (M 0)).toNat
      (acctMktMmBps m1).toNat (acctMktMinMm m1).toNat ≤ r.lockedMm) :
    StepLegCadenceCovered m1 r := by
  let P : Nat → Nat := fun i => (acctMktMarkPrice (M i)).toNat
  let K : Nat → Nat := fun i => (if r.side = SIDE_LONG then acctMktKLong (M i) else acctMktKShort (M i)).toNat
  let hCl := fun i hi => oracleMarkClamped_step_dk_le_maxMove (W i hi) (hMAcct i (by omega)) (hMAcct (i + 1) (by omega))
    (hMLive i (by omega)) (hMLive (i + 1) (by omega)) (hMAdl i hi) (hMNonEmp i hi)
  have hStep : ∀ i < n, (natAbsDiff (P (i + 1)) (P i) + 0) * BPS_DEN.toNat ≤ P i * (acctMktMaxMoveBps m1).toNat := fun i hi => by
    rw [Nat.add_zero, ← hSameBps i hi]; exact (hCl i hi).1
  have hKStep : ∀ i < n, (K i - K (i + 1)) * BPS_DEN.toNat ≤ P i * (acctMktMaxMoveBps m1).toNat * K_SCALE.toNat := fun i hi => by
    have hDiffLe : K i - K (i + 1) ≤ natAbsDiff (K (i + 1)) (K i) := by unfold natAbsDiff; split <;> omega
    have hAbs : natAbsDiff (K (i + 1)) (K i) * BPS_DEN.toNat ≤ P i * (acctMktMaxMoveBps (M i)).toNat * K_SCALE.toNat := by
      dsimp only [K, P]; by_cases hLong : r.side = SIDE_LONG
      · simp only [hLong, ↓reduceIte]; exact (hCl i hi).2.1
      · simp only [hLong, ↓reduceIte]; exact (hCl i hi).2.2
    rw [← hSameBps i hi]; exact Nat.le_trans (Nat.mul_le_mul_right _ hDiffLe) hAbs
  have hBound := (k5_compound_move_bound P (fun _ => 0) (acctMktMaxMoveBps m1).toNat n hMax hn hStep).2.2.2.2.2.2 K hKStep
  dsimp only [K] at hBound; rw [← hEntryK, ← hKSide] at hBound; exact Or.inr ⟨P 0, hLock, hBound⟩

/-- **`stepHonestKeeper_of_keeper_cadence`**:
    Directly discharges **`KeeperTraceAlgebra.StepHonestKeeper df mktKey w`** (and `r.shortfall = 0`)
    for ANY `w : Spec.ChainStepSummary df c1 c2 signers` from `ChainMktExactCreationRules` + `StepLegCadenceCovered`. -/
theorem stepHonestKeeper_of_keeper_cadence
    {df : DeploymentFacts} {c1 c2 : Chain} {signers : List Pubkey} {mktKey : Pubkey}
    (w : Spec.ChainStepSummary df c1 c2 signers) (hRules : ChainMktExactCreationRules df c1 mktKey)
    (hCadence : ∀ r ∈ w.settleRecords, r.mktKey = mktKey →
      ∀ m1 : ChainAcct, c1.accts mktKey = some m1 → StepLegCadenceCovered m1 r) :
    StepHonestKeeper df mktKey w ∧ (∀ r ∈ w.settleRecords, r.mktKey = mktKey → r.shortfall = 0) := by
  rcases hRules with ⟨m1, hm1, _, hK5, _, _, _⟩
  have hKeeper : StepHonestKeeper df mktKey w := fun r hr hMkt => by
    have hVal := (w.settleRecordsValid r hr).1
    rcases hCadence r hr hMkt m1 hm1 with hTriv | ⟨p0, hLock, hDrift⟩
    · have hLoss0 : r.loss = 0 := by
        rw [hVal.1]; split
        · next h => exfalso; rcases hTriv with hF | hR | hK; exact h.1 hF; omega; omega
        · rfl
      omega
    · have hLossBound := adverse_loss_le_lockedMm_unreduced r.side r.rawB p0
        (acctMktMmBps m1).toNat (acctMktLiqFeeBps m1).toNat (acctMktMaxMoveBps m1).toNat (acctMktMinMm m1).toNat
        r.lockedMm r.posPnl (r.entryK - r.kSide) hK5 hLock hDrift
      rw [hVal.1]; split; exact hLossBound.2.2; omega
  exact ⟨hKeeper, step_honestKeeper_zero_shortfall w hKeeper⟩

/-- **`keeperGuardedStep_of_keeper_cadence`**:
    Direct real-trace constructor for `KeeperTraceAlgebra.KeeperGuardedStep df mktKey c1 c2 signers`
    closing the bridge into `ProofB`'s `keeper_real_trace_zero_shortfall_buffer_ins_equity`. -/
theorem keeperGuardedStep_of_keeper_cadence
    {df : DeploymentFacts} {mktKey : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    (w : Spec.ChainStepSummary df c1 c2 signers) (hRules : ChainMktExactCreationRules df c1 mktKey)
    (hCadence : ∀ r ∈ w.settleRecords, r.mktKey = mktKey →
      ∀ m1 : ChainAcct, c1.accts mktKey = some m1 → StepLegCadenceCovered m1 r)
    (hNoBuf : StepNoAuthBufWithdraw c1 mktKey signers) (hNoIns : StepNoAuthInsWithdraw c1 mktKey signers)
    (hNoStale : ¬ StepMktOracleStale c1 mktKey) :
    KeeperGuardedStep df mktKey c1 c2 signers :=
  keeperGuardedStep_of_summary w (stepHonestKeeper_of_keeper_cadence w hRules hCadence).1 hNoBuf hNoIns hNoStale

end Percolator.Verify.KeeperCadenceBridge
