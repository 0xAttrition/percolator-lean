/-
  Percolator.Verify.ChainPnlSolvent
  Chain-level P&L solvency & zero-insurance-loss machinery for Gap 4 ("never cut while live")
  and `maxFrontBps = 5000` under honest keeper:
    1. Integer 1D/2D chain-leg summation (`sumListInt`, `sumChainLegsInt`) mirroring
       `LeanSVM.Verify.ChainLegSum.sumChainLegs`, with congruence, zero, add, scalar,
       cons-zero, single/two-slot update, and `kShift_win` / `kShift_lose` lemmas.
    2. Per-leg unrealized P&L term (`legSideUnrealInt`), `D_PNL := POS_SCALE * K_SCALE`,
       and `ChainMktPnlSolventInv` over live `STATUS_ACTIVE` markets.
    3. Clean, composable preservation theorems:
       - `pnlSolventInv_genesis`
       - `pnlSolventInv_preserved_by_frame`
       - `pnlSolventInv_preserved_by_add_fresh_pfl`
       - `pnlSolventInv_preserved_by_sidePay`
       - `pnlSolventInv_preserved_by_win_settle`
       - `pnlSolventInv_preserved_by_loss_settle_active`
       - `pnlSolventInv_preserved_by_realize_1to1`
       - `pnlSolventInv_preserved_by_realize_fronted`
       - `pnlSolventInv_preserved_by_settled_raw_update`
    4. Decisive corollary `active_flat_market_zero_fronted_full_pot_and_ins_noloss`:
       an active flat market (`rawBasisLong = 0 ∧ rawBasisShort = 0`) satisfying
       `ChainMktPnlSolventInv`, `ChainMktPotMutex`, and `ChainMktFrontCounterInv`
       has `insFronted = 0`, `totalPosPnl ≤ realizedPool` (Gap 4), `cumRepaid = cumFronted`,
       and `insurance ≥ ins0` (zero insurance loss at `maxFrontBps = 5000`).

  Strictly pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only):
  0 `sorry`, 0 custom `axiom`, 0 `bv_decide`, 0 `native_decide`, 0 warnings.
-/
import LeanSVM.Verify.ChainLegSum
import Percolator.Verify.Spec

namespace Percolator.Verify.ChainPnlSolvent

open LeanSVM.Verify LeanSVM.Verify.ChainLegSum
open Percolator Percolator.Verify Percolator.Verify.Spec

/-! ### 1. Integer List & 2D Chain-Leg Sums (`sumListInt`, `sumChainLegsInt`) -/

/-- Sum of `f x` over `xs : List α` in `Int` via `List.foldl`. -/
def sumListInt {α : Type} (f : α → Int) (xs : List α) : Int :=
  xs.foldl (fun acc x => acc + f x) 0

/-- 2D integer chain-leg sum `∑_{k ∈ ks} ∑_{i ∈ List.range n} legVal k i`,
    mirroring `LeanSVM.Verify.ChainLegSum.sumChainLegs` over `Int`. -/
def sumChainLegsInt {α : Type} (legVal : α → Nat → Int) (n : Nat) (ks : List α) : Int :=
  sumListInt (fun k => sumListInt (legVal k) (List.range n)) ks

theorem foldl_add_int_shift {α : Type} (f : α → Int) (xs : List α) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f x), ih (0 + f x)]
    omega

theorem sumListInt_zero_of_all_zero {α : Type} (f : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, f x = 0) :
    sumListInt f xs = 0 := by
  unfold sumListInt
  revert h
  induction xs with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h
    have ha : f a = 0 := h a (List.mem_cons_self)
    have has : ∀ x ∈ as, f x = 0 := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp [List.foldl_cons, ha, ih has]

private theorem foldl_int_congr_aux {α : Type} (f g : α → Int) :
    ∀ (acc : Int) (xs : List α), (∀ x ∈ xs, f x = g x) →
      xs.foldl (fun acc x => acc + f x) acc = xs.foldl (fun acc x => acc + g x) acc := by
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h
    have ha : f a = g a := h a List.mem_cons_self
    have has : ∀ x ∈ as, f x = g x := fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [List.foldl_cons, List.foldl_cons, ha, ih (acc + g a) has]

theorem sumListInt_congr {α : Type} (f g : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    sumListInt f xs = sumListInt g xs :=
  foldl_int_congr_aux f g 0 xs h

theorem sumListInt_add {α : Type} (f g : α → Int) (xs : List α) :
    sumListInt (fun x => f x + g x) xs = sumListInt f xs + sumListInt g xs := by
  unfold sumListInt
  have key : ∀ (a b : Int), xs.foldl (fun acc x => acc + (f x + g x)) (a + b) =
      xs.foldl (fun acc x => acc + f x) a + xs.foldl (fun acc x => acc + g x) b := by
    induction xs with
    | nil => intro a b; simp
    | cons x xs ih =>
      intro a b
      simp only [List.foldl_cons]
      rw [show a + b + (f x + g x) = (a + f x) + (b + g x) by omega]
      rw [ih (a + f x) (b + g x)]
  exact key 0 0

theorem sumListInt_mul_const_right {α : Type} (f : α → Int) (c : Int) (xs : List α) :
    sumListInt (fun x => f x * c) xs = sumListInt f xs * c := by
  unfold sumListInt
  have aux1 : ∀ (ys : List α) (a : Int),
      ys.foldl (fun acc x => acc + f x * c) a = ys.foldl (fun acc x => acc + f x) 0 * c + a := by
    intro ys
    induction ys with
    | nil => intro a; simp
    | cons y ys ih =>
      intro a
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (a + f y * c), foldl_add_int_shift f ys (f y), Int.add_mul]
      omega
  have h := aux1 xs 0
  simpa using h

theorem sumListInt_nat_cast {α : Type} (f : α → Nat) (xs : List α) :
    sumListInt (fun x => (f x : Int)) xs = ((xs.foldl (fun acc x => acc + f x) 0 : Nat) : Int) := by
  unfold sumListInt
  have key : ∀ (a : Nat), xs.foldl (fun acc x => acc + (f x : Int)) (a : Int) =
      ((xs.foldl (fun acc x => acc + f x) a : Nat) : Int) := by
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons]
      have hcast : (a : Int) + (f x : Int) = ((a + f x : Nat) : Int) := (Int.natCast_add a (f x)).symm
      rw [hcast]
      exact ih (a + f x)
  exact key 0

private theorem foldl_nat_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f x), ih (0 + f x)]
    omega

theorem foldl_nat_eq_sumListMap {α : Type} (f : α → Nat) (xs : List α) :
    xs.foldl (fun acc x => acc + f x) 0 = sumListMap f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, sumListMap]
    rw [foldl_nat_shift f xs (f x), ih]

theorem foldl_range_nat_eq_sumN (f : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = sumN f n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rfl

theorem sumListInt_nat_eq_sumListMap {α : Type} (f : α → Nat) (xs : List α) :
    sumListInt (fun x => (f x : Int)) xs = (sumListMap f xs : Int) := by
  rw [sumListInt_nat_cast, foldl_nat_eq_sumListMap]

theorem sumListInt_range_nat_eq_sumN (f : Nat → Nat) (n : Nat) :
    sumListInt (fun i => (f i : Int)) (List.range n) = (sumN f n : Int) := by
  rw [sumListInt_nat_cast, foldl_range_nat_eq_sumN]

theorem sumListInt_cons_zero {α : Type} (f : α → Int) (a : α) (xs : List α) (h0 : f a = 0) :
    sumListInt f (a :: xs) = sumListInt f xs := by
  unfold sumListInt
  rw [List.foldl_cons, h0, Int.add_zero]

theorem sumListInt_update_one {α : Type} [DecidableEq α] (f g : α → Int) (xs : List α) (a : α)
    (hNodup : xs.Nodup) (hMem : a ∈ xs) (hOther : ∀ x ∈ xs, x ≠ a → g x = f x) :
    sumListInt g xs = sumListInt f xs - f a + g a := by
  unfold sumListInt
  induction xs with
  | nil => exact absurd hMem (by simp)
  | cons b ys ih =>
    by_cases hab : a = b
    · subst hab
      have hnodup' := List.nodup_cons.mp hNodup
      have hcong : ys.foldl (fun acc x => acc + g x) 0 = ys.foldl (fun acc x => acc + f x) 0 := by
        apply sumListInt_congr
        intro x hx
        have hxa : x ≠ a := fun hcontra => hnodup'.1 (hcontra ▸ hx)
        exact hOther x (List.mem_cons_of_mem a hx) hxa
      have h1 := foldl_add_int_shift g ys (g a)
      have h2 := foldl_add_int_shift f ys (f a)
      simp only [List.foldl_cons, Int.zero_add]
      omega
    · have hgb : g b = f b := hOther b List.mem_cons_self (fun h => hab h.symm)
      have hMem' : a ∈ ys := (List.mem_cons.mp hMem).resolve_left (fun h => hab h)
      have hNodup' : ys.Nodup := (List.nodup_cons.mp hNodup).2
      have hIH := ih hNodup' hMem' (fun x hx hx' => hOther x (List.mem_cons_of_mem b hx) hx')
      have h1 := foldl_add_int_shift g ys (f b)
      have h2 := foldl_add_int_shift f ys (f b)
      simp only [List.foldl_cons, Int.zero_add]
      rw [hgb]
      omega

theorem sumListInt_kShift_win {α : Type} (rawB entryK : α → Nat) (k dk : Nat) (xs : List α) :
    sumListInt (fun x => (rawB x : Int) * ((entryK x : Int) - ((k + dk : Nat) : Int))) xs =
      sumListInt (fun x => (rawB x : Int) * ((entryK x : Int) - (k : Int))) xs -
      ((xs.foldl (fun acc x => acc + rawB x) 0 : Nat) : Int) * (dk : Int) := by
  have hKey : ∀ x : α,
      (rawB x : Int) * ((entryK x : Int) - ((k + dk : Nat) : Int)) + (rawB x : Int) * (dk : Int) =
      (rawB x : Int) * ((entryK x : Int) - (k : Int)) := by
    intro x
    have hsub : (entryK x : Int) - ((k + dk : Nat) : Int) = (entryK x : Int) - (k : Int) - (dk : Int) := by
      rw [Int.natCast_add]; omega
    rw [hsub, Int.mul_sub]
    omega
  have hAdd := sumListInt_add
    (fun x => (rawB x : Int) * ((entryK x : Int) - ((k + dk : Nat) : Int)))
    (fun x => (rawB x : Int) * (dk : Int)) xs
  have hCong : sumListInt
      (fun x => (rawB x : Int) * ((entryK x : Int) - ((k + dk : Nat) : Int)) + (rawB x : Int) * (dk : Int)) xs =
      sumListInt (fun x => (rawB x : Int) * ((entryK x : Int) - (k : Int))) xs :=
    sumListInt_congr _ _ xs (fun x _ => hKey x)
  rw [hCong] at hAdd
  rw [sumListInt_mul_const_right, sumListInt_nat_cast] at hAdd
  omega

theorem sumListInt_kShift_lose {α : Type} (rawB entryK : α → Nat) (k dk : Nat) (xs : List α)
    (hLe : dk ≤ k) :
    sumListInt (fun x => (rawB x : Int) * ((entryK x : Int) - ((k - dk : Nat) : Int))) xs =
      sumListInt (fun x => (rawB x : Int) * ((entryK x : Int) - (k : Int))) xs +
      ((xs.foldl (fun acc x => acc + rawB x) 0 : Nat) : Int) * (dk : Int) := by
  have hcast : ((k - dk : Nat) : Int) = (k : Int) - (dk : Int) := Int.natCast_sub hLe
  have hKey : ∀ x : α, (rawB x : Int) * ((entryK x : Int) - ((k - dk : Nat) : Int)) =
      (rawB x : Int) * ((entryK x : Int) - (k : Int)) + (rawB x : Int) * (dk : Int) := by
    intro x
    rw [hcast]
    have h1 : (entryK x : Int) - ((k : Int) - (dk : Int)) = (entryK x : Int) - (k : Int) + (dk : Int) := by omega
    rw [h1, Int.mul_add]
  rw [sumListInt_congr _ _ xs (fun x _ => hKey x), sumListInt_add, sumListInt_mul_const_right,
      sumListInt_nat_cast]

theorem sumChainLegsInt_zero_of_all_zero {α : Type} (f : α → Nat → Int) (n : Nat) (ks : List α)
    (h : ∀ k ∈ ks, ∀ i < n, f k i = 0) :
    sumChainLegsInt f n ks = 0 := by
  apply sumListInt_zero_of_all_zero
  intro k hk
  apply sumListInt_zero_of_all_zero
  intro i hi
  exact h k hk i (List.mem_range.mp hi)

theorem sumChainLegsInt_congr {α : Type} (f g : α → Nat → Int) (n : Nat) (ks : List α)
    (h : ∀ k ∈ ks, ∀ i < n, f k i = g k i) :
    sumChainLegsInt f n ks = sumChainLegsInt g n ks := by
  apply sumListInt_congr
  intro k hk
  apply sumListInt_congr
  intro i hi
  exact h k hk i (List.mem_range.mp hi)

theorem sumChainLegsInt_add {α : Type} (f g : α → Nat → Int) (n : Nat) (ks : List α) :
    sumChainLegsInt (fun k i => f k i + g k i) n ks =
      sumChainLegsInt f n ks + sumChainLegsInt g n ks := by
  unfold sumChainLegsInt
  have hInner : sumListInt (fun k => sumListInt (fun i => f k i + g k i) (List.range n)) ks =
      sumListInt (fun k => sumListInt (f k) (List.range n) + sumListInt (g k) (List.range n)) ks :=
    sumListInt_congr _ _ ks (fun k _ => sumListInt_add (f k) (g k) (List.range n))
  rw [hInner, sumListInt_add]

theorem sumChainLegsInt_mul_const_right {α : Type} (f : α → Nat → Int) (c : Int) (n : Nat) (ks : List α) :
    sumChainLegsInt (fun k i => f k i * c) n ks = sumChainLegsInt f n ks * c := by
  unfold sumChainLegsInt
  have hInner : sumListInt (fun k => sumListInt (fun i => f k i * c) (List.range n)) ks =
      sumListInt (fun k => sumListInt (f k) (List.range n) * c) ks :=
    sumListInt_congr _ _ ks (fun k _ => sumListInt_mul_const_right (f k) c (List.range n))
  rw [hInner, sumListInt_mul_const_right]

theorem sumChainLegsInt_nat_cast {α : Type} (f : α → Nat → Nat) (n : Nat) (ks : List α) :
    sumChainLegsInt (fun k i => (f k i : Int)) n ks = (sumChainLegs f n ks : Int) := by
  unfold sumChainLegsInt sumChainLegs
  have hInner : sumListInt (fun k => sumListInt (fun i => (f k i : Int)) (List.range n)) ks =
      sumListInt (fun k => (sumN (f k) n : Int)) ks :=
    sumListInt_congr _ _ ks (fun k _ => sumListInt_range_nat_eq_sumN (f k) n)
  rw [hInner, sumListInt_nat_eq_sumListMap]

theorem sumChainLegsInt_cons_zero {α : Type} (f : α → Nat → Int) (n : Nat)
    (kNew : α) (ks : List α) (hZero : ∀ i < n, f kNew i = 0) :
    sumChainLegsInt f n (kNew :: ks) = sumChainLegsInt f n ks := by
  apply sumListInt_cons_zero
  apply sumListInt_zero_of_all_zero
  intro i hi
  exact hZero i (List.mem_range.mp hi)

theorem sumChainLegsInt_update_one {α : Type} [DecidableEq α]
    (f g : α → Nat → Int) (n : Nat) (ks : List α) (k0 : α) (idx : Nat)
    (hNd : ks.Nodup) (hMem : k0 ∈ ks) (hi : idx < n)
    (hOther : ∀ k ∈ ks, ∀ i < n, (k ≠ k0 ∨ i ≠ idx) → g k i = f k i) :
    sumChainLegsInt g n ks = sumChainLegsInt f n ks - f k0 idx + g k0 idx := by
  unfold sumChainLegsInt
  have hRow0 : sumListInt (g k0) (List.range n) =
      sumListInt (f k0) (List.range n) - f k0 idx + g k0 idx :=
    sumListInt_update_one (f k0) (g k0) (List.range n) idx List.nodup_range (List.mem_range.mpr hi)
      (fun i hi' hne => hOther k0 hMem i (List.mem_range.mp hi') (Or.inr hne))
  have hOuter := sumListInt_update_one
    (fun k => sumListInt (f k) (List.range n))
    (fun k => sumListInt (g k) (List.range n))
    ks k0 hNd hMem (fun k hk hne =>
      sumListInt_congr (g k) (f k) (List.range n) (fun i hi' =>
        hOther k hk i (List.mem_range.mp hi') (Or.inl hne)))
  omega

theorem sumChainLegsInt_update_two {α : Type} [DecidableEq α]
    (f g : α → Nat → Int) (n : Nat) (ks : List α) (k1 k2 : α) (i1 i2 : Nat)
    (hNd : ks.Nodup) (hm1 : k1 ∈ ks) (hm2 : k2 ∈ ks) (hne : k1 ≠ k2 ∨ i1 ≠ i2)
    (hi1 : i1 < n) (hi2 : i2 < n)
    (hOther : ∀ k ∈ ks, ∀ i < n, (k ≠ k1 ∨ i ≠ i1) → (k ≠ k2 ∨ i ≠ i2) → g k i = f k i) :
    sumChainLegsInt g n ks = sumChainLegsInt f n ks - f k1 i1 - f k2 i2 + g k1 i1 + g k2 i2 := by
  let h : α → Nat → Int := fun k i => if k = k1 ∧ i = i1 then g k1 i1 else f k i
  have hAt1 : h k1 i1 = g k1 i1 := by simp [h]
  have hAt2 : h k2 i2 = f k2 i2 := by
    have hNot : ¬ (k2 = k1 ∧ i2 = i1) := fun ⟨a, b⟩ => hne.elim (fun h => h a.symm) (fun h => h b.symm)
    simp [h, hNot]
  have h1 : sumChainLegsInt h n ks = sumChainLegsInt f n ks - f k1 i1 + g k1 i1 := by
    rw [← hAt1]
    apply sumChainLegsInt_update_one f h n ks k1 i1 hNd hm1 hi1
    intro k _ i _ hNot
    have hki : ¬ (k = k1 ∧ i = i1) := fun ⟨a, b⟩ => hNot.elim (· a) (· b)
    simp [h, hki]
  have h2 : sumChainLegsInt g n ks = sumChainLegsInt h n ks - h k2 i2 + g k2 i2 := by
    apply sumChainLegsInt_update_one h g n ks k2 i2 hNd hm2 hi2
    intro k hk i hi' hNot2
    by_cases hki1 : k = k1 ∧ i = i1
    · rcases hki1 with ⟨rfl, rfl⟩
      simp [h]
    · simp only [h, hki1, ite_false]
      have hNot1 : k ≠ k1 ∨ i ≠ i1 := by
        by_cases hk1 : k = k1
        · exact Or.inr (fun hii => hki1 ⟨hk1, hii⟩)
        · exact Or.inl hk1
      exact hOther k hk i hi' hNot1 hNot2
  rw [hAt2, h1] at h2
  omega

theorem sumChainLegsInt_kShift_win {α : Type} (rawB entryK : α → Nat → Nat) (kSide dk : Nat)
    (n : Nat) (ks : List α) :
    sumChainLegsInt (fun k i => (rawB k i : Int) * ((entryK k i : Int) - ((kSide + dk : Nat) : Int))) n ks =
      sumChainLegsInt (fun k i => (rawB k i : Int) * ((entryK k i : Int) - (kSide : Int))) n ks -
      (sumChainLegs rawB n ks : Int) * (dk : Int) := by
  have hKey : ∀ k i,
      (rawB k i : Int) * ((entryK k i : Int) - ((kSide + dk : Nat) : Int)) +
      (rawB k i : Int) * (dk : Int) =
      (rawB k i : Int) * ((entryK k i : Int) - (kSide : Int)) := by
    intro k i
    have hsub : (entryK k i : Int) - ((kSide + dk : Nat) : Int) =
        (entryK k i : Int) - (kSide : Int) - (dk : Int) := by
      rw [Int.natCast_add]; omega
    rw [hsub, Int.mul_sub]
    omega
  have hAdd := sumChainLegsInt_add
    (fun k i => (rawB k i : Int) * ((entryK k i : Int) - ((kSide + dk : Nat) : Int)))
    (fun k i => (rawB k i : Int) * (dk : Int)) n ks
  have hCong : sumChainLegsInt
      (fun k i => (rawB k i : Int) * ((entryK k i : Int) - ((kSide + dk : Nat) : Int)) +
                  (rawB k i : Int) * (dk : Int)) n ks =
      sumChainLegsInt (fun k i => (rawB k i : Int) * ((entryK k i : Int) - (kSide : Int))) n ks :=
    sumChainLegsInt_congr _ _ n ks (fun k _ i _ => hKey k i)
  rw [hCong] at hAdd
  rw [sumChainLegsInt_mul_const_right, sumChainLegsInt_nat_cast] at hAdd
  omega

theorem sumChainLegsInt_kShift_lose {α : Type} (rawB entryK : α → Nat → Nat) (kSide dk : Nat)
    (n : Nat) (ks : List α) (hLe : dk ≤ kSide) :
    sumChainLegsInt (fun k i => (rawB k i : Int) * ((entryK k i : Int) - ((kSide - dk : Nat) : Int))) n ks =
      sumChainLegsInt (fun k i => (rawB k i : Int) * ((entryK k i : Int) - (kSide : Int))) n ks +
      (sumChainLegs rawB n ks : Int) * (dk : Int) := by
  have hcast : ((kSide - dk : Nat) : Int) = (kSide : Int) - (dk : Int) := Int.natCast_sub hLe
  have hKey : ∀ k i, (rawB k i : Int) * ((entryK k i : Int) - ((kSide - dk : Nat) : Int)) =
      (rawB k i : Int) * ((entryK k i : Int) - (kSide : Int)) + (rawB k i : Int) * (dk : Int) := by
    intro k i
    rw [hcast]
    have h1 : (entryK k i : Int) - ((kSide : Int) - (dk : Int)) =
        (entryK k i : Int) - (kSide : Int) + (dk : Int) := by omega
    rw [h1, Int.mul_add]
  rw [sumChainLegsInt_congr _ _ n ks (fun k _ i _ => hKey k i),
      sumChainLegsInt_add, sumChainLegsInt_mul_const_right, sumChainLegsInt_nat_cast]

/-! ### 2. Per-Leg Unrealized P&L & `ChainMktPnlSolventInv` -/

/-- Exact P&L fixed-point denominator `POS_SCALE * K_SCALE = 10^10`. -/
def D_PNL : Nat := POS_SCALE.toNat * K_SCALE.toNat

theorem D_PNL_pos : 0 < D_PNL := by decide

/-- Boolean predicate for a live `df` portfolio account. -/
def isLiveDexPflBool (df : DeploymentFacts) (a : ChainAcct) : Bool :=
  a.owner == df.percProgId && a.data.size == PflOff.size.toNat &&
    acctMagic a == MAGIC_PORTFOLIO && acctPflDex a == df.dexKey

theorem isLiveDexPflBool_eq_true_iff {df : DeploymentFacts} {a : ChainAcct} :
    isLiveDexPflBool df a = true ↔ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey := by
  unfold isLiveDexPflBool isLivePflAcct
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Raw basis of `pKey`'s active leg at `slotIdx` in market `mktKey` on `side`, or `0`. -/
def legSideRawBasis (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) (side : UInt8)
    (pKey : Pubkey) (slotIdx : Nat) : Nat :=
  match c.accts pKey with
  | none => 0
  | some p =>
    if isLiveDexPflBool df p && acctLegActive p slotIdx != 0 &&
       acctLegMarket p slotIdx == mktKey && acctLegSide p slotIdx == side
    then (acctLegRawBasis p slotIdx).toNat else 0

/-- `entryK` of `pKey`'s active leg at `slotIdx` in market `mktKey` on `side`, or `0`. -/
def legSideEntryK (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) (side : UInt8)
    (pKey : Pubkey) (slotIdx : Nat) : Nat :=
  match c.accts pKey with
  | none => 0
  | some p =>
    if isLiveDexPflBool df p && acctLegActive p slotIdx != 0 &&
       acctLegMarket p slotIdx == mktKey && acctLegSide p slotIdx == side
    then (acctLegEntryK p slotIdx).toNat else 0

/-- Exact signed unrealized P&L numerator `rawB * (entryK - kSide)` of `pKey`'s active leg
    at `slotIdx` in market `mktKey` on `side`, or `0` if inactive / other market / other side.
    Note: negative when the leg has positive unrealized gain (`kSide > entryK`), positive when
    the leg has positive unrealized loss (`entryK > kSide`). -/
def legSideUnrealInt (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) (side : UInt8)
    (kSide : Nat) (pKey : Pubkey) (slotIdx : Nat) : Int :=
  match c.accts pKey with
  | none => 0
  | some p =>
    if isLiveDexPflBool df p && acctLegActive p slotIdx != 0 &&
       acctLegMarket p slotIdx == mktKey && acctLegSide p slotIdx == side
    then ((acctLegRawBasis p slotIdx).toNat : Int) * (((acctLegEntryK p slotIdx).toNat : Int) - (kSide : Int))
    else 0

theorem legSideUnrealInt_eq_mul (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey)
    (side : UInt8) (kSide : Nat) (pKey : Pubkey) (slotIdx : Nat) :
    legSideUnrealInt df c mktKey side kSide pKey slotIdx =
      (legSideRawBasis df c mktKey side pKey slotIdx : Int) *
      ((legSideEntryK df c mktKey side pKey slotIdx : Int) - (kSide : Int)) := by
  unfold legSideUnrealInt legSideRawBasis legSideEntryK
  cases c.accts pKey with
  | none => simp
  | some p =>
    by_cases hC : (isLiveDexPflBool df p && acctLegActive p slotIdx != 0 &&
        acctLegMarket p slotIdx == mktKey && acctLegSide p slotIdx == side) = true
    · simp [hC]
    · simp [hC]

theorem legSideRawBasis_of_live {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey}
    {p : ChainAcct} {side : UInt8} {slotIdx : Nat}
    (hGet : c.accts pKey = some p) (hLive : isLivePflAcct df.percProgId p) (hDex : acctPflDex p = df.dexKey)
    (hAct : acctLegActive p slotIdx ≠ 0) (hMkt : acctLegMarket p slotIdx = mktKey) (hSide : acctLegSide p slotIdx = side) :
    legSideRawBasis df c mktKey side pKey slotIdx = (acctLegRawBasis p slotIdx).toNat := by
  unfold legSideRawBasis
  simp [hGet, isLiveDexPflBool_eq_true_iff.mpr ⟨hLive, hDex⟩, hAct, hMkt, hSide]

theorem legSideEntryK_of_live {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey}
    {p : ChainAcct} {side : UInt8} {slotIdx : Nat}
    (hGet : c.accts pKey = some p) (hLive : isLivePflAcct df.percProgId p) (hDex : acctPflDex p = df.dexKey)
    (hAct : acctLegActive p slotIdx ≠ 0) (hMkt : acctLegMarket p slotIdx = mktKey) (hSide : acctLegSide p slotIdx = side) :
    legSideEntryK df c mktKey side pKey slotIdx = (acctLegEntryK p slotIdx).toNat := by
  unfold legSideEntryK
  simp [hGet, isLiveDexPflBool_eq_true_iff.mpr ⟨hLive, hDex⟩, hAct, hMkt, hSide]

theorem legSideUnrealInt_of_live {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey}
    {p : ChainAcct} {side : UInt8} {kSide slotIdx : Nat}
    (hGet : c.accts pKey = some p) (hLive : isLivePflAcct df.percProgId p) (hDex : acctPflDex p = df.dexKey)
    (hAct : acctLegActive p slotIdx ≠ 0) (hMkt : acctLegMarket p slotIdx = mktKey) (hSide : acctLegSide p slotIdx = side) :
    legSideUnrealInt df c mktKey side kSide pKey slotIdx =
      ((acctLegRawBasis p slotIdx).toNat : Int) * (((acctLegEntryK p slotIdx).toNat : Int) - (kSide : Int)) := by
  rw [legSideUnrealInt_eq_mul, legSideRawBasis_of_live hGet hLive hDex hAct hMkt hSide,
      legSideEntryK_of_live hGet hLive hDex hAct hMkt hSide]

theorem legSideUnrealInt_zero_of_rawBasis_zero {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey}
    {side : UInt8} {kSide slotIdx : Nat}
    (hZero : legSideRawBasis df c mktKey side pKey slotIdx = 0) :
    legSideUnrealInt df c mktKey side kSide pKey slotIdx = 0 := by
  rw [legSideUnrealInt_eq_mul, hZero]
  simp

theorem legSideUnrealInt_zero_of_settled {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey}
    {side : UInt8} {kSide slotIdx : Nat}
    (hSet : legSideEntryK df c mktKey side pKey slotIdx = kSide) :
    legSideUnrealInt df c mktKey side kSide pKey slotIdx = 0 := by
  rw [legSideUnrealInt_eq_mul, hSet]
  simp

theorem legSideUnrealInt_zero_of_settled_or_zero {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey}
    {side : UInt8} {kSide slotIdx : Nat}
    (h : legSideRawBasis df c mktKey side pKey slotIdx = 0 ∨
         legSideEntryK df c mktKey side pKey slotIdx = kSide) :
    legSideUnrealInt df c mktKey side kSide pKey slotIdx = 0 :=
  h.elim legSideUnrealInt_zero_of_rawBasis_zero legSideUnrealInt_zero_of_settled

theorem legSideRawBasis_zero_of_other_side {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey}
    {p : ChainAcct} {side otherSide : UInt8} {slotIdx : Nat}
    (hGet : c.accts pKey = some p) (hSide : acctLegSide p slotIdx = side) (hNe : side ≠ otherSide) :
    legSideRawBasis df c mktKey otherSide pKey slotIdx = 0 := by
  unfold legSideRawBasis
  simp [hGet, hSide, hNe]

theorem legSideRawBasis_zero_of_inactive {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey}
    {p : ChainAcct} {side : UInt8} {slotIdx : Nat}
    (hGet : c.accts pKey = some p) (hCl : acctLegActive p slotIdx = 0 ∨ acctLegMarket p slotIdx ≠ mktKey) :
    legSideRawBasis df c mktKey side pKey slotIdx = 0 := by
  unfold legSideRawBasis
  rcases hCl with hAct | hMkt
  · simp [hGet, hAct]
  · simp [hGet, hMkt]

/-- **Chain-Level Market P&L Solvency Invariant (`ChainMktPnlSolventInv`)**:
    On a finite `Nodup` cover `pflKeys` of all live `df` portfolios in `c`, whenever `mktKey`
    is a live `df` market with `acctMktStatus m = STATUS_ACTIVE`:
    1. Balanced open interest (`oiLong = oiShort`) and exact chain-wide raw basis sums,
    2. `oiLong ≤ rawBasisLong`, `oiShort ≤ rawBasisShort`,
    3. Derived-ADL upper bounds `rawBasisLong * adlLong ≤ oiLong * ADL_ONE` and `Short`,
    4. Exact integer P&L solvency:
       `realizedPool * D_PNL + unrealLong + unrealShort ≥ (totalPosPnl + insFronted) * D_PNL`. -/
def ChainMktPnlSolventInv (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey)
    (pflKeys : List Pubkey) : Prop :=
  pflKeys.Nodup ∧
  (∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
    pKey ∈ pflKeys) ∧
  (∀ m, c.accts mktKey = some m → isLiveMktAcct df.percProgId m → acctMktDex m = df.dexKey →
    acctMktStatus m = STATUS_ACTIVE →
    (acctMktOiLong m).toNat = (acctMktOiShort m).toNat ∧
    (acctMktRawBasisLong m).toNat = sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
    (acctMktRawBasisShort m).toNat = sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧
    (acctMktOiLong m).toNat ≤ (acctMktRawBasisLong m).toNat ∧
    (acctMktOiShort m).toNat ≤ (acctMktRawBasisShort m).toNat ∧
    (acctMktRawBasisLong m).toNat * (acctMktAdlLong m).toNat ≤ (acctMktOiLong m).toNat * ADL_ONE.toNat ∧
    (acctMktRawBasisShort m).toNat * (acctMktAdlShort m).toNat ≤ (acctMktOiShort m).toNat * ADL_ONE.toNat ∧
    ((acctMktRealizedPool m).toNat : Int) * D_PNL +
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys +
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys ≥
      (((acctMktTotalPosPnl m).toNat : Int) + (acctMktInsFronted m).toNat) * D_PNL)

/-! ### 3. Pure Arithmetic Leaf Lemmas (Gap 4 + `maxFrontBps = 5000` Insurance Custody) -/

theorem gap4_deriveAdl_mul_le_oi (adlOne oi r : Nat) (hOi : oi ≤ r) :
    let adl := if r = 0 ∨ oi ≥ r then adlOne else (adlOne * oi) / r
    r * adl ≤ oi * adlOne := by
  intro adl
  by_cases h : r = 0 ∨ oi ≥ r
  · rcases h with rfl | hge
    · have hadl : adl = adlOne := by simp [adl]
      rw [hadl]; simp
    · have h2 : oi = r := Nat.le_antisymm hOi hge
      have hadl : adl = adlOne := by simp [adl, hge]
      rw [hadl, h2]
      exact Nat.le_refl _
  · have hadl : adl = (adlOne * oi) / r := by simp [adl, h]
    rw [hadl]
    calc r * ((adlOne * oi) / r)
        = (adlOne * oi) / r * r := Nat.mul_comm _ _
      _ ≤ adlOne * oi := Nat.div_mul_le_self _ _
      _ = oi * adlOne := Nat.mul_comm _ _

theorem gap4_applySidePay_win_mul_le_lose_mul (adlOne oi rW rL deltaK : Nat)
    (hAdlOne : 0 < adlOne) (hOiW : oi ≤ rW) (hOiL : oi ≤ rL) :
    let adlW := if rW = 0 ∨ oi ≥ rW then adlOne else (adlOne * oi) / rW
    let dkW := (adlW * deltaK) / adlOne
    let dkL := if rL = 0 then deltaK else (oi * deltaK + rL - 1) / rL
    rW * dkW ≤ rL * dkL := by
  intro adlW dkW dkL
  have hAdlMul : rW * adlW ≤ oi * adlOne := gap4_deriveAdl_mul_le_oi adlOne oi rW hOiW
  have hStep1 : dkW * adlOne ≤ adlW * deltaK := Nat.div_mul_le_self _ _
  have hLhsBound : (rW * dkW) * adlOne ≤ (oi * deltaK) * adlOne := by
    calc (rW * dkW) * adlOne
        = rW * (dkW * adlOne) := Nat.mul_assoc _ _ _
      _ ≤ rW * (adlW * deltaK) := Nat.mul_le_mul_left rW hStep1
      _ = (rW * adlW) * deltaK := (Nat.mul_assoc _ _ _).symm
      _ ≤ (oi * adlOne) * deltaK := Nat.mul_le_mul_right deltaK hAdlMul
      _ = (oi * deltaK) * adlOne := by rw [Nat.mul_assoc, Nat.mul_comm adlOne deltaK, ← Nat.mul_assoc]
  have hLhsLe : rW * dkW ≤ oi * deltaK := Nat.le_of_mul_le_mul_right hLhsBound hAdlOne
  have hPart2 : oi * deltaK ≤ rL * dkL := by
    by_cases hRl : rL = 0
    · have hOi0 : oi = 0 := by omega
      simp [dkL, hRl, hOi0]
    · have hRlPos : 0 < rL := Nat.pos_of_ne_zero hRl
      have hDkL : dkL = (oi * deltaK + rL - 1) / rL := by simp [dkL, hRl]
      have h1 := Nat.div_add_mod (oi * deltaK + rL - 1) rL
      have h2 := Nat.mod_lt (oi * deltaK + rL - 1) hRlPos
      rw [hDkL]
      omega
  exact Nat.le_trans hLhsLe hPart2

theorem gap4_pnl_solvent_preserved_by_sidePay
    (pool fronted totPnl D rW rL dkW dkL : Nat) (unrealW unrealL : Int)
    (hInv : (pool : Int) * D + unrealW + unrealL ≥ ((totPnl : Int) + fronted) * D)
    (hPay : rW * dkW ≤ rL * dkL) :
    (pool : Int) * D + (unrealW - (rW : Int) * dkW) + (unrealL + (rL : Int) * dkL) ≥
      ((totPnl : Int) + fronted) * D := by
  have h1 : (rW : Int) * (dkW : Int) ≤ (rL : Int) * (dkL : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    exact Int.ofNat_le.mpr hPay
  omega

theorem gap4_pnl_solvent_preserved_by_realize_1to1
    (pool fronted totPnl D posPnl : Nat) (unreal : Int)
    (hLePool : posPnl ≤ pool) (hLeTot : posPnl ≤ totPnl)
    (hInv : (pool : Int) * D + unreal ≥ ((totPnl : Int) + fronted) * D) :
    ((pool - posPnl : Nat) : Int) * D + unreal ≥ (((totPnl - posPnl : Nat) : Int) + fronted) * D := by
  rw [Int.ofNat_sub hLePool, Int.ofNat_sub hLeTot, Int.sub_mul]
  have h4 : (((totPnl : Int) - (posPnl : Int)) + fronted) * D =
      ((totPnl : Int) + fronted) * D - (posPnl : Int) * D := by
    rw [Int.add_mul, Int.sub_mul, Int.add_mul]; omega
  rw [h4]
  omega

theorem gap4_pnl_solvent_preserved_by_realize_fronted
    (pool fronted totPnl D posPnl : Nat) (unreal : Int)
    (hLeTot : posPnl ≤ totPnl)
    (hInv : (pool : Int) * D + unreal ≥ ((totPnl : Int) + fronted) * D) :
    let fromR := min posPnl pool
    let fromIns := posPnl - fromR
    ((pool - fromR : Nat) : Int) * D + unreal ≥
      (((totPnl - posPnl : Nat) : Int) + (fronted + fromIns : Nat)) * D := by
  intro fromR fromIns
  by_cases h : posPnl ≤ pool
  · have hmin : fromR = posPnl := Nat.min_eq_left h
    have hfromIns : fromIns = 0 := by show posPnl - fromR = 0; rw [hmin, Nat.sub_self]
    have hcast1 : ((pool - fromR : Nat) : Int) = (pool : Int) - posPnl := by
      rw [hmin]; exact Int.ofNat_sub h
    have hcast2 : (((totPnl - posPnl : Nat) : Int) + (fronted + fromIns : Nat)) =
        ((totPnl : Int) + fronted) - posPnl := by
      rw [hfromIns, Int.ofNat_sub hLeTot]; simp; omega
    rw [hcast1, hcast2, Int.sub_mul, Int.sub_mul]
    omega
  · have hle : pool ≤ posPnl := by omega
    have hmin : fromR = pool := Nat.min_eq_right hle
    have hfromIns : fromIns = posPnl - pool := by show posPnl - fromR = posPnl - pool; rw [hmin]
    have hcast1 : ((pool - fromR : Nat) : Int) = 0 := by rw [hmin]; simp
    have hcast2 : (((totPnl - posPnl : Nat) : Int) + (fronted + fromIns : Nat)) =
        ((totPnl : Int) + fronted) - pool := by
      rw [hfromIns, Int.ofNat_sub hLeTot, Int.natCast_add, Int.ofNat_sub hle]
      omega
    rw [hcast1, hcast2, Int.sub_mul]
    simp only [Int.zero_mul, Int.zero_add]
    omega

theorem gap4_zero_unreal_implies_pool_ge_totPnl_plus_fronted
    (pool fronted totPnl D : Nat) (hD : 0 < D)
    (hInv : (pool : Int) * D + 0 ≥ ((totPnl : Int) + fronted) * D) :
    totPnl + fronted ≤ pool ∧ totPnl ≤ pool := by
  have h1 : ((totPnl + fronted : Nat) : Int) * (D : Int) ≤ (pool : Int) * (D : Int) := by
    rw [Int.natCast_add]; omega
  have h2 : (totPnl + fronted) * D ≤ pool * D := by exact_mod_cast h1
  have h3 : totPnl + fronted ≤ pool := Nat.le_of_mul_le_mul_right h2 hD
  exact ⟨h3, Nat.le_trans (Nat.le_add_right totPnl fronted) h3⟩

theorem gap4_active_buffer_nonzero_implies_full_shortfall_paid (sf buf : Nat)
    (hActiveAfter : 0 < buf - min sf buf) :
    min sf buf = sf := by
  by_cases h : sf ≤ buf
  · exact Nat.min_eq_left h
  · have hmin : min sf buf = buf := Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))
    rw [hmin, Nat.sub_self] at hActiveAfter
    exact absurd hActiveAfter (Nat.lt_irrefl 0)

theorem gap4_win_gain_mul_D_le (rawB diff D gain : Nat)
    (hGain : gain ≤ (rawB * diff) / D) :
    gain * D ≤ rawB * diff :=
  Nat.le_trans (Nat.mul_le_mul_right D hGain) (Nat.div_mul_le_self (rawB * diff) D)

theorem gap4_loss_ceil_mul_D_ge (rawB diff D : Nat) (hD : 0 < D) :
    rawB * diff ≤ ((rawB * diff + D - 1) / D) * D := by
  have h1 := Nat.div_add_mod (rawB * diff + D - 1) D
  rw [Nat.mul_comm] at h1
  have h2 := Nat.mod_lt (rawB * diff + D - 1) hD
  omega

theorem gap4_pnl_solvent_preserved_by_win_settle
    (pool fronted totPnl D rawB kSide entryK gain : Nat) (unrealOther : Int)
    (hK : entryK ≤ kSide) (hGain : gain * D ≤ rawB * (kSide - entryK))
    (hInv : (pool : Int) * D + (unrealOther + (rawB : Int) * ((entryK : Int) - kSide)) ≥
      ((totPnl : Int) + fronted) * D) :
    (pool : Int) * D + unrealOther ≥ (((totPnl + gain : Nat) : Int) + fronted) * D := by
  have h1 : (gain : Int) * (D : Int) ≤ (rawB : Int) * ((kSide - entryK : Nat) : Int) := by
    have h := Int.ofNat_le.mpr hGain
    rwa [Int.natCast_mul, Int.natCast_mul] at h
  have h2 : (entryK : Int) - (kSide : Int) = -((kSide - entryK : Nat) : Int) := by omega
  have h3 : (rawB : Int) * ((entryK : Int) - (kSide : Int)) =
      -((rawB : Int) * ((kSide - entryK : Nat) : Int)) := by rw [h2, Int.mul_neg]
  rw [h3] at hInv
  have h4 : (((totPnl + gain : Nat) : Int) + (fronted : Int)) * (D : Int) =
      ((totPnl : Int) + (fronted : Int)) * (D : Int) + (gain : Int) * (D : Int) := by
    rw [Int.natCast_add, Int.add_mul, Int.add_mul, Int.add_mul]; omega
  rw [h4]
  omega

theorem gap4_pnl_solvent_preserved_by_loss_settle_active
    (pool fronted totPnl D rawB kSide entryK loss pnlBurned capIn : Nat) (unrealOther : Int)
    (hK : kSide ≤ entryK) (hLoss : rawB * (entryK - kSide) ≤ loss * D)
    (hFull : pnlBurned + capIn = loss) (hBurn : pnlBurned ≤ totPnl)
    (hInv : (pool : Int) * D + (unrealOther + (rawB : Int) * ((entryK : Int) - kSide)) ≥
      ((totPnl : Int) + fronted) * D) :
    ((pool + (capIn - min fronted capIn) : Nat) : Int) * D + unrealOther ≥
      (((totPnl - pnlBurned : Nat) : Int) + ((fronted - min fronted capIn : Nat) : Int)) * D := by
  rw [Int.natCast_add, Int.natCast_sub (Nat.min_le_right fronted capIn),
      Int.natCast_sub (Nat.min_le_left fronted capIn), Int.natCast_sub hBurn]
  have hLoss' : (rawB : Int) * ((entryK : Int) - kSide) ≤ (loss : Int) * D := by
    have h5 : ((rawB * (entryK - kSide) : Nat) : Int) ≤ ((loss * D : Nat) : Int) := Int.ofNat_le.mpr hLoss
    rwa [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub hK] at h5
  have hFull' : (loss : Int) = (pnlBurned : Int) + (capIn : Int) := by
    have h6 : ((pnlBurned + capIn : Nat) : Int) = (loss : Int) := by rw [hFull]
    rw [Int.natCast_add] at h6
    exact h6.symm
  have hLoss'' : (rawB : Int) * ((entryK : Int) - kSide) ≤ ((pnlBurned : Int) + (capIn : Int)) * D := by
    rw [← hFull']; exact hLoss'
  simp only [Int.add_mul, Int.sub_mul] at hInv hLoss'' ⊢
  omega

theorem gap4_potMutex_and_solvent_zero_unreal_implies_insFronted_zero_and_full_repay
    (pool totPnl fronted cumFronted cumRepaid : Nat)
    (hSolv : totPnl + fronted ≤ pool)
    (hMutex : pool = 0 ∨ fronted = 0)
    (hCounter : fronted + cumRepaid = cumFronted) :
    fronted = 0 ∧ totPnl ≤ pool ∧ cumRepaid = cumFronted := by
  rcases hMutex with rfl | rfl <;> omega

theorem ins_noloss_at_5000_when_fronted_repaid
    (ins0 fronted0 insN frontedN deposits withdrawals : Nat)
    (hCon : insN + frontedN + withdrawals ≥ ins0 + fronted0 + deposits)
    (hF0 : fronted0 = 0) (hFN : frontedN = 0) (hW : withdrawals = 0) :
    insN ≥ ins0 := by
  subst hF0 hFN hW; omega

theorem ins_total_equity_preserved_on_front (ins fronted fromIns : Nat) (hLe : fromIns ≤ ins) :
    (ins - fromIns) + (fronted + fromIns) = ins + fronted := by omega

theorem ins_total_equity_preserved_on_repay (ins fronted repay : Nat) (hLe : repay ≤ fronted) :
    (ins + repay) + (fronted - repay) = ins + fronted := by omega

theorem ins_total_equity_preserved_on_deposit (ins fronted amt : Nat) :
    (ins + amt) + fronted = ins + fronted + amt := by omega

theorem ins_total_equity_nondec_on_dust_sweep (ins fronted dust : Nat) :
    (ins + dust) + fronted ≥ ins + fronted := by omega

/-! ### 4. Chain-Level Preservation Theorems for `ChainMktPnlSolventInv` -/

/-- **Genesis (`CreateMarket`)**: a freshly initialized active market with zero OI, raw basis,
    realized pool, positive P&L, and insurance fronted, and no existing active legs on `mktKey`,
    establishes `ChainMktPnlSolventInv`. -/
theorem pnlSolventInv_genesis {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey}
    {pflKeys : List Pubkey} {m : ChainAcct}
    (hNd : pflKeys.Nodup)
    (hCover : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMkt : c.accts mktKey = some m)
    (hOiL0 : acctMktOiLong m = 0) (hOiS0 : acctMktOiShort m = 0)
    (hRL0 : acctMktRawBasisLong m = 0) (hRS0 : acctMktRawBasisShort m = 0)
    (hPool0 : acctMktRealizedPool m = 0) (hTot0 : acctMktTotalPosPnl m = 0)
    (hFront0 : acctMktInsFronted m = 0)
    (hNoLegs : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p → isLivePflAcct df.percProgId p →
      acctPflDex p = df.dexKey → ∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarket p i ≠ mktKey) :
    ChainMktPnlSolventInv df c mktKey pflKeys := by
  refine ⟨hNd, hCover, fun m' hM' hLiveM hDexM _ => ?_⟩
  rw [hMkt] at hM'; cases hM'
  have hLegRaw0 : ∀ side : UInt8, ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c mktKey side pKey i = 0 := by
    intro side pKey hk i hi
    unfold legSideRawBasis
    cases hGet : c.accts pKey with
    | none => rfl
    | some p =>
      by_cases hC : (isLiveDexPflBool df p && acctLegActive p i != 0 &&
          acctLegMarket p i == mktKey && acctLegSide p i == side) = true
      · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hC
        obtain ⟨⟨⟨hL, hA⟩, hM⟩, _⟩ := hC
        obtain ⟨hLP, hDP⟩ := isLiveDexPflBool_eq_true_iff.mp hL
        exact absurd hM (hNoLegs pKey hk p hGet hLP hDP i hi hA)
      · simp [hC]
  have hUn0 : ∀ side : UInt8, ∀ kSide : Nat,
      sumChainLegsInt (legSideUnrealInt df c mktKey side kSide) MAX_LEGS.toNat pflKeys = 0 := by
    intro side kSide
    apply sumChainLegsInt_zero_of_all_zero
    intro k hk i hi
    exact legSideUnrealInt_zero_of_rawBasis_zero (hLegRaw0 side k hk i hi)
  refine ⟨by rw [hOiL0, hOiS0],
    by rw [hRL0]; exact ((sumChainLegs_eq_zero_iff _ _ _).mpr (hLegRaw0 SIDE_LONG)).symm,
    by rw [hRS0]; exact ((sumChainLegs_eq_zero_iff _ _ _).mpr (hLegRaw0 SIDE_SHORT)).symm,
    by rw [hOiL0, hRL0]; exact Nat.le_refl _,
    by rw [hOiS0, hRS0]; exact Nat.le_refl _,
    by rw [hRL0, hOiL0]; simp,
    by rw [hRS0, hOiS0]; simp,
    ?_⟩
  rw [hPool0, hTot0, hFront0, hUn0 SIDE_LONG, hUn0 SIDE_SHORT]
  simp

/-- **Frame Preservation (field-level)**: preserved whenever `c'` adds no uncovered live `df`
    portfolios, preserves all `mktKey` legs on `pflKeys`, and any active live `df` market `m'`
    at `mktKey` matches a live active `m` in `c` on the P&L-solvency fields. -/
theorem pnlSolventInv_preserved_by_frame {df : DeploymentFacts} {c c' : Chain}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hLegsSame : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c' mktKey SIDE_LONG pKey i = legSideEntryK df c mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c' mktKey SIDE_SHORT pKey i = legSideEntryK df c mktKey SIDE_SHORT pKey i)
    (hMktSame : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, hBody⟩ := hInv
  refine ⟨hNd, hCover', fun m' hM' hLiveM' hDexM' hAct' => ?_⟩
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS, hPool, hTot, hFr⟩ :=
    hMktSame m' hM' hLiveM' hDexM' hAct'
  obtain ⟨hOiEq, hSumL, hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, hSolv⟩ := hBody m hM hLiveM hDexM hAct
  have hSumRawL : sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys :=
    sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).1)
  have hSumRawS : sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys :=
    sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).2.1)
  have hUnL : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m').toNat) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys := by
    rw [hKL]
    apply sumChainLegsInt_congr
    intro k hk i hi
    rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).1, (hLegsSame k hk i hi).2.2.1]
  have hUnS : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m').toNat) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys := by
    rw [hKS]
    apply sumChainLegsInt_congr
    intro k hk i hi
    rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).2.1, (hLegsSame k hk i hi).2.2.2]
  rw [hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hPool, hTot, hFr] at *
  refine ⟨hOiEq, by rw [hSumRawL]; exact hSumL, by rw [hSumRawS]; exact hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, ?_⟩
  rw [hUnL, hUnS]
  exact hSolv

/-- **Account-level Frame Preservation**: convenience specialization when `mktKey` and every
    `pKey ∈ pflKeys` are completely unchanged between `c` and `c'`. -/
theorem pnlSolventInv_preserved_by_acct_frame {df : DeploymentFacts} {c c' : Chain}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMktEq : c'.accts mktKey = c.accts mktKey)
    (hPflsEq : ∀ pKey ∈ pflKeys, c'.accts pKey = c.accts pKey) :
    ChainMktPnlSolventInv df c' mktKey pflKeys :=
  pnlSolventInv_preserved_by_frame hInv hCover'
    (fun pKey hk i _ => by simp [legSideRawBasis, legSideEntryK, hPflsEq pKey hk])
    (fun m' hM' hL hD hA => ⟨m', by rw [← hMktEq]; exact hM', hL, hD, hA,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- **Add Fresh Portfolio (`InitPortfolio`)**: preserved when `pNew ∉ pflKeys` is added with
    all legs inactive (zero raw basis on `mktKey`), leaving `mktKey` and existing portfolios unchanged. -/
theorem pnlSolventInv_preserved_by_add_fresh_pfl {df : DeploymentFacts} {c c' : Chain}
    {mktKey pNew : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hNotMem : pNew ∉ pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pNew :: pflKeys)
    (hLegsSame : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c' mktKey SIDE_LONG pKey i = legSideEntryK df c mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c' mktKey SIDE_SHORT pKey i = legSideEntryK df c mktKey SIDE_SHORT pKey i)
    (hFreshZero : ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pNew i = 0 ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pNew i = 0)
    (hMktSame : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m) :
    ChainMktPnlSolventInv df c' mktKey (pNew :: pflKeys) := by
  obtain ⟨hNd, _, hBody⟩ := hInv
  refine ⟨List.nodup_cons.mpr ⟨hNotMem, hNd⟩, hCover', fun m' hM' hLiveM' hDexM' hAct' => ?_⟩
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS, hPool, hTot, hFr⟩ :=
    hMktSame m' hM' hLiveM' hDexM' hAct'
  obtain ⟨hOiEq, hSumL, hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, hSolv⟩ := hBody m hM hLiveM hDexM hAct
  have hRawConsL : sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat (pNew :: pflKeys) =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys := by
    rw [sumChainLegs_add_fresh_key _ _ _ pNew (fun i hi => (hFreshZero i hi).1)]
    exact sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).1)
  have hRawConsS : sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat (pNew :: pflKeys) =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys := by
    rw [sumChainLegs_add_fresh_key _ _ _ pNew (fun i hi => (hFreshZero i hi).2)]
    exact sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).2.1)
  have hUnConsL : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m').toNat) MAX_LEGS.toNat (pNew :: pflKeys) =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys := by
    rw [sumChainLegsInt_cons_zero _ _ _ _ (fun i hi => legSideUnrealInt_zero_of_rawBasis_zero (hFreshZero i hi).1), hKL]
    apply sumChainLegsInt_congr
    intro k hk i hi
    rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).1, (hLegsSame k hk i hi).2.2.1]
  have hUnConsS : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m').toNat) MAX_LEGS.toNat (pNew :: pflKeys) =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys := by
    rw [sumChainLegsInt_cons_zero _ _ _ _ (fun i hi => legSideUnrealInt_zero_of_rawBasis_zero (hFreshZero i hi).2), hKS]
    apply sumChainLegsInt_congr
    intro k hk i hi
    rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).2.1, (hLegsSame k hk i hi).2.2.2]
  rw [hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hPool, hTot, hFr] at *
  refine ⟨hOiEq, by rw [hRawConsL]; exact hSumL, by rw [hRawConsS]; exact hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, ?_⟩
  rw [hUnConsL, hUnConsS]
  exact hSolv

/-- **`applySidePay` Preservation (general inequality form)**: preserved whenever `kWin' = kWin + dkW`,
    `kLose' = kLose - dkL` (`dkL ≤ kLose`), and `rWin * dkW ≤ rLose * dkL`. -/
theorem pnlSolventInv_preserved_by_sidePay_gen {df : DeploymentFacts} {c c' : Chain}
    {mktKey : Pubkey} {pflKeys : List Pubkey} (winLong : Bool) (dkW dkL : Nat)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hLegsSame : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c' mktKey SIDE_LONG pKey i = legSideEntryK df c mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c' mktKey SIDE_SHORT pKey i = legSideEntryK df c mktKey SIDE_SHORT pKey i)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        (if winLong then
          (acctMktKLong m').toNat = (acctMktKLong m).toNat + dkW ∧
          dkL ≤ (acctMktKShort m).toNat ∧
          (acctMktKShort m').toNat = (acctMktKShort m).toNat - dkL ∧
          (acctMktRawBasisLong m).toNat * dkW ≤ (acctMktRawBasisShort m).toNat * dkL
        else
          (acctMktKShort m').toNat = (acctMktKShort m).toNat + dkW ∧
          dkL ≤ (acctMktKLong m).toNat ∧
          (acctMktKLong m').toNat = (acctMktKLong m).toNat - dkL ∧
          (acctMktRawBasisShort m).toNat * dkW ≤ (acctMktRawBasisLong m).toNat * dkL)) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, hBody⟩ := hInv
  refine ⟨hNd, hCover', fun m' hM' hLiveM' hDexM' hAct' => ?_⟩
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hPool, hTot, hFr, hKStep⟩ :=
    hMktStep m' hM' hLiveM' hDexM' hAct'
  obtain ⟨hOiEq, hSumL, hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, hSolv⟩ := hBody m hM hLiveM hDexM hAct
  have hRawL' : sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys :=
    sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).1)
  have hRawS' : sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys :=
    sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).2.1)
  have hUnCongL : ∀ kSide : Nat,
      sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG kSide) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (fun k i => (legSideRawBasis df c mktKey SIDE_LONG k i : Int) *
        ((legSideEntryK df c mktKey SIDE_LONG k i : Int) - (kSide : Int))) MAX_LEGS.toNat pflKeys := by
    intro kSide
    apply sumChainLegsInt_congr; intro k hk i hi
    rw [legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).1, (hLegsSame k hk i hi).2.2.1]
  have hUnCongS : ∀ kSide : Nat,
      sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT kSide) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (fun k i => (legSideRawBasis df c mktKey SIDE_SHORT k i : Int) *
        ((legSideEntryK df c mktKey SIDE_SHORT k i : Int) - (kSide : Int))) MAX_LEGS.toNat pflKeys := by
    intro kSide
    apply sumChainLegsInt_congr; intro k hk i hi
    rw [legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).2.1, (hLegsSame k hk i hi).2.2.2]
  have hPreEq : ∀ side : UInt8, ∀ kSide : Nat,
      sumChainLegsInt (fun k i => (legSideRawBasis df c mktKey side k i : Int) *
        ((legSideEntryK df c mktKey side k i : Int) - (kSide : Int))) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey side kSide) MAX_LEGS.toNat pflKeys := by
    intro side kSide
    apply sumChainLegsInt_congr
    intro k _ i _
    exact (legSideUnrealInt_eq_mul df c mktKey side kSide k i).symm
  rw [hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hPool, hTot, hFr]
  refine ⟨hOiEq, by rw [hRawL']; exact hSumL, by rw [hRawS']; exact hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, ?_⟩
  cases winLong
  · simp only [Bool.false_eq_true, ↓reduceIte] at hKStep
    obtain ⟨hKS', hLeKL, hKL', hPay⟩ := hKStep
    rw [hKL', hKS', hUnCongL _, hUnCongS _]
    rw [sumChainLegsInt_kShift_lose _ _ _ _ _ _ hLeKL,
        sumChainLegsInt_kShift_win _ _ _ _ _ _,
        hPreEq SIDE_LONG _, hPreEq SIDE_SHORT _, ← hSumL, ← hSumS]
    have hSolv' : ((acctMktRealizedPool m).toNat : Int) * D_PNL +
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys +
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys ≥
        (((acctMktTotalPosPnl m).toNat : Int) + (acctMktInsFronted m).toNat) * D_PNL := by omega
    have hRes := gap4_pnl_solvent_preserved_by_sidePay
      (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat D_PNL
      (acctMktRawBasisShort m).toNat (acctMktRawBasisLong m).toNat dkW dkL _ _ hSolv' hPay
    omega
  · simp only [↓reduceIte] at hKStep
    obtain ⟨hKL', hLeKS, hKS', hPay⟩ := hKStep
    rw [hKL', hKS', hUnCongL _, hUnCongS _]
    rw [sumChainLegsInt_kShift_win _ _ _ _ _ _,
        sumChainLegsInt_kShift_lose _ _ _ _ _ _ hLeKS,
        hPreEq SIDE_LONG _, hPreEq SIDE_SHORT _, ← hSumL, ← hSumS]
    exact gap4_pnl_solvent_preserved_by_sidePay
      (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat D_PNL
      (acctMktRawBasisLong m).toNat (acctMktRawBasisShort m).toNat dkW dkL _ _ hSolv hPay

/-- **`applySidePay` Preservation (exact `Program.applySidePay` formulas)**:
    preserved when `kWin' = kWin + dkW` with `dkW = (adlWin * deltaK) / ADL_ONE`, and
    `kLose' = kLose - dkL` with `dkL = if rLose = 0 then deltaK else (oiLose * deltaK + rLose - 1) / rLose`. -/
theorem pnlSolventInv_preserved_by_sidePay {df : DeploymentFacts} {c c' : Chain}
    {mktKey : Pubkey} {pflKeys : List Pubkey} (winLong : Bool) (deltaK dkW dkL : Nat)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hLegsSame : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c' mktKey SIDE_LONG pKey i = legSideEntryK df c mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c' mktKey SIDE_SHORT pKey i = legSideEntryK df c mktKey SIDE_SHORT pKey i)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        (if winLong then
          dkW = ((acctMktAdlLong m).toNat * deltaK) / ADL_ONE.toNat ∧
          dkL = (if (acctMktRawBasisShort m).toNat = 0 then deltaK
                 else ((acctMktOiShort m).toNat * deltaK + (acctMktRawBasisShort m).toNat - 1) / (acctMktRawBasisShort m).toNat) ∧
          (acctMktKLong m').toNat = (acctMktKLong m).toNat + dkW ∧
          dkL ≤ (acctMktKShort m).toNat ∧
          (acctMktKShort m').toNat = (acctMktKShort m).toNat - dkL
        else
          dkW = ((acctMktAdlShort m).toNat * deltaK) / ADL_ONE.toNat ∧
          dkL = (if (acctMktRawBasisLong m).toNat = 0 then deltaK
                 else ((acctMktOiLong m).toNat * deltaK + (acctMktRawBasisLong m).toNat - 1) / (acctMktRawBasisLong m).toNat) ∧
          (acctMktKShort m').toNat = (acctMktKShort m).toNat + dkW ∧
          dkL ≤ (acctMktKLong m).toNat ∧
          (acctMktKLong m').toNat = (acctMktKLong m).toNat - dkL)) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  have hInvCopy := hInv
  obtain ⟨_, _, hBody⟩ := hInvCopy
  apply pnlSolventInv_preserved_by_sidePay_gen winLong dkW dkL hInv hCover' hLegsSame
  intro m' hM' hLiveM' hDexM' hAct'
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hPool, hTot, hFr, hKStep⟩ :=
    hMktStep m' hM' hLiveM' hDexM' hAct'
  obtain ⟨hOiEq, _, _, hLeL, hLeS, hAdlMulL, hAdlMulS, _⟩ := hBody m hM hLiveM hDexM hAct
  refine ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hPool, hTot, hFr, ?_⟩
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  have sidePay_bound : ∀ rW adlW oiW oiL rL : Nat,
      rW * adlW ≤ oiW * ADL_ONE.toNat → oiW = oiL → oiL ≤ rL →
      dkW = (adlW * deltaK) / ADL_ONE.toNat →
      dkL = (if rL = 0 then deltaK else (oiL * deltaK + rL - 1) / rL) →
      rW * dkW ≤ rL * dkL := by
    intro rW adlW oiW oiL rL hAdl hOiEq' hOiLe hDkW hDkL
    have hStep1 : dkW * ADL_ONE.toNat ≤ adlW * deltaK := by
      rw [hDkW]; exact Nat.div_mul_le_self _ _
    have hLhsBound : (rW * dkW) * ADL_ONE.toNat ≤ (oiW * deltaK) * ADL_ONE.toNat := by
      calc (rW * dkW) * ADL_ONE.toNat
          = rW * (dkW * ADL_ONE.toNat) := Nat.mul_assoc _ _ _
        _ ≤ rW * (adlW * deltaK) := Nat.mul_le_mul_left rW hStep1
        _ = (rW * adlW) * deltaK := (Nat.mul_assoc _ _ _).symm
        _ ≤ (oiW * ADL_ONE.toNat) * deltaK := Nat.mul_le_mul_right deltaK hAdl
        _ = (oiW * deltaK) * ADL_ONE.toNat := by rw [Nat.mul_assoc, Nat.mul_comm ADL_ONE.toNat deltaK, ← Nat.mul_assoc]
    have hLhsLe : rW * dkW ≤ oiL * deltaK := by
      rw [← hOiEq']; exact Nat.le_of_mul_le_mul_right hLhsBound hOnePos
    have hPart2 : oiL * deltaK ≤ rL * dkL := by
      rw [hDkL]
      by_cases hRl0 : rL = 0
      · have hOi0 : oiL = 0 := by omega
        simp [hRl0, hOi0]
      · have hRlPos : 0 < rL := Nat.pos_of_ne_zero hRl0
        simp only [hRl0, ↓reduceIte]
        have h1 := gap4_loss_ceil_mul_D_ge oiL deltaK rL hRlPos
        rwa [Nat.mul_comm rL _]
    exact Nat.le_trans hLhsLe hPart2
  cases winLong
  · simp only [Bool.false_eq_true, ↓reduceIte] at hKStep ⊢
    obtain ⟨hDkW, hDkL, hKS', hLeKL, hKL'⟩ := hKStep
    exact ⟨hKS', hLeKL, hKL', sidePay_bound _ _ _ _ _ hAdlMulS hOiEq.symm hLeL hDkW hDkL⟩
  · simp only [↓reduceIte] at hKStep ⊢
    obtain ⟨hDkW, hDkL, hKL', hLeKS, hKS'⟩ := hKStep
    exact ⟨hKL', hLeKS, hKS', sidePay_bound _ _ _ _ _ hAdlMulL hOiEq hLeS hDkW hDkL⟩

/-- **Win Settlement Preservation**: preserved when one active leg `(pKey, slotIdx)` on
    `mktKey` (`side = SIDE_LONG` or `SIDE_SHORT`) settles a win (`entryK' = kSide`,
    `totalPosPnl' = totalPosPnl + gain`, `gain ≤ rawB * (kSide - entryK) / D_PNL`). -/
theorem pnlSolventInv_preserved_by_win_settle {df : DeploymentFacts} {c c' : Chain}
    {mktKey pKey : Pubkey} {pflKeys : List Pubkey} {p : ChainAcct}
    {side : UInt8} {slotIdx gain : Nat}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ k acct, c'.accts k = some acct → isLivePflAcct df.percProgId acct → acctPflDex acct = df.dexKey → k ∈ pflKeys)
    (hSlot : slotIdx < MAX_LEGS.toNat)
    (hPfl : c.accts pKey = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey)
    (hActLeg : acctLegActive p slotIdx ≠ 0) (hMktLeg : acctLegMarket p slotIdx = mktKey)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT) (hLegSide : acctLegSide p slotIdx = side)
    (hOtherSame : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, (k ≠ pKey ∨ i ≠ slotIdx) →
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legSideEntryK df c' mktKey SIDE_LONG k i = legSideEntryK df c mktKey SIDE_LONG k i ∧
      legSideEntryK df c' mktKey SIDE_SHORT k i = legSideEntryK df c mktKey SIDE_SHORT k i)
    (hLegPostRaw : legSideRawBasis df c' mktKey SIDE_LONG pKey slotIdx = legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx ∧
                   legSideRawBasis df c' mktKey SIDE_SHORT pKey slotIdx = legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktInsFronted m' = acctMktInsFronted m ∧
        (acctMktTotalPosPnl m').toNat = (acctMktTotalPosPnl m).toNat + gain ∧
        let kSide := (if side = SIDE_LONG then acctMktKLong m else acctMktKShort m).toNat
        (acctLegEntryK p slotIdx).toNat ≤ kSide ∧
        gain ≤ ((acctLegRawBasis p slotIdx).toNat * (kSide - (acctLegEntryK p slotIdx).toNat)) / D_PNL ∧
        legSideEntryK df c' mktKey side pKey slotIdx = kSide) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, hCover, hBody⟩ := hInv
  have hMem : pKey ∈ pflKeys := hCover pKey p hPfl hLiveP hDexP
  refine ⟨hNd, hCover', fun m' hM' hLiveM' hDexM' hAct' => ?_⟩
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS, hPool, hFr,
    hTot', hEntryLe, hGainLe, hSettled'⟩ := hMktStep m' hM' hLiveM' hDexM' hAct'
  obtain ⟨hOiEq, hSumL, hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, hSolv⟩ := hBody m hM hLiveM hDexM hAct
  have hRawL' : sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys := by
    apply sumChainLegs_congr; intro k hk i hi
    by_cases hki : k = pKey ∧ i = slotIdx
    · rcases hki with ⟨rfl, rfl⟩; exact hLegPostRaw.1
    · exact (hOtherSame k hk i hi (by by_cases hkk : k = pKey; exact Or.inr (fun h => hki ⟨hkk, h⟩); exact Or.inl hkk)).1
  have hRawS' : sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys := by
    apply sumChainLegs_congr; intro k hk i hi
    by_cases hki : k = pKey ∧ i = slotIdx
    · rcases hki with ⟨rfl, rfl⟩; exact hLegPostRaw.2
    · exact (hOtherSame k hk i hi (by by_cases hkk : k = pKey; exact Or.inr (fun h => hki ⟨hkk, h⟩); exact Or.inl hkk)).2.1
  rw [hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hPool, hFr, hKL, hKS, hTot']
  refine ⟨hOiEq, by rw [hRawL']; exact hSumL, by rw [hRawS']; exact hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, ?_⟩
  have hGainMul := gap4_win_gain_mul_D_le (acctLegRawBasis p slotIdx).toNat _ D_PNL gain hGainLe
  rcases hSide with rfl | rfl
  · simp only [↓reduceIte] at hEntryLe hGainMul hSettled'
    have hShortOther0 : legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx = 0 :=
      legSideRawBasis_zero_of_other_side hPfl hLegSide (by decide)
    have hUnS' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys =
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys := by
      apply sumChainLegsInt_congr; intro k hk i hi
      by_cases hki : k = pKey ∧ i = slotIdx
      · rcases hki with ⟨rfl, rfl⟩
        rw [legSideUnrealInt_zero_of_rawBasis_zero (by rw [hLegPostRaw.2]; exact hShortOther0),
            legSideUnrealInt_zero_of_rawBasis_zero hShortOther0]
      · have hNot : k ≠ pKey ∨ i ≠ slotIdx := by
          by_cases hkk : k = pKey; exact Or.inr (fun h => hki ⟨hkk, h⟩); exact Or.inl hkk
        rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul,
            (hOtherSame k hk i hi hNot).2.1, (hOtherSame k hk i hi hNot).2.2.2]
    have hUnL' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys =
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys -
        legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat pKey slotIdx := by
      have hUpd := sumChainLegsInt_update_one
        (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat)
        (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat)
        MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot
        (fun k hk i hi hNot => by
          rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul,
              (hOtherSame k hk i hi hNot).1, (hOtherSame k hk i hi hNot).2.2.1])
      rw [legSideUnrealInt_zero_of_settled hSettled'] at hUpd
      omega
    have hLegPre := legSideUnrealInt_of_live (kSide := (acctMktKLong m).toNat)
      hPfl hLiveP hDexP hActLeg hMktLeg hLegSide
    rw [hUnL', hUnS']
    have hSolv' : ((acctMktRealizedPool m).toNat : Int) * D_PNL +
        ((sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys -
          legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat pKey slotIdx +
          sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys) +
         ((acctLegRawBasis p slotIdx).toNat : Int) * (((acctLegEntryK p slotIdx).toNat : Int) - (acctMktKLong m).toNat)) ≥
        (((acctMktTotalPosPnl m).toNat : Int) + (acctMktInsFronted m).toNat) * D_PNL := by
      rw [← hLegPre]; omega
    have hRes := gap4_pnl_solvent_preserved_by_win_settle
      (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat D_PNL
      (acctLegRawBasis p slotIdx).toNat (acctMktKLong m).toNat (acctLegEntryK p slotIdx).toNat gain
      _ hEntryLe hGainMul hSolv'
    omega
  · simp only [show (SIDE_SHORT = SIDE_LONG) = False from by decide, ↓reduceIte] at hEntryLe hGainMul hSettled'
    have hLongOther0 : legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx = 0 :=
      legSideRawBasis_zero_of_other_side hPfl hLegSide (by decide)
    have hUnL' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys =
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys := by
      apply sumChainLegsInt_congr; intro k hk i hi
      by_cases hki : k = pKey ∧ i = slotIdx
      · rcases hki with ⟨rfl, rfl⟩
        rw [legSideUnrealInt_zero_of_rawBasis_zero (by rw [hLegPostRaw.1]; exact hLongOther0),
            legSideUnrealInt_zero_of_rawBasis_zero hLongOther0]
      · have hNot : k ≠ pKey ∨ i ≠ slotIdx := by
          by_cases hkk : k = pKey; exact Or.inr (fun h => hki ⟨hkk, h⟩); exact Or.inl hkk
        rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul,
            (hOtherSame k hk i hi hNot).1, (hOtherSame k hk i hi hNot).2.2.1]
    have hUnS' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys =
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys -
        legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat pKey slotIdx := by
      have hUpd := sumChainLegsInt_update_one
        (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat)
        (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat)
        MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot
        (fun k hk i hi hNot => by
          rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul,
              (hOtherSame k hk i hi hNot).2.1, (hOtherSame k hk i hi hNot).2.2.2])
      rw [legSideUnrealInt_zero_of_settled hSettled'] at hUpd
      omega
    have hLegPre := legSideUnrealInt_of_live (kSide := (acctMktKShort m).toNat)
      hPfl hLiveP hDexP hActLeg hMktLeg hLegSide
    rw [hUnL', hUnS']
    have hSolv' : ((acctMktRealizedPool m).toNat : Int) * D_PNL +
        ((sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys +
          (sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys -
           legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat pKey slotIdx)) +
         ((acctLegRawBasis p slotIdx).toNat : Int) * (((acctLegEntryK p slotIdx).toNat : Int) - (acctMktKShort m).toNat)) ≥
        (((acctMktTotalPosPnl m).toNat : Int) + (acctMktInsFronted m).toNat) * D_PNL := by
      rw [← hLegPre]; omega
    have hRes := gap4_pnl_solvent_preserved_by_win_settle
      (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat D_PNL
      (acctLegRawBasis p slotIdx).toNat (acctMktKShort m).toNat (acctLegEntryK p slotIdx).toNat gain
      _ hEntryLe hGainMul hSolv'
    omega

/-- **Loss Settlement (Active) Preservation**: preserved when one active leg `(pKey, slotIdx)`
    settles a loss while the market remains `STATUS_ACTIVE` (`entryK' = kSide`,
    `pnlBurned + capDeb + bufPaid = loss`, `repay = min fronted (capDeb + bufPaid)`,
    `pool' = pool + ((capDeb + bufPaid) - repay)`, `fronted' = fronted - repay`,
    `totalPosPnl' = totalPosPnl - pnlBurned`). -/
theorem pnlSolventInv_preserved_by_loss_settle_active {df : DeploymentFacts} {c c' : Chain}
    {mktKey pKey : Pubkey} {pflKeys : List Pubkey} {p : ChainAcct}
    {side : UInt8} {slotIdx loss pnlBurned capDeb bufPaid : Nat}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ k acct, c'.accts k = some acct → isLivePflAcct df.percProgId acct → acctPflDex acct = df.dexKey → k ∈ pflKeys)
    (hSlot : slotIdx < MAX_LEGS.toNat)
    (hPfl : c.accts pKey = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey)
    (hActLeg : acctLegActive p slotIdx ≠ 0) (hMktLeg : acctLegMarket p slotIdx = mktKey)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT) (hLegSide : acctLegSide p slotIdx = side)
    (hOtherSame : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, (k ≠ pKey ∨ i ≠ slotIdx) →
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legSideEntryK df c' mktKey SIDE_LONG k i = legSideEntryK df c mktKey SIDE_LONG k i ∧
      legSideEntryK df c' mktKey SIDE_SHORT k i = legSideEntryK df c mktKey SIDE_SHORT k i)
    (hLegPostRaw : legSideRawBasis df c' mktKey SIDE_LONG pKey slotIdx = legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx ∧
                   legSideRawBasis df c' mktKey SIDE_SHORT pKey slotIdx = legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        let capIn := capDeb + bufPaid
        let repay := min (acctMktInsFronted m).toNat capIn
        (acctMktRealizedPool m').toNat = (acctMktRealizedPool m).toNat + (capIn - repay) ∧
        (acctMktInsFronted m').toNat = (acctMktInsFronted m).toNat - repay ∧
        (acctMktTotalPosPnl m').toNat = (acctMktTotalPosPnl m).toNat - pnlBurned ∧
        pnlBurned ≤ (acctMktTotalPosPnl m).toNat ∧
        pnlBurned + capDeb + bufPaid = loss ∧
        let kSide := (if side = SIDE_LONG then acctMktKLong m else acctMktKShort m).toNat
        kSide ≤ (acctLegEntryK p slotIdx).toNat ∧
        (acctLegRawBasis p slotIdx).toNat * ((acctLegEntryK p slotIdx).toNat - kSide) ≤ loss * D_PNL ∧
        legSideEntryK df c' mktKey side pKey slotIdx = kSide) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, hCover, hBody⟩ := hInv
  have hMem : pKey ∈ pflKeys := hCover pKey p hPfl hLiveP hDexP
  refine ⟨hNd, hCover', fun m' hM' hLiveM' hDexM' hAct' => ?_⟩
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS,
    hPool', hFr', hTot', hBurn, hFull, hKLe, hLossMul, hSettled'⟩ := hMktStep m' hM' hLiveM' hDexM' hAct'
  obtain ⟨hOiEq, hSumL, hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, hSolv⟩ := hBody m hM hLiveM hDexM hAct
  have hRawL' : sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys := by
    apply sumChainLegs_congr; intro k hk i hi
    by_cases hki : k = pKey ∧ i = slotIdx
    · rcases hki with ⟨rfl, rfl⟩; exact hLegPostRaw.1
    · exact (hOtherSame k hk i hi (by by_cases hkk : k = pKey; exact Or.inr (fun h => hki ⟨hkk, h⟩); exact Or.inl hkk)).1
  have hRawS' : sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys := by
    apply sumChainLegs_congr; intro k hk i hi
    by_cases hki : k = pKey ∧ i = slotIdx
    · rcases hki with ⟨rfl, rfl⟩; exact hLegPostRaw.2
    · exact (hOtherSame k hk i hi (by by_cases hkk : k = pKey; exact Or.inr (fun h => hki ⟨hkk, h⟩); exact Or.inl hkk)).2.1
  rw [hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS, hPool', hFr', hTot']
  refine ⟨hOiEq, by rw [hRawL']; exact hSumL, by rw [hRawS']; exact hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, ?_⟩
  have hFull' : pnlBurned + (capDeb + bufPaid) = loss := by omega
  rcases hSide with rfl | rfl
  · simp only [↓reduceIte] at hKLe hLossMul hSettled'
    have hShortOther0 : legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx = 0 :=
      legSideRawBasis_zero_of_other_side hPfl hLegSide (by decide)
    have hUnS' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys =
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys := by
      apply sumChainLegsInt_congr; intro k hk i hi
      by_cases hki : k = pKey ∧ i = slotIdx
      · rcases hki with ⟨rfl, rfl⟩
        rw [legSideUnrealInt_zero_of_rawBasis_zero (by rw [hLegPostRaw.2]; exact hShortOther0),
            legSideUnrealInt_zero_of_rawBasis_zero hShortOther0]
      · have hNot : k ≠ pKey ∨ i ≠ slotIdx := by
          by_cases hkk : k = pKey; exact Or.inr (fun h => hki ⟨hkk, h⟩); exact Or.inl hkk
        rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul,
            (hOtherSame k hk i hi hNot).2.1, (hOtherSame k hk i hi hNot).2.2.2]
    have hUnL' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys =
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys -
        legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat pKey slotIdx := by
      have hUpd := sumChainLegsInt_update_one
        (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat)
        (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat)
        MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot
        (fun k hk i hi hNot => by
          rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul,
              (hOtherSame k hk i hi hNot).1, (hOtherSame k hk i hi hNot).2.2.1])
      rw [legSideUnrealInt_zero_of_settled hSettled'] at hUpd
      omega
    have hLegPre := legSideUnrealInt_of_live (kSide := (acctMktKLong m).toNat)
      hPfl hLiveP hDexP hActLeg hMktLeg hLegSide
    rw [hUnL', hUnS']
    have hSolv' : ((acctMktRealizedPool m).toNat : Int) * D_PNL +
        ((sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys -
          legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat pKey slotIdx +
          sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys) +
         ((acctLegRawBasis p slotIdx).toNat : Int) * (((acctLegEntryK p slotIdx).toNat : Int) - (acctMktKLong m).toNat)) ≥
        (((acctMktTotalPosPnl m).toNat : Int) + (acctMktInsFronted m).toNat) * D_PNL := by
      rw [← hLegPre]; omega
    have hRes := gap4_pnl_solvent_preserved_by_loss_settle_active
      (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat D_PNL
      (acctLegRawBasis p slotIdx).toNat (acctMktKLong m).toNat (acctLegEntryK p slotIdx).toNat
      loss pnlBurned (capDeb + bufPaid) _ hKLe hLossMul hFull' hBurn hSolv'
    omega
  · simp only [show (SIDE_SHORT = SIDE_LONG) = False from by decide, ↓reduceIte] at hKLe hLossMul hSettled'
    have hLongOther0 : legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx = 0 :=
      legSideRawBasis_zero_of_other_side hPfl hLegSide (by decide)
    have hUnL' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys =
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys := by
      apply sumChainLegsInt_congr; intro k hk i hi
      by_cases hki : k = pKey ∧ i = slotIdx
      · rcases hki with ⟨rfl, rfl⟩
        rw [legSideUnrealInt_zero_of_rawBasis_zero (by rw [hLegPostRaw.1]; exact hLongOther0),
            legSideUnrealInt_zero_of_rawBasis_zero hLongOther0]
      · have hNot : k ≠ pKey ∨ i ≠ slotIdx := by
          by_cases hkk : k = pKey; exact Or.inr (fun h => hki ⟨hkk, h⟩); exact Or.inl hkk
        rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul,
            (hOtherSame k hk i hi hNot).1, (hOtherSame k hk i hi hNot).2.2.1]
    have hUnS' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys =
        sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys -
        legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat pKey slotIdx := by
      have hUpd := sumChainLegsInt_update_one
        (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat)
        (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat)
        MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot
        (fun k hk i hi hNot => by
          rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul,
              (hOtherSame k hk i hi hNot).2.1, (hOtherSame k hk i hi hNot).2.2.2])
      rw [legSideUnrealInt_zero_of_settled hSettled'] at hUpd
      omega
    have hLegPre := legSideUnrealInt_of_live (kSide := (acctMktKShort m).toNat)
      hPfl hLiveP hDexP hActLeg hMktLeg hLegSide
    rw [hUnL', hUnS']
    have hSolv' : ((acctMktRealizedPool m).toNat : Int) * D_PNL +
        ((sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys +
          (sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys -
           legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat pKey slotIdx)) +
         ((acctLegRawBasis p slotIdx).toNat : Int) * (((acctLegEntryK p slotIdx).toNat : Int) - (acctMktKShort m).toNat)) ≥
        (((acctMktTotalPosPnl m).toNat : Int) + (acctMktInsFronted m).toNat) * D_PNL := by
      rw [← hLegPre]; omega
    have hRes := gap4_pnl_solvent_preserved_by_loss_settle_active
      (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat D_PNL
      (acctLegRawBasis p slotIdx).toNat (acctMktKShort m).toNat (acctLegEntryK p slotIdx).toNat
      loss pnlBurned (capDeb + bufPaid) _ hKLe hLossMul hFull' hBurn hSolv'
    omega

/-- **1:1 Realization Preservation (`realizeWinnerPnl` unfronted branch)**:
    preserved when `realizedPool' = realizedPool - posPnl` and `totalPosPnl' = totalPosPnl - posPnl`
    (`posPnl ≤ realizedPool`, `posPnl ≤ totalPosPnl`), leaving legs' `(rawBasis, entryK)` unchanged. -/
theorem pnlSolventInv_preserved_by_realize_1to1 {df : DeploymentFacts} {c c' : Chain}
    {mktKey : Pubkey} {pflKeys : List Pubkey} (posPnl : Nat)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hLegsSame : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c' mktKey SIDE_LONG pKey i = legSideEntryK df c mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c' mktKey SIDE_SHORT pKey i = legSideEntryK df c mktKey SIDE_SHORT pKey i)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        posPnl ≤ (acctMktRealizedPool m).toNat ∧ posPnl ≤ (acctMktTotalPosPnl m).toNat ∧
        (acctMktRealizedPool m').toNat = (acctMktRealizedPool m).toNat - posPnl ∧
        (acctMktTotalPosPnl m').toNat = (acctMktTotalPosPnl m).toNat - posPnl) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, hBody⟩ := hInv
  refine ⟨hNd, hCover', fun m' hM' hLiveM' hDexM' hAct' => ?_⟩
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS, hFr,
    hLePool, hLeTot, hPool', hTot'⟩ := hMktStep m' hM' hLiveM' hDexM' hAct'
  obtain ⟨hOiEq, hSumL, hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, hSolv⟩ := hBody m hM hLiveM hDexM hAct
  have hRawL' := sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).1)
  have hRawS' := sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).2.1)
  have hUnL' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys := by
    apply sumChainLegsInt_congr; intro k hk i hi
    rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).1, (hLegsSame k hk i hi).2.2.1]
  have hUnS' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys := by
    apply sumChainLegsInt_congr; intro k hk i hi
    rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).2.1, (hLegsSame k hk i hi).2.2.2]
  rw [hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS, hFr, hPool', hTot']
  refine ⟨hOiEq, by rw [hRawL']; exact hSumL, by rw [hRawS']; exact hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, ?_⟩
  rw [hUnL', hUnS']
  have hRes := gap4_pnl_solvent_preserved_by_realize_1to1
    (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat D_PNL posPnl
    (sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys +
     sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys)
    hLePool hLeTot (by omega)
  omega

/-- **Fronted Realization Preservation (`realizeFrontedPnl`)**: preserved when
    `fromR = min posPnl realizedPool`, `fromIns = posPnl - fromR`,
    `realizedPool' = realizedPool - fromR`, `insFronted' = insFronted + fromIns`,
    `totalPosPnl' = totalPosPnl - posPnl` (`posPnl ≤ totalPosPnl`). -/
theorem pnlSolventInv_preserved_by_realize_fronted {df : DeploymentFacts} {c c' : Chain}
    {mktKey : Pubkey} {pflKeys : List Pubkey} (posPnl : Nat)
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hLegsSame : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c' mktKey SIDE_LONG pKey i = legSideEntryK df c mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c' mktKey SIDE_SHORT pKey i = legSideEntryK df c mktKey SIDE_SHORT pKey i)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        posPnl ≤ (acctMktTotalPosPnl m).toNat ∧
        let fromR := min posPnl (acctMktRealizedPool m).toNat
        let fromIns := posPnl - fromR
        (acctMktRealizedPool m').toNat = (acctMktRealizedPool m).toNat - fromR ∧
        (acctMktInsFronted m').toNat = (acctMktInsFronted m).toNat + fromIns ∧
        (acctMktTotalPosPnl m').toNat = (acctMktTotalPosPnl m).toNat - posPnl) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, hBody⟩ := hInv
  refine ⟨hNd, hCover', fun m' hM' hLiveM' hDexM' hAct' => ?_⟩
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS,
    hLeTot, hPool', hFr', hTot'⟩ := hMktStep m' hM' hLiveM' hDexM' hAct'
  obtain ⟨hOiEq, hSumL, hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, hSolv⟩ := hBody m hM hLiveM hDexM hAct
  have hRawL' := sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).1)
  have hRawS' := sumChainLegs_congr _ _ _ _ (fun k hk i hi => (hLegsSame k hk i hi).2.1)
  have hUnL' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys := by
    apply sumChainLegsInt_congr; intro k hk i hi
    rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).1, (hLegsSame k hk i hi).2.2.1]
  have hUnS' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys := by
    apply sumChainLegsInt_congr; intro k hk i hi
    rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, (hLegsSame k hk i hi).2.1, (hLegsSame k hk i hi).2.2.2]
  rw [hOiL, hOiS, hRL, hRS, hAdlL, hAdlS, hKL, hKS, hPool', hFr', hTot']
  refine ⟨hOiEq, by rw [hRawL']; exact hSumL, by rw [hRawS']; exact hSumS, hLeL, hLeS, hAdlMulL, hAdlMulS, ?_⟩
  rw [hUnL', hUnS']
  have hRes := gap4_pnl_solvent_preserved_by_realize_fronted
    (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat D_PNL posPnl
    (sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys +
     sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys)
    hLeTot (by omega)
  omega

/-- **Zero-Unrealized Raw-Basis Update (general pointwise congruence)**: preserved across any
    update to already-settled or zero legs (`legSideUnrealInt` identical in `c'` and `c`),
    preserving `oiL' = oiS'`, `rL' = sum`, `rS' = sum`, `oi_s' ≤ r_s'`, and `r_s' * adl_s' ≤ oi_s' * ADL_ONE`. -/
theorem pnlSolventInv_preserved_by_zero_unreal_raw_update {df : DeploymentFacts} {c c' : Chain}
    {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        (acctMktOiLong m').toNat = (acctMktOiShort m').toNat ∧
        (acctMktRawBasisLong m').toNat = sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
        (acctMktRawBasisShort m').toNat = sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧
        (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
        (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
        (acctMktRawBasisLong m').toNat * (acctMktAdlLong m').toNat ≤ (acctMktOiLong m').toNat * ADL_ONE.toNat ∧
        (acctMktRawBasisShort m').toNat * (acctMktAdlShort m').toNat ≤ (acctMktOiShort m').toNat * ADL_ONE.toNat ∧
        (∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
          legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m).toNat k i =
            legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat k i ∧
          legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m).toNat k i =
            legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat k i)) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, hBody⟩ := hInv
  refine ⟨hNd, hCover', fun m' hM' hLiveM' hDexM' hAct' => ?_⟩
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hKL, hKS, hPool, hTot, hFr,
    hOiEq', hSumL', hSumS', hLeL', hLeS', hAdlMulL', hAdlMulS', hUnrealCong⟩ :=
    hMktStep m' hM' hLiveM' hDexM' hAct'
  obtain ⟨_, _, _, _, _, _, _, hSolv⟩ := hBody m hM hLiveM hDexM hAct
  have hUnL' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_LONG (acctMktKLong m').toNat) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys := by
    rw [hKL]
    exact sumChainLegsInt_congr _ _ _ _ (fun k hk i hi => (hUnrealCong k hk i hi).1)
  have hUnS' : sumChainLegsInt (legSideUnrealInt df c' mktKey SIDE_SHORT (acctMktKShort m').toNat) MAX_LEGS.toNat pflKeys =
      sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys := by
    rw [hKS]
    exact sumChainLegsInt_congr _ _ _ _ (fun k hk i hi => (hUnrealCong k hk i hi).2)
  refine ⟨hOiEq', hSumL', hSumS', hLeL', hLeS', hAdlMulL', hAdlMulS', ?_⟩
  rw [hPool, hTot, hFr, hUnL', hUnS']
  exact hSolv

/-- **Settled 1- or 2-Leg Raw-Basis Update (`Trade`, `TradeWithMatcher`, `Liquidate`, `ClearDeadLeg`)**:
    preserved when at most 2 already-settled legs `(p1, i1)` and `(p2, i2)` (set `(p2, i2) = (p1, i1)`
    for a 1-leg update) change `rawBasis` (open/reduce/handoff/ADL close), preserving
    `oiL' = oiS'`, `rL' = sum`, `rS' = sum`, `oi_s' ≤ r_s'`, and `r_s' * adl_s' ≤ oi_s' * ADL_ONE`. -/
theorem pnlSolventInv_preserved_by_settled_raw_update {df : DeploymentFacts} {c c' : Chain}
    {mktKey p1 p2 : Pubkey} {i1 i2 : Nat} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hOtherSame : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      (k ≠ p1 ∨ i ≠ i1) → (k ≠ p2 ∨ i ≠ i2) →
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legSideEntryK df c' mktKey SIDE_LONG k i = legSideEntryK df c mktKey SIDE_LONG k i ∧
      legSideEntryK df c' mktKey SIDE_SHORT k i = legSideEntryK df c mktKey SIDE_SHORT k i)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        (acctMktOiLong m').toNat = (acctMktOiShort m').toNat ∧
        (acctMktRawBasisLong m').toNat = sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
        (acctMktRawBasisShort m').toNat = sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧
        (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
        (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
        (acctMktRawBasisLong m').toNat * (acctMktAdlLong m').toNat ≤ (acctMktOiLong m').toNat * ADL_ONE.toNat ∧
        (acctMktRawBasisShort m').toNat * (acctMktAdlShort m').toNat ≤ (acctMktOiShort m').toNat * ADL_ONE.toNat ∧
        (legSideRawBasis df c mktKey SIDE_LONG p1 i1 = 0 ∨ legSideEntryK df c mktKey SIDE_LONG p1 i1 = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c mktKey SIDE_SHORT p1 i1 = 0 ∨ legSideEntryK df c mktKey SIDE_SHORT p1 i1 = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c' mktKey SIDE_LONG p1 i1 = 0 ∨ legSideEntryK df c' mktKey SIDE_LONG p1 i1 = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c' mktKey SIDE_SHORT p1 i1 = 0 ∨ legSideEntryK df c' mktKey SIDE_SHORT p1 i1 = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c mktKey SIDE_LONG p2 i2 = 0 ∨ legSideEntryK df c mktKey SIDE_LONG p2 i2 = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c mktKey SIDE_SHORT p2 i2 = 0 ∨ legSideEntryK df c mktKey SIDE_SHORT p2 i2 = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c' mktKey SIDE_LONG p2 i2 = 0 ∨ legSideEntryK df c' mktKey SIDE_LONG p2 i2 = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c' mktKey SIDE_SHORT p2 i2 = 0 ∨ legSideEntryK df c' mktKey SIDE_SHORT p2 i2 = (acctMktKShort m).toNat)) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  apply pnlSolventInv_preserved_by_zero_unreal_raw_update hInv hCover'
  intro m' hM' hLiveM' hDexM' hAct'
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hKL, hKS, hPool, hTot, hFr,
    hOiEq', hSumL', hSumS', hLeL', hLeS', hAdlMulL', hAdlMulS',
    h1L, h1S, h1L', h1S', h2L, h2S, h2L', h2S'⟩ := hMktStep m' hM' hLiveM' hDexM' hAct'
  refine ⟨m, hM, hLiveM, hDexM, hAct, hKL, hKS, hPool, hTot, hFr,
    hOiEq', hSumL', hSumS', hLeL', hLeS', hAdlMulL', hAdlMulS', ?_⟩
  intro k hk i hi
  by_cases hki1 : k = p1 ∧ i = i1
  · rcases hki1 with ⟨rfl, rfl⟩
    exact ⟨by rw [legSideUnrealInt_zero_of_settled_or_zero h1L', legSideUnrealInt_zero_of_settled_or_zero h1L],
           by rw [legSideUnrealInt_zero_of_settled_or_zero h1S', legSideUnrealInt_zero_of_settled_or_zero h1S]⟩
  · by_cases hki2 : k = p2 ∧ i = i2
    · rcases hki2 with ⟨rfl, rfl⟩
      exact ⟨by rw [legSideUnrealInt_zero_of_settled_or_zero h2L', legSideUnrealInt_zero_of_settled_or_zero h2L],
             by rw [legSideUnrealInt_zero_of_settled_or_zero h2S', legSideUnrealInt_zero_of_settled_or_zero h2S]⟩
    · have hNot1 : k ≠ p1 ∨ i ≠ i1 := by
        by_cases hkk : k = p1; exact Or.inr (fun h => hki1 ⟨hkk, h⟩); exact Or.inl hkk
      have hNot2 : k ≠ p2 ∨ i ≠ i2 := by
        by_cases hkk : k = p2; exact Or.inr (fun h => hki2 ⟨hkk, h⟩); exact Or.inl hkk
      have hs := hOtherSame k hk i hi hNot1 hNot2
      exact ⟨by rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, hs.1, hs.2.2.1],
             by rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, hs.2.1, hs.2.2.2]⟩

/-! ### 5. Decisive Corollary: Active Flat Market Solvency & Zero Insurance Loss (`maxFrontBps = 5000`) -/

/-- When an active market is flat (`rawBasisLong = 0 ∧ rawBasisShort = 0`), both Long and Short
    unrealized sums vanish, forcing `totalPosPnl + insFronted ≤ realizedPool`. -/
theorem active_flat_market_pool_ge_totPnl_plus_fronted {df : DeploymentFacts} {c : Chain}
    {mktKey : Pubkey} {pflKeys : List Pubkey} {m : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hMkt : c.accts mktKey = some m) (hLive : isLiveMktAcct df.percProgId m)
    (hDex : acctMktDex m = df.dexKey) (hAct : acctMktStatus m = STATUS_ACTIVE)
    (hFlatL : acctMktRawBasisLong m = 0) (hFlatS : acctMktRawBasisShort m = 0) :
    (acctMktTotalPosPnl m).toNat + (acctMktInsFronted m).toNat ≤ (acctMktRealizedPool m).toNat ∧
    (acctMktTotalPosPnl m).toNat ≤ (acctMktRealizedPool m).toNat := by
  obtain ⟨_, _, hBody⟩ := hInv
  obtain ⟨_, hSumL, hSumS, _, _, _, _, hSolv⟩ := hBody m hMkt hLive hDex hAct
  have hRL0 : sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys = 0 := by
    rw [← hSumL, hFlatL]; rfl
  have hRS0 : sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys = 0 := by
    rw [← hSumS, hFlatS]; rfl
  have hUnL0 : sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_LONG (acctMktKLong m).toNat) MAX_LEGS.toNat pflKeys = 0 := by
    apply sumChainLegsInt_zero_of_all_zero
    intro k hk i hi
    exact legSideUnrealInt_zero_of_rawBasis_zero ((sumChainLegs_eq_zero_iff _ _ _).mp hRL0 k hk i hi)
  have hUnS0 : sumChainLegsInt (legSideUnrealInt df c mktKey SIDE_SHORT (acctMktKShort m).toNat) MAX_LEGS.toNat pflKeys = 0 := by
    apply sumChainLegsInt_zero_of_all_zero
    intro k hk i hi
    exact legSideUnrealInt_zero_of_rawBasis_zero ((sumChainLegs_eq_zero_iff _ _ _).mp hRS0 k hk i hi)
  rw [hUnL0, hUnS0] at hSolv
  exact gap4_zero_unreal_implies_pool_ge_totPnl_plus_fronted
    (acctMktRealizedPool m).toNat (acctMktInsFronted m).toNat (acctMktTotalPosPnl m).toNat
    D_PNL D_PNL_pos (by omega)

/-- **THE DECISIVE COROLLARY (`Gap 4` + `maxFrontBps = 5000` Zero Insurance Loss)**:
    On any active flat market (`rawBasisLong = 0 ∧ rawBasisShort = 0`) satisfying
    `ChainMktPnlSolventInv`, `ChainMktPotMutex`, and `ChainMktFrontCounterInv`, together with
    insurance equity conservation (`insN + insFrontedN + withdrawals ≥ ins0 + insFronted0 + deposits`,
    `insFronted0 = 0`, `withdrawals = 0`):
    1. `acctMktInsFronted m = 0` (all fronted insurance repaid),
    2. `(acctMktTotalPosPnl m).toNat ≤ (acctMktRealizedPool m).toNat` (**Gap 4: never cut while live!**),
    3. `acctMktCumRepaid m = acctMktCumFronted m` (100% of cumulative fronts repaid),
    4. `(acctMktInsurance m).toNat ≥ ins0` (**zero insurance loss even at `maxFrontBps = 5000`!**). -/
theorem active_flat_market_zero_fronted_full_pot_and_ins_noloss
    {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {m : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hMkt : c.accts mktKey = some m) (hLive : isLiveMktAcct df.percProgId m)
    (hDex : acctMktDex m = df.dexKey) (hAct : acctMktStatus m = STATUS_ACTIVE)
    (hFlatL : acctMktRawBasisLong m = 0) (hFlatS : acctMktRawBasisShort m = 0)
    (hMutex : ChainMktPotMutex df.percProgId m)
    (hCounter : ChainMktFrontCounterInv df.percProgId m)
    (ins0 insFronted0 deposits withdrawals : Nat)
    (hCon : (acctMktInsurance m).toNat + (acctMktInsFronted m).toNat + withdrawals ≥
      ins0 + insFronted0 + deposits)
    (hF0 : insFronted0 = 0) (hW : withdrawals = 0) :
    acctMktInsFronted m = 0 ∧
    (acctMktTotalPosPnl m).toNat ≤ (acctMktRealizedPool m).toNat ∧
    acctMktCumRepaid m = acctMktCumFronted m ∧
    (acctMktInsurance m).toNat ≥ ins0 := by
  have ⟨hSolv, hPot⟩ := active_flat_market_pool_ge_totPnl_plus_fronted hInv hMkt hLive hDex hAct hFlatL hFlatS
  have hMutNat : (acctMktRealizedPool m).toNat = 0 ∨ (acctMktInsFronted m).toNat = 0 := by
    rcases hMutex hLive with hP | hF
    · exact Or.inl (by rw [hP]; rfl)
    · exact Or.inr (by rw [hF]; rfl)
  have hFrontNat0 : (acctMktInsFronted m).toNat = 0 := by
    rcases hMutNat with hP0 | hF0'
    · omega
    · exact hF0'
  have hFront0 : acctMktInsFronted m = 0 := UInt64.toNat_inj.mp hFrontNat0
  have hCnt : acctMktInsFronted m + acctMktCumRepaid m = acctMktCumFronted m :=
    hCounter hLive (Or.inl hAct)
  rw [hFront0, UInt64.zero_add] at hCnt
  have hIns : (acctMktInsurance m).toNat ≥ ins0 :=
    ins_noloss_at_5000_when_fronted_repaid
      ins0 insFronted0 (acctMktInsurance m).toNat (acctMktInsFronted m).toNat
      deposits withdrawals hCon hF0 hFrontNat0 hW
  exact ⟨hFront0, hPot, hCnt, hIns⟩

/-! ### 6. Per-Opcode `ChainMktPnlSolventInv` Preservation & Composition Helpers -/

theorem sumChainLegsInt_telescope_steps {α : Type}
    (n k : Nat) (ks : List α)
    (f : Nat → α → Nat → Int) (r : Nat → Int)
    (hStep : ∀ t < k,
      r (t + 1) + sumChainLegsInt (f (t + 1)) n ks ≥ r t + sumChainLegsInt (f t) n ks) :
    r k + sumChainLegsInt (f k) n ks ≥ r 0 + sumChainLegsInt (f 0) n ks := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hStepK : r (k + 1) + sumChainLegsInt (f (k + 1)) n ks ≥ r k + sumChainLegsInt (f k) n ks :=
      hStep k (by omega)
    have hIH : r k + sumChainLegsInt (f k) n ks ≥ r 0 + sumChainLegsInt (f 0) n ks := by
      apply ih
      intro t ht
      exact hStep t (by omega)
    omega

theorem gap4_pnl_solvent_preserved_by_liq_mode0_active
    (pool fronted totPnl D rawB kSide entryK loss pnlBurned capDeb sf buf : Nat)
    (unrealOther : Int)
    (hK : kSide ≤ entryK) (hLoss : rawB * (entryK - kSide) ≤ loss * D)
    (hFull : pnlBurned + capDeb + sf = loss)
    (hBurn : pnlBurned ≤ totPnl)
    (hBufPos : 0 < buf - min sf buf)
    (hInv : (pool : Int) * D + (unrealOther + (rawB : Int) * ((entryK : Int) - kSide)) ≥
      ((totPnl : Int) + fronted) * D) :
    let bufPaid := min sf buf
    let capIn := capDeb + bufPaid
    let repay := min fronted capIn
    ((pool + (capIn - repay) : Nat) : Int) * D + unrealOther ≥
      (((totPnl - pnlBurned : Nat) : Int) + ((fronted - repay : Nat) : Int)) * D := by
  intro bufPaid capIn repay
  have hbuf : min sf buf = sf :=
    gap4_active_buffer_nonzero_implies_full_shortfall_paid sf buf hBufPos
  have hcap : pnlBurned + capIn = loss := by
    dsimp only [capIn, bufPaid]
    rw [hbuf]
    exact Nat.add_assoc pnlBurned capDeb sf ▸ hFull
  exact gap4_pnl_solvent_preserved_by_loss_settle_active
    pool fronted totPnl D rawB kSide entryK loss pnlBurned capIn unrealOther
    hK hLoss hcap hBurn hInv

theorem gap4_pnl_solvent_preserved_by_liq_mode1_takeover_arith
    (rawLoser rawLiq rawClose kSide : Nat) (hLe : rawClose ≤ rawLoser) :
    ((rawLoser - rawClose : Nat) : Int) * ((kSide : Int) - (kSide : Int)) +
      ((rawLiq + rawClose : Nat) : Int) * ((kSide : Int) - (kSide : Int)) = 0 := by
  let _ := hLe; omega

theorem gap4_pnl_solvent_preserved_by_two_loss_settles_active
    (pool fronted totPnl D raw1 k1 entry1 loss1 burn1 cap1 raw2 k2 entry2 loss2 burn2 cap2 : Nat)
    (unrealOther : Int)
    (hK1 : k1 ≤ entry1) (hLoss1 : raw1 * (entry1 - k1) ≤ loss1 * D) (hFull1 : burn1 + cap1 = loss1) (hB1 : burn1 ≤ totPnl)
    (hK2 : k2 ≤ entry2) (hLoss2 : raw2 * (entry2 - k2) ≤ loss2 * D) (hFull2 : burn2 + cap2 = loss2) (hB2 : burn2 ≤ totPnl - burn1)
    (hInv : (pool : Int) * D + (unrealOther + (raw1 : Int) * ((entry1 : Int) - k1) + (raw2 : Int) * ((entry2 : Int) - k2)) ≥
      ((totPnl : Int) + fronted) * D) :
    let rep1 := min fronted cap1
    let pool1 := pool + (cap1 - rep1)
    let fr1 := fronted - rep1
    let rep2 := min fr1 cap2
    ((pool1 + (cap2 - rep2) : Nat) : Int) * D + unrealOther ≥
      (((totPnl - burn1 - burn2 : Nat) : Int) + ((fr1 - rep2 : Nat) : Int)) * D := by
  intro rep1 pool1 fr1 rep2
  have hInv1 : (pool : Int) * D + ((unrealOther + (raw2 : Int) * ((entry2 : Int) - k2)) + (raw1 : Int) * ((entry1 : Int) - k1)) ≥
      ((totPnl : Int) + fronted) * D := by
    have h1 : (pool : Int) * D + (unrealOther + (raw1 : Int) * ((entry1 : Int) - k1) + (raw2 : Int) * ((entry2 : Int) - k2)) =
        (pool : Int) * D + ((unrealOther + (raw2 : Int) * ((entry2 : Int) - k2)) + (raw1 : Int) * ((entry1 : Int) - k1)) := by omega
    rw [h1] at hInv
    exact hInv
  have hRes1 := gap4_pnl_solvent_preserved_by_loss_settle_active
    pool fronted totPnl D raw1 k1 entry1 loss1 burn1 cap1
    (unrealOther + (raw2 : Int) * ((entry2 : Int) - k2)) hK1 hLoss1 hFull1 hB1 hInv1
  have hRes2 := gap4_pnl_solvent_preserved_by_loss_settle_active
    (pool + (cap1 - min fronted cap1)) (fronted - min fronted cap1) (totPnl - burn1) D
    raw2 k2 entry2 loss2 burn2 cap2 unrealOther hK2 hLoss2 hFull2 hB2 hRes1
  simp only [rep1, pool1, fr1, rep2] at hRes2 ⊢
  omega

theorem gap4_pnl_solvent_preserved_by_two_win_settles
    (pool fronted totPnl D raw1 k1 entry1 gain1 raw2 k2 entry2 gain2 : Nat)
    (unrealOther : Int)
    (hK1 : entry1 ≤ k1) (hGain1 : gain1 * D ≤ raw1 * (k1 - entry1))
    (hK2 : entry2 ≤ k2) (hGain2 : gain2 * D ≤ raw2 * (k2 - entry2))
    (hInv : (pool : Int) * D + (unrealOther + (raw1 : Int) * ((entry1 : Int) - k1) + (raw2 : Int) * ((entry2 : Int) - k2)) ≥
      ((totPnl : Int) + fronted) * D) :
    (pool : Int) * D + unrealOther ≥ (((totPnl + gain1 + gain2 : Nat) : Int) + fronted) * D := by
  have h1 : (gain1 : Int) * (D : Int) ≤ (raw1 : Int) * ((k1 - entry1 : Nat) : Int) := by
    have h := Int.ofNat_le.mpr hGain1
    rwa [Int.natCast_mul, Int.natCast_mul] at h
  have h3 : (entry1 : Int) - (k1 : Int) = -((k1 - entry1 : Nat) : Int) := by omega
  have h3' : (raw1 : Int) * ((entry1 : Int) - k1) = -((raw1 : Int) * ((k1 - entry1 : Nat) : Int)) := by
    rw [h3, Int.mul_neg]
  have hInv1 : (pool : Int) * D + (unrealOther + (raw2 : Int) * ((entry2 : Int) - k2)) ≥
      (((totPnl + gain1 : Nat) : Int) + fronted) * D := by
    have hcast : (((totPnl + gain1 : Nat) : Int) + (fronted : Int)) * (D : Int) =
        ((totPnl : Int) + (fronted : Int)) * (D : Int) + (gain1 : Int) * (D : Int) := by
      rw [Int.natCast_add, Int.add_mul, Int.add_mul, Int.add_mul]; omega
    rw [hcast]
    have hInv' := hInv
    rw [h3'] at hInv'
    omega
  exact gap4_pnl_solvent_preserved_by_win_settle pool fronted (totPnl + gain1) D raw2 k2 entry2 gain2
    unrealOther hK2 hGain2 hInv1

theorem gap4_pnl_solvent_preserved_by_win_then_loss_settle
    (pool fronted totPnl D rawW kW entryW gain rawL kL entryL loss pnlBurned capIn : Nat)
    (unrealOther : Int)
    (hKW : entryW ≤ kW) (hGain : gain * D ≤ rawW * (kW - entryW))
    (hKL : kL ≤ entryL) (hLoss : rawL * (entryL - kL) ≤ loss * D)
    (hFull : pnlBurned + capIn = loss) (hBurn : pnlBurned ≤ totPnl + gain)
    (hInv : (pool : Int) * D + (unrealOther + (rawW : Int) * ((entryW : Int) - kW) + (rawL : Int) * ((entryL : Int) - kL)) ≥
      ((totPnl : Int) + fronted) * D) :
    ((pool + (capIn - min fronted capIn) : Nat) : Int) * D + unrealOther ≥
      (((totPnl + gain - pnlBurned : Nat) : Int) + ((fronted - min fronted capIn : Nat) : Int)) * D := by
  have hInv' : (pool : Int) * D + ((unrealOther + (rawL : Int) * ((entryL : Int) - kL)) +
        (rawW : Int) * ((entryW : Int) - kW)) ≥ ((totPnl : Int) + fronted) * D := by omega
  have hstep1 : (pool : Int) * D + (unrealOther + (rawL : Int) * ((entryL : Int) - kL)) ≥
      (((totPnl + gain : Nat) : Int) + fronted) * D :=
    gap4_pnl_solvent_preserved_by_win_settle pool fronted totPnl D rawW kW entryW gain
      (unrealOther + (rawL : Int) * ((entryL : Int) - kL)) hKW hGain hInv'
  have hgoal : ((pool + (capIn - min fronted capIn) : Nat) : Int) * D + unrealOther ≥
      (((totPnl + gain - pnlBurned : Nat) : Int) + ((fronted - min fronted capIn : Nat) : Int)) * D :=
    gap4_pnl_solvent_preserved_by_loss_settle_active pool fronted (totPnl + gain) D
      rawL kL entryL loss pnlBurned capIn unrealOther hKL hLoss hFull hBurn hstep1
  exact hgoal

theorem legSideRawBasis_entryK_zero_of_all_inactive
    {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {p : ChainAcct}
    (hGet : c.accts pKey = some p)
    (hInact : ∀ i < MAX_LEGS.toNat, acctLegActive p i = 0) :
    ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c mktKey SIDE_LONG pKey i = 0 ∧
      legSideRawBasis df c mktKey SIDE_SHORT pKey i = 0 ∧
      legSideEntryK df c mktKey SIDE_LONG pKey i = 0 ∧
      legSideEntryK df c mktKey SIDE_SHORT pKey i = 0 := by
  intro i hi
  have hAct : acctLegActive p i = 0 := hInact i hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold legSideRawBasis; simp [hGet, hAct]
  · unfold legSideRawBasis; simp [hGet, hAct]
  · unfold legSideEntryK; simp [hGet, hAct]
  · unfold legSideEntryK; simp [hGet, hAct]

theorem legSideRawBasis_entryK_zero_of_closed
    {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {a : ChainAcct}
    (hGet : c.accts pKey = some a)
    (hClosed : isClosedAcct df.percProgId a) :
    ∀ i : Nat,
      legSideRawBasis df c mktKey SIDE_LONG pKey i = 0 ∧
      legSideRawBasis df c mktKey SIDE_SHORT pKey i = 0 ∧
      legSideEntryK df c mktKey SIDE_LONG pKey i = 0 ∧
      legSideEntryK df c mktKey SIDE_SHORT pKey i = 0 := by
  intro i
  have hBool : isLiveDexPflBool df a = false := by
    cases h : isLiveDexPflBool df a with
    | false => rfl
    | true =>
      obtain ⟨_, _, hMagic⟩ := (isLiveDexPflBool_eq_true_iff.mp h).1
      exact absurd (hMagic.symm.trans hClosed.2.2) (by decide)
  exact ⟨by simp [legSideRawBasis, hGet, hBool],
         by simp [legSideRawBasis, hGet, hBool],
         by simp [legSideEntryK, hGet, hBool],
         by simp [legSideEntryK, hGet, hBool]⟩

theorem pnlSolventInv_of_not_active_post
    {df : DeploymentFacts} {c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hNd : pflKeys.Nodup)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hNotAct : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      acctMktStatus m' ≠ STATUS_ACTIVE) :
    ChainMktPnlSolventInv df c' mktKey pflKeys :=
  ⟨hNd, hCover', fun m' hM' hLM' hDM' hAct' => absurd hAct' (hNotAct m' hM' hLM' hDM')⟩

theorem pnlSolventInv_preserved_by_close_empty_pfl
    {df : DeploymentFacts} {c c' : Chain} {mktKey pClose : Pubkey} {pflKeys : List Pubkey}
    {p1 p2 : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMktEq : c'.accts mktKey = c.accts mktKey)
    (hOtherEq : ∀ pKey ∈ pflKeys, pKey ≠ pClose → c'.accts pKey = c.accts pKey)
    (hPre : c.accts pClose = some p1)
    (hPreInact : ∀ i < MAX_LEGS.toNat, acctLegActive p1 i = 0)
    (hPost : c'.accts pClose = some p2)
    (hClosed : isClosedAcct df.percProgId p2) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  have hBool : isLiveDexPflBool df p2 = false := by
    cases h : isLiveDexPflBool df p2 with
    | false => rfl
    | true => exact absurd ((isLiveDexPflBool_eq_true_iff.mp h).1.2.2.symm.trans hClosed.2.2) (by decide)
  refine pnlSolventInv_preserved_by_frame hInv hCover' ?_ ?_
  · intro pKey hk i hi
    by_cases hPC : pKey = pClose
    · subst hPC
      simp [legSideRawBasis, legSideEntryK, hPre, hPost, hBool, hPreInact _ hi]
    · simp [legSideRawBasis, legSideEntryK, hOtherEq pKey hk hPC]
  · intro m' hM' hL hD hA
    exact ⟨m', by rw [← hMktEq]; exact hM', hL, hD, hA,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pnlSolventInv_preserved_by_createMarket_new
    {df : DeploymentFacts} {c c' : Chain} {mktNew : Pubkey} {pflKeys : List Pubkey} {mNew : ChainAcct}
    (hNd : pflKeys.Nodup)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMkt : c'.accts mktNew = some mNew)
    (hOiL0 : acctMktOiLong mNew = 0) (hOiS0 : acctMktOiShort mNew = 0)
    (hRL0 : acctMktRawBasisLong mNew = 0) (hRS0 : acctMktRawBasisShort mNew = 0)
    (hPool0 : acctMktRealizedPool mNew = 0) (hTot0 : acctMktTotalPosPnl mNew = 0)
    (hFront0 : acctMktInsFronted mNew = 0)
    (hPflsSame : ∀ pKey ∈ pflKeys, c'.accts pKey = c.accts pKey)
    (hNoLegsPre : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p → isLivePflAcct df.percProgId p →
      acctPflDex p = df.dexKey → ∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarket p i ≠ mktNew) :
    ChainMktPnlSolventInv df c' mktNew pflKeys := by
  refine pnlSolventInv_genesis hNd hCover' hMkt hOiL0 hOiS0 hRL0 hRS0 hPool0 hTot0 hFront0 ?_
  intro pKey hk p hp hLive hDex i hi hA
  exact hNoLegsPre pKey hk p (by rw [← hPflsSame pKey hk]; exact hp) hLive hDex i hi hA

theorem pnlSolventInv_preserved_by_createMarket_other
    {df : DeploymentFacts} {c c' : Chain} {mktKey mktNew : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hNe : mktKey ≠ mktNew)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hUntouched : ∀ k, k ≠ mktNew → c'.accts k = c.accts k)
    (hPflsNe : ∀ pKey ∈ pflKeys, pKey ≠ mktNew) :
    ChainMktPnlSolventInv df c' mktKey pflKeys :=
  pnlSolventInv_preserved_by_acct_frame hInv hCover' (hUntouched mktKey hNe) (fun k hk => hUntouched k (hPflsNe k hk))

theorem pnlSolventInv_preserved_by_initPortfolio
    {df : DeploymentFacts} {c c' : Chain} {mktKey pNew : Pubkey} {pflKeys : List Pubkey} {pAcct : ChainAcct}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hNotMem : pNew ∉ pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pNew :: pflKeys)
    (hMktEq : c'.accts mktKey = c.accts mktKey)
    (hOldEq : ∀ pKey ∈ pflKeys, c'.accts pKey = c.accts pKey)
    (hNewGet : c'.accts pNew = some pAcct)
    (hNewInact : ∀ i < MAX_LEGS.toNat, acctLegActive pAcct i = 0) :
    ChainMktPnlSolventInv df c' mktKey (pNew :: pflKeys) := by
  refine pnlSolventInv_preserved_by_add_fresh_pfl hInv hNotMem hCover' ?legs ?fresh ?mkt
  · intro pKey hk i _
    simp [legSideRawBasis, legSideEntryK, hOldEq pKey hk]
  · intro i hi
    exact ⟨legSideRawBasis_zero_of_inactive hNewGet (Or.inl (hNewInact i hi)),
      legSideRawBasis_zero_of_inactive hNewGet (Or.inl (hNewInact i hi))⟩
  · intro m' hM' hL hD hA
    exact ⟨m', by rw [← hMktEq]; exact hM', hL, hD, hA,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pnlSolventInv_preserved_by_kShift_and_settled_raw
    {df : DeploymentFacts} {c0 c1 c2 : Chain} {mktKey p1 p2 : Pubkey} {i1 i2 : Nat}
    {pflKeys : List Pubkey} (winLong : Bool) (deltaK dkW dkL : Nat)
    (hInv0 : ChainMktPnlSolventInv df c0 mktKey pflKeys)
    (hCover1 : ∀ pKey p, c1.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hLegsSame1 : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c1 mktKey SIDE_LONG pKey i = legSideRawBasis df c0 mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c1 mktKey SIDE_SHORT pKey i = legSideRawBasis df c0 mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c1 mktKey SIDE_LONG pKey i = legSideEntryK df c0 mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c1 mktKey SIDE_SHORT pKey i = legSideEntryK df c0 mktKey SIDE_SHORT pKey i)
    (hMktStep1 : ∀ m', c1.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c0.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        (if winLong then
          dkW = ((acctMktAdlLong m).toNat * deltaK) / ADL_ONE.toNat ∧
          dkL = (if (acctMktRawBasisShort m).toNat = 0 then deltaK
                 else ((acctMktOiShort m).toNat * deltaK + (acctMktRawBasisShort m).toNat - 1) / (acctMktRawBasisShort m).toNat) ∧
          (acctMktKLong m').toNat = (acctMktKLong m).toNat + dkW ∧
          dkL ≤ (acctMktKShort m).toNat ∧
          (acctMktKShort m').toNat = (acctMktKShort m).toNat - dkL
        else
          dkW = ((acctMktAdlShort m).toNat * deltaK) / ADL_ONE.toNat ∧
          dkL = (if (acctMktRawBasisLong m).toNat = 0 then deltaK
                 else ((acctMktOiLong m).toNat * deltaK + (acctMktRawBasisLong m).toNat - 1) / (acctMktRawBasisLong m).toNat) ∧
          (acctMktKShort m').toNat = (acctMktKShort m).toNat + dkW ∧
          dkL ≤ (acctMktKLong m).toNat ∧
          (acctMktKLong m').toNat = (acctMktKLong m).toNat - dkL))
    (hCover2 : ∀ pKey p, c2.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hOtherSame2 : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      (k ≠ p1 ∨ i ≠ i1) → (k ≠ p2 ∨ i ≠ i2) →
      legSideRawBasis df c2 mktKey SIDE_LONG k i = legSideRawBasis df c1 mktKey SIDE_LONG k i ∧
      legSideRawBasis df c2 mktKey SIDE_SHORT k i = legSideRawBasis df c1 mktKey SIDE_SHORT k i ∧
      legSideEntryK df c2 mktKey SIDE_LONG k i = legSideEntryK df c1 mktKey SIDE_LONG k i ∧
      legSideEntryK df c2 mktKey SIDE_SHORT k i = legSideEntryK df c1 mktKey SIDE_SHORT k i)
    (hMktStep2 : ∀ m', c2.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c1.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        (acctMktOiLong m').toNat = (acctMktOiShort m').toNat ∧
        (acctMktRawBasisLong m').toNat = sumChainLegs (legSideRawBasis df c2 mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
        (acctMktRawBasisShort m').toNat = sumChainLegs (legSideRawBasis df c2 mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧
        (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
        (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
        (acctMktRawBasisLong m').toNat * (acctMktAdlLong m').toNat ≤ (acctMktOiLong m').toNat * ADL_ONE.toNat ∧
        (acctMktRawBasisShort m').toNat * (acctMktAdlShort m').toNat ≤ (acctMktOiShort m').toNat * ADL_ONE.toNat ∧
        (legSideRawBasis df c1 mktKey SIDE_LONG p1 i1 = 0 ∨ legSideEntryK df c1 mktKey SIDE_LONG p1 i1 = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c1 mktKey SIDE_SHORT p1 i1 = 0 ∨ legSideEntryK df c1 mktKey SIDE_SHORT p1 i1 = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c2 mktKey SIDE_LONG p1 i1 = 0 ∨ legSideEntryK df c2 mktKey SIDE_LONG p1 i1 = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c2 mktKey SIDE_SHORT p1 i1 = 0 ∨ legSideEntryK df c2 mktKey SIDE_SHORT p1 i1 = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c1 mktKey SIDE_LONG p2 i2 = 0 ∨ legSideEntryK df c1 mktKey SIDE_LONG p2 i2 = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c1 mktKey SIDE_SHORT p2 i2 = 0 ∨ legSideEntryK df c1 mktKey SIDE_SHORT p2 i2 = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c2 mktKey SIDE_LONG p2 i2 = 0 ∨ legSideEntryK df c2 mktKey SIDE_LONG p2 i2 = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c2 mktKey SIDE_SHORT p2 i2 = 0 ∨ legSideEntryK df c2 mktKey SIDE_SHORT p2 i2 = (acctMktKShort m).toNat)) :
    ChainMktPnlSolventInv df c2 mktKey pflKeys :=
  pnlSolventInv_preserved_by_settled_raw_update
    (pnlSolventInv_preserved_by_sidePay winLong deltaK dkW dkL hInv0 hCover1 hLegsSame1 hMktStep1)
    hCover2 hOtherSame2 hMktStep2

theorem pnlSolventInv_preserved_by_liq_mode0_winddown
    {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hWindDown : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_WINDDOWN) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  refine ⟨hInv.1, hCover', fun m' h1 h2 h3 hAct => ?_⟩
  have hWD := hWindDown m' h1 h2 h3
  rw [hWD] at hAct
  exact absurd hAct (by decide)

theorem pnlSolventInv_preserved_by_liq_mode1_takeover
    {df : DeploymentFacts} {c c' : Chain} {mktKey pLoser pLiq : Pubkey} {iLoser iLiq : Nat}
    {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hOtherSame : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      (k ≠ pLoser ∨ i ≠ iLoser) → (k ≠ pLiq ∨ i ≠ iLiq) →
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legSideEntryK df c' mktKey SIDE_LONG k i = legSideEntryK df c mktKey SIDE_LONG k i ∧
      legSideEntryK df c' mktKey SIDE_SHORT k i = legSideEntryK df c mktKey SIDE_SHORT k i)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        (acctMktOiLong m').toNat = (acctMktOiShort m').toNat ∧
        (acctMktRawBasisLong m').toNat = sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
        (acctMktRawBasisShort m').toNat = sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧
        (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
        (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
        (acctMktRawBasisLong m').toNat * (acctMktAdlLong m').toNat ≤ (acctMktOiLong m').toNat * ADL_ONE.toNat ∧
        (acctMktRawBasisShort m').toNat * (acctMktAdlShort m').toNat ≤ (acctMktOiShort m').toNat * ADL_ONE.toNat ∧
        (legSideRawBasis df c mktKey SIDE_LONG pLoser iLoser = 0 ∨ legSideEntryK df c mktKey SIDE_LONG pLoser iLoser = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c mktKey SIDE_SHORT pLoser iLoser = 0 ∨ legSideEntryK df c mktKey SIDE_SHORT pLoser iLoser = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c' mktKey SIDE_LONG pLoser iLoser = 0 ∨ legSideEntryK df c' mktKey SIDE_LONG pLoser iLoser = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c' mktKey SIDE_SHORT pLoser iLoser = 0 ∨ legSideEntryK df c' mktKey SIDE_SHORT pLoser iLoser = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c mktKey SIDE_LONG pLiq iLiq = 0 ∨ legSideEntryK df c mktKey SIDE_LONG pLiq iLiq = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c mktKey SIDE_SHORT pLiq iLiq = 0 ∨ legSideEntryK df c mktKey SIDE_SHORT pLiq iLiq = (acctMktKShort m).toNat) ∧
        (legSideRawBasis df c' mktKey SIDE_LONG pLiq iLiq = 0 ∨ legSideEntryK df c' mktKey SIDE_LONG pLiq iLiq = (acctMktKLong m).toNat) ∧
        (legSideRawBasis df c' mktKey SIDE_SHORT pLiq iLiq = 0 ∨ legSideEntryK df c' mktKey SIDE_SHORT pLiq iLiq = (acctMktKShort m).toNat)) :
    ChainMktPnlSolventInv df c' mktKey pflKeys :=
  pnlSolventInv_preserved_by_settled_raw_update hInv hCover' hOtherSame hMktStep

theorem pnlSolventInv_preserved_by_mkt_closed_or_none
    {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hDead : c'.accts mktKey = none ∨ ∃ a', c'.accts mktKey = some a' ∧ isClosedAcct df.percProgId a') :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, -, -⟩ := hInv
  refine ⟨hNd, hCover', fun m' hM' hLiveM' _ _ => ?_⟩
  rcases hDead with hNone | ⟨a', ha', hClosed⟩
  · rw [hNone] at hM'
    cases hM'
  · have hEq : m' = a' := Option.some.inj (hM'.symm.trans ha')
    subst hEq
    exact absurd hClosed (isLiveMktAcct_not_closed hLiveM')

theorem pnlSolventInv_preserved_by_non_active_transition
    {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hNotAct : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      acctMktStatus m' ≠ STATUS_ACTIVE) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, _⟩ := hInv
  exact ⟨hNd, hCover', fun m' hM' hLM' hDM' hAct' => absurd hAct' (hNotAct m' hM' hLM' hDM')⟩

theorem pnlSolventInv_preserved_by_non_pnl_mkt_fields
    {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hLegsSame : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c' mktKey SIDE_LONG pKey i = legSideEntryK df c mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c' mktKey SIDE_SHORT pKey i = legSideEntryK df c mktKey SIDE_SHORT pKey i)
    (hMktNonPnl : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktAdlLong m' = acctMktAdlLong m ∧ acctMktAdlShort m' = acctMktAdlShort m ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m) :
    ChainMktPnlSolventInv df c' mktKey pflKeys :=
  pnlSolventInv_preserved_by_frame hInv hCover' hLegsSame hMktNonPnl

theorem pnlSolventInv_preserved_by_other_mkt_op
    {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMktUnch : c'.accts mktKey = c.accts mktKey)
    (hOtherLegs : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legSideEntryK df c' mktKey SIDE_LONG pKey i = legSideEntryK df c mktKey SIDE_LONG pKey i ∧
      legSideEntryK df c' mktKey SIDE_SHORT pKey i = legSideEntryK df c mktKey SIDE_SHORT pKey i) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  apply pnlSolventInv_preserved_by_frame hInv hCover' hOtherLegs
  intro m' hM' hLiveM' hDexM' hAct'
  refine ⟨m', ?_, hLiveM', hDexM', hAct', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hMktUnch]; exact hM'

theorem pnlSolventInv_preserved_by_three_step_compose
    {df : DeploymentFacts} {c0 c1 c2 c3 : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv0 : ChainMktPnlSolventInv df c0 mktKey pflKeys)
    (hStep1 : ChainMktPnlSolventInv df c0 mktKey pflKeys → ChainMktPnlSolventInv df c1 mktKey pflKeys)
    (hStep2 : ChainMktPnlSolventInv df c1 mktKey pflKeys → ChainMktPnlSolventInv df c2 mktKey pflKeys)
    (hStep3 : ChainMktPnlSolventInv df c2 mktKey pflKeys → ChainMktPnlSolventInv df c3 mktKey pflKeys) :
    ChainMktPnlSolventInv df c3 mktKey pflKeys :=
  hStep3 (hStep2 (hStep1 hInv0))

theorem pnlSolventInv_preserved_by_two_step_compose
    {df : DeploymentFacts} {c0 c1 c2 : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv0 : ChainMktPnlSolventInv df c0 mktKey pflKeys)
    (hStep1 : ChainMktPnlSolventInv df c0 mktKey pflKeys → ChainMktPnlSolventInv df c1 mktKey pflKeys)
    (hStep2 : ChainMktPnlSolventInv df c1 mktKey pflKeys → ChainMktPnlSolventInv df c2 mktKey pflKeys) :
    ChainMktPnlSolventInv df c2 mktKey pflKeys :=
  hStep2 (hStep1 hInv0)

theorem op23_settled_two_pfl_pnlSolvent_pres
    {df : DeploymentFacts} {c c' : Chain} {mktKey pT pL : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hOtherSame : ∀ k ∈ pflKeys, k ≠ pT → k ≠ pL → ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legSideEntryK df c' mktKey SIDE_LONG k i = legSideEntryK df c mktKey SIDE_LONG k i ∧
      legSideEntryK df c' mktKey SIDE_SHORT k i = legSideEntryK df c mktKey SIDE_SHORT k i)
    (hMktStep : ∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' →
      acctMktDex m' = df.dexKey → acctMktStatus m' = STATUS_ACTIVE →
      ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧
        acctMktDex m = df.dexKey ∧ acctMktStatus m = STATUS_ACTIVE ∧
        acctMktKLong m' = acctMktKLong m ∧ acctMktKShort m' = acctMktKShort m ∧
        acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m ∧
        acctMktInsFronted m' = acctMktInsFronted m ∧
        (acctMktOiLong m').toNat = (acctMktOiShort m').toNat ∧
        (acctMktRawBasisLong m').toNat = sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
        (acctMktRawBasisShort m').toNat = sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧
        (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
        (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
        (acctMktRawBasisLong m').toNat * (acctMktAdlLong m').toNat ≤ (acctMktOiLong m').toNat * ADL_ONE.toNat ∧
        (acctMktRawBasisShort m').toNat * (acctMktAdlShort m').toNat ≤ (acctMktOiShort m').toNat * ADL_ONE.toNat ∧
        (∀ i < MAX_LEGS.toNat,
          (legSideRawBasis df c mktKey SIDE_LONG pT i = 0 ∨ legSideEntryK df c mktKey SIDE_LONG pT i = (acctMktKLong m).toNat) ∧
          (legSideRawBasis df c mktKey SIDE_SHORT pT i = 0 ∨ legSideEntryK df c mktKey SIDE_SHORT pT i = (acctMktKShort m).toNat) ∧
          (legSideRawBasis df c' mktKey SIDE_LONG pT i = 0 ∨ legSideEntryK df c' mktKey SIDE_LONG pT i = (acctMktKLong m).toNat) ∧
          (legSideRawBasis df c' mktKey SIDE_SHORT pT i = 0 ∨ legSideEntryK df c' mktKey SIDE_SHORT pT i = (acctMktKShort m).toNat) ∧
          (legSideRawBasis df c mktKey SIDE_LONG pL i = 0 ∨ legSideEntryK df c mktKey SIDE_LONG pL i = (acctMktKLong m).toNat) ∧
          (legSideRawBasis df c mktKey SIDE_SHORT pL i = 0 ∨ legSideEntryK df c mktKey SIDE_SHORT pL i = (acctMktKShort m).toNat) ∧
          (legSideRawBasis df c' mktKey SIDE_LONG pL i = 0 ∨ legSideEntryK df c' mktKey SIDE_LONG pL i = (acctMktKLong m).toNat) ∧
          (legSideRawBasis df c' mktKey SIDE_SHORT pL i = 0 ∨ legSideEntryK df c' mktKey SIDE_SHORT pL i = (acctMktKShort m).toNat))) :
    ChainMktPnlSolventInv df c' mktKey pflKeys := by
  apply pnlSolventInv_preserved_by_zero_unreal_raw_update hInv hCover'
  intro m' hM' hLiveM' hDexM' hAct'
  obtain ⟨m, hM, hLiveM, hDexM, hAct, hKL, hKS, hPool, hTot, hFr,
    hOiEq', hSumL', hSumS', hLeL', hLeS', hAdlMulL', hAdlMulS', hSettled⟩ :=
    hMktStep m' hM' hLiveM' hDexM' hAct'
  refine ⟨m, hM, hLiveM, hDexM, hAct, hKL, hKS, hPool, hTot, hFr,
    hOiEq', hSumL', hSumS', hLeL', hLeS', hAdlMulL', hAdlMulS', ?_⟩
  intro k hk i hi
  by_cases hkT : k = pT
  · subst hkT
    obtain ⟨h1L, h1S, h1L', h1S', _, _, _, _⟩ := hSettled i hi
    exact ⟨by rw [legSideUnrealInt_zero_of_settled_or_zero h1L',
                  legSideUnrealInt_zero_of_settled_or_zero h1L],
           by rw [legSideUnrealInt_zero_of_settled_or_zero h1S',
                  legSideUnrealInt_zero_of_settled_or_zero h1S]⟩
  · by_cases hkL : k = pL
    · subst hkL
      obtain ⟨_, _, _, _, h2L, h2S, h2L', h2S'⟩ := hSettled i hi
      exact ⟨by rw [legSideUnrealInt_zero_of_settled_or_zero h2L',
                    legSideUnrealInt_zero_of_settled_or_zero h2L],
             by rw [legSideUnrealInt_zero_of_settled_or_zero h2S',
                    legSideUnrealInt_zero_of_settled_or_zero h2S]⟩
    · have hs := hOtherSame k hk hkT hkL i hi
      exact ⟨by rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, hs.1, hs.2.2.1],
             by rw [legSideUnrealInt_eq_mul, legSideUnrealInt_eq_mul, hs.2.1, hs.2.2.2]⟩

end Percolator.Verify.ChainPnlSolvent
