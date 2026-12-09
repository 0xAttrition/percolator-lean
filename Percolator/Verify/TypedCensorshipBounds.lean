/-
  Percolator.Verify.TypedCensorshipBounds

  PDD proofs for GitHub Issues #44 (Finding 3), #45 and #42/#46's `ADL_MIN` invariant on the
  Typed-DSL Core (`Percolator.Core.SimpleOps.handleUpdateOracle`, `Percolator.Core.Kernels.*`).

  Part A — oracle-schedule censorship survival.  The compiled speed limit is
      `effMaxMove = if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove`
  so a legal update at gap `dt = curSlot - lastSlot ≥ 2` (in particular the FIRST update of a
  window when `lastSlot ≤ t - 2`) gets a FULL `rawMaxMove` step and only `dt = 1` gets the half step.
  `Reach` models EVERY legal schedule (arbitrary slots, arbitrary prices respecting the clamp);
  `Nb`/`Lo` are the exact optimal-schedule dynamic programs (best/worst compounded ratio over
  `r` remaining slots); `reach_up`/`reach_dn`/`window_up`/`window_dn` prove they bound every
  schedule; `censorship_schedule_m*_exact` instantiate `mmBps = 1000, liqFeeBps = 50` at the exact
  largest sound `K`, and `*_tight` give a concrete legal schedule that breaks the bound at `K + 1`.
  `compiled_handleUpdateOracle_effMaxMove_matches` ties the model to the compiled handler.

  Part B — `ADL_MIN` preservation of the compiled `postAdlRawAddU64` / `sideCapAndRedU64`, and the
  Issue #45 loser-funding overcharge bound for the compiled `mulDiv64Ceil`.

  Strictly `[propext, Classical.choice, Quot.sound]`; no placeholders, no custom axioms, no native evaluation.
-/
import Percolator.Layout
import Percolator.Core.SimpleOps
import Percolator.Core.Kernels
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedAdlSafety
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedCensorshipBounds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator

/-! ## A.1  Model of the compiled speed limit -/

/-- `BPS_DEN`. -/
def D : Nat := 10000

theorem D_eq : BPS_DEN.toNat = D := rfl
theorem D_pos : 0 < D := by decide

/-- Compiled `effMaxMove`, over `Nat`: `if cur == last + 1 && m > 1 then m >>> 1 else m`. -/
def effMove (m cur last : Nat) : Nat := if cur = last + 1 ∧ 1 < m then m / 2 else m

/-- `|q - p|` over `Nat`. -/
def absd (p q : Nat) : Nat := if q ≥ p then q - p else p - q

/-- One legal clamped step `p → q` with per-step budget `e` bps: `|q - p| ≤ ⌊p·e / BPS_DEN⌋`
    (the compiled `diff <= mulDiv64 oldPrice effMaxMove BPS_DEN`). -/
def Within (p q e : Nat) : Prop := absd p q ≤ p * e / D

theorem Within.up {p q e : Nat} (h : Within p q e) : q * D ≤ p * (D + e) := by
  unfold Within absd at h
  by_cases hq : q ≥ p
  · simp only [hq, ↓reduceIte] at h
    have h1 := (Nat.le_div_iff_mul_le D_pos).mp h
    have h2 : q * D = p * D + (q - p) * D := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [Nat.mul_add]; omega
  · have : q ≤ p := by omega
    have h3 : q * D ≤ p * D := Nat.mul_le_mul_right _ this
    rw [Nat.mul_add]; omega

theorem Within.dn {p q e : Nat} (h : Within p q e) (he : e ≤ D) : p * (D - e) ≤ q * D := by
  unfold Within absd at h
  by_cases hq : q ≥ p
  · have h3 : p * D ≤ q * D := Nat.mul_le_mul_right _ hq
    have h4 : p * (D - e) ≤ p * D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  · simp only [hq, ↓reduceIte] at h
    have h1 := (Nat.le_div_iff_mul_le D_pos).mp h
    have h2 : p * D = q * D + (p - q) * D := by
      rw [← Nat.add_mul]; congr 1; omega
    have h5 : p * (D - e) + p * e = p * D := by rw [← Nat.mul_add]; congr 1; omega
    omega

/-- Every legal oracle schedule from slot `s` (last update, price `p`) to final price `q`, using only
    update slots `s < s₁ < s₂ < … ≤ E`, each clamped by `effMove` at ITS OWN gap. -/
inductive Reach (m E : Nat) : Nat → Nat → Nat → Prop
  | done (s p : Nat) : Reach m E s p p
  | step (s s' p p' q : Nat) : s < s' → s' ≤ E → Within p p' (effMove m s' s) →
      Reach m E s' p' q → Reach m E s p q

/-- Legal schedule inside the `K`-slot window `[t, t+K-1]` when the market's `lastOracleSlot = last`:
    either no update, or a first update at `s₀ ∈ [t, t+K-1]` (clamped at gap `s₀ - last`) followed by a
    `Reach` schedule. -/
def LegalWindow (m last t K p q : Nat) : Prop :=
  q = p ∨ ∃ s₀ p₁, t ≤ s₀ ∧ s₀ < t + K ∧ Within p p₁ (effMove m s₀ last) ∧
    Reach m (t + K - 1) s₀ p₁ q

/-! ## A.2  Optimal-schedule dynamic programs

`Nb m r` = best (largest) numerator, over denominator `D^r`, of the compounded price ratio over `r`
slots after an update: `Nb (r+2) = max (Nb (r+1)·(D+h)) (Nb r·(D+m)·D)` (`dt = 1` half step `h` vs.
`dt = 2` full step costing two slots; `dt ≥ 3` is dominated by padding). `Lo` is the symmetric worst
(smallest) ratio for downward moves. -/

/-- half-step budget `effMove m (s+1) s`. -/
def hMove (m : Nat) : Nat := effMove m 1 0

theorem effMove_dt1 (m s : Nat) : effMove m (s + 1) s = hMove m := by
  unfold hMove effMove; simp

theorem effMove_ge2 (m s s' : Nat) (h : s + 2 ≤ s') : effMove m s' s = m := by
  unfold effMove
  have : ¬ (s' = s + 1 ∧ 1 < m) := by omega
  simp [this]

def pairN (m : Nat) : Nat → Nat × Nat
  | 0 => (1, D + hMove m)
  | r + 1 => ((pairN m r).2,
      max ((pairN m r).2 * (D + hMove m)) ((pairN m r).1 * (D + m) * D))

def Nb (m r : Nat) : Nat := (pairN m r).1

def pairL (m : Nat) : Nat → Nat × Nat
  | 0 => (1, D - hMove m)
  | r + 1 => ((pairL m r).2,
      min ((pairL m r).2 * (D - hMove m)) ((pairL m r).1 * (D - m) * D))

def Lo (m r : Nat) : Nat := (pairL m r).1

theorem Nb_zero (m : Nat) : Nb m 0 = 1 := rfl
theorem Nb_one (m : Nat) : Nb m 1 = D + hMove m := rfl
theorem Nb_add2 (m r : Nat) :
    Nb m (r + 2) = max (Nb m (r + 1) * (D + hMove m)) (Nb m r * (D + m) * D) := rfl
theorem Lo_zero (m : Nat) : Lo m 0 = 1 := rfl
theorem Lo_one (m : Nat) : Lo m 1 = D - hMove m := rfl
theorem Lo_add2 (m r : Nat) :
    Lo m (r + 2) = min (Lo m (r + 1) * (D - hMove m)) (Lo m r * (D - m) * D) := rfl

theorem Nb_step1 (m r : Nat) : Nb m r * (D + hMove m) ≤ Nb m (r + 1) := by
  cases r with
  | zero => rw [Nb_zero, Nb_one]; omega
  | succ j => rw [Nb_add2]; exact Nat.le_max_left _ _

theorem Nb_stepD (m r : Nat) : Nb m r * D ≤ Nb m (r + 1) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nb_step1 m r)

theorem Nb_step2 (m r : Nat) : Nb m r * (D + m) * D ≤ Nb m (r + 2) := by
  rw [Nb_add2]; exact Nat.le_max_right _ _

theorem Nb_pad (m a : Nat) : ∀ k, Nb m a * D ^ k ≤ Nb m (a + k)
  | 0 => by simp
  | k + 1 => by
    calc Nb m a * D ^ (k + 1) = (Nb m a * D ^ k) * D := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ Nb m (a + k) * D := Nat.mul_le_mul_right _ (Nb_pad m a k)
      _ ≤ Nb m (a + k + 1) := Nb_stepD m _

theorem Nb_ge_pow (m r : Nat) : D ^ r ≤ Nb m r := by
  have := Nb_pad m 0 r; rw [Nb_zero, Nat.one_mul, Nat.zero_add] at this; exact this

theorem Lo_step1 (m r : Nat) : Lo m (r + 1) ≤ Lo m r * (D - hMove m) := by
  cases r with
  | zero => rw [Lo_zero, Lo_one]; omega
  | succ j => rw [Lo_add2]; exact Nat.min_le_left _ _

theorem Lo_stepD (m r : Nat) : Lo m (r + 1) ≤ Lo m r * D :=
  Nat.le_trans (Lo_step1 m r) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem Lo_step2 (m r : Nat) : Lo m (r + 2) ≤ Lo m r * (D - m) * D := by
  rw [Lo_add2]; exact Nat.min_le_right _ _

theorem Lo_pad (m a : Nat) : ∀ k, Lo m (a + k) ≤ Lo m a * D ^ k
  | 0 => by simp
  | k + 1 => by
    calc Lo m (a + (k + 1)) = Lo m (a + k + 1) := rfl
      _ ≤ Lo m (a + k) * D := Lo_stepD m _
      _ ≤ (Lo m a * D ^ k) * D := Nat.mul_le_mul_right _ (Lo_pad m a k)
      _ = Lo m a * D ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl

theorem Lo_le_pow (m r : Nat) : Lo m r ≤ D ^ r := by
  have := Lo_pad m 0 r; rw [Lo_zero, Nat.one_mul, Nat.zero_add] at this; simpa using this

/-! ## A.3  Universal upper/lower bounds over EVERY legal schedule -/

theorem reach_up {m E s p q : Nat} (h : Reach m E s p q) :
    ∀ r, E = s + r → q * D ^ r ≤ p * Nb m r := by
  induction h with
  | done s p =>
    intro r _
    exact Nat.mul_le_mul_left _ (Nb_ge_pow m r)
  | step s s' p p' q hlt hle hw hrest ih =>
    intro r hr
    obtain ⟨r', hr'⟩ : ∃ r', E = s' + r' := ⟨E - s', by omega⟩
    have hih := ih r' hr'
    by_cases h1 : s' = s + 1
    · subst h1
      rw [effMove_dt1] at hw
      have hr1 : r = r' + 1 := by omega
      subst hr1
      have hu := hw.up
      calc q * D ^ (r' + 1) = (q * D ^ r') * D := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (p' * Nb m r') * D := Nat.mul_le_mul_right _ hih
        _ = (p' * D) * Nb m r' := by ac_rfl
        _ ≤ (p * (D + hMove m)) * Nb m r' := Nat.mul_le_mul_right _ hu
        _ = p * (Nb m r' * (D + hMove m)) := by ac_rfl
        _ ≤ p * Nb m (r' + 1) := Nat.mul_le_mul_left _ (Nb_step1 m r')
    · rw [effMove_ge2 m s s' (by omega)] at hw
      obtain ⟨k, hk⟩ : ∃ k, r = r' + 2 + k := ⟨r - r' - 2, by omega⟩
      subst hk
      have hu := hw.up
      have hpad := Nb_pad m r' k
      have hs2 := Nb_step2 m (r' + k)
      have e1 : r' + 2 + k = r' + k + 2 := by omega
      rw [e1]
      calc q * D ^ (r' + k + 2) = (q * D ^ r') * D ^ k * D * D := by
            rw [show r' + k + 2 = r' + k + 1 + 1 from rfl, Nat.pow_succ, Nat.pow_succ, Nat.pow_add]; ac_rfl
        _ ≤ (p' * Nb m r') * D ^ k * D * D := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ hih
        _ = (p' * D) * (Nb m r' * D ^ k) * D := by ac_rfl
        _ ≤ (p * (D + m)) * Nb m (r' + k) * D := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul hu hpad
        _ = p * (Nb m (r' + k) * (D + m) * D) := by ac_rfl
        _ ≤ p * Nb m (r' + k + 2) := Nat.mul_le_mul_left _ hs2

theorem reach_dn {m E s p q : Nat} (hm : m ≤ D) (h : Reach m E s p q) :
    ∀ r, E = s + r → p * Lo m r ≤ q * D ^ r := by
  induction h with
  | done s p =>
    intro r _
    exact Nat.mul_le_mul_left _ (Lo_le_pow m r)
  | step s s' p p' q hlt hle hw hrest ih =>
    intro r hr
    obtain ⟨r', hr'⟩ : ∃ r', E = s' + r' := ⟨E - s', by omega⟩
    have hih := ih r' hr'
    by_cases h1 : s' = s + 1
    · subst h1
      rw [effMove_dt1] at hw
      have hr1 : r = r' + 1 := by omega
      subst hr1
      have hh : hMove m ≤ D := by
        unfold hMove effMove; simp only; split <;> omega
      have hd := hw.dn (by unfold hMove effMove at hh ⊢; simpa using hh)
      calc p * Lo m (r' + 1) ≤ p * (Lo m r' * (D - hMove m)) := Nat.mul_le_mul_left _ (Lo_step1 m r')
        _ = (p * (D - hMove m)) * Lo m r' := by ac_rfl
        _ ≤ (p' * D) * Lo m r' := Nat.mul_le_mul_right _ hd
        _ = D * (p' * Lo m r') := by ac_rfl
        _ ≤ D * (q * D ^ r') := Nat.mul_le_mul_left _ hih
        _ = q * D ^ (r' + 1) := by rw [Nat.pow_succ]; ac_rfl
    · rw [effMove_ge2 m s s' (by omega)] at hw
      obtain ⟨k, hk⟩ : ∃ k, r = r' + 2 + k := ⟨r - r' - 2, by omega⟩
      subst hk
      have hd := hw.dn hm
      have hpad := Lo_pad m r' k
      have hs2 := Lo_step2 m (r' + k)
      have e1 : r' + 2 + k = r' + k + 2 := by omega
      rw [e1]
      calc p * Lo m (r' + k + 2) ≤ p * (Lo m (r' + k) * (D - m) * D) := Nat.mul_le_mul_left _ hs2
        _ = (p * (D - m)) * Lo m (r' + k) * D := by ac_rfl
        _ ≤ (p' * D) * (Lo m r' * D ^ k) * D := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul hd hpad
        _ = (p' * Lo m r') * D ^ k * D * D := by ac_rfl
        _ ≤ (q * D ^ r') * D ^ k * D * D := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ hih
        _ = q * D ^ (r' + k + 2) := by
            rw [show r' + k + 2 = r' + k + 1 + 1 from rfl, Nat.pow_succ, Nat.pow_succ, Nat.pow_add]; ac_rfl

/-- **Universal window bound (up)**: over ANY legal schedule in a `K`-slot window starting from
    `lastSlot ≤ t - 2` (first update full step `m`), `q · D^K ≤ p · (D+m) · Nb m (K-1)`. -/
theorem window_up {m last t K p q : Nat} (hl : last + 2 ≤ t) (hK : 1 ≤ K)
    (h : LegalWindow m last t K p q) : q * D ^ K ≤ p * ((D + m) * Nb m (K - 1)) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases h with hqp | ⟨s₀, p₁, ht, hs, hw, hr⟩
  · rw [hqp]
    calc p * D ^ (K' + 1) = p * (D ^ K' * D) := by rw [Nat.pow_succ]
      _ ≤ p * (Nb m K' * (D + m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nb_ge_pow m K') (by omega))
      _ = p * ((D + m) * Nb m K') := by ac_rfl
  · rw [effMove_ge2 m last s₀ (by omega)] at hw
    have hu := hw.up
    obtain ⟨r₁, hr₁⟩ : ∃ r₁, t + (K' + 1) - 1 = s₀ + r₁ := ⟨t + (K' + 1) - 1 - s₀, by omega⟩
    have hih := reach_up hr r₁ hr₁
    obtain ⟨o, ho⟩ : ∃ o, K' = r₁ + o := ⟨K' - r₁, by omega⟩
    have hpad := Nb_pad m r₁ o
    have hKo : K' = r₁ + o := ho
    rw [hKo]
    calc q * D ^ (r₁ + o + 1) = (q * D ^ r₁) * D ^ o * D := by
          rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
      _ ≤ (p₁ * Nb m r₁) * D ^ o * D := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ hih
      _ = (p₁ * D) * (Nb m r₁ * D ^ o) := by ac_rfl
      _ ≤ (p * (D + m)) * Nb m (r₁ + o) := Nat.mul_le_mul hu hpad
      _ = p * ((D + m) * Nb m (r₁ + o)) := by ac_rfl

/-- **Universal window bound (down)**. -/
theorem window_dn {m last t K p q : Nat} (hm : m ≤ D) (hl : last + 2 ≤ t) (hK : 1 ≤ K)
    (h : LegalWindow m last t K p q) : p * ((D - m) * Lo m (K - 1)) ≤ q * D ^ K := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases h with hqp | ⟨s₀, p₁, ht, hs, hw, hr⟩
  · rw [hqp]
    calc p * ((D - m) * Lo m K') ≤ p * (D * D ^ K') :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) (Lo_le_pow m K'))
      _ = p * D ^ (K' + 1) := by rw [Nat.pow_succ]; ac_rfl
  · rw [effMove_ge2 m last s₀ (by omega)] at hw
    have hd := hw.dn hm
    obtain ⟨r₁, hr₁⟩ : ∃ r₁, t + (K' + 1) - 1 = s₀ + r₁ := ⟨t + (K' + 1) - 1 - s₀, by omega⟩
    have hih := reach_dn hm hr r₁ hr₁
    obtain ⟨o, ho⟩ : ∃ o, K' = r₁ + o := ⟨K' - r₁, by omega⟩
    have hpad := Lo_pad m r₁ o
    rw [ho]
    calc p * ((D - m) * Lo m (r₁ + o)) ≤ p * ((D - m) * (Lo m r₁ * D ^ o)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpad)
      _ = (p * (D - m)) * (Lo m r₁ * D ^ o) := by ac_rfl
      _ ≤ (p₁ * D) * (Lo m r₁ * D ^ o) := Nat.mul_le_mul_right _ hd
      _ = D * (p₁ * Lo m r₁) * D ^ o := by ac_rfl
      _ ≤ D * (q * D ^ r₁) * D ^ o := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hih
      _ = q * D ^ (r₁ + o + 1) := by rw [Nat.pow_succ, Nat.pow_add]; ac_rfl

/-! ## A.4  From the compound-ratio bounds to `loss + liqFee ≤ eq₀` -/

open Percolator.Verify.TypedAdlSafety (ceilDivN le_ceilDivN_mul)

/-- Pure arithmetic core: both compound bounds and both rounding hypotheses give `loss + liqFee ≤ eq₀`
    (`loss := qty·|q - p| / PS`, margin requirement `⌈qty·p/PS⌉ · mm / BPS_DEN ≤ eq₀`). -/
theorem surv_arith {PS qty p q eq₀ liqFee mm liq X R Lw : Nat}
    (hPS : 0 < PS) (hX : 0 < X) (hmm : mm ≤ D) (hliq : liq ≤ D)
    (hUpW : q * X ≤ p * R) (hDnW : p * Lw ≤ q * X)
    (hUp : R * (D + liq) ≤ X * (D + mm)) (hDn : X * (D - mm) ≤ Lw * (D - liq))
    (hMm : ceilDivN (qty * p) PS * mm / D ≤ eq₀)
    (hFee : liqFee ≤ (qty * q / PS * liq) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ := by
  have hloss : qty * absd p q / PS * PS ≤ qty * absd p q := Nat.div_mul_le_self _ _
  have hfee1 : liqFee * D ≤ qty * q / PS * liq := (Nat.le_div_iff_mul_le D_pos).mp hFee
  have hq1 : qty * q / PS * PS ≤ qty * q := Nat.div_mul_le_self _ _
  have hfee2 : liqFee * D * PS ≤ qty * q * liq := by
    calc liqFee * D * PS ≤ qty * q / PS * liq * PS := Nat.mul_le_mul_right _ hfee1
      _ = (qty * q / PS * PS) * liq := by ac_rfl
      _ ≤ qty * q * liq := Nat.mul_le_mul_right _ hq1
  -- T := (loss + liqFee) · D · PS
  have hT : (qty * absd p q / PS + liqFee) * D * PS ≤ qty * absd p q * D + qty * q * liq := by
    have : (qty * absd p q / PS + liqFee) * D * PS
        = qty * absd p q / PS * PS * D + liqFee * D * PS := by rw [Nat.add_mul, Nat.add_mul]; ac_rfl
    rw [this]
    have := Nat.mul_le_mul_right D hloss
    omega
  have hkey : (qty * absd p q / PS + liqFee) * D * PS ≤ qty * p * mm := by
    generalize (qty * absd p q / PS + liqFee) * D * PS = T at hT ⊢
    by_cases hqp : q ≥ p
    · have hab : absd p q = q - p := by unfold absd; simp [hqp]
      rw [hab] at hT
      have e1 : qty * (q - p) * D + qty * p * D = qty * q * D := by
        rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
      have h1 : T + qty * p * D ≤ qty * q * (D + liq) := by
        rw [Nat.mul_add (qty * q)]; omega
      have h2 : (T + qty * p * D) * X ≤ qty * q * (D + liq) * X := Nat.mul_le_mul_right _ h1
      have h3 : qty * q * (D + liq) * X = (qty * (q * X)) * (D + liq) := by ac_rfl
      have h4 : qty * (q * X) ≤ qty * (p * R) := Nat.mul_le_mul_left _ hUpW
      have h5 : (qty * (p * R)) * (D + liq) ≤ (qty * p) * (X * (D + mm)) := by
        calc (qty * (p * R)) * (D + liq) = (qty * p) * (R * (D + liq)) := by ac_rfl
          _ ≤ (qty * p) * (X * (D + mm)) := Nat.mul_le_mul_left _ hUp
      have h6 : (qty * (q * X)) * (D + liq) ≤ (qty * (p * R)) * (D + liq) := Nat.mul_le_mul_right _ h4
      have h7 : (qty * p) * (X * (D + mm)) = qty * p * D * X + qty * p * mm * X := by
        rw [Nat.mul_add X D mm, Nat.mul_add (qty * p)]; ac_rfl
      have h8 : (T + qty * p * D) * X = T * X + qty * p * D * X := Nat.add_mul _ _ _
      have h9 : T * X ≤ qty * p * mm * X := by omega
      exact Nat.le_of_mul_le_mul_right h9 hX
    · have hab : absd p q = p - q := by unfold absd; simp [hqp]
      rw [hab] at hT
      have hqp' : q ≤ p := by omega
      have e1 : qty * (p - q) * D + qty * q * D = qty * p * D := by
        rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
      have e2 : qty * q * liq + qty * q * (D - liq) = qty * q * D := by
        rw [← Nat.mul_add]; congr 1; omega
      have h1 : T + qty * q * (D - liq) ≤ qty * p * D := by omega
      have h2 : (T + qty * q * (D - liq)) * X ≤ qty * p * D * X := Nat.mul_le_mul_right _ h1
      have h3 : qty * p * (X * (D - mm)) ≤ qty * q * (X * (D - liq)) := by
        calc qty * p * (X * (D - mm)) ≤ qty * p * (Lw * (D - liq)) := Nat.mul_le_mul_left _ hDn
          _ = (qty * (p * Lw)) * (D - liq) := by ac_rfl
          _ ≤ (qty * (q * X)) * (D - liq) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDnW)
          _ = qty * q * (X * (D - liq)) := by ac_rfl
      have h4 : (T + qty * q * (D - liq)) * X = T * X + qty * q * (X * (D - liq)) := by
        rw [Nat.add_mul]; ac_rfl
      have h5 : qty * p * (X * (D - mm)) + qty * p * mm * X = qty * p * D * X := by
        have : D - mm + mm = D := by omega
        calc qty * p * (X * (D - mm)) + qty * p * mm * X
            = qty * p * X * (D - mm) + qty * p * X * mm := by ac_rfl
          _ = qty * p * X * ((D - mm) + mm) := by rw [Nat.mul_add]
          _ = qty * p * D * X := by rw [this]; ac_rfl
      have h9 : T * X ≤ qty * p * mm * X := by omega
      exact Nat.le_of_mul_le_mul_right h9 hX
  have hc : qty * p ≤ ceilDivN (qty * p) PS * PS := le_ceilDivN_mul hPS
  have hfin : (qty * absd p q / PS + liqFee) * D ≤ ceilDivN (qty * p) PS * mm := by
    have h1 : (qty * absd p q / PS + liqFee) * D * PS ≤ ceilDivN (qty * p) PS * mm * PS := by
      calc (qty * absd p q / PS + liqFee) * D * PS ≤ qty * p * mm := hkey
        _ ≤ (ceilDivN (qty * p) PS * PS) * mm := Nat.mul_le_mul_right _ hc
        _ = ceilDivN (qty * p) PS * mm * PS := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h1 hPS
  exact Nat.le_trans ((Nat.le_div_iff_mul_le D_pos).mpr hfin) hMm

/-- **Universal `K`-slot window survival**: ANY legal schedule in `[t, t+K-1]` from `lastSlot ≤ t-2`
    satisfies `loss + liqFee ≤ eq₀` whenever the optimal-schedule compound bounds hold. -/
theorem window_survival {m last t K p q qty PS eq₀ liqFee mm liq : Nat}
    (hm : m ≤ D) (hPS : 0 < PS) (hmm : mm ≤ D) (hliq : liq ≤ D)
    (hl : last + 2 ≤ t) (hK : 1 ≤ K) (hW : LegalWindow m last t K p q)
    (hUp : (D + m) * Nb m (K - 1) * (D + liq) ≤ D ^ K * (D + mm))
    (hDn : D ^ K * (D - mm) ≤ (D - m) * Lo m (K - 1) * (D - liq))
    (hMm : ceilDivN (qty * p) PS * mm / D ≤ eq₀)
    (hFee : liqFee ≤ (qty * q / PS * liq) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  surv_arith (R := (D + m) * Nb m (K - 1)) (Lw := (D - m) * Lo m (K - 1)) hPS
    (Nat.pow_pos D_pos) hmm hliq (window_up hl hK hW) (window_dn hm hl hK hW) hUp hDn hMm hFee

/-! ## A.5  Concrete exact-`K` theorems for `mmBps = 1000`, `liqFeeBps = 50`

Exact maxima (computed from the DPs above, both directions): `m=25 ↦ K=71`, `m=20 ↦ K=89`,
`m=12 ↦ K=149`, `m=8 ↦ K=224`; `K+1` is refuted by an explicit legal schedule in §A.6. -/

theorem censorship_schedule_m25_exact {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS)
    (hl : last + 2 ≤ t) (hW : LegalWindow 25 last t 71 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀)
    (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  window_survival (m := 25) (mm := 1000) (liq := 50) (K := 71) (by decide) hPS (by decide) (by decide)
    hl (by decide) hW (by decide +kernel) (by decide +kernel) hMm hFee

theorem censorship_schedule_m20_exact {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS)
    (hl : last + 2 ≤ t) (hW : LegalWindow 20 last t 89 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀)
    (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  window_survival (m := 20) (mm := 1000) (liq := 50) (K := 89) (by decide) hPS (by decide) (by decide)
    hl (by decide) hW (by decide +kernel) (by decide +kernel) hMm hFee

theorem censorship_schedule_m12_exact {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS)
    (hl : last + 2 ≤ t) (hW : LegalWindow 12 last t 149 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀)
    (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  window_survival (m := 12) (mm := 1000) (liq := 50) (K := 149) (by decide) hPS (by decide) (by decide)
    hl (by decide) hW (by decide +kernel) (by decide +kernel) hMm hFee

theorem censorship_schedule_m8_exact {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS)
    (hl : last + 2 ≤ t) (hW : LegalWindow 8 last t 224 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀)
    (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  window_survival (m := 8) (mm := 1000) (liq := 50) (K := 224) (by decide) hPS (by decide) (by decide)
    hl (by decide) hW (by decide +kernel) (by decide +kernel) hMm hFee

/-- The DP value equals the closed-form optimal schedule: odd `m` ⇒ `⌊r/2⌋` full `dt = 2` steps
    (each `(D+m)·D` over two slots) + `r % 2` half step; even `m` ⇒ all half (`dt = 1`) steps. -/
theorem dp_eq_closed_form :
    Nb 25 70 = ((D + 25) * D) ^ 35 ∧ Nb 25 71 = ((D + 25) * D) ^ 35 * (D + 12) ∧
    Nb 20 88 = (D + 10) ^ 88 ∧ Nb 12 148 = (D + 6) ^ 148 ∧ Nb 8 223 = (D + 4) ^ 223 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## A.6  Tightness: an explicit legal schedule breaking `K + 1` -/

/-- Budget of a step at gap `g`. -/
def climbE (m g : Nat) : Nat := effMove m g 0

/-- Greedy maximal climb along gaps `gs` (each step takes the full clamp `⌊p·e/D⌋`). -/
def climb (m : Nat) : List Nat → Nat → Nat
  | [], p => p
  | g :: gs, p => climb m gs (p + p * climbE m g / D)

theorem reach_climb (m E : Nat) : ∀ (gs : List Nat) (s p : Nat), (∀ g ∈ gs, 1 ≤ g) →
    s + gs.sum ≤ E → Reach m E s p (climb m gs p)
  | [], s, p, _, _ => Reach.done s p
  | g :: gs, s, p, hg, hs => by
    have hg1 : 1 ≤ g := hg g (List.mem_cons_self ..)
    have hsum : (g :: gs).sum = g + gs.sum := List.sum_cons
    refine Reach.step s (s + g) p (p + p * climbE m g / D) _ (by omega) (by omega) ?_
      (reach_climb m E gs (s + g) _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (by omega))
    have he : effMove m (s + g) s = climbE m g := by
      have : (s + g = s + 1) ↔ (g = 0 + 1) := by omega
      simp only [climbE, effMove, this]
    rw [he]
    unfold Within absd
    simp

theorem window_of_climb {m last t K p : Nat} (gs : List Nat) (hgs : ∀ g ∈ gs, 1 ≤ g)
    (hsum : gs.sum + 1 ≤ K) (hl : last + 2 ≤ t) :
    LegalWindow m last t K p (climb m (2 :: gs) p) := by
  right
  refine ⟨t, p + p * climbE m 2 / D, Nat.le_refl _, by omega, ?_, ?_⟩
  · have : effMove m t last = climbE m 2 := by
      have : ¬ (t = last + 1 ∧ 1 < m) := by omega
      simp [climbE, effMove, this]
    rw [this]; unfold Within absd; simp
  · exact reach_climb m (t + K - 1) gs t _ hgs (by omega)

/-- `m = 25`, `K = 72`: a legal schedule (first full step at `t`, then 35 gaps of 2 and one gap of 1)
    starting from `lastSlot = t - 2` and `P₀ = 10¹¹` gets `loss + liqFee = 10_084_108_362 > eq₀ = 10_000_000_000`
    (`qty = PS = 1`, `mmBps = 1000`, `liqFeeBps = 50`) — so `K = 71` is the exact maximum. -/
theorem censorship_schedule_m25_tight :
    LegalWindow 25 0 2 72 100000000000
      (climb 25 (2 :: (List.replicate 35 2 ++ [1])) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb 25 (2 :: (List.replicate 35 2 ++ [1])) 100000000000) / 1 +
      (1 * climb 25 (2 :: (List.replicate 35 2 ++ [1])) 100000000000 / 1 * 50) / D := by
  refine ⟨window_of_climb _ ?_ ?_ (by omega), by decide +kernel⟩
  · intro g hg; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hg; omega
  · decide +kernel

theorem censorship_schedule_m20_tight :
    LegalWindow 20 0 2 90 100000000000
      (climb 20 (2 :: List.replicate 89 1) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb 20 (2 :: List.replicate 89 1) 100000000000) / 1 +
      (1 * climb 20 (2 :: List.replicate 89 1) 100000000000 / 1 * 50) / D := by
  refine ⟨window_of_climb _ ?_ ?_ (by omega), by decide +kernel⟩
  · intro g hg; simp only [List.mem_replicate] at hg; omega
  · decide +kernel

theorem censorship_schedule_m12_tight :
    LegalWindow 12 0 2 150 100000000000
      (climb 12 (2 :: List.replicate 149 1) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb 12 (2 :: List.replicate 149 1) 100000000000) / 1 +
      (1 * climb 12 (2 :: List.replicate 149 1) 100000000000 / 1 * 50) / D := by
  refine ⟨window_of_climb _ ?_ ?_ (by omega), by decide +kernel⟩
  · intro g hg; simp only [List.mem_replicate] at hg; omega
  · decide +kernel

theorem censorship_schedule_m8_tight :
    LegalWindow 8 0 2 225 100000000000
      (climb 8 (2 :: List.replicate 224 1) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb 8 (2 :: List.replicate 224 1) 100000000000) / 1 +
      (1 * climb 8 (2 :: List.replicate 224 1) 100000000000 / 1 * 50) / D := by
  refine ⟨window_of_climb _ ?_ ?_ (by omega), by decide +kernel⟩
  · intro g hg; simp only [List.mem_replicate] at hg; omega
  · decide +kernel

/-! ## A.7  Link to the compiled `Core.SimpleOps.handleUpdateOracle` -/

/-- The compiled `UInt64` budget is the model's `effMove` at the `Nat` slots (given `last < slot`,
    so `last + 1` cannot wrap). -/
theorem effU64_toNat (slot l m eff : UInt64) (hlt : l < slot)
    (hEff : eff = if (slot == l + 1) = true ∧ m > 1 then m >>> 1 else m) :
    eff.toNat = effMove m.toNat slot.toNat l.toNat := by
  have hltN : l.toNat < slot.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hl1 : (l + 1).toNat = l.toNat + 1 := by
    rw [UInt64.toNat_add]
    have : (1 : UInt64).toNat = 1 := rfl
    have hb : slot.toNat < 2 ^ 64 := slot.toNat_lt
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  unfold effMove
  rw [hEff]
  by_cases hc : (slot == l + 1) = true ∧ m > 1
  · have hsl : slot.toNat = l.toNat + 1 := by
      have := beq_iff_eq.mp hc.1
      rw [this, hl1]
    have hm1 : 1 < m.toNat := UInt64.lt_iff_toNat_lt.mp hc.2
    simp only [hc, hsl, hm1, and_self, ↓reduceIte]
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  · have hc' : ¬ (slot.toNat = l.toNat + 1 ∧ 1 < m.toNat) := by
      rintro ⟨h1, h2⟩
      apply hc
      refine ⟨beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hl1]; exact h1)), ?_⟩
      exact UInt64.lt_iff_toNat_lt.mpr h2
    simp only [hc, hc', ↓reduceIte]

/-- compiled `diff` is the model's `absd`. -/
theorem diffU64_toNat (new old : UInt64) :
    (if new ≥ old then new - old else old - new).toNat = absd old.toNat new.toNat := by
  unfold absd
  by_cases hge : new ≥ old
  · have hge' : new.toNat ≥ old.toNat := UInt64.le_iff_toNat_le.mp hge
    simp only [hge, hge', ↓reduceIte]
    exact UInt64.toNat_sub_of_le _ _ hge
  · have hlt : new.toNat < old.toNat := UInt64.lt_iff_toNat_lt.mp (by simpa using hge)
    have hge' : ¬ new.toNat ≥ old.toNat := by omega
    simp only [hge, hge', ↓reduceIte]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))

open Percolator.TypedAccounts in
/-- **`compiled_handleUpdateOracle_effMaxMove_matches`**: whenever the compiled
    `Percolator.Core.SimpleOps.handleUpdateOracle` succeeds, on the (non-empty) market it updates,
    (i) the slot strictly advanced and is stamped into `lastOracleSlot`;
    (ii) the price step is a model `Within` step whose budget is `effMove` — the compiled
         `effMaxMove = if curSlot == lastSlot + 1 && raw > 1 then raw >>> 1 else raw` at the `Nat` slots —
         i.e. precisely the `hStep` shape consumed by `Reach.step`.
    (The empty-market fast snap, `OI = rawBasis = 0` on both sides, is excluded: no position exists there.) -/
theorem compiled_handleUpdateOracle_effMaxMove_matches
    (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNe : s.stackSp - 40 ≠ 0)
    (h : Core.SimpleOps.handleUpdateOracle input s = .ok () s') :
    ∃ mkt oracleAuth ix progId,
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot.toNat < s.slot.toNat ∧
        (Market.read s' (AccountView.dataPtr mkt)).lastOracleSlot = s.slot ∧
        (¬ ((Market.read s (AccountView.dataPtr mkt)).oiLong = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).oiShort = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).rawBasisLong = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).rawBasisShort = 0) →
          Within (Market.read s (AccountView.dataPtr mkt)).markPrice.toNat
            (Market.read s' (AccountView.dataPtr mkt)).markPrice.toNat
            (effMove (Market.read s (AccountView.dataPtr mkt)).maxMoveBps.toNat s.slot.toNat
              (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot.toNat))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, hUnpack, _, _, hspec⟩ :=
    TypedOracleAdapterSpecs.core_op4_oracle_auth_and_clamp input s s' hLo hHi hNe h
  refine ⟨mkt, oracleAuth, ix, progId, hUnpack, fun hv => ?_⟩
  obtain ⟨newPrice, eff, hLast, hGt, hMark, _, _, _, hEff, hClamp, -⟩ := hspec hv
  refine ⟨UInt64.lt_iff_toNat_lt.mp hGt, hLast, fun hne => ?_⟩
  rcases hClamp with hEmpty | hDiff
  · exact absurd hEmpty hne
  · have hE := effU64_toNat _ _ _ _ hGt hEff
    unfold Within
    rw [← hE, hMark, ← diffU64_toNat]
    exact hDiff

open Percolator.TypedAccounts in
/-- **Chaining the compiled handler into the schedule model**: a successful compiled update at slot
    `s.slot` extends any model `Reach` from the new `(slot, price)` back to the previous
    `(lastOracleSlot, markPrice)` — the compiled handler is exactly one `Reach.step`. -/
theorem compiled_handleUpdateOracle_is_reach_step
    (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNe : s.stackSp - 40 ≠ 0)
    (h : Core.SimpleOps.handleUpdateOracle input s = .ok () s') (E q : Nat) :
    ∃ mkt oracleAuth ix progId,
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        s.slot.toNat ≤ E →
        (¬ ((Market.read s (AccountView.dataPtr mkt)).oiLong = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).oiShort = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).rawBasisLong = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).rawBasisShort = 0)) →
        Reach (Market.read s (AccountView.dataPtr mkt)).maxMoveBps.toNat E s.slot.toNat
          (Market.read s' (AccountView.dataPtr mkt)).markPrice.toNat q →
        Reach (Market.read s (AccountView.dataPtr mkt)).maxMoveBps.toNat E
          (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot.toNat
          (Market.read s (AccountView.dataPtr mkt)).markPrice.toNat q) := by
  obtain ⟨mkt, oracleAuth, ix, progId, hUnpack, hm⟩ :=
    compiled_handleUpdateOracle_effMaxMove_matches input s s' hLo hHi hNe h
  refine ⟨mkt, oracleAuth, ix, progId, hUnpack, fun hv hE hne hr => ?_⟩
  obtain ⟨hGt, _, hW⟩ := hm hv
  exact Reach.step _ _ _ _ _ hGt hE (hW hne) hr

/-! ## B.1  `ADL_MIN` preservation on opens (`Op 11`/`23` mode 0, `postAdlRawAddU64`) -/

/-- Arithmetic: `r·oi ≤ qty·raw` and `ADL_MIN`-style ratio `a·raw ≤ b·oi` carry to the grown side. -/
theorem ratio_preserved_open (a b oi raw qty r : Nat) (hoi : 0 < oi)
    (h0 : a * raw ≤ b * oi) (hr : r * oi ≤ qty * raw) : a * (raw + r) ≤ b * (oi + qty) := by
  apply Nat.le_of_mul_le_mul_right (c := oi) _ hoi
  calc a * (raw + r) * oi = a * raw * oi + a * (r * oi) := by rw [Nat.mul_add, Nat.add_mul]; ac_rfl
    _ ≤ b * oi * oi + a * (qty * raw) := Nat.add_le_add (Nat.mul_le_mul_right _ h0) (Nat.mul_le_mul_left _ hr)
    _ = b * oi * oi + qty * (a * raw) := by ac_rfl
    _ ≤ b * oi * oi + qty * (b * oi) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h0) _
    _ = b * (oi + qty) * oi := by rw [Nat.mul_add, Nat.add_mul]; ac_rfl

/-- **`postAdl_open_preserves_adl_min`** (`mode 0`): the compiled `postAdlRawAddU64 qty oi raw` returns `add`
    with `oi·(raw + add) ≤ (oi + qty)·raw` — i.e. `(oi+qty)/(raw+add) ≥ oi/raw` (cross-multiplied, no
    division), `add ≥ qty`, and therefore a live side with `ADL_MIN ≤ ⌊ADL_ONE·oi/raw⌋` still satisfies it
    after the open. On an empty side (`raw = 0`) it mints exactly `qty`. -/
theorem postAdl_open_preserves_adl_min {qty oi raw add : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Core.Kernels.postAdlRawAddU64 qty oi raw s = .ok add s') :
    (raw = 0 → add.toNat = qty.toNat) ∧
    (raw ≠ 0 →
      0 < oi.toNat ∧ oi.toNat ≤ raw.toNat ∧ qty.toNat ≤ add.toNat ∧
      oi.toNat * (raw.toNat + add.toNat) ≤ (oi.toNat + qty.toNat) * raw.toNat ∧
      (ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat →
        ADL_MIN.toNat ≤ ADL_ONE.toNat * (oi.toNat + qty.toNat) / (raw.toNat + add.toNat))) := by
  obtain ⟨hv, hpos, -⟩ := Core.Kernels.Specs.postAdlRawAddU64_spec hSp h
  refine ⟨fun h0 => by rw [hv]; simp [h0], fun hne => ?_⟩
  obtain ⟨hoi, hle⟩ := hpos hne
  have hrawN : 0 < raw.toNat := Nat.lt_of_lt_of_le hoi hle
  have hne' : ¬ raw = 0 := hne
  have hq : qty.toNat ≤ add.toNat ∧ add.toNat * oi.toNat ≤ qty.toNat * raw.toNat := by
    rw [hv]; simp only [hne', ↓reduceIte]
    by_cases hEq : oi = raw
    · have : oi.toNat = raw.toNat := by rw [hEq]
      simp only [hEq, ↓reduceIte]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [hEq, ↓reduceIte]
      refine ⟨Nat.le_max_left _ _, ?_⟩
      rcases Nat.le_total (qty.toNat) (qty.toNat * raw.toNat / oi.toNat) with hc | hc
      · rw [Nat.max_eq_right hc]
        exact Nat.div_mul_le_self _ _
      · rw [Nat.max_eq_left hc]
        exact Nat.mul_le_mul_left _ hle
  obtain ⟨hqa, hmul⟩ := hq
  refine ⟨hoi, hle, hqa, ?_, fun hadl => ?_⟩
  · calc oi.toNat * (raw.toNat + add.toNat) = oi.toNat * raw.toNat + add.toNat * oi.toNat := by
          rw [Nat.mul_add]; ac_rfl
      _ ≤ oi.toNat * raw.toNat + qty.toNat * raw.toNat := Nat.add_le_add_left hmul _
      _ = (oi.toNat + qty.toNat) * raw.toNat := by rw [Nat.add_mul]
  · have h0 := (Nat.le_div_iff_mul_le hrawN).mp hadl
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (ratio_preserved_open _ _ _ _ _ _ hoi h0 hmul)

/-! ## B.2  `ADL_MIN` preservation on closes (`Op 11`/`23` mode 1, `sideCapAndRedU64`) -/

theorem sideCapAndRedU64_spec {oi rMkt rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Core.Kernels.sideCapAndRedU64 oi rMkt rLeg qty s = .ok red s') :
    qty.toNat ≤ oi.toNat ∧ 0 < rMkt.toNat ∧ 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧
    red.toNat ≤ rMkt.toNat ∧ qty.toNat * rMkt.toNat ≤ red.toNat * oi.toNat := by
  unfold Core.Kernels.sideCapAndRedU64 at h
  obtain ⟨_, s0, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hreq, hs0⟩ := (require_ok_iff _ _ _ _ _).mp h1
  subst s0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
  obtain ⟨⟨hqo, hLeg⟩, hMk⟩ := hreq
  have hqoN : qty.toNat ≤ oi.toNat := UInt64.le_iff_toNat_le.mp hqo
  have hMkN : 0 < rMkt.toNat := UInt64.lt_iff_toNat_lt.mp hMk
  have hLegN : 0 < rLeg.toNat := UInt64.lt_iff_toNat_lt.mp hLeg
  -- tail, given cap facts
  have hTail : ∀ (cap : UInt64) (s1 : SvmState), Core.Kernels.Specs.StepOK s s1 8 →
      cap.toNat * rMkt.toNat ≤ rLeg.toNat * oi.toNat → (oi = rMkt → cap.toNat ≤ rLeg.toNat) →
      (do SolanaM.require (qty ≤ cap) PErr.invalidParams
          let red0 ← Core.Kernels.proportionalRawRedU64 qty rLeg rMkt oi
          let red := if qty == cap then rLeg else red0
          SolanaM.require (red > 0 && rLeg >= red && rMkt >= red) PErr.invalidParams
          pure red) s1 = .ok red s' →
      qty.toNat ≤ oi.toNat ∧ 0 < rMkt.toNat ∧ 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧
      red.toNat ≤ rMkt.toNat ∧ qty.toNat * rMkt.toNat ≤ red.toNat * oi.toNat := by
    intro cap s1 hs1 hC1 hC2 hk
    obtain ⟨_, s1', h3, hk⟩ := (bind_ok_iff _ _ _ _ _).mp hk
    obtain ⟨hqc, hs1'⟩ := (require_ok_iff _ _ _ _ _).mp h3
    subst s1'
    have hqcN : qty.toNat ≤ cap.toNat := UInt64.le_iff_toNat_le.mp (by simpa using hqc)
    obtain ⟨red0, s2, h4, hk⟩ := (bind_ok_iff _ _ _ _ _).mp hk
    have hSp1 : StackRoom s1 8 := StackStep.room_after (need := 8) (k := 8) hSp hs1.1
    obtain ⟨hr0, hs2⟩ := Core.Kernels.Specs.proportionalRawRedU64_spec hSp1 h4
    obtain ⟨_, s2', h5, hk⟩ := (bind_ok_iff _ _ _ _ _).mp hk
    obtain ⟨hrq, hs2'⟩ := (require_ok_iff _ _ _ _ _).mp h5
    subst s2'
    obtain ⟨hv, -⟩ := (pure_ok_iff _ _ _ _).mp hk
    subst hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrq
    obtain ⟨⟨hrp, hrl⟩, hrm⟩ := hrq
    have hrpN : 0 < (if qty == cap then rLeg else red0).toNat := UInt64.lt_iff_toNat_lt.mp hrp
    have hrlN : (if qty == cap then rLeg else red0).toNat ≤ rLeg.toNat :=
      UInt64.le_iff_toNat_le.mp (by simpa using hrl)
    have hrmN : (if qty == cap then rLeg else red0).toNat ≤ rMkt.toNat :=
      UInt64.le_iff_toNat_le.mp (by simpa using hrm)
    refine ⟨hqoN, hMkN, hrpN, hrlN, hrmN, ?_⟩
    by_cases hqeq : qty == cap
    · have hqe : qty = cap := beq_iff_eq.mp hqeq
      simp only [hqeq, ↓reduceIte]
      rw [hqe]; exact hC1
    · simp only [hqeq, Bool.false_eq_true, ↓reduceIte]
      rw [hr0]
      by_cases hz : oi = 0 ∨ rMkt = 0
      · have : qty.toNat = 0 ∨ rMkt.toNat = 0 := by
          rcases hz with h0 | h0
          · left; have : oi.toNat = 0 := by rw [h0]; rfl
            omega
          · right; have : rMkt.toNat = 0 := by rw [h0]; rfl
            exact this
        have hq0 : qty.toNat * rMkt.toNat = 0 := by
          rcases this with h0 | h0 <;> simp [h0]
        rw [hq0]; exact Nat.zero_le _
      · simp only [hz, ↓reduceIte]
        by_cases hoe : oi = rMkt
        · have hoeN : oi.toNat = rMkt.toNat := by rw [hoe]
          simp only [hoe, ↓reduceIte]
          have hql : qty.toNat ≤ rLeg.toNat := Nat.le_trans hqcN (hC2 hoe)
          rw [← hoeN]
          have : qty.toNat ≤ min qty.toNat rLeg.toNat := Nat.le_min.mpr ⟨Nat.le_refl _, hql⟩
          exact Nat.mul_le_mul_right _ this
        · simp only [hoe, ↓reduceIte]
          unfold Core.Kernels.Specs.propClampNat
          have hoiN : 0 < oi.toNat := by
            rcases Nat.eq_zero_or_pos oi.toNat with h0 | h0
            · exact absurd (Or.inl (UInt64.toNat_inj.mp (by rw [h0]; rfl))) hz
            · exact h0
          have hc := Percolator.Verify.TypedAdlSafety.le_ceilDivN_mul (x := qty.toNat * rMkt.toNat) hoiN
          unfold Percolator.Verify.TypedAdlSafety.ceilDivN at hc
          rcases Nat.le_total (max 1 ((qty.toNat * rMkt.toNat + oi.toNat - 1) / oi.toNat)) rLeg.toNat with hm | hm
          · rw [Nat.min_eq_left hm]
            exact Nat.le_trans hc (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
          · rw [Nat.min_eq_right hm]
            exact Nat.le_trans (Nat.mul_le_mul_right _ hqcN) hC1
  by_cases hc : (oi == rMkt) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨cap, s1, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hcap, hs1⟩ := (pure_ok_iff _ _ _ _).mp h2
    subst s1
    have hoe : oi = rMkt := beq_iff_eq.mp hc
    have hcN : cap.toNat ≤ rLeg.toNat := by
      rw [hcap]
      by_cases hl : rLeg < oi
      · simp only [hl, ↓reduceIte]; exact Nat.le_refl _
      · have : ¬ rLeg.toNat < oi.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
        simp only [hl, ↓reduceIte]; omega
    refine hTail cap s (Core.Kernels.Specs.StepOK.refl _ _) ?_ (fun _ => hcN) h
    have : oi.toNat = rMkt.toNat := by rw [hoe]
    rw [← this]
    exact Nat.mul_le_mul_right _ hcN
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨q, s1, hq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hqv, hs1⟩ := Core.Kernels.Specs.mulDiv64_step (hSp.mono (by omega)) hq
    obtain ⟨cap, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hcap, hs2⟩ := (pure_ok_iff _ _ _ _).mp h2
    subst s2
    have hcq : cap.toNat ≤ q.toNat := by
      rw [hcap]
      by_cases hl : q < oi
      · simp only [hl, ↓reduceIte]; exact Nat.le_refl _
      · have : ¬ q.toNat < oi.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
        simp only [hl, ↓reduceIte]
        omega
    have hq2 : q.toNat * rMkt.toNat ≤ rLeg.toNat * oi.toNat := by
      rw [hqv]; exact Nat.div_mul_le_self _ _
    exact hTail cap s1 hs1 (Nat.le_trans (Nat.mul_le_mul_right _ hcq) hq2)
      (fun he => absurd (beq_iff_eq.mpr he) hc) h

/-- Arithmetic: a close removing `qq`-complement keeps the ratio. `oi·rr ≤ qq·rm` with
    `a·rm ≤ b·oi` gives `a·rr ≤ b·qq`. -/
theorem ratio_preserved_close (a b oi rm qq rr : Nat) (hoi : 0 < oi)
    (h0 : a * rm ≤ b * oi) (hc : oi * rr ≤ qq * rm) : a * rr ≤ b * qq := by
  apply Nat.le_of_mul_le_mul_right (c := oi) _ hoi
  calc a * rr * oi = a * (oi * rr) := by ac_rfl
    _ ≤ a * (qq * rm) := Nat.mul_le_mul_left _ hc
    _ = qq * (a * rm) := by ac_rfl
    _ ≤ qq * (b * oi) := Nat.mul_le_mul_left _ h0
    _ = b * qq * oi := by ac_rfl

/-- **`postAdl_close_preserves_adl_min`** (`mode 1`): the compiled `sideCapAndRedU64 oi raw rLeg qty` returns
    `red` with `oi·(raw - red) ≤ (oi - qty)·raw` — i.e. `(oi-qty)/(raw-red) ≥ oi/raw` (cross-multiplied) —
    and a live side with `ADL_MIN ≤ ⌊ADL_ONE·oi/raw⌋` that stays live (`raw - red > 0`) keeps
    `ADL_MIN ≤ ⌊ADL_ONE·(oi-qty)/(raw-red)⌋`. -/
theorem postAdl_close_preserves_adl_min {oi raw rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Core.Kernels.sideCapAndRedU64 oi raw rLeg qty s = .ok red s') :
    oi.toNat * (raw.toNat - red.toNat) ≤ (oi.toNat - qty.toNat) * raw.toNat ∧
    (0 < raw.toNat - red.toNat →
      ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat →
      ADL_MIN.toNat ≤ ADL_ONE.toNat * (oi.toNat - qty.toNat) / (raw.toNat - red.toNat)) := by
  obtain ⟨hqo, hraw, -, -, hrr, hmul⟩ := sideCapAndRedU64_spec hSp h
  obtain ⟨qq, hqq⟩ : ∃ qq, oi.toNat = qq + qty.toNat := ⟨oi.toNat - qty.toNat, by omega⟩
  obtain ⟨rr, hrr'⟩ : ∃ rr, raw.toNat = rr + red.toNat := ⟨raw.toNat - red.toNat, by omega⟩
  have hqs : oi.toNat - qty.toNat = qq := by omega
  have hrs : raw.toNat - red.toNat = rr := by omega
  have hc : oi.toNat * rr ≤ qq * raw.toNat := by
    rw [hqq] at hmul ⊢
    rw [hrr'] at hmul ⊢
    simp only [Nat.mul_add, Nat.add_mul] at hmul ⊢
    have e1 : red.toNat * qty.toNat = qty.toNat * red.toNat := Nat.mul_comm _ _
    have e2 : red.toNat * qq = qq * red.toNat := Nat.mul_comm _ _
    have e3 : qq * rr = rr * qq := Nat.mul_comm _ _
    omega
  rw [hqs, hrs]
  refine ⟨hc, fun hpos hadl => ?_⟩
  have h0 := (Nat.le_div_iff_mul_le hraw).mp hadl
  have hoi : 0 < oi.toNat := by
    rcases Nat.eq_zero_or_pos oi.toNat with h1 | h1
    · have hmin : ADL_MIN.toNat = 1000000 := rfl
      rw [h1, hmin] at h0
      omega
    · exact h1
  exact (Nat.le_div_iff_mul_le hpos).mpr (ratio_preserved_close _ _ _ _ _ _ hoi h0 hc)

/-! ## B.3  Issue #45 — loser-funding ceiling overcharge on an ADL'd (active) side -/

open Percolator.Verify.TypedAdlSafety (effQtyCeilNat rawB_le_thousand_eff raw_le_thousand_oi_of_adl_min) in
/-- **`active_funding_overcharge_bounded`**: for the compiled loser debit `mulDiv64Ceil oi dK raw`
    (`dK = fundE6 · K_SCALE`, `applySidePay`'s `loss`) on a live side with `ADL_MIN ≤ ⌊ADL_ONE·oi/raw⌋`
    (so `raw ≤ 1000·oi`), for ANY `fundE6 ≥ 1` (any `dK`):
    * never undercharges: `oi·dK ≤ r·raw`;
    * overcharges the exact rational `oi·dK/raw` by strictly less than ONE k-unit: `r ≤ ⌊oi·dK/raw⌋ + 1`;
    * that single k-unit is at most 10 % of the (≥ `10·fundE6`-k-unit) honest charge: `10·r ≤ 11·⌊oi·dK/raw⌋`
      — never the 10⁵× of #45 (which needed `raw/oi ≈ 10⁹`, i.e. below `ADL_MIN`);
    * in settlement units, a leg `rawB` pays at most `rawB·1 / (POS_SCALE·K_SCALE)`
      `≤ eff / 10⁷` extra per update (`eff = ⌈rawB·oi/raw⌉`, `POS_SCALE·K_SCALE = 10¹⁰`, `rawB ≤ 1000·eff`),
      which is `≤ 10 %` of the `eff/10⁶` honest charge of `fundE6 = 1`. -/
theorem active_funding_overcharge_bounded {oi raw fundE6 dK r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (hdK : dK.toNat = fundE6.toNat * K_SCALE.toNat)
    (h : Math.mulDiv64Ceil oi dK raw s = .ok r s')
    (hraw : 0 < raw.toNat) (hadl : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat)
    (hf : 1 ≤ fundE6.toNat) (rawB : Nat) :
    oi.toNat * dK.toNat ≤ r.toNat * raw.toNat ∧
    r.toNat ≤ oi.toNat * dK.toNat / raw.toNat + 1 ∧
    10 * fundE6.toNat ≤ oi.toNat * dK.toNat / raw.toNat ∧
    10 * r.toNat ≤ 11 * (oi.toNat * dK.toNat / raw.toNat) ∧
    rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) ≤ rawB ∧
    rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)
      ≤ effQtyCeilNat rawB oi.toNat raw.toNat / 10000000 := by
  obtain ⟨-, hr, -⟩ := Core.Kernels.Specs.mulDiv64Ceil_step hSp h
  have hr1000 : raw.toNat ≤ 1000 * oi.toNat := raw_le_thousand_oi_of_adl_min _ _ hraw hadl
  have hK : K_SCALE.toNat = 10000 := rfl
  have hPS : POS_SCALE.toNat = 1000000 := rfl
  -- ceiling facts
  have hc1 : (oi.toNat * dK.toNat) ≤ r.toNat * raw.toNat := by
    have := Percolator.Verify.TypedAdlSafety.le_ceilDivN_mul (x := (oi.toNat * dK.toNat)) hraw
    unfold Percolator.Verify.TypedAdlSafety.ceilDivN at this
    rw [hr]; exact this
  have hc2 : r.toNat ≤ (oi.toNat * dK.toNat) / raw.toNat + 1 := by
    rw [hr]
    have hd := Nat.div_add_mod (oi.toNat * dK.toNat) raw.toNat
    have hm := Nat.mod_lt (oi.toNat * dK.toNat) hraw
    apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    have : (oi.toNat * dK.toNat) + raw.toNat - 1 < raw.toNat * ((oi.toNat * dK.toNat) / raw.toNat + 1 + 1) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    exact this
  have hid : 10 * fundE6.toNat ≤ (oi.toNat * dK.toNat) / raw.toNat := by
    apply (Nat.le_div_iff_mul_le hraw).mpr
    rw [hdK, hK]
    calc 10 * fundE6.toNat * raw.toNat ≤ 10 * fundE6.toNat * (1000 * oi.toNat) :=
          Nat.mul_le_mul_left _ hr1000
      _ = oi.toNat * (fundE6.toNat * 10000) := by ac_rfl
  have hge : (oi.toNat * dK.toNat) / raw.toNat ≤ r.toNat := by
    calc (oi.toNat * dK.toNat) / raw.toNat ≤ r.toNat * raw.toNat / raw.toNat := Nat.div_le_div_right hc1
      _ = r.toNat := Nat.mul_div_cancel _ hraw
  have hdiff : r.toNat - (oi.toNat * dK.toNat) / raw.toNat ≤ 1 := by omega
  have hB : rawB * (r.toNat - (oi.toNat * dK.toNat) / raw.toNat) ≤ rawB := by
    calc rawB * (r.toNat - (oi.toNat * dK.toNat) / raw.toNat) ≤ rawB * 1 := Nat.mul_le_mul_left _ hdiff
      _ = rawB := Nat.mul_one _
  refine ⟨hc1, hc2, hid, by omega, hB, ?_⟩
  have hEff := rawB_le_thousand_eff rawB oi.toNat raw.toNat hraw hr1000
  rw [hPS, hK]
  calc rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) / (1000000 * 10000) ≤ rawB / (1000000 * 10000) :=
        Nat.div_le_div_right hB
    _ ≤ 1000 * effQtyCeilNat rawB oi.toNat raw.toNat / (1000000 * 10000) :=
        Nat.div_le_div_right hEff
    _ = 1000 * effQtyCeilNat rawB oi.toNat raw.toNat / (1000 * 10000000) := by rfl
    _ = effQtyCeilNat rawB oi.toNat raw.toNat / 10000000 := Nat.mul_div_mul_left _ _ (by decide)

end Percolator.Verify.TypedCensorshipBounds

/-! ## Hygiene audit and axiom report -/

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCensorshipBounds."

open Percolator.Verify.TypedCensorshipBounds in
#print axioms window_up
open Percolator.Verify.TypedCensorshipBounds in
#print axioms window_dn
open Percolator.Verify.TypedCensorshipBounds in
#print axioms window_survival
open Percolator.Verify.TypedCensorshipBounds in
#print axioms censorship_schedule_m25_exact
open Percolator.Verify.TypedCensorshipBounds in
#print axioms censorship_schedule_m20_exact
open Percolator.Verify.TypedCensorshipBounds in
#print axioms censorship_schedule_m12_exact
open Percolator.Verify.TypedCensorshipBounds in
#print axioms censorship_schedule_m8_exact
open Percolator.Verify.TypedCensorshipBounds in
#print axioms censorship_schedule_m25_tight
open Percolator.Verify.TypedCensorshipBounds in
#print axioms censorship_schedule_m20_tight
open Percolator.Verify.TypedCensorshipBounds in
#print axioms censorship_schedule_m12_tight
open Percolator.Verify.TypedCensorshipBounds in
#print axioms censorship_schedule_m8_tight
open Percolator.Verify.TypedCensorshipBounds in
#print axioms dp_eq_closed_form
open Percolator.Verify.TypedCensorshipBounds in
#print axioms compiled_handleUpdateOracle_effMaxMove_matches
open Percolator.Verify.TypedCensorshipBounds in
#print axioms compiled_handleUpdateOracle_is_reach_step
open Percolator.Verify.TypedCensorshipBounds in
#print axioms postAdl_open_preserves_adl_min
open Percolator.Verify.TypedCensorshipBounds in
#print axioms postAdl_close_preserves_adl_min
open Percolator.Verify.TypedCensorshipBounds in
#print axioms active_funding_overcharge_bounded
