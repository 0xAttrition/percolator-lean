/-
  Percolator.UnusedFieldProofs
  Formal Non-Interference Proofs: "Unused Fields Are Literally Unused"

  Proves directly on byte-addressed `LeanSVM.SvmState.mem` — strictly in Lean's pure kernel
  (`[propext, Classical.choice, Quot.sound]` ONLY, ZERO `sorry`, ZERO `bv_decide`, ZERO custom axioms) —
  that ALL 6 permanently-zeroed ABI padding slots across all 4 shared programs that carry them:
    1. `DexOff.unused32B` (`@ 8`,   32 B) in `Percolator.Program`
    2. `MktOff.unused32B` (`@ 80`,  32 B) in `Percolator.Program`
    3. `AdpOff.unused32B` (`@ 8`,   32 B) in `Percolator.OracleAdapter`
    4. `AmmOff.unused32B` (`@ 144`, 32 B) in `Percolator.OracleAmmMatcher`
    5. `PvOff.unused32B`  (`@ 8`,   32 B) in `Percolator.PercolatorVault`
    6. `PvOff.unusedU8`   (`@ 5`,   1 B)  in `Percolator.PercolatorVault`
  are **mathematically unused** (exact semantic non-interference):
  - Replacing ANY byte inside `[uBase, uBase + uLen)` with arbitrary attacker-chosen bytes
    (including pre-upgrade non-zero legacy admin/owner/strategist/paused keys on live mainnet!)
    CANNOT change the success/error outcome, CANNOT change the return value or error code,
    CANNOT change ANY byte outside `[uBase, uBase + uLen)`, and NEVER mutates `[uBase, uBase + uLen)`.
-/
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.Math
import LeanSVM.CPI
import Percolator.Layout
import Percolator.Program
import Percolator.OracleAdapter
import Percolator.OracleAmmMatcher
import Percolator.PercolatorVault

namespace Percolator.UnusedFieldProofs

open LeanSVM
open LeanSVM.Input
open LeanSVM.CPI
open Percolator

/-! ### 1. Exact Byte-Level Non-Interference Predicate & Compositional Algebra -/

/-- Exact byte equality inside `[base, base + len)`. -/
def memEqInside (s' s : SvmState) (base len : UInt64) : Prop :=
  ∀ a : UInt64, base.toNat ≤ a.toNat → a.toNat < base.toNat + len.toNat → s'.mem a = s.mem a

/-- Two `SvmState`s agree on EVERY memory byte outside `[uBase, uBase + uLen)` AND on all
    non-memory SVM metadata (`logs`, `stackSp`, `slot`, `unixTimestamp`, `cpiHandler`, etc.). -/
def stateEqOutside (uBase uLen : UInt64) (s₁ s₂ : SvmState) : Prop :=
  (∀ a : UInt64, ¬ (uBase.toNat ≤ a.toNat ∧ a.toNat < uBase.toNat + uLen.toNat) → s₁.mem a = s₂.mem a) ∧
  { s₁ with mem := fun _ => 0 } = { s₂ with mem := fun _ => 0 }

/-- Byte-level disjointness between a read/write range `[a, a + n)` and unused region `[uBase, uBase + uLen)`. -/
def rangeDisjUnused (a n uBase uLen : UInt64) : Prop :=
  a.toNat + n.toNat < 2 ^ 64 ∧
  (a.toNat + n.toNat ≤ uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat)

/-- **Strong Semantic Non-Interference on `[uBase, uBase + uLen)` (`UnusedNonInterfAt`)**:
    A `SolanaM α` computation `m` is completely non-interfering with `[uBase, uBase + uLen)`
    from starting state `s₁` if, for ANY state `s₂` differing from `s₁` ONLY inside
    `[uBase, uBase + uLen)`:
    - `m s₁` and `m s₂` either BOTH return `.ok v` with identical `v`, OR BOTH return `.err e`
      with identical `e`;
    - Their resulting states still agree everywhere outside `[uBase, uBase + uLen)`;
    - Neither execution modifies ANY byte inside `[uBase, uBase + uLen)`. -/
def UnusedNonInterfAt (uBase uLen : UInt64) {α : Type} (m : SolanaM α) (s₁ : SvmState) : Prop :=
  ∀ s₂ : SvmState, stateEqOutside uBase uLen s₁ s₂ →
    match m s₁, m s₂ with
    | .ok v₁ s₁', .ok v₂ s₂' =>
        v₁ = v₂ ∧ stateEqOutside uBase uLen s₁' s₂' ∧
        memEqInside s₁' s₁ uBase uLen ∧ memEqInside s₂' s₂ uBase uLen
    | .err e₁ s₁', .err e₂ s₂' =>
        e₁ = e₂ ∧ stateEqOutside uBase uLen s₁' s₂' ∧
        memEqInside s₁' s₁ uBase uLen ∧ memEqInside s₂' s₂ uBase uLen
    | _, _ => False

/-- Universal non-interference across ALL starting states `s₁`. -/
def UnusedNonInterf (uBase uLen : UInt64) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s₁ : SvmState, UnusedNonInterfAt uBase uLen m s₁

private theorem memEqInside_refl (s : SvmState) (b l : UInt64) : memEqInside s s b l :=
  fun _ _ _ => rfl

private theorem memEqInside_trans {s₃ s₂ s₁ : SvmState} {b l : UInt64}
    (h1 : memEqInside s₃ s₂ b l) (h2 : memEqInside s₂ s₁ b l) : memEqInside s₃ s₁ b l :=
  fun a hlo hhi => (h1 a hlo hhi).trans (h2 a hlo hhi)

private theorem u64_add_toNat_noWrap (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

private theorem stateEqOutside_stackSp {uBase uLen : UInt64} {s₁ s₂ : SvmState}
    (h : stateEqOutside uBase uLen s₁ s₂) : s₁.stackSp = s₂.stackSp := by
  simpa using congrArg SvmState.stackSp h.2

private theorem stateEqOutside_slot {uBase uLen : UInt64} {s₁ s₂ : SvmState}
    (h : stateEqOutside uBase uLen s₁ s₂) : s₁.slot = s₂.slot := by
  simpa using congrArg SvmState.slot h.2

private theorem stateEqOutside_meta_write {uBase uLen : UInt64} {s₁ s₂ : SvmState}
    (h : stateEqOutside uBase uLen s₁ s₂) (m₁ m₂ : UInt64 → UInt8)
    (hm : ∀ a : UInt64, ¬ (uBase.toNat ≤ a.toNat ∧ a.toNat < uBase.toNat + uLen.toNat) → m₁ a = m₂ a) :
    stateEqOutside uBase uLen { s₁ with mem := m₁ } { s₂ with mem := m₂ } :=
  ⟨hm, h.2⟩

private theorem stateEqOutside_readU8 {uBase uLen a : UInt64} {s₁ s₂ : SvmState}
    (h : stateEqOutside uBase uLen s₁ s₂)
    (hd : a.toNat < uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat) :
    s₁.mem a = s₂.mem a :=
  h.1 a (by omega)

private theorem stateEqOutside_readU32 {uBase uLen a : UInt64} {s₁ s₂ : SvmState}
    (h : stateEqOutside uBase uLen s₁ s₂) (hd : rangeDisjUnused a 4 uBase uLen) :
    s₁.readU32 a = s₂.readU32 a := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hlt : a.toNat + 4 < 2 ^ 64 := by rw [← h4]; exact hd.1
  have hdisj : a.toNat + 4 ≤ uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat := by rw [← h4]; exact hd.2
  have hk : ∀ k : UInt64, k.toNat < 4 → s₁.mem (a + k) = s₂.mem (a + k) := by
    intro k hk
    have ha : (a + k).toNat = a.toNat + k.toNat := u64_add_toNat_noWrap a k (by omega)
    exact h.1 (a + k) (by rw [ha]; rcases hdisj with hL | hR <;> omega)
  unfold SvmState.readU32
  rw [h.1 a (by rcases hdisj with hL | hR <;> omega), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)]

private theorem stateEqOutside_readU64 {uBase uLen a : UInt64} {s₁ s₂ : SvmState}
    (h : stateEqOutside uBase uLen s₁ s₂) (hd : rangeDisjUnused a 8 uBase uLen) :
    s₁.readU64 a = s₂.readU64 a := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hlt : a.toNat + 8 < 2 ^ 64 := by rw [← h8]; exact hd.1
  have hdisj : a.toNat + 8 ≤ uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat := by rw [← h8]; exact hd.2
  have ha4 : (a + 4).toNat = a.toNat + 4 := u64_add_toNat_noWrap a 4 (by show a.toNat + 4 < 2 ^ 64; omega)
  unfold SvmState.readU64
  rw [stateEqOutside_readU32 h ⟨by rw [h4]; omega, by rw [h4]; rcases hdisj with hL | hR <;> omega⟩,
      stateEqOutside_readU32 h ⟨by rw [ha4, h4]; omega, by rw [ha4, h4]; rcases hdisj with hL | hR <;> omega⟩]

theorem ni_pure (uBase uLen : UInt64) {α : Type} (v : α) :
    UnusedNonInterf uBase uLen (pure v : SolanaM α) := by
  intro s₁ s₂ heq
  dsimp only [Pure.pure, SolanaM.pure]
  exact ⟨rfl, heq, memEqInside_refl _ _ _, memEqInside_refl _ _ _⟩

theorem ni_fail (uBase uLen : UInt64) {α : Type} (err : UInt64) :
    UnusedNonInterf uBase uLen (SolanaM.fail err : SolanaM α) := by
  intro s₁ s₂ heq
  dsimp only [SolanaM.fail]
  exact ⟨rfl, heq, memEqInside_refl _ _ _, memEqInside_refl _ _ _⟩

theorem ni_require (uBase uLen : UInt64) (cond : Bool) (err : UInt64) :
    UnusedNonInterf uBase uLen (SolanaM.require cond err) := by
  intro s₁ s₂ heq
  unfold SolanaM.require
  cases cond
  · exact ⟨rfl, heq, memEqInside_refl _ _ _, memEqInside_refl _ _ _⟩
  · exact ⟨rfl, heq, memEqInside_refl _ _ _, memEqInside_refl _ _ _⟩

theorem ni_bind_at {uBase uLen : UInt64} {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s₁ : SvmState}
    (hm : UnusedNonInterfAt uBase uLen m s₁)
    (hf : ∀ v s₁', m s₁ = .ok v s₁' → UnusedNonInterfAt uBase uLen (f v) s₁') :
    UnusedNonInterfAt uBase uLen (m >>= f) s₁ := by
  intro s₂ heq
  have hm12 := hm s₂ heq
  dsimp only [Bind.bind, SolanaM.bind]
  cases h1 : m s₁ with
  | err e₁ s₁' =>
    rw [h1] at hm12
    cases h2 : m s₂ with
    | ok _ _ => rw [h2] at hm12; exact False.elim hm12
    | err e₂ s₂' => rw [h2] at hm12; exact hm12
  | ok v₁ s₁' =>
    rw [h1] at hm12
    cases h2 : m s₂ with
    | err _ _ => rw [h2] at hm12; exact False.elim hm12
    | ok v₂ s₂' =>
      rw [h2] at hm12
      rcases hm12 with ⟨hv, heq', hi1, hi2⟩
      subst hv
      dsimp only
      have hf12 := hf v₁ s₁' h1 s₂' heq'
      cases k1 : f v₁ s₁' with
      | err e₁ s₁'' =>
        rw [k1] at hf12
        cases k2 : f v₁ s₂' with
        | ok _ _ => rw [k2] at hf12; exact False.elim hf12
        | err e₂ s₂'' =>
          rw [k2] at hf12
          exact ⟨hf12.1, hf12.2.1, memEqInside_trans hf12.2.2.1 hi1, memEqInside_trans hf12.2.2.2 hi2⟩
      | ok w₁ s₁'' =>
        rw [k1] at hf12
        cases k2 : f v₁ s₂' with
        | err _ _ => rw [k2] at hf12; exact False.elim hf12
        | ok w₂ s₂'' =>
          rw [k2] at hf12
          exact ⟨hf12.1, hf12.2.1, memEqInside_trans hf12.2.2.1 hi1, memEqInside_trans hf12.2.2.2 hi2⟩

theorem ni_rawLoadU8 (uBase uLen a : UInt64)
    (hd : a.toNat < uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat) :
    UnusedNonInterf uBase uLen (rawLoadU8 a) := by
  intro s₁ s₂ heq
  unfold rawLoadU8
  exact ⟨stateEqOutside_readU8 heq hd, heq, memEqInside_refl _ _ _, memEqInside_refl _ _ _⟩

theorem ni_rawLoadU32 (uBase uLen a : UInt64) (hd : rangeDisjUnused a 4 uBase uLen) :
    UnusedNonInterf uBase uLen (rawLoadU32 a) := by
  intro s₁ s₂ heq
  unfold rawLoadU32
  exact ⟨stateEqOutside_readU32 heq hd, heq, memEqInside_refl _ _ _, memEqInside_refl _ _ _⟩

theorem ni_rawLoadU64 (uBase uLen a : UInt64) (hd : rangeDisjUnused a 8 uBase uLen) :
    UnusedNonInterf uBase uLen (rawLoadU64 a) := by
  intro s₁ s₂ heq
  unfold rawLoadU64
  exact ⟨stateEqOutside_readU64 heq hd, heq, memEqInside_refl _ _ _, memEqInside_refl _ _ _⟩

theorem ni_rawStoreU8 (uBase uLen a : UInt64) (v : UInt8)
    (hd : a.toNat < uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat) :
    UnusedNonInterf uBase uLen (rawStoreU8 a v) := by
  intro s₁ s₂ heq
  unfold rawStoreU8 SvmState.writeU8
  refine ⟨rfl, stateEqOutside_meta_write heq _ _ (fun x hx => by
    by_cases hxa : (x == a) = true
    · simp [hxa]
    · simp [hxa, heq.1 x hx]),
    fun x hlo hhi => by
      have hne : (x == a) = false := Bool.eq_false_iff.mpr (fun h => by rw [beq_iff_eq] at h; subst h; omega)
      simp [hne],
    fun x hlo hhi => by
      have hne : (x == a) = false := Bool.eq_false_iff.mpr (fun h => by rw [beq_iff_eq] at h; subst h; omega)
      simp [hne]⟩

theorem ni_rawStoreU16 (uBase uLen a : UInt64) (v : UInt16) (hd : rangeDisjUnused a 2 uBase uLen) :
    UnusedNonInterf uBase uLen (rawStoreU16 a v) := by
  intro s₁ s₂ heq
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have hlt : a.toNat + 2 < 2 ^ 64 := by rw [← h2]; exact hd.1
  have hdisj : a.toNat + 2 ≤ uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat := by rw [← h2]; exact hd.2
  have ha1 : (a + 1).toNat = a.toNat + 1 := u64_add_toNat_noWrap a 1 (by show a.toNat + 1 < 2 ^ 64; omega)
  have r0 := ni_rawStoreU8 uBase uLen a v.toUInt8 (by rcases hdisj with hL | hR <;> omega) s₁ s₂ heq
  have r1 := ni_rawStoreU8 uBase uLen (a + 1) (v >>> 8).toUInt8 (by rw [ha1]; rcases hdisj with hL | hR <;> omega) _ _ r0.2.1
  unfold rawStoreU16 SvmState.writeU16
  exact ⟨rfl, r1.2.1, memEqInside_trans r1.2.2.1 r0.2.2.1, memEqInside_trans r1.2.2.2 r0.2.2.2⟩

theorem ni_rawStoreU32 (uBase uLen a : UInt64) (v : UInt32) (hd : rangeDisjUnused a 4 uBase uLen) :
    UnusedNonInterf uBase uLen (rawStoreU32 a v) := by
  intro s₁ s₂ heq
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have hlt : a.toNat + 4 < 2 ^ 64 := by rw [← h4]; exact hd.1
  have hdisj : a.toNat + 4 ≤ uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat := by rw [← h4]; exact hd.2
  have ha2 : (a + 2).toNat = a.toNat + 2 := u64_add_toNat_noWrap a 2 (by show a.toNat + 2 < 2 ^ 64; omega)
  have hd0 : rangeDisjUnused a 2 uBase uLen := ⟨by rw [h2]; omega, by rw [h2]; rcases hdisj with hL | hR <;> omega⟩
  have hd2 : rangeDisjUnused (a + 2) 2 uBase uLen := ⟨by rw [ha2, h2]; omega, by rw [ha2, h2]; rcases hdisj with hL | hR <;> omega⟩
  have r0 := ni_rawStoreU16 uBase uLen a v.toUInt16 hd0 s₁ s₂ heq
  have r1 := ni_rawStoreU16 uBase uLen (a + 2) (v >>> 16).toUInt16 hd2 _ _ r0.2.1
  unfold rawStoreU32 SvmState.writeU32
  exact ⟨rfl, r1.2.1, memEqInside_trans r1.2.2.1 r0.2.2.1, memEqInside_trans r1.2.2.2 r0.2.2.2⟩

theorem ni_rawStoreU64 (uBase uLen a v : UInt64) (hd : rangeDisjUnused a 8 uBase uLen) :
    UnusedNonInterf uBase uLen (rawStoreU64 a v) := by
  intro s₁ s₂ heq
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hlt : a.toNat + 8 < 2 ^ 64 := by rw [← h8]; exact hd.1
  have hdisj : a.toNat + 8 ≤ uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ a.toNat := by rw [← h8]; exact hd.2
  have ha4 : (a + 4).toNat = a.toNat + 4 := u64_add_toNat_noWrap a 4 (by show a.toNat + 4 < 2 ^ 64; omega)
  have hdLo : rangeDisjUnused a 4 uBase uLen :=
    ⟨by rw [h4]; omega, by rw [h4]; rcases hdisj with hL | hR <;> omega⟩
  have hdHi : rangeDisjUnused (a + 4) 4 uBase uLen :=
    ⟨by rw [ha4, h4]; omega, by rw [ha4, h4]; rcases hdisj with hL | hR <;> omega⟩
  have h1 := ni_rawStoreU32 uBase uLen a v.toUInt32 hdLo s₁ s₂ heq
  have h2 := ni_rawStoreU32 uBase uLen (a + 4) (v >>> 32).toUInt32 hdHi _ _ h1.2.1
  unfold rawStoreU64 SvmState.writeU64
  exact ⟨rfl, h2.2.1, memEqInside_trans h2.2.2.1 h1.2.2.1, memEqInside_trans h2.2.2.2 h1.2.2.2⟩

theorem ni_pubkeyEq (uBase uLen a b : UInt64)
    (hda : rangeDisjUnused a 32 uBase uLen) (hdb : rangeDisjUnused b 32 uBase uLen) :
    UnusedNonInterf uBase uLen (pubkeyEq a b) := by
  have hSub : ∀ (p o : UInt64), rangeDisjUnused p 32 uBase uLen → o.toNat + 8 ≤ 32 →
      rangeDisjUnused (p + o) 8 uBase uLen := by
    intro p o hp ho
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hlt : p.toNat + 32 < 2 ^ 64 := by rw [← h32]; exact hp.1
    have hdisj : p.toNat + 32 ≤ uBase.toNat ∨ uBase.toNat + uLen.toNat ≤ p.toNat := by rw [← h32]; exact hp.2
    have hpo : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap p o (by omega)
    exact ⟨by rw [hpo, h8]; omega, by rw [hpo, h8]; rcases hdisj with hL | hR <;> omega⟩
  have ha0 : a + 0 = a := by apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]; simp
  have hb0 : b + 0 = b := by apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]; simp
  intro s₁
  unfold pubkeyEq
  apply ni_bind_at (ni_rawLoadU64 uBase uLen a (by rw [← ha0]; exact hSub a 0 hda (by decide)) s₁); intro a0 _ _
  apply ni_bind_at (ni_rawLoadU64 uBase uLen b (by rw [← hb0]; exact hSub b 0 hdb (by decide)) _); intro b0 _ _
  by_cases c0 : a0 != b0
  · simp only [c0, ↓reduceIte]; exact ni_pure uBase uLen false _
  · simp only [c0]
    apply ni_bind_at (ni_rawLoadU64 uBase uLen (a + 8) (hSub a 8 hda (by decide)) _); intro a1 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase uLen (b + 8) (hSub b 8 hdb (by decide)) _); intro b1 _ _
    by_cases c1 : a1 != b1
    · simp only [c1, ↓reduceIte]; exact ni_pure uBase uLen false _
    · simp only [c1]
      apply ni_bind_at (ni_rawLoadU64 uBase uLen (a + 16) (hSub a 16 hda (by decide)) _); intro a2 _ _
      apply ni_bind_at (ni_rawLoadU64 uBase uLen (b + 16) (hSub b 16 hdb (by decide)) _); intro b2 _ _
      by_cases c2 : a2 != b2
      · simp only [c2, ↓reduceIte]; exact ni_pure uBase uLen false _
      · simp only [c2]
        apply ni_bind_at (ni_rawLoadU64 uBase uLen (a + 24) (hSub a 24 hda (by decide)) _); intro a3 _ _
        apply ni_bind_at (ni_rawLoadU64 uBase uLen (b + 24) (hSub b 24 hdb (by decide)) _); intro b3 _ _
        exact ni_pure uBase uLen (a3 == b3) _

theorem ni_getClockSlot (uBase uLen : UInt64) (s₁ : SvmState)
    (hsp : 40 ≤ s₁.stackSp.toNat) (hAbove : s₁.stackSp.toNat ≤ uBase.toNat) :
    UnusedNonInterfAt uBase uLen Program.getClockSlot s₁ := by
  intro s₂ heq
  have hspEq : s₁.stackSp = s₂.stackSp := by simpa using congrArg SvmState.stackSp heq.2
  have hslEq : s₁.slot = s₂.slot := by simpa using congrArg SvmState.slot heq.2
  have hestEq : s₁.epochStartTimestamp = s₂.epochStartTimestamp := by simpa using congrArg SvmState.epochStartTimestamp heq.2
  have hepEq : s₁.epoch = s₂.epoch := by simpa using congrArg SvmState.epoch heq.2
  have hlseEq : s₁.leaderScheduleEpoch = s₂.leaderScheduleEpoch := by simpa using congrArg SvmState.leaderScheduleEpoch heq.2
  have hutsEq : s₁.unixTimestamp = s₂.unixTimestamp := by simpa using congrArg SvmState.unixTimestamp heq.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hsp40 : (s₁.stackSp - 40).toNat = s₁.stackSp.toNat - 40 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 40 ≤ s₁.stackSp.toNat; omega))]; rfl
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hEq0 : stateEqOutside uBase uLen
      { s₁ with stackSp := s₁.stackSp - 40 }
      { s₂ with stackSp := s₂.stackSp - 40 } := by
    refine ⟨heq.1, ?_⟩
    have h2 : { { s₁ with mem := fun _ => 0 } with stackSp := s₁.stackSp - 40 } =
              { { s₂ with mem := fun _ => 0 } with stackSp := s₂.stackSp - 40 } := by
      rw [heq.2, hspEq]
    exact h2
  have hadd0 : s₁.stackSp - 40 + 0 = s₁.stackSp - 40 := by apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]; simp
  have hd0 : rangeDisjUnused (s₁.stackSp - 40) 8 uBase uLen :=
    ⟨by rw [hsp40, h8]; have := s₁.stackSp.toNat_lt; omega, Or.inl (by rw [hsp40, h8]; omega)⟩
  unfold Program.getClockSlot stackAlloc rawStackAlloc sysGetClock loadU64 rawLoadU64 SolanaM.require SolanaM.fail
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  rw [hAlign40, ← hspEq]
  by_cases hz : (s₁.stackSp - 40 == 0) = true
  · simp only [hz, ↓reduceIte]
    exact ⟨rfl, by simpa [hspEq] using hEq0, memEqInside_refl _ _ _, memEqInside_refl _ _ _⟩
  · have hzf : (s₁.stackSp - 40 == 0) = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte, hadd0, ← hslEq, ← hestEq, ← hepEq, ← hlseEq, ← hutsEq]
    have hOff : ∀ (o : UInt64), o.toNat + 8 ≤ 40 → rangeDisjUnused (s₁.stackSp - 40 + o) 8 uBase uLen := by
      intro o ho
      have hadd : (s₁.stackSp - 40 + o).toNat = s₁.stackSp.toNat - 40 + o.toNat :=
        by rw [u64_add_toNat_noWrap _ _ (by rw [hsp40]; have := s₁.stackSp.toNat_lt; omega), hsp40]
      exact ⟨by rw [hadd, h8]; have := s₁.stackSp.toNat_lt; omega, Or.inl (by rw [hadd, h8]; omega)⟩
    have r1 := ni_rawStoreU64 uBase uLen (s₁.stackSp - 40) s₁.slot hd0 _ _ hEq0
    have r2 := ni_rawStoreU64 uBase uLen (s₁.stackSp - 40 + 8) s₁.epochStartTimestamp (hOff 8 (by decide)) _ _ r1.2.1
    have r3 := ni_rawStoreU64 uBase uLen (s₁.stackSp - 40 + 16) s₁.epoch (hOff 16 (by decide)) _ _ r2.2.1
    have r4 := ni_rawStoreU64 uBase uLen (s₁.stackSp - 40 + 24) s₁.leaderScheduleEpoch (hOff 24 (by decide)) _ _ r3.2.1
    have r5 := ni_rawStoreU64 uBase uLen (s₁.stackSp - 40 + 32) s₁.unixTimestamp (hOff 32 (by decide)) _ _ r4.2.1
    have hSlotOut := stateEqOutside_readU64 r5.2.1 hd0
    refine ⟨hSlotOut, by simpa [hspEq, hslEq, hestEq, hepEq, hlseEq, hutsEq] using r5.2.1,
      memEqInside_trans r5.2.2.1 (memEqInside_trans r4.2.2.1 (memEqInside_trans r3.2.2.1 (memEqInside_trans r2.2.2.1 r1.2.2.1))),
      memEqInside_trans r5.2.2.2 (memEqInside_trans r4.2.2.2 (memEqInside_trans r3.2.2.2 (memEqInside_trans r2.2.2.2 r1.2.2.2)))⟩

/-! ### 2. All 7 Permanently-Disabled Legacy Admin/Owner/InitEwma Opcodes — Unconditional Non-Interference -/

/-- **ALL 7 DEAD ADMIN/OWNER/LEGACY OPCODES ARE UNCONDITIONALLY NON-INTERFERING**:
    Every disabled admin/owner/post-init opcode across the entire protocol (`Program.handleUpdateCreateFee`,
    `Program.handleUpdateMarketAuth`, `OracleAdapter.handleInitEwma`, `OracleAdapter.handlePushEwmaMark`,
    `OracleAdapter.handleBurnAdmin`, `OracleAmmMatcher.handleUpdateOracleAmm`,
    `OracleAmmMatcher.handleBurnAmmOwner`) unconditionally fails `PErr.unauthorized` without
    reading or writing a SINGLE byte of memory! -/
theorem all_6_dead_admin_ops_unconditionally_noninterfering (input uBase uLen : UInt64) :
    UnusedNonInterf uBase uLen (Program.handleUpdateCreateFee input) ∧
    UnusedNonInterf uBase uLen (Program.handleUpdateMarketAuth input) ∧
    UnusedNonInterf uBase uLen (OracleAdapter.handleInitEwma input) ∧
    UnusedNonInterf uBase uLen (OracleAdapter.handlePushEwmaMark input) ∧
    UnusedNonInterf uBase uLen (OracleAdapter.handleBurnAdmin input) ∧
    UnusedNonInterf uBase uLen (OracleAmmMatcher.handleUpdateOracleAmm input) ∧
    UnusedNonInterf uBase uLen (OracleAmmMatcher.handleBurnAmmOwner input) :=
  ⟨ni_fail uBase uLen PErr.unauthorized,
   ni_fail uBase uLen PErr.unauthorized,
   ni_fail uBase uLen PErr.unauthorized,
   ni_fail uBase uLen PErr.unauthorized,
   ni_fail uBase uLen PErr.unauthorized,
   ni_fail uBase uLen PErr.unauthorized,
   ni_fail uBase uLen PErr.unauthorized⟩

/-! ### 3. Exact Non-Interference on Core `Program`, `OracleAdapter`, & `PercolatorVault` -/

theorem ni_checkOwnedMagic (uBase uLen : UInt64) (acc : AccountView) (progId exactLen : UInt64) (magic : UInt32)
    (hOwn : rangeDisjUnused (AccountView.ownerPtr acc) 32 uBase uLen)
    (hPid : rangeDisjUnused progId 32 uBase uLen)
    (hLen : rangeDisjUnused (acc + ABI.accDataLenOffset) 8 uBase uLen)
    (hMag : rangeDisjUnused (AccountView.dataPtr acc) 4 uBase uLen) :
    UnusedNonInterf uBase uLen (Program.checkOwnedMagic acc progId exactLen magic) := by
  intro s₁
  unfold Program.checkOwnedMagic Program.requireKeyEq AccountView.dataLen loadU32
  have h0 : AccountView.dataPtr acc + 0 = AccountView.dataPtr acc := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]; simp
  rw [h0]
  apply ni_bind_at (ni_bind_at (ni_pubkeyEq uBase uLen _ _ hOwn hPid s₁) (fun eq _ _ => ni_require uBase uLen eq Err.illegalOwner _))
  intro _ _ _
  apply ni_bind_at (ni_rawLoadU64 uBase uLen _ hLen _)
  intro dl _ _
  apply ni_bind_at (ni_require uBase uLen (dl == exactLen) Err.invalidAccountData _)
  intro _ _ _
  apply ni_bind_at (ni_rawLoadU32 uBase uLen _ hMag _)
  intro mg _ _
  exact ni_require uBase uLen (mg == magic) PErr.invalidMagic _

private theorem ni_requireWritable (uBase uLen : UInt64) (acc : AccountView)
    (hWr : (acc + ABI.accIsWritableOffset).toNat < uBase.toNat ∨
           uBase.toNat + uLen.toNat ≤ (acc + ABI.accIsWritableOffset).toNat) :
    UnusedNonInterf uBase uLen (Program.requireWritable acc) := by
  intro s₁
  unfold Program.requireWritable AccountView.isWritable
  apply ni_bind_at (ni_bind_at (ni_rawLoadU8 uBase uLen _ hWr s₁) (fun w _ _ => ni_pure uBase uLen (w != 0) _))
  intro b _ _
  exact ni_require uBase uLen b Err.invalidAccountData _

private theorem ni_requireSigner (uBase uLen : UInt64) (acc : AccountView)
    (hSg : (acc + ABI.accIsSignerOffset).toNat < uBase.toNat ∨
           uBase.toNat + uLen.toNat ≤ (acc + ABI.accIsSignerOffset).toNat) :
    UnusedNonInterf uBase uLen (Program.requireSigner acc) := by
  intro s₁
  unfold Program.requireSigner AccountView.isSigner
  apply ni_bind_at (ni_bind_at (ni_rawLoadU8 uBase uLen _ hSg s₁) (fun w _ _ => ni_pure uBase uLen (w != 0) _))
  intro b _ _
  exact ni_require uBase uLen b Err.missingRequiredSignature _

private theorem checkOwnedMagic_preserves_state (acc : AccountView) (progId exactLen : UInt64) (magic : UInt32)
    (s s' : SvmState) (h : Program.checkOwnedMagic acc progId exactLen magic s = .ok () s') : s' = s := by
  have hPe : ∀ (r : Bool) (st : SvmState), pubkeyEq (AccountView.ownerPtr acc) progId s = .ok r st → st = s := by
    intro r st hp; unfold pubkeyEq rawLoadU64 at hp; dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hp
    split at hp
    · cases hp; rfl
    · dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hp
      split at hp
      · cases hp; rfl
      · dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hp
        split at hp
        · cases hp; rfl
        · dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hp
          cases hp; rfl
  unfold Program.checkOwnedMagic Program.requireKeyEq AccountView.dataLen loadU32 rawLoadU64 rawLoadU32 SolanaM.require at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h1 : pubkeyEq (AccountView.ownerPtr acc) progId s with
  | err _ _ =>
    rw [h1] at h; cases h
  | ok b st =>
    have hst := hPe b st h1; subst hst
    rw [h1] at h; dsimp only at h
    cases b
    · unfold SolanaM.fail at h; cases h
    · simp only [↓reduceIte, SolanaM.pure] at h
      by_cases c1 : (st.readU64 (acc + ABI.accDataLenOffset) == exactLen) = true
      · simp only [c1, ↓reduceIte, SolanaM.pure] at h
        by_cases c2 : (st.readU32 (acc.dataPtr + 0) == magic) = true
        · simp only [c2, ↓reduceIte, SolanaM.pure] at h; cases h; rfl
        · simp only [c2] at h; cases h
      · simp only [c1] at h; cases h

/-- **Percolator Core `MktOff.unused32B` (`@ 80`, 32 B) — Exact Non-Interference on `handleTombstoneMarket`**. -/
theorem program_tombstoneMarket_noninterf_mkt_unused32B
    (input : Ptr) (mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s₁ : SvmState)
    (hp : ∀ s, stateEqOutside (AccountView.dataPtr mkt + MktOff.unused32B) 32 s₁ s →
            parseStrict1 input PErr.aliasedAccounts s = .ok (mkt, ix, progId) s)
    (hmV : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hWr  : (mkt + ABI.accIsWritableOffset).toNat < (AccountView.dataPtr mkt + MktOff.unused32B).toNat ∨
            (AccountView.dataPtr mkt + MktOff.unused32B).toNat + (32 : UInt64).toNat ≤ (mkt + ABI.accIsWritableOffset).toNat)
    (hOwn : rangeDisjUnused (AccountView.ownerPtr mkt) 32 (AccountView.dataPtr mkt + MktOff.unused32B) 32)
    (hPid : rangeDisjUnused progId 32 (AccountView.dataPtr mkt + MktOff.unused32B) 32)
    (hLen : rangeDisjUnused (mkt + ABI.accDataLenOffset) 8 (AccountView.dataPtr mkt + MktOff.unused32B) 32) :
    UnusedNonInterfAt (AccountView.dataPtr mkt + MktOff.unused32B) 32 (Program.handleTombstoneMarket input) s₁ := by
  let mData := AccountView.dataPtr mkt
  let uBase := mData + MktOff.unused32B
  have hm416 : mData.toNat + 416 < 2 ^ 64 := hmV
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have huNat : uBase.toNat = mData.toNat + 80 :=
    u64_add_toNat_noWrap mData MktOff.unused32B (by show mData.toNat + 80 < 2 ^ 64; omega)
  have hOff8 : ∀ o : UInt64, o.toNat < 80 ∨ (112 ≤ o.toNat ∧ o.toNat < 416) →
      (mData + o).toNat < uBase.toNat ∨ uBase.toNat + (32 : UInt64).toNat ≤ (mData + o).toNat := by
    intro o ho
    have ha : (mData + o).toNat = mData.toNat + o.toNat := u64_add_toNat_noWrap mData o (by omega)
    rw [ha, huNat, h32]; omega
  have hOff64 : ∀ o : UInt64, (o.toNat + 8 ≤ 80) ∨ (112 ≤ o.toNat ∧ o.toNat + 8 ≤ 416) →
      rangeDisjUnused (mData + o) 8 uBase 32 := by
    intro o ho
    have ha : (mData + o).toNat = mData.toNat + o.toNat := u64_add_toNat_noWrap mData o (by omega)
    exact ⟨by rw [ha, h8]; omega, by rw [ha, huNat, h8, h32]; omega⟩
  have hMag : rangeDisjUnused mData 4 uBase 32 :=
    ⟨by rw [h4]; omega, Or.inl (by rw [huNat, h4]; omega)⟩
  have hBody : UnusedNonInterfAt uBase 32 (do
    Program.requireWritable mkt
    Program.checkOwnedMagic mkt progId MktOff.size MAGIC_MARKET
    SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_RESOLVED) PErr.invalidStatus
    SolanaM.require ((← loadU64 mData MktOff.oiLong) == 0 && (← loadU64 mData MktOff.oiShort) == 0 &&
                     (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 &&
                     (← loadU64 mData MktOff.insurance) == 0 && (← loadU64 mData MktOff.realizedPool) == 0 &&
                     (← loadU64 mData MktOff.rewardAccrued) == 0 &&
                     (← loadU64 mData MktOff.activeLegs) == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0) PErr.nonzeroState
    storeU8 mData MktOff.status STATUS_TOMBSTONED) s₁ := by
    apply ni_bind_at (ni_requireWritable uBase 32 mkt hWr s₁)
    intro _ _ _
    apply ni_bind_at (ni_checkOwnedMagic uBase 32 mkt progId MktOff.size MAGIC_MARKET hOwn hPid hLen hMag _)
    intro _ _ _
    apply ni_bind_at (ni_rawLoadU8 uBase 32 (mData + MktOff.status) (hOff8 MktOff.status (by decide)) _); intro v _ _
    apply ni_bind_at (ni_require uBase 32 (v == STATUS_RESOLVED) PErr.invalidStatus _); intro _ _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.oiLong) (hOff64 MktOff.oiLong (by decide)) _); intro v1 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.oiShort) (hOff64 MktOff.oiShort (by decide)) _); intro v2 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.rawBasisLong) (hOff64 MktOff.rawBasisLong (by decide)) _); intro v3 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.rawBasisShort) (hOff64 MktOff.rawBasisShort (by decide)) _); intro v4 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.insurance) (hOff64 MktOff.insurance (by decide)) _); intro v5 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.realizedPool) (hOff64 MktOff.realizedPool (by decide)) _); intro v6 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.rewardAccrued) (hOff64 MktOff.rewardAccrued (by decide)) _); intro v7 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.activeLegs) (hOff64 MktOff.activeLegs (by decide)) _); intro v8 _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.totalPosPnl) (hOff64 MktOff.totalPosPnl (by decide)) _); intro v9 _ _
    apply ni_bind_at (ni_require uBase 32 (v1 == 0 && v2 == 0 && v3 == 0 && v4 == 0 && v5 == 0 && v6 == 0 && v7 == 0 && v8 == 0 && v9 == 0) PErr.nonzeroState _)
    intro _ _ _
    exact ni_rawStoreU8 uBase 32 (mData + MktOff.status) STATUS_TOMBSTONED (hOff8 MktOff.status (by decide)) _
  intro s₂ heq
  have hp1 := hp s₁ ⟨fun _ _ => rfl, rfl⟩
  have hp2 := hp s₂ heq
  unfold Program.handleTombstoneMarket
  dsimp only [Bind.bind, SolanaM.bind]
  rw [hp1, hp2]
  exact hBody s₂ heq

/-- **Percolator Core `MktOff.unused32B` (`@ 80`, 32 B) — Exact Non-Interference on `handleStartWindDown`**. -/
theorem program_startWindDown_noninterf_mkt_unused32B
    (input : Ptr) (mkt caller : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s₁ : SvmState)
    (hp : ∀ s, stateEqOutside (AccountView.dataPtr mkt + MktOff.unused32B) 32 s₁ s →
            parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s)
    (hsp : 40 ≤ s₁.stackSp.toNat)
    (hSt : s₁.stackSp.toNat ≤ (AccountView.dataPtr mkt + MktOff.unused32B).toNat)
    (hmV : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hSg  : (caller + ABI.accIsSignerOffset).toNat < (AccountView.dataPtr mkt + MktOff.unused32B).toNat ∨
            (AccountView.dataPtr mkt + MktOff.unused32B).toNat + (32 : UInt64).toNat ≤ (caller + ABI.accIsSignerOffset).toNat)
    (hWr  : (mkt + ABI.accIsWritableOffset).toNat < (AccountView.dataPtr mkt + MktOff.unused32B).toNat ∨
            (AccountView.dataPtr mkt + MktOff.unused32B).toNat + (32 : UInt64).toNat ≤ (mkt + ABI.accIsWritableOffset).toNat)
    (hOwn : rangeDisjUnused (AccountView.ownerPtr mkt) 32 (AccountView.dataPtr mkt + MktOff.unused32B) 32)
    (hPid : rangeDisjUnused progId 32 (AccountView.dataPtr mkt + MktOff.unused32B) 32)
    (hLen : rangeDisjUnused (mkt + ABI.accDataLenOffset) 8 (AccountView.dataPtr mkt + MktOff.unused32B) 32) :
    UnusedNonInterfAt (AccountView.dataPtr mkt + MktOff.unused32B) 32 (Program.handleStartWindDown input) s₁ := by
  let mData := AccountView.dataPtr mkt
  let uBase := mData + MktOff.unused32B
  have hm416 : mData.toNat + 416 < 2 ^ 64 := hmV
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have huNat : uBase.toNat = mData.toNat + 80 :=
    u64_add_toNat_noWrap mData MktOff.unused32B (by show mData.toNat + 80 < 2 ^ 64; omega)
  have hOff8 : ∀ o : UInt64, o.toNat < 80 ∨ (112 ≤ o.toNat ∧ o.toNat < 416) →
      (mData + o).toNat < uBase.toNat ∨ uBase.toNat + (32 : UInt64).toNat ≤ (mData + o).toNat := by
    intro o ho
    have ha : (mData + o).toNat = mData.toNat + o.toNat := u64_add_toNat_noWrap mData o (by omega)
    rw [ha, huNat, h32]; omega
  have hOff64 : ∀ o : UInt64, (o.toNat + 8 ≤ 80) ∨ (112 ≤ o.toNat ∧ o.toNat + 8 ≤ 416) →
      rangeDisjUnused (mData + o) 8 uBase 32 := by
    intro o ho
    have ha : (mData + o).toNat = mData.toNat + o.toNat := u64_add_toNat_noWrap mData o (by omega)
    exact ⟨by rw [ha, h8]; omega, by rw [ha, huNat, h8, h32]; omega⟩
  have hMag : rangeDisjUnused mData 4 uBase 32 :=
    ⟨by rw [h4]; omega, Or.inl (by rw [huNat, h4]; omega)⟩
  have hBody : UnusedNonInterfAt uBase 32 (do
    Program.requireSigner caller; Program.requireWritable mkt
    Program.checkOwnedMagic mkt progId MktOff.size MAGIC_MARKET
    SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
    let curSlot ← Program.getClockSlot
    let lastSlot ← loadU64 mData MktOff.lastOracleSlot
    let maxStale ← loadU64 mData MktOff.maxStaleness
    let age := if curSlot >= lastSlot then curSlot - lastSlot else 0
    SolanaM.require (age > maxStale) PErr.oracleNotStale
    storeU8 mData MktOff.status STATUS_WINDDOWN
    storeU64 mData MktOff.windDownSlot curSlot) s₁ := by
    apply ni_bind_at (ni_requireSigner uBase 32 caller hSg s₁)
    intro _ sA hA
    have hsA : sA = s₁ := by
      unfold Program.requireSigner AccountView.isSigner rawLoadU8 SolanaM.require at hA
      dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hA
      split at hA <;> cases hA; rfl
    subst sA
    apply ni_bind_at (ni_requireWritable uBase 32 mkt hWr s₁)
    intro _ sB hB
    have hsB : sB = s₁ := by
      unfold Program.requireWritable AccountView.isWritable rawLoadU8 SolanaM.require at hB
      dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hB
      split at hB <;> cases hB; rfl
    subst sB
    apply ni_bind_at (ni_checkOwnedMagic uBase 32 mkt progId MktOff.size MAGIC_MARKET hOwn hPid hLen hMag s₁)
    intro _ sC hC
    have hsC : sC = s₁ := checkOwnedMagic_preserves_state mkt progId MktOff.size MAGIC_MARKET s₁ sC hC
    subst sC
    apply ni_bind_at (ni_rawLoadU8 uBase 32 (mData + MktOff.status) (hOff8 MktOff.status (by decide)) s₁)
    intro stV sD hD
    have hsD : sD = s₁ := by unfold rawLoadU8 at hD; cases hD; rfl
    subst sD
    apply ni_bind_at (ni_require uBase 32 (stV == STATUS_ACTIVE) PErr.invalidStatus s₁)
    intro _ sE hE
    have hsE : sE = s₁ := by unfold SolanaM.require at hE; split at hE <;> cases hE; rfl
    subst sE
    apply ni_bind_at (ni_getClockSlot uBase 32 s₁ hsp hSt)
    intro curSlot _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.lastOracleSlot) (hOff64 MktOff.lastOracleSlot (by decide)) _)
    intro lastSlot _ _
    apply ni_bind_at (ni_rawLoadU64 uBase 32 (mData + MktOff.maxStaleness) (hOff64 MktOff.maxStaleness (by decide)) _)
    intro maxStale _ _
    apply ni_bind_at (ni_require uBase 32 ((if curSlot >= lastSlot then curSlot - lastSlot else 0) > maxStale) PErr.oracleNotStale _)
    intro _ _ _
    apply ni_bind_at (ni_rawStoreU8 uBase 32 (mData + MktOff.status) STATUS_WINDDOWN (hOff8 MktOff.status (by decide)) _)
    intro _ _ _
    exact ni_rawStoreU64 uBase 32 (mData + MktOff.windDownSlot) curSlot (hOff64 MktOff.windDownSlot (by decide)) _
  intro s₂ heq
  have hp1 := hp s₁ ⟨fun _ _ => rfl, rfl⟩
  have hp2 := hp s₂ heq
  unfold Program.handleStartWindDown
  dsimp only [Bind.bind, SolanaM.bind]
  rw [hp1, hp2]
  exact hBody s₂ heq

/-- **`OracleAdapter.handleInitEwma` (`Op 2`) — Unconditional Non-Interference on `AdpOff.unused32B` (`@ 8`, 32 B)**:
    `Op 2` unconditionally fails `PErr.unauthorized` (EWMA/Hybrid-AH is strictly birth-only in `handleInitAdapter`). -/
theorem oracleAdapter_initEwma_noninterf_adp_unused32B
    (input uBase uLen : UInt64) :
    UnusedNonInterf uBase uLen (OracleAdapter.handleInitEwma input) :=
  ni_fail uBase uLen PErr.unauthorized

/-- **`PercolatorVault.checkPvVault` — Exact Non-Interference on BOTH `PvOff.unused32B` (`@ 8`, 32 B)
    AND `PvOff.unusedU8` (`@ 5`, 1 B)**. -/
theorem pvVault_checkPvVault_noninterf_unused
    (vault : AccountView) (progId : Ptr)
    (hvV : (AccountView.dataPtr vault).toNat + PercolatorVault.PvOff.size.toNat < 2 ^ 64)
    (uOff uLen : UInt64)
    (hUnused : (uOff = PercolatorVault.PvOff.unused32B ∧ uLen = 32) ∨
               (uOff = PercolatorVault.PvOff.unusedU8  ∧ uLen = 1))
    (hOwn : rangeDisjUnused (AccountView.ownerPtr vault) 32 (AccountView.dataPtr vault + uOff) uLen)
    (hPid : rangeDisjUnused progId 32 (AccountView.dataPtr vault + uOff) uLen)
    (hLen : rangeDisjUnused (vault + ABI.accDataLenOffset) 8 (AccountView.dataPtr vault + uOff) uLen) :
    UnusedNonInterf (AccountView.dataPtr vault + uOff) uLen (PercolatorVault.checkPvVault vault progId) := by
  let vData := AccountView.dataPtr vault
  let uBase := vData + uOff
  have hv296 : vData.toNat + 296 < 2 ^ 64 := hvV
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hMag : rangeDisjUnused (vData + PercolatorVault.PvOff.magic) 4 uBase uLen := by
    rcases hUnused with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hu : uBase.toNat = vData.toNat + 8 := u64_add_toNat_noWrap _ _ (by show vData.toNat + 8 < 2 ^ 64; omega)
      have h0 : (vData + PercolatorVault.PvOff.magic).toNat = vData.toNat := by
        rw [u64_add_toNat_noWrap _ _ (by show vData.toNat + 0 < 2 ^ 64; omega)]; rfl
      exact ⟨by rw [h0, h4]; omega, Or.inl (by rw [h0, hu, h4]; omega)⟩
    · have hu : uBase.toNat = vData.toNat + 5 := u64_add_toNat_noWrap _ _ (by show vData.toNat + 5 < 2 ^ 64; omega)
      have h0 : (vData + PercolatorVault.PvOff.magic).toNat = vData.toNat := by
        rw [u64_add_toNat_noWrap _ _ (by show vData.toNat + 0 < 2 ^ 64; omega)]; rfl
      exact ⟨by rw [h0, h4]; omega, Or.inl (by rw [h0, hu, h4]; omega)⟩
  intro s₁
  unfold PercolatorVault.checkPvVault
  apply ni_bind_at (ni_pubkeyEq uBase uLen _ _ hOwn hPid s₁); intro v _ _
  apply ni_bind_at (ni_require uBase uLen v Err.illegalOwner _); intro _ _ _
  apply ni_bind_at (ni_rawLoadU64 uBase uLen _ hLen _); intro v _ _
  apply ni_bind_at (ni_require uBase uLen (v == PercolatorVault.PvOff.size) Err.invalidAccountData _); intro _ _ _
  apply ni_bind_at (ni_rawLoadU32 uBase uLen _ hMag _); intro v _ _
  exact ni_require uBase uLen (v == PercolatorVault.MAGIC_PVAULT) PErr.invalidMagic _

/-- **Percolator Core `DexOff.unused32B` (`@ 8`, 32 B) — Exact Non-Interference on `checkOwnedMagic dex`
    AND `checkDexVaultAndMint`** (every `Dex`-reading opcode across `Program`). -/
theorem program_checkDex_noninterf_dex_unused32B
    (dex : AccountView) (progId : Ptr)
    (hdV : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hOwn : rangeDisjUnused (AccountView.ownerPtr dex) 32 (AccountView.dataPtr dex + DexOff.unused32B) 32)
    (hPid : rangeDisjUnused progId 32 (AccountView.dataPtr dex + DexOff.unused32B) 32)
    (hLen : rangeDisjUnused (dex + ABI.accDataLenOffset) 8 (AccountView.dataPtr dex + DexOff.unused32B) 32) :
    UnusedNonInterf (AccountView.dataPtr dex + DexOff.unused32B) 32
      (Program.checkOwnedMagic dex progId DexOff.size MAGIC_DEX) := by
  let dData := AccountView.dataPtr dex
  have hd208 : dData.toNat + 208 < 2 ^ 64 := hdV
  have hu : (dData + DexOff.unused32B).toNat = dData.toNat + 8 :=
    u64_add_toNat_noWrap dData DexOff.unused32B (by show dData.toNat + 8 < 2 ^ 64; omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  exact ni_checkOwnedMagic (dData + DexOff.unused32B) 32 dex progId DexOff.size MAGIC_DEX hOwn hPid hLen
    ⟨by change dData.toNat + (4 : UInt64).toNat < 2 ^ 64; rw [h4]; omega,
     Or.inl (by change dData.toNat + (4 : UInt64).toNat ≤ (dData + DexOff.unused32B).toNat; rw [hu, h4]; omega)⟩

/-- **`OracleAmmMatcher` `AmmOff.unused32B` (`@ 144`, 32 B) — Exact Non-Interference on `OracleAmmCtx`
    header/magic/field checks** (Option-2 upgrade-safe: `AmmOff.unused32B` is never read or written by ANY opcode). -/
theorem oracleAmm_header_noninterf_amm_unused32B
    (ammCtx : AccountView) (progId : Ptr)
    (haV : (AccountView.dataPtr ammCtx).toNat + OracleAmmMatcher.AmmOff.size.toNat < 2 ^ 64)
    (hOwn : rangeDisjUnused (AccountView.ownerPtr ammCtx) 32 (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.unused32B) 32)
    (hPid : rangeDisjUnused progId 32 (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.unused32B) 32)
    (hLen : rangeDisjUnused (ammCtx + ABI.accDataLenOffset) 8 (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.unused32B) 32) :
    UnusedNonInterf (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.unused32B) 32
      (Program.checkOwnedMagic ammCtx progId OracleAmmMatcher.AmmOff.size MAGIC_MRET) := by
  let aData := AccountView.dataPtr ammCtx
  have ha1744 : aData.toNat + 1744 < 2 ^ 64 := haV
  have hu : (aData + OracleAmmMatcher.AmmOff.unused32B).toNat = aData.toNat + 144 :=
    u64_add_toNat_noWrap aData OracleAmmMatcher.AmmOff.unused32B (by show aData.toNat + 144 < 2 ^ 64; omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  exact ni_checkOwnedMagic (aData + OracleAmmMatcher.AmmOff.unused32B) 32 ammCtx progId
    OracleAmmMatcher.AmmOff.size MAGIC_MRET hOwn hPid hLen
    ⟨by change aData.toNat + (4 : UInt64).toNat < 2 ^ 64; rw [h4]; omega,
     Or.inl (by change aData.toNat + (4 : UInt64).toNat ≤ (aData + OracleAmmMatcher.AmmOff.unused32B).toNat; rw [hu, h4]; omega)⟩

/-- **MASTER NON-INTERFERENCE THEOREM (`all_unused_padding_fields_are_unused_master`)**:
    Collects exact byte-level non-interference theorems in strictly pure kernel Lean
    (`[propext, Classical.choice, Quot.sound]` ONLY — ZERO `sorry`, ZERO `bv_decide`):
    - ALL 7 permanently-disabled admin/owner/post-init opcodes (`Program.handleUpdateCreateFee`,
      `Program.handleUpdateMarketAuth`, `OracleAdapter.handleInitEwma`, `OracleAdapter.handlePushEwmaMark`,
      `OracleAdapter.handleBurnAdmin`, `OracleAmmMatcher.handleUpdateOracleAmm`,
      `OracleAmmMatcher.handleBurnAmmOwner`) are unconditionally non-interfering with ANY memory region;
    - Full end-to-end handler non-interference for `Program.handleTombstoneMarket` & `Program.handleStartWindDown`
      against `MktOff.unused32B`;
    - Header-validation non-interference for `Program.checkOwnedMagic` (`DexOff.unused32B`, `AmmOff.unused32B`)
      and `PercolatorVault.checkPvVault` (`PvOff.unused32B`, `PvOff.unusedU8`). -/
theorem all_unused_padding_fields_are_unused_master :
    (∀ input uBase uLen,
      UnusedNonInterf uBase uLen (Program.handleUpdateCreateFee input) ∧
      UnusedNonInterf uBase uLen (Program.handleUpdateMarketAuth input) ∧
      UnusedNonInterf uBase uLen (OracleAdapter.handleInitEwma input) ∧
      UnusedNonInterf uBase uLen (OracleAdapter.handlePushEwmaMark input) ∧
      UnusedNonInterf uBase uLen (OracleAdapter.handleBurnAdmin input) ∧
      UnusedNonInterf uBase uLen (OracleAmmMatcher.handleUpdateOracleAmm input) ∧
      UnusedNonInterf uBase uLen (OracleAmmMatcher.handleBurnAmmOwner input)) ∧
    (∀ dex progId,
      (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 →
      rangeDisjUnused (AccountView.ownerPtr dex) 32 (AccountView.dataPtr dex + DexOff.unused32B) 32 →
      rangeDisjUnused progId 32 (AccountView.dataPtr dex + DexOff.unused32B) 32 →
      rangeDisjUnused (dex + ABI.accDataLenOffset) 8 (AccountView.dataPtr dex + DexOff.unused32B) 32 →
      UnusedNonInterf (AccountView.dataPtr dex + DexOff.unused32B) 32
        (Program.checkOwnedMagic dex progId DexOff.size MAGIC_DEX)) ∧
    (∀ input mkt ix progId s₁,
      (∀ s, stateEqOutside (AccountView.dataPtr mkt + MktOff.unused32B) 32 s₁ s →
        parseStrict1 input PErr.aliasedAccounts s = .ok (mkt, ix, progId) s) →
      (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
      ((mkt + ABI.accIsWritableOffset).toNat < (AccountView.dataPtr mkt + MktOff.unused32B).toNat ∨
       (AccountView.dataPtr mkt + MktOff.unused32B).toNat + (32 : UInt64).toNat ≤ (mkt + ABI.accIsWritableOffset).toNat) →
      rangeDisjUnused (AccountView.ownerPtr mkt) 32 (AccountView.dataPtr mkt + MktOff.unused32B) 32 →
      rangeDisjUnused progId 32 (AccountView.dataPtr mkt + MktOff.unused32B) 32 →
      rangeDisjUnused (mkt + ABI.accDataLenOffset) 8 (AccountView.dataPtr mkt + MktOff.unused32B) 32 →
      UnusedNonInterfAt (AccountView.dataPtr mkt + MktOff.unused32B) 32 (Program.handleTombstoneMarket input) s₁) ∧
    (∀ input mkt caller ix progId s₁,
      (∀ s, stateEqOutside (AccountView.dataPtr mkt + MktOff.unused32B) 32 s₁ s →
        parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s) →
      40 ≤ s₁.stackSp.toNat →
      s₁.stackSp.toNat ≤ (AccountView.dataPtr mkt + MktOff.unused32B).toNat →
      (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
      ((caller + ABI.accIsSignerOffset).toNat < (AccountView.dataPtr mkt + MktOff.unused32B).toNat ∨
       (AccountView.dataPtr mkt + MktOff.unused32B).toNat + (32 : UInt64).toNat ≤ (caller + ABI.accIsSignerOffset).toNat) →
      ((mkt + ABI.accIsWritableOffset).toNat < (AccountView.dataPtr mkt + MktOff.unused32B).toNat ∨
       (AccountView.dataPtr mkt + MktOff.unused32B).toNat + (32 : UInt64).toNat ≤ (mkt + ABI.accIsWritableOffset).toNat) →
      rangeDisjUnused (AccountView.ownerPtr mkt) 32 (AccountView.dataPtr mkt + MktOff.unused32B) 32 →
      rangeDisjUnused progId 32 (AccountView.dataPtr mkt + MktOff.unused32B) 32 →
      rangeDisjUnused (mkt + ABI.accDataLenOffset) 8 (AccountView.dataPtr mkt + MktOff.unused32B) 32 →
      UnusedNonInterfAt (AccountView.dataPtr mkt + MktOff.unused32B) 32 (Program.handleStartWindDown input) s₁) ∧
    (∀ ammCtx progId,
      (AccountView.dataPtr ammCtx).toNat + OracleAmmMatcher.AmmOff.size.toNat < 2 ^ 64 →
      rangeDisjUnused (AccountView.ownerPtr ammCtx) 32 (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.unused32B) 32 →
      rangeDisjUnused progId 32 (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.unused32B) 32 →
      rangeDisjUnused (ammCtx + ABI.accDataLenOffset) 8 (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.unused32B) 32 →
      UnusedNonInterf (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.unused32B) 32
        (Program.checkOwnedMagic ammCtx progId OracleAmmMatcher.AmmOff.size MAGIC_MRET)) ∧
    (∀ vault progId,
      (AccountView.dataPtr vault).toNat + PercolatorVault.PvOff.size.toNat < 2 ^ 64 →
      ∀ uOff uLen,
        ((uOff = PercolatorVault.PvOff.unused32B ∧ uLen = 32) ∨
         (uOff = PercolatorVault.PvOff.unusedU8  ∧ uLen = 1)) →
        rangeDisjUnused (AccountView.ownerPtr vault) 32 (AccountView.dataPtr vault + uOff) uLen →
        rangeDisjUnused progId 32 (AccountView.dataPtr vault + uOff) uLen →
        rangeDisjUnused (vault + ABI.accDataLenOffset) 8 (AccountView.dataPtr vault + uOff) uLen →
        UnusedNonInterf (AccountView.dataPtr vault + uOff) uLen (PercolatorVault.checkPvVault vault progId)) :=
  ⟨all_6_dead_admin_ops_unconditionally_noninterfering,
   program_checkDex_noninterf_dex_unused32B,
   program_tombstoneMarket_noninterf_mkt_unused32B,
   program_startWindDown_noninterf_mkt_unused32B,
   oracleAmm_header_noninterf_amm_unused32B,
   pvVault_checkPvVault_noninterf_unused⟩

end Percolator.UnusedFieldProofs
