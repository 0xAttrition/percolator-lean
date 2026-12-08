/-
  Percolator.Verify.Spec
  Unified v2 Chain-level Specification for `percolator-lean`:
    1. Pure `Nat` fixed-point, saturating `mulDiv`, pro-rata haircut, and derived ADL helpers.
    2. Total `ChainAcct` & `Chain` byte readers for `Dex` (136 B), `Market` (464 B),
       and `Portfolio` (976 B = 144 B header + 8 × 104 B `Leg`).
    3. Birth-frozen byte predicates (`DexBirthFrozenOff`, `MktBirthFrozenOff`,
       `PflBirthFrozenOff`) and field-preservation lemmas (including `bufferAuth`).
    4. Core Chain invariants:
       - `ChainDexConserved` (5-bucket `C + I + R + F + B = V ≤ vaultAcct.splAmount`),
       - `ChainMktAdlProRataInv` + pro-rata effective-OI sum bound,
       - `ChainMktMaxFrontValid`, `ChainMktPotMutex`, `ChainMktFrontCounterInv`
         (`insFronted + cumRepaid = cumFronted` until resolution),
       - `MktInsStepLaw` (Core insurance custody & origination-cap law),
       - `MktBufferStepLaw` (Core bad-debt buffer step law & buffer-death wind-down),
       - `ChainActivePflOk`, `ChainClosedPflOk`.
    5. Unified single-pass `SettleRecord`, `MktValueEvent` (pure-`Nat` value conservation
       with `bufCharge`), `CompiledLiqTriggerAndFee`, `MatcherFillBounds`,
       10-constructor `BoundedStepEvent` (ZERO arbitrary `capDelta : Int`!),
       `BoundedEventValid`, and `ChainStepSummary`.
    6. Shared handler account-check (`requireDexAcct_ok`, `requireMktAcct_ok`, `requirePflAcct_ok`)
       and `listSum_*` helper library.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 `UserSecurity.*` references.
-/
import Percolator.Verify.Assumptions

namespace Percolator.Verify.Spec

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: PURE `Nat` ARITHMETIC & ECONOMIC HELPERS
    =========================================================================== -/

export LeanSVM.Verify.MathSpecs (natAbsDiff natAbsDiff_self)

theorem natAbsDiff_comm (a b : Nat) : natAbsDiff a b = natAbsDiff b a :=
  MathSpecs.natAbsDiff_symm a b

theorem natAbsDiff_zero_right (a : Nat) : natAbsDiff a 0 = a := by
  unfold natAbsDiff; simp

theorem natAbsDiff_le_of_le {a b k : Nat} (h1 : a ≤ b + k) (h2 : b ≤ a + k) :
    natAbsDiff a b ≤ k :=
  MathSpecs.natAbsDiff_le_of_bounds h1 h2

/-- Overflow-saturated `min (2^64 - 1) ⌊a * b / d⌋`. -/
def mulDivSatNat (a b d : Nat) : Nat :=
  min (2 ^ 64 - 1) (mulDivNat a b d)

/-- Overflow-saturated `min (2^64 - 1) ⌈a * b / d⌉`. -/
def mulDivCeilSatNat (a b d : Nat) : Nat :=
  min (2 ^ 64 - 1) (mulDivCeilNat a b d)

theorem mulDivSatNat_le_mulDiv (a b d : Nat) :
    mulDivSatNat a b d ≤ mulDivNat a b d :=
  Nat.min_le_right _ _

theorem mulDivCeilSatNat_le_ceil (a b d : Nat) :
    mulDivCeilSatNat a b d ≤ mulDivCeilNat a b d :=
  Nat.min_le_right _ _

theorem mulDivSatNat_le_ceilSat (a b d : Nat) :
    mulDivSatNat a b d ≤ mulDivCeilSatNat a b d := by
  unfold mulDivSatNat mulDivCeilSatNat
  have h := mulDivNat_le_ceil a b d
  omega

/-- Pure `Nat` version of `Program.haircutPayoutU64`. -/
def haircutPayoutNat (p rPool totPnl : Nat) : Nat :=
  if totPnl = 0 ∨ p = 0 ∨ rPool = 0 then 0
  else mulDivNat p (min rPool totPnl) totPnl

theorem haircutPayoutNat_le_p (p rPool totPnl : Nat) :
    haircutPayoutNat p rPool totPnl ≤ p := by
  unfold haircutPayoutNat
  split
  · exact Nat.zero_le _
  · next h =>
    have hT : 0 < totPnl := by omega
    apply mulDivNat_le_of_mul_le hT
    exact Nat.mul_le_mul_left p (Nat.min_le_right rPool totPnl)

theorem haircutPayoutNat_le_rPool (p rPool totPnl : Nat) (hp : p ≤ totPnl) :
    haircutPayoutNat p rPool totPnl ≤ rPool := by
  unfold haircutPayoutNat
  split
  · exact Nat.zero_le _
  · next h =>
    have hT : 0 < totPnl := by omega
    calc mulDivNat p (min rPool totPnl) totPnl
        ≤ min rPool totPnl := proRata_payout_le_pool p (min rPool totPnl) totPnl hp hT
      _ ≤ rPool := Nat.min_le_left _ _

theorem haircutPayoutNat_full {p rPool totPnl : Nat} (hT : 0 < totPnl) (hR : totPnl ≤ rPool) :
    haircutPayoutNat p rPool totPnl = p := by
  unfold haircutPayoutNat
  by_cases hp : p = 0
  · subst hp; simp
  · have hRpos : rPool ≠ 0 := by omega
    have hCond : ¬ (totPnl = 0 ∨ p = 0 ∨ rPool = 0) := by omega
    simp only [hCond, ↓reduceIte, Nat.min_eq_right hR]
    unfold mulDivNat
    exact Nat.mul_div_cancel p hT

/-- Pure `Nat` version of `Program.deriveAdlU64`. -/
def deriveAdlNat (oi rawB : Nat) : Nat :=
  if rawB = 0 ∨ rawB ≤ oi then ADL_ONE.toNat
  else mulDivNat ADL_ONE.toNat oi rawB

theorem deriveAdlNat_le_adlOne (oi rawB : Nat) :
    deriveAdlNat oi rawB ≤ ADL_ONE.toNat := by
  unfold deriveAdlNat
  split
  · exact Nat.le_refl _
  · next h =>
    have hPos : 0 < rawB := by omega
    apply mulDivNat_le_of_mul_le hPos
    exact Nat.mul_le_mul_left ADL_ONE.toNat (by omega)

theorem deriveAdlNat_mul_le (oi rawB : Nat) (hle : oi ≤ rawB) :
    deriveAdlNat oi rawB * rawB ≤ ADL_ONE.toNat * oi := by
  unfold deriveAdlNat
  split
  · next h =>
    rcases h with rfl | hge
    · simp
    · have heq : oi = rawB := by omega
      rw [heq]; exact Nat.le_refl _
  · exact mulDivNat_mul_le ADL_ONE.toNat oi rawB

theorem deriveAdlNat_eq_adlOne_of_eq (x : Nat) :
    deriveAdlNat x x = ADL_ONE.toNat := by
  unfold deriveAdlNat
  simp

/-- Exact 1-ULP lower bound on `deriveAdlNat`: whenever `0 < rawB` and `oi ≤ rawB`,
    `ADL_ONE * oi < (deriveAdlNat oi rawB + 1) * rawB`. -/
theorem deriveAdlNat_lt_succ {oi rawB : Nat} (hPos : 0 < rawB) (hle : oi ≤ rawB) :
    ADL_ONE.toNat * oi < (deriveAdlNat oi rawB + 1) * rawB := by
  unfold deriveAdlNat
  split
  · next h =>
    rcases h with h0 | hge
    · omega
    · have heq : oi = rawB := by omega
      rw [heq, Nat.add_mul, Nat.one_mul]
      omega
  · unfold mulDivNat
    have hlt := Nat.lt_mul_div_succ (ADL_ONE.toNat * oi) hPos
    exact Nat.lt_of_lt_of_eq hlt (Nat.mul_comm rawB _)

/-- Combined 1-ULP upper + lower bracket for `deriveAdlNat`. -/
theorem deriveAdlNat_bracket {oi rawB : Nat} (hle : oi ≤ rawB) :
    deriveAdlNat oi rawB * rawB ≤ ADL_ONE.toNat * oi ∧
    (0 < rawB → ADL_ONE.toNat * oi < (deriveAdlNat oi rawB + 1) * rawB) :=
  ⟨deriveAdlNat_mul_le oi rawB hle, fun hPos => deriveAdlNat_lt_succ hPos hle⟩

/-- **Non-Dilution Ratio Monotonicity (`deriveAdlNat_mono_of_ratio`)**:
    If `(oi, r, adl)` satisfies the derived-ADL upper bound (`r = 0 → oi = 0 ∧ adl = ADL_ONE`,
    `0 < r → oi ≤ r ∧ adl * r ≤ ADL_ONE * oi`), and `(oi', r')` satisfies `r = 0 → r' ≤ oi'`
    and `(0 < r → oi * r' ≤ oi' * r)`, then `adl ≤ deriveAdlNat oi' r'`! -/
theorem deriveAdlNat_mono_of_ratio {oi r adl oi' r' : Nat}
    (hFlat : r = 0 → oi = 0 ∧ adl = ADL_ONE.toNat)
    (hPos : 0 < r → oi ≤ r ∧ adl * r ≤ ADL_ONE.toNat * oi)
    (hFlat' : r = 0 → r' ≤ oi')
    (hRatio : 0 < r → oi * r' ≤ oi' * r) :
    adl ≤ deriveAdlNat oi' r' := by
  have hAdlLe : adl ≤ ADL_ONE.toNat := by
    by_cases hr : r = 0
    · rw [(hFlat hr).2]; exact Nat.le_refl _
    · have hrPos : 0 < r := by omega
      have ⟨hLe, hMul⟩ := hPos hrPos
      have hBound : adl * r ≤ ADL_ONE.toNat * r :=
        Nat.le_trans hMul (Nat.mul_le_mul_left ADL_ONE.toNat hLe)
      exact Nat.le_of_mul_le_mul_right hBound hrPos
  unfold deriveAdlNat
  split
  · exact hAdlLe
  · next hNot =>
    have hr'Pos : 0 < r' := by omega
    have hrPos : 0 < r := by
      by_cases hr0 : r = 0
      · exact False.elim (hNot (Or.inr (hFlat' hr0)))
      · omega
    have ⟨_, hMul⟩ := hPos hrPos
    have hRat := hRatio hrPos
    have hProd : (adl * r') * r ≤ (ADL_ONE.toNat * oi') * r := by
      calc (adl * r') * r
          = (adl * r) * r' := by rw [Nat.mul_right_comm]
        _ ≤ (ADL_ONE.toNat * oi) * r' := Nat.mul_le_mul_right r' hMul
        _ = ADL_ONE.toNat * (oi * r') := Nat.mul_assoc _ _ _
        _ ≤ ADL_ONE.toNat * (oi' * r) := Nat.mul_le_mul_left ADL_ONE.toNat hRat
        _ = (ADL_ONE.toNat * oi') * r := (Nat.mul_assoc _ _ _).symm
    have hMul' : adl * r' ≤ ADL_ONE.toNat * oi' :=
      Nat.le_of_mul_le_mul_right hProd hrPos
    unfold mulDivNat
    exact (Nat.le_div_iff_mul_le hr'Pos).mpr hMul'

/-- **Mode 0 Open Non-Dilution (`postAdlRawAdd_adl_mono`)**:
    Floor raw-basis minting `postAdlRawAddU64` (`rawAdd = ⌊qty * r / oi⌋` when `0 < oi < r`,
    else `qty`) guarantees `qty ≤ rawAdd`, `oi + qty ≤ r + rawAdd`, AND
    `adl ≤ deriveAdlNat (oi + qty) (r + rawAdd)` (ZERO post-ADL rounding dilution on opens!). -/
theorem postAdlRawAdd_adl_mono {oi r adl qty rawAdd : Nat}
    (hFlat : r = 0 → oi = 0 ∧ adl = ADL_ONE.toNat)
    (hPos : 0 < r → oi ≤ r ∧ adl * r ≤ ADL_ONE.toNat * oi)
    (hRaw : (r = 0 ∧ rawAdd = qty) ∨
            (0 < r ∧ oi = r ∧ rawAdd = qty) ∨
            (0 < oi ∧ oi < r ∧ rawAdd = max qty (mulDivNat qty r oi))) :
    qty ≤ rawAdd ∧
    oi + qty ≤ r + rawAdd ∧
    adl ≤ deriveAdlNat (oi + qty) (r + rawAdd) := by
  have hQtyLe : qty ≤ rawAdd := by
    rcases hRaw with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_max_left _ _
  have hOiLeR : oi ≤ r := by
    by_cases hr : r = 0
    · rw [(hFlat hr).1]; omega
    · exact (hPos (by omega)).1
  have hLe' : oi + qty ≤ r + rawAdd := Nat.add_le_add hOiLeR hQtyLe
  refine ⟨hQtyLe, hLe', deriveAdlNat_mono_of_ratio hFlat hPos ?_ ?_⟩
  · intro hr0
    rcases hRaw with ⟨_, rfl⟩ | ⟨hP, _, _⟩ | ⟨_, hLt, _⟩
    · rw [hr0, (hFlat hr0).1]; exact Nat.le_refl _
    · omega
    · omega
  · intro hrPos
    rcases hRaw with ⟨hr0, _⟩ | ⟨_, hEq, rfl⟩ | ⟨hOiPos, hLt, rfl⟩
    · omega
    · rw [hEq, Nat.mul_comm]; exact Nat.le_refl _
    · have hFloorGe : qty ≤ mulDivNat qty r oi := by
        unfold mulDivNat
        exact (Nat.le_div_iff_mul_le hOiPos).mpr (Nat.mul_le_mul_left qty (by omega))
      have hMaxEq : max qty (mulDivNat qty r oi) = mulDivNat qty r oi :=
        Nat.max_eq_right hFloorGe
      rw [hMaxEq, Nat.mul_add, Nat.add_mul]
      have hMulLe : oi * mulDivNat qty r oi ≤ qty * r := by
        rw [Nat.mul_comm]; exact mulDivNat_mul_le qty r oi
      omega

/-- **Mode 1 Close Non-Dilution (`closeFloorCap_adl_mono`)**:
    Floor close cap `cap = min ⌊rLeg * oi / r⌋ oi` with exact full-close snap (`red = rLeg` when
    `qty = cap`, else `min ⌈qty * r / oi⌉ rLeg`) guarantees `qty * r ≤ red * oi` AND
    `adl ≤ deriveAdlNat (oi - qty) (r - red)` (ZERO post-ADL rounding dilution on closes!). -/
theorem closeFloorCap_adl_mono {oi r adl rLeg qty cap red : Nat}
    (hPos : 0 < r)
    (hLe : oi ≤ r)
    (hAdlMul : adl * r ≤ ADL_ONE.toNat * oi)
    (hQtyOi : qty ≤ oi)
    (hRedR : red ≤ r)
    (hCap : (oi = r ∧ cap = min rLeg oi) ∨ (oi ≠ r ∧ cap = min (mulDivNat rLeg oi r) oi))
    (hQtyCap : qty ≤ cap)
    (hRed : red = rLeg ∨ (0 < oi ∧ red = mulDivCeilNat qty r oi) ∨ (oi = r ∧ red = qty)) :
    qty * r ≤ red * oi ∧
    adl ≤ deriveAdlNat (oi - qty) (r - red) := by
  have hCross : qty * r ≤ red * oi := by
    rcases hRed with rfl | ⟨hOiPos, rfl⟩ | ⟨hEq, rfl⟩
    · rcases hCap with ⟨hEq, hC⟩ | ⟨_, hC⟩
      · have hQtyLeg : qty ≤ red := by rw [hC] at hQtyCap; omega
        rw [hEq]; exact Nat.mul_le_mul_right r hQtyLeg
      · have hQtyFl : qty ≤ mulDivNat red oi r := by rw [hC] at hQtyCap; omega
        unfold mulDivNat at hQtyFl
        exact (Nat.le_div_iff_mul_le hPos).mp hQtyFl
    · exact mulDivCeilNat_mul_ge qty r oi hOiPos
    · rw [hEq]; exact Nat.le_refl _
  refine ⟨hCross, deriveAdlNat_mono_of_ratio (fun h0 => by omega) (fun _ => ⟨hLe, hAdlMul⟩)
    (fun h0 => by omega) (fun _ => ?_)⟩
  have h1 : oi * (r - red) + oi * red = oi * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hRedR]
  have h2 : (oi - qty) * r + qty * r = oi * r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hQtyOi]
  have h3 : red * oi = oi * red := Nat.mul_comm red oi
  omega

/-- **Item 5 / P4 Pure Per-User ADL Scaling Bounds (`perUser_adl_effQty_bounds`)**:
    For ANY leg with `rawB`, `entryAdl > 0`, and ADL scaling step `adl1 → adl2` with
    `0 < oi`, `eff ≤ oi` satisfying the exact 1-ULP bracket
    `adl2 * oi ≤ adl1 * (oi - eff) < (adl2 + 1) * oi`,
    the user's post-ADL effective quantity `eff_u' = (rawB * adl2) / entryAdl` is tightly
    bracketed BOTH above and below relative to exact proportional scaling
    `prop_u = (rawB * adl1 * (oi - eff)) / (entryAdl * oi)`:
      `eff_u' ≤ prop_u ∧ prop_u ≤ eff_u' + rawB / entryAdl + 1`. -/
theorem perUser_adl_effQty_bounds (rawB entryAdl adl1 adl2 oi eff : Nat)
    (hEntryPos : 0 < entryAdl) (hOiPos : 0 < oi)
    (hLo : adl2 * oi ≤ adl1 * (oi - eff))
    (hHi : adl1 * (oi - eff) < (adl2 + 1) * oi) :
    let eff_u' := (rawB * adl2) / entryAdl
    let prop_u := (rawB * adl1 * (oi - eff)) / (entryAdl * oi)
    eff_u' ≤ prop_u ∧ prop_u ≤ eff_u' + rawB / entryAdl + 1 := by
  dsimp only
  have hDenPos : 0 < entryAdl * oi := Nat.mul_pos hEntryPos hOiPos
  constructor
  · apply (Nat.le_div_iff_mul_le hDenPos).mpr
    calc ((rawB * adl2) / entryAdl) * (entryAdl * oi)
        = (((rawB * adl2) / entryAdl) * entryAdl) * oi := by rw [Nat.mul_assoc]
      _ ≤ (rawB * adl2) * oi := Nat.mul_le_mul_right oi (Nat.div_mul_le_self _ _)
      _ = rawB * (adl2 * oi) := Nat.mul_assoc _ _ _
      _ ≤ rawB * (adl1 * (oi - eff)) := Nat.mul_le_mul_left rawB hLo
      _ = rawB * adl1 * (oi - eff) := (Nat.mul_assoc _ _ _).symm
  · have hDivLe : ((rawB * adl1 * (oi - eff)) / (entryAdl * oi)) * (entryAdl * oi) ≤
        rawB * adl1 * (oi - eff) := Nat.div_mul_le_self _ _
    have hAdlHi : adl1 * (oi - eff) ≤ adl2 * oi + oi := by
      rw [Nat.add_mul, Nat.one_mul] at hHi; omega
    have hEffHi : rawB * adl2 < ((rawB * adl2) / entryAdl + 1) * entryAdl :=
      Nat.lt_of_lt_of_eq (Nat.lt_mul_div_succ (rawB * adl2) hEntryPos) (Nat.mul_comm entryAdl _)
    have hRawHi : rawB < (rawB / entryAdl + 1) * entryAdl :=
      Nat.lt_of_lt_of_eq (Nat.lt_mul_div_succ rawB hEntryPos) (Nat.mul_comm entryAdl _)
    have hStep1 : rawB * adl1 * (oi - eff) ≤ (rawB * adl2) * oi + rawB * oi := by
      rw [Nat.mul_assoc rawB adl1 (oi - eff)]
      calc rawB * (adl1 * (oi - eff))
          ≤ rawB * (adl2 * oi + oi) := Nat.mul_le_mul_left rawB hAdlHi
        _ = rawB * (adl2 * oi) + rawB * oi := Nat.mul_add _ _ _
        _ = (rawB * adl2) * oi + rawB * oi := by rw [Nat.mul_assoc]
    have hStep2 : (rawB * adl2) * oi < ((rawB * adl2) / entryAdl + 1) * entryAdl * oi :=
      Nat.mul_lt_mul_of_pos_right hEffHi hOiPos
    have hStep3 : rawB * oi ≤ (rawB / entryAdl + 1) * entryAdl * oi :=
      Nat.mul_le_mul_right oi (Nat.le_of_lt hRawHi)
    have hStrict : ((rawB * adl1 * (oi - eff)) / (entryAdl * oi)) * (entryAdl * oi) <
        ((rawB * adl2) / entryAdl + rawB / entryAdl + 2) * (entryAdl * oi) := by
      have hRhs : ((rawB * adl2) / entryAdl + 1) * entryAdl * oi +
          (rawB / entryAdl + 1) * entryAdl * oi =
          ((rawB * adl2) / entryAdl + rawB / entryAdl + 2) * (entryAdl * oi) := by
        simp only [Nat.mul_assoc, ← Nat.add_mul]
        congr 1; omega
      have hTot := Nat.add_lt_add_of_lt_of_le hStep2 hStep3
      rw [hRhs] at hTot
      exact Nat.lt_of_le_of_lt (Nat.le_trans hDivLe hStep1) hTot
    have hLt := Nat.lt_of_mul_lt_mul_right hStrict
    omega

/-- **Item 5 / P4 Derived-ADL Per-User Bounds (`perUser_derivedAdl_effQty_bounds`)**:
    Matches `Program.legEffectiveQty` (`mulDivNat rawB adl ADL_ONE`) directly against exact
    pro-rata share `mulDivNat rawB oi rawSide` under any 1-ULP bracketed `adl`:
      `eff_u ≤ ideal_u ∧ ideal_u ≤ eff_u + rawB / ADL_ONE + 1`. -/
theorem perUser_derivedAdl_effQty_bounds (rawB oi rawSide adl : Nat)
    (hRawPos : 0 < rawSide)
    (hLo : adl * rawSide ≤ ADL_ONE.toNat * oi)
    (hHi : ADL_ONE.toNat * oi < (adl + 1) * rawSide) :
    let eff_u := mulDivNat rawB adl ADL_ONE.toNat
    let ideal_u := mulDivNat rawB oi rawSide
    eff_u ≤ ideal_u ∧ ideal_u ≤ eff_u + rawB / ADL_ONE.toNat + 1 := by
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  have hMain := perUser_adl_effQty_bounds rawB ADL_ONE.toNat ADL_ONE.toNat adl rawSide (rawSide - oi)
    hOnePos hRawPos
  -- Even cleaner direct specialization using `oi` directly:
  clear hMain
  dsimp only; unfold mulDivNat
  have hDenPos : 0 < ADL_ONE.toNat * rawSide := Nat.mul_pos hOnePos hRawPos
  constructor
  · apply (Nat.le_div_iff_mul_le hRawPos).mpr
    apply Nat.le_of_mul_le_mul_left _ hOnePos
    calc ADL_ONE.toNat * ((rawB * adl) / ADL_ONE.toNat * rawSide)
        = ((rawB * adl) / ADL_ONE.toNat * ADL_ONE.toNat) * rawSide := by
            rw [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm ADL_ONE.toNat rawSide, ← Nat.mul_assoc]
      _ ≤ (rawB * adl) * rawSide := Nat.mul_le_mul_right rawSide (Nat.div_mul_le_self _ _)
      _ = rawB * (adl * rawSide) := Nat.mul_assoc _ _ _
      _ ≤ rawB * (ADL_ONE.toNat * oi) := Nat.mul_le_mul_left rawB hLo
      _ = ADL_ONE.toNat * (rawB * oi) := by rw [Nat.mul_left_comm]
  · have hDivLe : ((rawB * oi) / rawSide) * rawSide ≤ rawB * oi := Nat.div_mul_le_self _ _
    have hAdlHi : ADL_ONE.toNat * oi ≤ adl * rawSide + rawSide := by
      rw [Nat.add_mul, Nat.one_mul] at hHi; omega
    have hEffHi : rawB * adl < ((rawB * adl) / ADL_ONE.toNat + 1) * ADL_ONE.toNat :=
      Nat.lt_of_lt_of_eq (Nat.lt_mul_div_succ (rawB * adl) hOnePos) (Nat.mul_comm ADL_ONE.toNat _)
    have hRawHi : rawB < (rawB / ADL_ONE.toNat + 1) * ADL_ONE.toNat :=
      Nat.lt_of_lt_of_eq (Nat.lt_mul_div_succ rawB hOnePos) (Nat.mul_comm ADL_ONE.toNat _)
    have hStep1 : ((rawB * oi) / rawSide) * (ADL_ONE.toNat * rawSide) ≤
        (rawB * adl) * rawSide + rawB * rawSide := by
      calc ((rawB * oi) / rawSide) * (ADL_ONE.toNat * rawSide)
          = (((rawB * oi) / rawSide) * rawSide) * ADL_ONE.toNat := by
              rw [Nat.mul_comm ADL_ONE.toNat rawSide, ← Nat.mul_assoc]
        _ ≤ (rawB * oi) * ADL_ONE.toNat := Nat.mul_le_mul_right ADL_ONE.toNat hDivLe
        _ = rawB * (ADL_ONE.toNat * oi) := by rw [Nat.mul_assoc, Nat.mul_comm oi ADL_ONE.toNat]
        _ ≤ rawB * (adl * rawSide + rawSide) := Nat.mul_le_mul_left rawB hAdlHi
        _ = (rawB * adl) * rawSide + rawB * rawSide := by rw [Nat.mul_add, Nat.mul_assoc]
    have hStep2 : (rawB * adl) * rawSide < ((rawB * adl) / ADL_ONE.toNat + 1) * ADL_ONE.toNat * rawSide :=
      Nat.mul_lt_mul_of_pos_right hEffHi hRawPos
    have hStep3 : rawB * rawSide ≤ (rawB / ADL_ONE.toNat + 1) * ADL_ONE.toNat * rawSide :=
      Nat.mul_le_mul_right rawSide (Nat.le_of_lt hRawHi)
    have hStrict : ((rawB * oi) / rawSide) * (ADL_ONE.toNat * rawSide) <
        ((rawB * adl) / ADL_ONE.toNat + rawB / ADL_ONE.toNat + 2) * (ADL_ONE.toNat * rawSide) := by
      have hRhs : ((rawB * adl) / ADL_ONE.toNat + 1) * ADL_ONE.toNat * rawSide +
          (rawB / ADL_ONE.toNat + 1) * ADL_ONE.toNat * rawSide =
          ((rawB * adl) / ADL_ONE.toNat + rawB / ADL_ONE.toNat + 2) * (ADL_ONE.toNat * rawSide) := by
        simp only [Nat.mul_assoc, ← Nat.add_mul]
        congr 1; omega
      have hTot := Nat.add_lt_add_of_lt_of_le hStep2 hStep3
      rw [hRhs] at hTot
      exact Nat.lt_of_le_of_lt hStep1 hTot
    have hLt := Nat.lt_of_mul_lt_mul_right hStrict
    omega

/-- Pure `Nat` margin formula matching `Program.computeMarginReq`. -/
def marginReqNat (effQty markPrice bps : Nat) : Nat :=
  if effQty = 0 then 0
  else mulDivCeilNat (mulDivCeilNat effQty markPrice POS_SCALE.toNat) bps BPS_DEN.toNat

/-- Pure `Nat` margin-with-floor formula matching `Program.computeMarginWithFloor`. -/
def marginWithFloorNat (effQty markPrice bps floor : Nat) : Nat :=
  if effQty = 0 then 0
  else max (marginReqNat effQty markPrice bps) floor

/-- **Active-Leg Margin Floor (`ActiveLegMarginPositive` pure spec)**:
    Matches `Program.syncLegMargins` and `Program.verifyLegFreshAgainstMkt` — any active
    non-flat leg (`side ≠ SIDE_FLAT ∧ 0 < rawB`) is ALWAYS charged at least `minMm`,
    even if post-ADL truncation reduces `effQty` to `0`! -/
def marginWithFloorActiveNat (side : UInt8) (rawB effQty markPrice bps minMm : Nat) : Nat :=
  if side ≠ SIDE_FLAT ∧ 0 < rawB then max (marginWithFloorNat effQty markPrice bps minMm) minMm
  else marginWithFloorNat effQty markPrice bps minMm

theorem marginWithFloorActiveNat_ge_minMm {side : UInt8} {rawB effQty markPrice bps minMm : Nat}
    (hSide : side ≠ SIDE_FLAT) (hRaw : 0 < rawB) :
    minMm ≤ marginWithFloorActiveNat side rawB effQty markPrice bps minMm := by
  unfold marginWithFloorActiveNat
  simp only [hSide, ne_eq, not_false_eq_true, hRaw, and_self, ↓reduceIte]
  exact Nat.le_max_right _ _

/-- Paced oracle move cap in bps matching `handleUpdateOracle` (`dt == 1` half-step pacing). -/
def effOracleMaxMoveBps (lastSlot curSlot maxMoveBps : Nat) : Nat :=
  if curSlot = lastSlot + 1 ∧ 1 < maxMoveBps then maxMoveBps / 2 else maxMoveBps

theorem effOracleMaxMoveBps_le (lastSlot curSlot maxMoveBps : Nat) :
    effOracleMaxMoveBps lastSlot curSlot maxMoveBps ≤ maxMoveBps := by
  unfold effOracleMaxMoveBps
  split
  · exact Nat.div_le_self _ _
  · exact Nat.le_refl _

/-- Compiled opening execution-spread cap in bps (`Program.applyExecSpread`, Cut 9a):
    `imBps - mmBps` in `UInt64`, equal to `imBps.toNat - mmBps.toNat`
    for every birth-valid market (`mmBps < imBps ≤ BPS_DEN`). -/
def openExecSpreadCapBps (_maxMoveBps imBps mmBps : UInt64) : UInt64 :=
  imBps - mmBps

theorem openExecSpreadCapBps_toNat_eq {maxMoveBps imBps mmBps : UInt64}
    (hMmLe : mmBps.toNat ≤ imBps.toNat) (_hMax : maxMoveBps.toNat * 8 < 2 ^ 64) :
    (openExecSpreadCapBps maxMoveBps imBps mmBps).toNat =
      imBps.toNat - mmBps.toNat := by
  unfold openExecSpreadCapBps
  exact UInt64.toNat_sub_of_le imBps mmBps (UInt64.le_iff_toNat_le.mpr hMmLe)

theorem openExecSpreadCapBps_le_imGap {maxMoveBps imBps mmBps : UInt64}
    (hMmLe : mmBps.toNat ≤ imBps.toNat) (hMax : maxMoveBps.toNat * 8 < 2 ^ 64) :
    (openExecSpreadCapBps maxMoveBps imBps mmBps).toNat ≤ imBps.toNat - mmBps.toNat := by
  rw [openExecSpreadCapBps_toNat_eq hMmLe hMax]
  exact Nat.le_refl _

/-- Exact upper bound on trade fee paid by one portfolio in `tradeCore` (`mode ∈ {0,1,2,3}`)
    or `tradeNettedCore` (`mode = 4`, at most 2 fee sub-steps: hand-off + open). -/
def maxTradeFeeNat (mode : UInt8) (qty markPrice tradeFeeBps : Nat) : Nat :=
  if mode = 1 then 0
  else if mode = 4 then
    marginReqNat qty markPrice tradeFeeBps + mulDivCeilNat 1 tradeFeeBps BPS_DEN.toNat + 1
  else
    marginReqNat qty markPrice tradeFeeBps

/-- Exact upper bound on `execPrice`-vs-`markPrice` spread paid by one portfolio in
    `tradeCore` (`mode ∈ {0,1,2,3}`, 0-ULP slack) or `tradeNettedCore` (`mode = 4`,
    at most 3 sub-steps ⇒ ≤ 2 raw quote atoms ceiling-rounding slack). -/
def maxTradeSpreadNat (mode : UInt8) (qty execPrice markPrice : Nat) : Nat :=
  if execPrice = 0 ∨ execPrice = markPrice then 0
  else mulDivCeilNat qty (natAbsDiff execPrice markPrice) POS_SCALE.toNat +
       (if mode = 4 then 2 else 0)

theorem mulDivCeilNat_mono_left {a b c d : Nat} (hle : a ≤ b) :
    mulDivCeilNat a c d ≤ mulDivCeilNat b c d := by
  unfold mulDivCeilNat
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right c hle) _)

theorem mulDivCeilNat_add_le {a b c d : Nat} (hd : 0 < d) :
    mulDivCeilNat a c d + mulDivCeilNat b c d ≤ mulDivCeilNat (a + b) c d + 1 := by
  unfold mulDivCeilNat
  have h1 : (a * c + (d - 1)) / d + (b * c + (d - 1)) / d ≤
      ((a * c + (d - 1)) + (b * c + (d - 1))) / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h2 : (a * c + (d - 1)) + (b * c + (d - 1)) ≤ ((a + b) * c + (d - 1)) + d := by
    rw [Nat.add_mul]; omega
  have h3 : (((a + b) * c + (d - 1)) + d) / d = ((a + b) * c + (d - 1)) / d + 1 := by
    rw [Nat.add_div_right _ hd]
  exact Nat.le_trans h1 (Nat.le_trans (Nat.div_le_div_right h2) (Nat.le_of_eq h3))

theorem mulDivCeilNat_add_one_le {n b d : Nat} (hd : 0 < d) :
    mulDivCeilNat (n + 1) b d ≤ mulDivCeilNat n b d + mulDivCeilNat 1 b d := by
  unfold mulDivCeilNat
  simp only [Nat.one_mul]
  have h1 : n * b ≤ ((n * b + (d - 1)) / d) * d := by
    have hlt := Nat.lt_of_lt_of_eq (Nat.lt_mul_div_succ (n * b + (d - 1)) hd) (Nat.mul_comm d _)
    have : ((n * b + (d - 1)) / d + 1) * d = ((n * b + (d - 1)) / d) * d + d := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : b ≤ ((b + (d - 1)) / d) * d := by
    have hlt := Nat.lt_of_lt_of_eq (Nat.lt_mul_div_succ (b + (d - 1)) hd) (Nat.mul_comm d _)
    have : ((b + (d - 1)) / d + 1) * d = ((b + (d - 1)) / d) * d + d := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hSum : (n + 1) * b + (d - 1) < (((n * b + (d - 1)) / d) + ((b + (d - 1)) / d) + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr hSum)

theorem marginReqNat_mono_qty {q1 q2 markPrice bps : Nat} (hle : q1 ≤ q2) :
    marginReqNat q1 markPrice bps ≤ marginReqNat q2 markPrice bps := by
  unfold marginReqNat
  by_cases h1 : q1 = 0
  · simp [h1]
  · have h2 : q2 ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact mulDivCeilNat_mono_left (mulDivCeilNat_mono_left hle)

theorem marginReqNat_add_le_mode4 {q2 q3 qty markPrice bps : Nat} (hSum : q2 + q3 ≤ qty) :
    marginReqNat q2 markPrice bps + marginReqNat q3 markPrice bps ≤
      maxTradeFeeNat 4 qty markPrice bps := by
  unfold maxTradeFeeNat
  have h4ne1 : ((4 : UInt8) = 1) = False := by decide
  simp only [h4ne1, ↓reduceIte]
  by_cases h2 : q2 = 0
  · subst h2; unfold marginReqNat; simp only [↓reduceIte, Nat.zero_add]
    have hLe := marginReqNat_mono_qty (markPrice := markPrice) (bps := bps) (by omega : q3 ≤ qty)
    unfold marginReqNat at hLe; omega
  · by_cases h3 : q3 = 0
    · subst h3; unfold marginReqNat; simp only [↓reduceIte, Nat.add_zero]
      have hLe := marginReqNat_mono_qty (markPrice := markPrice) (bps := bps) (by omega : q2 ≤ qty)
      unfold marginReqNat at hLe; omega
    · have hQtyNe : qty ≠ 0 := by omega
      have hS : 0 < POS_SCALE.toNat := by decide
      have hD : 0 < BPS_DEN.toNat := by decide
      unfold marginReqNat
      simp only [h2, h3, hQtyNe, ↓reduceIte]
      have hN : mulDivCeilNat q2 markPrice POS_SCALE.toNat + mulDivCeilNat q3 markPrice POS_SCALE.toNat ≤
          mulDivCeilNat qty markPrice POS_SCALE.toNat + 1 :=
        Nat.le_trans (mulDivCeilNat_add_le hS)
          (Nat.add_le_add_right (mulDivCeilNat_mono_left hSum) 1)
      calc mulDivCeilNat (mulDivCeilNat q2 markPrice POS_SCALE.toNat) bps BPS_DEN.toNat +
            mulDivCeilNat (mulDivCeilNat q3 markPrice POS_SCALE.toNat) bps BPS_DEN.toNat
          ≤ mulDivCeilNat (mulDivCeilNat q2 markPrice POS_SCALE.toNat +
              mulDivCeilNat q3 markPrice POS_SCALE.toNat) bps BPS_DEN.toNat + 1 :=
            mulDivCeilNat_add_le hD
        _ ≤ mulDivCeilNat (mulDivCeilNat qty markPrice POS_SCALE.toNat + 1) bps BPS_DEN.toNat + 1 :=
            Nat.add_le_add_right (mulDivCeilNat_mono_left hN) 1
        _ ≤ mulDivCeilNat (mulDivCeilNat qty markPrice POS_SCALE.toNat) bps BPS_DEN.toNat +
              mulDivCeilNat 1 bps BPS_DEN.toNat + 1 :=
            Nat.add_le_add_right (mulDivCeilNat_add_one_le hD) 1

theorem maxTradeFeeNat_mode4_le {qty markPrice tradeFeeBps : Nat}
    (hBps : tradeFeeBps ≤ BPS_DEN.toNat) :
    maxTradeFeeNat 4 qty markPrice tradeFeeBps ≤ marginReqNat qty markPrice tradeFeeBps + 2 := by
  unfold maxTradeFeeNat mulDivCeilNat
  have h4ne1 : ((4 : UInt8) = 1) = False := by decide
  have hD : BPS_DEN.toNat = 10_000 := rfl
  simp only [h4ne1, ↓reduceIte, hD]
  have h1 : (1 * tradeFeeBps + (10_000 - 1)) / 10_000 ≤ 1 := by omega
  omega

theorem maxTradeSpreadNat_tri_le {q1 q2 q3 qty execPrice markPrice : Nat} (hSum : q1 + q2 + q3 ≤ qty) :
    maxTradeSpreadNat 1 q1 execPrice markPrice +
    maxTradeSpreadNat 2 q2 execPrice markPrice +
    maxTradeSpreadNat 0 q3 execPrice markPrice ≤
      maxTradeSpreadNat 4 qty execPrice markPrice := by
  unfold maxTradeSpreadNat
  by_cases h0 : execPrice = 0 ∨ execPrice = markPrice
  · simp [h0]
  · have h1ne : ((1 : UInt8) = 4) = False := by decide
    have h2ne : ((2 : UInt8) = 4) = False := by decide
    have h0ne : ((0 : UInt8) = 4) = False := by decide
    simp only [h0, h1ne, h2ne, h0ne, ↓reduceIte]
    have hS : 0 < POS_SCALE.toNat := by decide
    have h12 := mulDivCeilNat_add_le (a := q1) (b := q2) (c := natAbsDiff execPrice markPrice) hS
    have h123 := mulDivCeilNat_add_le (a := q1 + q2) (b := q3) (c := natAbsDiff execPrice markPrice) hS
    have hMono := mulDivCeilNat_mono_left (c := natAbsDiff execPrice markPrice) (d := POS_SCALE.toNat) hSum
    omega

/-! ===========================================================================
    SECTION 2: CHAIN ACCOUNT KIND PREDICATES & TOTAL BYTE READERS
    =========================================================================== -/

/-- 4-byte account discriminator magic at offset 0 of a persistent `ChainAcct`. -/
def acctMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0

def isLiveDexAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = DexOff.size.toNat ∧ acctMagic a = MAGIC_DEX

def isLiveMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET

def isLivePflAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧ acctMagic a = MAGIC_PORTFOLIO

def isClosedAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ 4 ≤ a.data.size ∧ acctMagic a = MAGIC_CLOSED

theorem isLiveDexAcct_not_mkt {progId : Pubkey} {a : ChainAcct} (h : isLiveDexAcct progId a) :
    ¬ isLiveMktAcct progId a := fun hm => absurd (h.2.2.symm.trans hm.2.2) (by decide)
theorem isLiveDexAcct_not_pfl {progId : Pubkey} {a : ChainAcct} (h : isLiveDexAcct progId a) :
    ¬ isLivePflAcct progId a := fun hp => absurd (h.2.2.symm.trans hp.2.2) (by decide)
theorem isLiveDexAcct_not_closed {progId : Pubkey} {a : ChainAcct} (h : isLiveDexAcct progId a) :
    ¬ isClosedAcct progId a := fun hc => absurd (h.2.2.symm.trans hc.2.2) (by decide)
theorem isLiveMktAcct_not_dex {progId : Pubkey} {a : ChainAcct} (h : isLiveMktAcct progId a) :
    ¬ isLiveDexAcct progId a := fun hd => isLiveDexAcct_not_mkt hd h
theorem isLiveMktAcct_not_pfl {progId : Pubkey} {a : ChainAcct} (h : isLiveMktAcct progId a) :
    ¬ isLivePflAcct progId a := fun hp => absurd (h.2.2.symm.trans hp.2.2) (by decide)
theorem isLiveMktAcct_not_closed {progId : Pubkey} {a : ChainAcct} (h : isLiveMktAcct progId a) :
    ¬ isClosedAcct progId a := fun hc => absurd (h.2.2.symm.trans hc.2.2) (by decide)
theorem isLivePflAcct_not_dex {progId : Pubkey} {a : ChainAcct} (h : isLivePflAcct progId a) :
    ¬ isLiveDexAcct progId a := fun hd => isLiveDexAcct_not_pfl hd h
theorem isLivePflAcct_not_mkt {progId : Pubkey} {a : ChainAcct} (h : isLivePflAcct progId a) :
    ¬ isLiveMktAcct progId a := fun hm => isLiveMktAcct_not_pfl hm h
theorem isLivePflAcct_not_closed {progId : Pubkey} {a : ChainAcct} (h : isLivePflAcct progId a) :
    ¬ isClosedAcct progId a := fun hc => absurd (h.2.2.symm.trans hc.2.2) (by decide)

/-! #### 2.1 `Dex` Readers (136 B, 5-Bucket `C + I + R + F + B = V`) -/

def acctDexVersion         (a : ChainAcct) : UInt8  := byteArrayRead       a.data DexOff.version.toNat
def acctDexVaultBump       (a : ChainAcct) : UInt8  := byteArrayRead       a.data DexOff.vaultBump.toNat
def acctDexDecimals        (a : ChainAcct) : UInt8  := byteArrayRead       a.data DexOff.decimals.toNat
def acctDexAllowFreeze     (a : ChainAcct) : UInt8  := byteArrayRead       a.data DexOff.allowFreeze.toNat
def acctDexQuoteMint       (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data DexOff.quoteMint.toNat
def acctDexVaultPda        (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data DexOff.vaultPda.toNat
def acctDexNextMarketId    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.nextMarketId.toNat
def acctDexNextPortfolioId (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.nextPortfolioId.toNat
def acctDexVaultBalance    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.vaultBalance.toNat
def acctDexTotalCapital    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalCapital.toNat
def acctDexTotalInsurance  (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalInsurance.toNat
def acctDexTotalResidual   (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalResidual.toNat
def acctDexTotalRewards    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalRewards.toNat
def acctDexTotalBuffer     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalBuffer.toNat

/-- Sum of the 5 disjoint DEX accounting buckets `C_tot + I_tot + R_tot + F_tot + B_tot` (in exact `Nat`). -/
def acctDexFiveBuckets (a : ChainAcct) : Nat :=
  (acctDexTotalCapital a).toNat + (acctDexTotalInsurance a).toNat +
  (acctDexTotalResidual a).toNat + (acctDexTotalRewards a).toNat +
  (acctDexTotalBuffer a).toNat

def chainDexVaultBalance   (c : Chain) (k : Pubkey) : UInt64 := acctDexVaultBalance   (c.acctOrEmpty k)
def chainDexTotalCapital   (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalCapital   (c.acctOrEmpty k)
def chainDexTotalInsurance (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalInsurance (c.acctOrEmpty k)
def chainDexTotalResidual  (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalResidual  (c.acctOrEmpty k)
def chainDexTotalRewards   (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalRewards   (c.acctOrEmpty k)
def chainDexTotalBuffer    (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalBuffer    (c.acctOrEmpty k)

/-! #### 2.2 `Market` Readers (464 B, Isolated Per-Market Risk, Buffer & Counter Domain) -/

def acctMktStatus          (a : ChainAcct) : UInt8  := byteArrayRead       a.data MktOff.status.toNat
def acctMktMaxFrontBps     (a : ChainAcct) : UInt16 := byteArrayReadU16    a.data MktOff.maxFrontBps.toNat
def acctMktMarketId        (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.marketId.toNat
def acctMktDex             (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.dex.toNat
def acctMktOracleAuth      (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.oracleAuth.toNat
def acctMktMarkPrice       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.markPrice.toNat
def acctMktLastOracleSlot  (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.lastOracleSlot.toNat
def acctMktWindDownSlot    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.windDownSlot.toNat
def acctMktExitWindow      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.exitWindow.toNat
def acctMktMaxStaleness    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.maxStaleness.toNat
def acctMktImBps           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.imBps.toNat
def acctMktMmBps           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.mmBps.toNat
def acctMktLiqFeeBps       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.liqFeeBps.toNat
def acctMktTradeFeeBps     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.tradeFeeBps.toNat
def acctMktMaxMoveBps      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.maxMoveBps.toNat
def acctMktOpenSpreadCapBps (a : ChainAcct) : UInt64 :=
  openExecSpreadCapBps (acctMktMaxMoveBps a) (acctMktImBps a) (acctMktMmBps a)
def acctMktMaxOi           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.maxOi.toNat
def acctMktRealizedPool    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.realizedPool.toNat
def acctMktInsurance       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.insurance.toNat
def acctMktTotalPosPnl     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.totalPosPnl.toNat
def acctMktTotalInsShares  (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.totalInsShares.toNat
def acctMktOiLong          (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.oiLong.toNat
def acctMktOiShort         (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.oiShort.toNat
def acctMktRawBasisLong    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.rawBasisLong.toNat
def acctMktRawBasisShort   (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.rawBasisShort.toNat
def acctMktAdlLong         (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.adlLong.toNat
def acctMktAdlShort        (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.adlShort.toNat
def acctMktKLong           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.kLong.toNat
def acctMktKShort          (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.kShort.toNat
def acctMktResolvedNum     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.resolvedNum.toNat
def acctMktResolvedDen     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.resolvedDen.toNat
def acctMktActiveLegs      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.activeLegs.toNat
def acctMktMinMm           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.minMm.toNat
def acctMktRewardAccrued   (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.rewardAccrued.toNat
def acctMktRewardRecipient (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.rewardRecipient.toNat
def acctMktFundingCfg      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.fundingCfg.toNat
def acctMktPremiumEwma     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.premiumEwma.toNat
def acctMktInsFronted      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.insFronted.toNat
def acctMktInsuranceAuth   (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.insuranceAuth.toNat
def acctMktBuffer          (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.buffer.toNat
def acctMktBufferAuth      (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.bufferAuth.toNat
def acctMktCumFronted      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.cumFronted.toNat
def acctMktCumRepaid       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.cumRepaid.toNat
def acctMktCumBadDebtPaid  (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.cumBadDebtPaid.toNat

def chainMktStatus          (c : Chain) (k : Pubkey) : UInt8  := acctMktStatus          (c.acctOrEmpty k)
def chainMktMaxFrontBps     (c : Chain) (k : Pubkey) : UInt16 := acctMktMaxFrontBps     (c.acctOrEmpty k)
def chainMktMarketId        (c : Chain) (k : Pubkey) : UInt64 := acctMktMarketId        (c.acctOrEmpty k)
def chainMktDex             (c : Chain) (k : Pubkey) : Pubkey := acctMktDex             (c.acctOrEmpty k)
def chainMktOracleAuth      (c : Chain) (k : Pubkey) : Pubkey := acctMktOracleAuth      (c.acctOrEmpty k)
def chainMktMarkPrice       (c : Chain) (k : Pubkey) : UInt64 := acctMktMarkPrice       (c.acctOrEmpty k)
def chainMktLastOracleSlot  (c : Chain) (k : Pubkey) : UInt64 := acctMktLastOracleSlot  (c.acctOrEmpty k)
def chainMktWindDownSlot    (c : Chain) (k : Pubkey) : UInt64 := acctMktWindDownSlot    (c.acctOrEmpty k)
def chainMktExitWindow      (c : Chain) (k : Pubkey) : UInt64 := acctMktExitWindow      (c.acctOrEmpty k)
def chainMktMaxStaleness    (c : Chain) (k : Pubkey) : UInt64 := acctMktMaxStaleness    (c.acctOrEmpty k)
def chainMktImBps           (c : Chain) (k : Pubkey) : UInt64 := acctMktImBps           (c.acctOrEmpty k)
def chainMktMmBps           (c : Chain) (k : Pubkey) : UInt64 := acctMktMmBps           (c.acctOrEmpty k)
def chainMktLiqFeeBps       (c : Chain) (k : Pubkey) : UInt64 := acctMktLiqFeeBps       (c.acctOrEmpty k)
def chainMktTradeFeeBps     (c : Chain) (k : Pubkey) : UInt64 := acctMktTradeFeeBps     (c.acctOrEmpty k)
def chainMktMaxMoveBps      (c : Chain) (k : Pubkey) : UInt64 := acctMktMaxMoveBps      (c.acctOrEmpty k)
def chainMktMaxOi           (c : Chain) (k : Pubkey) : UInt64 := acctMktMaxOi           (c.acctOrEmpty k)
def chainMktRealizedPool    (c : Chain) (k : Pubkey) : UInt64 := acctMktRealizedPool    (c.acctOrEmpty k)
def chainMktInsurance       (c : Chain) (k : Pubkey) : UInt64 := acctMktInsurance       (c.acctOrEmpty k)
def chainMktTotalPosPnl     (c : Chain) (k : Pubkey) : UInt64 := acctMktTotalPosPnl     (c.acctOrEmpty k)
def chainMktTotalInsShares  (c : Chain) (k : Pubkey) : UInt64 := acctMktTotalInsShares  (c.acctOrEmpty k)
def chainMktOiLong          (c : Chain) (k : Pubkey) : UInt64 := acctMktOiLong          (c.acctOrEmpty k)
def chainMktOiShort         (c : Chain) (k : Pubkey) : UInt64 := acctMktOiShort         (c.acctOrEmpty k)
def chainMktRawBasisLong    (c : Chain) (k : Pubkey) : UInt64 := acctMktRawBasisLong    (c.acctOrEmpty k)
def chainMktRawBasisShort   (c : Chain) (k : Pubkey) : UInt64 := acctMktRawBasisShort   (c.acctOrEmpty k)
def chainMktAdlLong         (c : Chain) (k : Pubkey) : UInt64 := acctMktAdlLong         (c.acctOrEmpty k)
def chainMktAdlShort        (c : Chain) (k : Pubkey) : UInt64 := acctMktAdlShort        (c.acctOrEmpty k)
def chainMktKLong           (c : Chain) (k : Pubkey) : UInt64 := acctMktKLong           (c.acctOrEmpty k)
def chainMktKShort          (c : Chain) (k : Pubkey) : UInt64 := acctMktKShort          (c.acctOrEmpty k)
def chainMktResolvedNum     (c : Chain) (k : Pubkey) : UInt64 := acctMktResolvedNum     (c.acctOrEmpty k)
def chainMktResolvedDen     (c : Chain) (k : Pubkey) : UInt64 := acctMktResolvedDen     (c.acctOrEmpty k)
def chainMktActiveLegs      (c : Chain) (k : Pubkey) : UInt64 := acctMktActiveLegs      (c.acctOrEmpty k)
def chainMktMinMm           (c : Chain) (k : Pubkey) : UInt64 := acctMktMinMm           (c.acctOrEmpty k)
def chainMktRewardAccrued   (c : Chain) (k : Pubkey) : UInt64 := acctMktRewardAccrued   (c.acctOrEmpty k)
def chainMktRewardRecipient (c : Chain) (k : Pubkey) : Pubkey := acctMktRewardRecipient (c.acctOrEmpty k)
def chainMktFundingCfg      (c : Chain) (k : Pubkey) : UInt64 := acctMktFundingCfg      (c.acctOrEmpty k)
def chainMktPremiumEwma     (c : Chain) (k : Pubkey) : UInt64 := acctMktPremiumEwma     (c.acctOrEmpty k)
def chainMktInsFronted      (c : Chain) (k : Pubkey) : UInt64 := acctMktInsFronted      (c.acctOrEmpty k)
def chainMktInsuranceAuth   (c : Chain) (k : Pubkey) : Pubkey := acctMktInsuranceAuth   (c.acctOrEmpty k)
def chainMktBuffer          (c : Chain) (k : Pubkey) : UInt64 := acctMktBuffer          (c.acctOrEmpty k)
def chainMktBufferAuth      (c : Chain) (k : Pubkey) : Pubkey := acctMktBufferAuth      (c.acctOrEmpty k)
def chainMktCumFronted      (c : Chain) (k : Pubkey) : UInt64 := acctMktCumFronted      (c.acctOrEmpty k)
def chainMktCumRepaid       (c : Chain) (k : Pubkey) : UInt64 := acctMktCumRepaid       (c.acctOrEmpty k)
def chainMktCumBadDebtPaid  (c : Chain) (k : Pubkey) : UInt64 := acctMktCumBadDebtPaid  (c.acctOrEmpty k)

/-! #### 2.3 `Portfolio` & `Leg` Readers (976 B = 144 B Header + 8 × 104 B Legs) -/

def acctPflLegCount      (a : ChainAcct) : UInt8  := byteArrayRead       a.data PflOff.legCount.toNat
def acctPflPortfolioId   (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.portfolioId.toNat
def acctPflTotalLockedMm (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.totalLockedMm.toNat
def acctPflDex           (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data PflOff.dex.toNat
def acctPflOwner         (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data PflOff.owner.toNat
def acctPflCapital       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.capital.toNat
def acctPflTotalMm       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.totalMm.toNat
def acctPflTotalIm       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.totalIm.toNat
def acctPflMatcherCtx    (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data PflOff.matcherCtx.toNat

/-- Total portfolio collateral `freeCapital + totalLockedMm` (in exact `Nat`). -/
def acctPflTotalCap (a : ChainAcct) : Nat :=
  (acctPflCapital a).toNat + (acctPflTotalLockedMm a).toNat

/-- Byte offset of leg slot `slotIdx` inside a `Portfolio` account's data array. -/
def legOffNat (slotIdx : Nat) : Nat :=
  PflOff.headerSize.toNat + slotIdx * PflOff.legStride.toNat

def acctLegActive          (a : ChainAcct) (i : Nat) : UInt8  := byteArrayRead       a.data (legOffNat i + LegOff.active.toNat)
def acctLegSide            (a : ChainAcct) (i : Nat) : UInt8  := byteArrayRead       a.data (legOffNat i + LegOff.side.toNat)
def acctLegBankruptMark    (a : ChainAcct) (i : Nat) : UInt8  := byteArrayRead       a.data (legOffNat i + LegOff.bankruptMark.toNat)
def acctLegPostOracle      (a : ChainAcct) (i : Nat) : UInt8  := byteArrayRead       a.data (legOffNat i + LegOff.postOracle.toNat)
def acctLegMarketId        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.marketId.toNat)
def acctLegMarket          (a : ChainAcct) (i : Nat) : Pubkey := byteArrayReadPubkey a.data (legOffNat i + LegOff.market.toNat)
def acctLegRawBasis        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.rawBasis.toNat)
def acctLegEntryK          (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.entryK.toNat)
def acctLegPosPnl          (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.posPnl.toNat)
def acctLegCachedMm        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.cachedMm.toNat)
def acctLegCachedIm        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.cachedIm.toNat)
def acctLegLastRefreshSlot (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.lastRefreshSlot.toNat)
def acctLegLockedMm        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.lockedMm.toNat)

def chainPflOwner         (c : Chain) (k : Pubkey) : Pubkey := acctPflOwner         (c.acctOrEmpty k)
def chainPflDex           (c : Chain) (k : Pubkey) : Pubkey := acctPflDex           (c.acctOrEmpty k)
def chainPflCapital       (c : Chain) (k : Pubkey) : UInt64 := acctPflCapital       (c.acctOrEmpty k)
def chainPflTotalLockedMm (c : Chain) (k : Pubkey) : UInt64 := acctPflTotalLockedMm (c.acctOrEmpty k)
def chainPflTotalCap      (c : Chain) (k : Pubkey) : Nat    := acctPflTotalCap      (c.acctOrEmpty k)
def chainPflTotalMm       (c : Chain) (k : Pubkey) : UInt64 := acctPflTotalMm       (c.acctOrEmpty k)
def chainPflTotalIm       (c : Chain) (k : Pubkey) : UInt64 := acctPflTotalIm       (c.acctOrEmpty k)
def chainPflMatcherCtx    (c : Chain) (k : Pubkey) : Pubkey := acctPflMatcherCtx    (c.acctOrEmpty k)

def chainLegActive          (c : Chain) (k : Pubkey) (i : Nat) : UInt8  := acctLegActive          (c.acctOrEmpty k) i
def chainLegMarket          (c : Chain) (k : Pubkey) (i : Nat) : Pubkey := acctLegMarket          (c.acctOrEmpty k) i
def chainLegSide            (c : Chain) (k : Pubkey) (i : Nat) : UInt8  := acctLegSide            (c.acctOrEmpty k) i
def chainLegRawBasis        (c : Chain) (k : Pubkey) (i : Nat) : UInt64 := acctLegRawBasis        (c.acctOrEmpty k) i
def chainLegEntryK          (c : Chain) (k : Pubkey) (i : Nat) : UInt64 := acctLegEntryK          (c.acctOrEmpty k) i
def chainLegPosPnl          (c : Chain) (k : Pubkey) (i : Nat) : UInt64 := acctLegPosPnl          (c.acctOrEmpty k) i
def chainLegLockedMm        (c : Chain) (k : Pubkey) (i : Nat) : UInt64 := acctLegLockedMm        (c.acctOrEmpty k) i

/-- Bit-for-bit equality of all 104 bytes of leg slot `slotIdx` between two `Portfolio` accounts. -/
def legBytesEq (a1 a2 : ChainAcct) (slotIdx : Nat) : Prop :=
  ∀ j : Nat, j < PflOff.legStride.toNat →
    byteArrayRead a1.data (legOffNat slotIdx + j) = byteArrayRead a2.data (legOffNat slotIdx + j)

/-- Bit-for-bit equality of all 8 leg slots between two `Portfolio` accounts. -/
def allLegsBytesEq (a1 a2 : ChainAcct) : Prop :=
  ∀ slotIdx : Nat, slotIdx < MAX_LEGS.toNat → legBytesEq a1 a2 slotIdx

/-- Bit-for-bit equality of all 7 leg slots OTHER than `slotIdx`. -/
def otherLegsBytesEq (a1 a2 : ChainAcct) (slotIdx : Nat) : Prop :=
  ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → legBytesEq a1 a2 j

/-- Bit-for-bit equality of every active leg slot whose `marketId ≠ mid` (Proof B trade isolation). -/
def otherMktIdLegsBytesEq (a1 a2 : ChainAcct) (mid : UInt64) : Prop :=
  ∀ j : Nat, j < MAX_LEGS.toNat →
    acctLegActive a1 j ≠ 0 → acctLegMarketId a1 j ≠ mid → legBytesEq a1 a2 j

theorem legBytesEq_refl (a : ChainAcct) (i : Nat) : legBytesEq a a i :=
  fun _ _ => rfl

theorem legBytesEq_symm {a1 a2 : ChainAcct} {i : Nat} (h : legBytesEq a1 a2 i) :
    legBytesEq a2 a1 i :=
  fun j hj => (h j hj).symm

theorem legBytesEq_trans {a1 a2 a3 : ChainAcct} {i : Nat}
    (h12 : legBytesEq a1 a2 i) (h23 : legBytesEq a2 a3 i) : legBytesEq a1 a3 i :=
  fun j hj => (h12 j hj).trans (h23 j hj)

theorem allLegsBytesEq_refl (a : ChainAcct) : allLegsBytesEq a a :=
  fun i _ => legBytesEq_refl a i

theorem allLegsBytesEq_trans {a1 a2 a3 : ChainAcct}
    (h12 : allLegsBytesEq a1 a2) (h23 : allLegsBytesEq a2 a3) : allLegsBytesEq a1 a3 :=
  fun i hi => legBytesEq_trans (h12 i hi) (h23 i hi)

theorem allLegsBytesEq_implies_other {a1 a2 : ChainAcct} (h : allLegsBytesEq a1 a2) (i : Nat) :
    otherLegsBytesEq a1 a2 i :=
  fun j hj _ => h j hj

/-- Helper: byte-range equality implies `byteArrayReadU16` equality. -/
theorem byteArrayReadU16_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ j : Nat, j < 2 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU16 a off = byteArrayReadU16 b off := by
  unfold byteArrayReadU16
  rw [show off = off + 0 from rfl, h 0 (by decide), h 1 (by decide)]

/-- Helper: byte-range equality implies `byteArrayReadU32` equality. -/
theorem byteArrayReadU32_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ j : Nat, j < 4 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  rw [show off = off + 0 from rfl, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- Helper: byte-range equality implies `byteArrayReadU64` equality. -/
theorem byteArrayReadU64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ j : Nat, j < 8 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  have hLo : byteArrayReadU32 a off = byteArrayReadU32 b off :=
    byteArrayReadU32_eq_of_bytes (fun j hj => h j (by omega))
  have hHi : byteArrayReadU32 a (off + 4) = byteArrayReadU32 b (off + 4) :=
    byteArrayReadU32_eq_of_bytes (fun j hj => by
      rw [Nat.add_assoc]; exact h (4 + j) (by omega))
  rw [hLo, hHi]

/-- Helper: byte-range equality implies `byteArrayReadPubkey` equality. -/
theorem byteArrayReadPubkey_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ j : Nat, j < 32 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  have h0 : byteArrayReadU64 a off = byteArrayReadU64 b off :=
    byteArrayReadU64_eq_of_bytes (fun j hj => h j (by omega))
  have h1 : byteArrayReadU64 a (off + 8) = byteArrayReadU64 b (off + 8) :=
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (8 + j) (by omega))
  have h2 : byteArrayReadU64 a (off + 16) = byteArrayReadU64 b (off + 16) :=
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (16 + j) (by omega))
  have h3 : byteArrayReadU64 a (off + 24) = byteArrayReadU64 b (off + 24) :=
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (24 + j) (by omega))
  rw [h0, h1, h2, h3]

/-- `legBytesEq` preserves every single `Leg` field reader. -/
theorem legBytesEq_preserves_fields {a1 a2 : ChainAcct} {i : Nat} (h : legBytesEq a1 a2 i) :
    acctLegActive a1 i = acctLegActive a2 i ∧
    acctLegSide a1 i = acctLegSide a2 i ∧
    acctLegMarketId a1 i = acctLegMarketId a2 i ∧
    acctLegMarket a1 i = acctLegMarket a2 i ∧
    acctLegRawBasis a1 i = acctLegRawBasis a2 i ∧
    acctLegEntryK a1 i = acctLegEntryK a2 i ∧
    acctLegPosPnl a1 i = acctLegPosPnl a2 i ∧
    acctLegCachedMm a1 i = acctLegCachedMm a2 i ∧
    acctLegCachedIm a1 i = acctLegCachedIm a2 i ∧
    acctLegLockedMm a1 i = acctLegLockedMm a2 i := by
  have hStride : PflOff.legStride.toNat = 104 := rfl
  refine ⟨h 0 (by omega), h 1 (by omega),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (8 + j) (by omega)),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (16 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (48 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (56 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (64 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (72 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (80 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (96 + j) (by omega))⟩

/-- Per-slot locked-MM contribution (`lockedMm` when `active ≠ 0`, `0` otherwise). -/
def pflLegLockedContribution (a : ChainAcct) (j : Nat) : Nat :=
  if acctLegActive a j ≠ 0 then (acctLegLockedMm a j).toNat else 0

/-- Sum of `lockedMm` across all `MAX_LEGS = 8` active leg slots of portfolio `a`. -/
def pflSumLegLockedMm (a : ChainAcct) : Nat :=
  (List.range MAX_LEGS.toNat).foldl (fun acc j => acc + pflLegLockedContribution a j) 0

/-- **Portfolio `totalLockedMm` Sum Exactness (`PflTotalLockedMmExact` — Issue #41)**:
    `acctPflTotalLockedMm a` equals the exact sum of `acctLegLockedMm a j` over all
    active leg slots `j < MAX_LEGS`, proving every active leg's `lockedMm` firewall is
    explicitly backed by `acctPflTotalLockedMm` and `acctPflTotalCap`! -/
def PflTotalLockedMmExact (a : ChainAcct) : Prop :=
  (acctPflTotalLockedMm a).toNat = pflSumLegLockedMm a

theorem pflSumLegLockedMm_eq_sum8 (a : ChainAcct) :
    pflSumLegLockedMm a =
      pflLegLockedContribution a 0 + pflLegLockedContribution a 1 +
      pflLegLockedContribution a 2 + pflLegLockedContribution a 3 +
      pflLegLockedContribution a 4 + pflLegLockedContribution a 5 +
      pflLegLockedContribution a 6 + pflLegLockedContribution a 7 := by
  unfold pflSumLegLockedMm
  rw [show MAX_LEGS.toNat = 8 from rfl]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.append_assoc,
    List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]

/-- Every active leg's `lockedMm` is bounded by `acctPflTotalLockedMm` and `acctPflTotalCap`. -/
theorem pflTotalLockedMmExact_ge_leg {a : ChainAcct} (hEx : PflTotalLockedMmExact a)
    {j : Nat} (hj : j < MAX_LEGS.toNat) (hAct : acctLegActive a j ≠ 0) :
    (acctLegLockedMm a j).toNat ≤ (acctPflTotalLockedMm a).toNat ∧
    (acctLegLockedMm a j).toNat ≤ acctPflTotalCap a := by
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have hSum := hEx.trans (pflSumLegLockedMm_eq_sum8 a)
  have hContrib : pflLegLockedContribution a j = (acctLegLockedMm a j).toNat := by
    unfold pflLegLockedContribution; simp only [ne_eq, hAct, not_false_eq_true, ↓reduceIte]
  have hLe : (acctLegLockedMm a j).toNat ≤ (acctPflTotalLockedMm a).toNat := by
    rw [hSum, ← hContrib]
    rcases Nat.lt_trichotomy j 0 with h0 | rfl | h0
    · omega
    · omega
    · rcases Nat.lt_trichotomy j 1 with h1 | rfl | h1
      · omega
      · omega
      · rcases Nat.lt_trichotomy j 2 with h2 | rfl | h2
        · omega
        · omega
        · rcases Nat.lt_trichotomy j 3 with h3 | rfl | h3
          · omega
          · omega
          · rcases Nat.lt_trichotomy j 4 with h4 | rfl | h4
            · omega
            · omega
            · rcases Nat.lt_trichotomy j 5 with h5 | rfl | h5
              · omega
              · omega
              · rcases Nat.lt_trichotomy j 6 with h6 | rfl | h6
                · omega
                · omega
                · have hj7 : j = 7 := by omega
                  subst hj7; omega
  refine ⟨hLe, Nat.le_trans hLe (Nat.le_add_left _ _)⟩

theorem pflTotalLockedMmExact_of_data_eq {a1 a2 : ChainAcct}
    (hData : a2.data = a1.data) (h1 : PflTotalLockedMmExact a1) : PflTotalLockedMmExact a2 := by
  unfold PflTotalLockedMmExact pflSumLegLockedMm pflLegLockedContribution
    acctPflTotalLockedMm acctLegActive acctLegLockedMm at h1 ⊢
  rw [hData]; exact h1

theorem pflTotalLockedMmExact_of_allLegsBytesEq {a1 a2 : ChainAcct}
    (hLock : acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1)
    (hLegs : allLegsBytesEq a1 a2) (h1 : PflTotalLockedMmExact a1) :
    PflTotalLockedMmExact a2 := by
  have hCon : ∀ j < MAX_LEGS.toNat, pflLegLockedContribution a2 j = pflLegLockedContribution a1 j := by
    intro j hj
    have hF := legBytesEq_preserves_fields (hLegs j hj)
    unfold pflLegLockedContribution
    rw [← hF.1, ← hF.2.2.2.2.2.2.2.2.2]
  have h8 : MAX_LEGS.toNat = 8 := rfl
  unfold PflTotalLockedMmExact at h1 ⊢
  rw [hLock, h1, pflSumLegLockedMm_eq_sum8, pflSumLegLockedMm_eq_sum8,
      hCon 0 (by omega), hCon 1 (by omega), hCon 2 (by omega), hCon 3 (by omega),
      hCon 4 (by omega), hCon 5 (by omega), hCon 6 (by omega), hCon 7 (by omega)]

theorem pflTotalLockedMmExact_of_otherLegsBytesEq {a1 a2 : ChainAcct} {slotIdx : Nat}
    (hSlot : slotIdx < MAX_LEGS.toNat) (hOther : otherLegsBytesEq a1 a2 slotIdx)
    (hDelta : (acctPflTotalLockedMm a2).toNat + pflLegLockedContribution a1 slotIdx =
      (acctPflTotalLockedMm a1).toNat + pflLegLockedContribution a2 slotIdx)
    (h1 : PflTotalLockedMmExact a1) : PflTotalLockedMmExact a2 := by
  have hCon : ∀ j < MAX_LEGS.toNat, j ≠ slotIdx →
      pflLegLockedContribution a2 j = pflLegLockedContribution a1 j := by
    intro j hj hNe
    have hF := legBytesEq_preserves_fields (hOther j hj hNe)
    unfold pflLegLockedContribution
    rw [← hF.1, ← hF.2.2.2.2.2.2.2.2.2]
  have hSum1 := h1.trans (pflSumLegLockedMm_eq_sum8 a1)
  have hSum2 := pflSumLegLockedMm_eq_sum8 a2
  unfold PflTotalLockedMmExact
  rw [hSum2]
  have h8 : MAX_LEGS.toNat = 8 := rfl
  by_cases h0 : 0 = slotIdx
  · subst h0
    rw [hCon 1 (by omega) (by omega), hCon 2 (by omega) (by omega), hCon 3 (by omega) (by omega),
        hCon 4 (by omega) (by omega), hCon 5 (by omega) (by omega), hCon 6 (by omega) (by omega),
        hCon 7 (by omega) (by omega)]; omega
  · by_cases h1' : 1 = slotIdx
    · subst h1'
      rw [hCon 0 (by omega) (by omega), hCon 2 (by omega) (by omega), hCon 3 (by omega) (by omega),
          hCon 4 (by omega) (by omega), hCon 5 (by omega) (by omega), hCon 6 (by omega) (by omega),
          hCon 7 (by omega) (by omega)]; omega
    · by_cases h2 : 2 = slotIdx
      · subst h2
        rw [hCon 0 (by omega) (by omega), hCon 1 (by omega) (by omega), hCon 3 (by omega) (by omega),
            hCon 4 (by omega) (by omega), hCon 5 (by omega) (by omega), hCon 6 (by omega) (by omega),
            hCon 7 (by omega) (by omega)]; omega
      · by_cases h3 : 3 = slotIdx
        · subst h3
          rw [hCon 0 (by omega) (by omega), hCon 1 (by omega) (by omega), hCon 2 (by omega) (by omega),
              hCon 4 (by omega) (by omega), hCon 5 (by omega) (by omega), hCon 6 (by omega) (by omega),
              hCon 7 (by omega) (by omega)]; omega
        · by_cases h4 : 4 = slotIdx
          · subst h4
            rw [hCon 0 (by omega) (by omega), hCon 1 (by omega) (by omega), hCon 2 (by omega) (by omega),
                hCon 3 (by omega) (by omega), hCon 5 (by omega) (by omega), hCon 6 (by omega) (by omega),
                hCon 7 (by omega) (by omega)]; omega
          · by_cases h5 : 5 = slotIdx
            · subst h5
              rw [hCon 0 (by omega) (by omega), hCon 1 (by omega) (by omega), hCon 2 (by omega) (by omega),
                  hCon 3 (by omega) (by omega), hCon 4 (by omega) (by omega), hCon 6 (by omega) (by omega),
                  hCon 7 (by omega) (by omega)]; omega
            · by_cases h6 : 6 = slotIdx
              · subst h6
                rw [hCon 0 (by omega) (by omega), hCon 1 (by omega) (by omega), hCon 2 (by omega) (by omega),
                    hCon 3 (by omega) (by omega), hCon 4 (by omega) (by omega), hCon 5 (by omega) (by omega),
                    hCon 7 (by omega) (by omega)]; omega
              · have h7 : 7 = slotIdx := by omega
                subst h7
                rw [hCon 0 (by omega) (by omega), hCon 1 (by omega) (by omega), hCon 2 (by omega) (by omega),
                    hCon 3 (by omega) (by omega), hCon 4 (by omega) (by omega), hCon 5 (by omega) (by omega),
                    hCon 6 (by omega) (by omega)]; omega

theorem pflTotalLockedMmExact_of_zero {a : ChainAcct}
    (hLock : acctPflTotalLockedMm a = 0)
    (hAllZero : ∀ j < MAX_LEGS.toNat, acctLegActive a j = 0) : PflTotalLockedMmExact a := by
  have hCon : ∀ j < MAX_LEGS.toNat, pflLegLockedContribution a j = 0 := fun j hj => by
    unfold pflLegLockedContribution; simp [hAllZero j hj]
  have h8 : MAX_LEGS.toNat = 8 := rfl
  unfold PflTotalLockedMmExact
  rw [hLock, pflSumLegLockedMm_eq_sum8,
      hCon 0 (by omega), hCon 1 (by omega), hCon 2 (by omega), hCon 3 (by omega),
      hCon 4 (by omega), hCon 5 (by omega), hCon 6 (by omega), hCon 7 (by omega)]
  rfl

/-! ===========================================================================
    SECTION 3: BIRTH-FROZEN BYTE PREDICATES (Z1 IMMUTABILITY)
    =========================================================================== -/

/-- Birth-frozen byte offsets of compact v2 `Dex` (`[0..72)`: `magic`, `version`, `vaultBump`,
    `decimals`, `allowFreeze`, `quoteMint`, `vaultPda`; excludes counters & 5 buckets). -/
def DexBirthFrozenOff (i : Nat) : Prop := i < 72

/-- Birth-frozen byte offsets of compact v2 `Market` (464 B):
    - `[0, 4)`: `magic`
    - `[6, 8)`: `maxFrontBps`
    - `[8, 80)`: `marketId`, `dex`, `oracleAuth`
    - `[104, 120)`: `exitWindow`, `maxStaleness`
    - `[128, 176)`: `imBps`, `mmBps`, `liqFeeBps`, `tradeFeeBps`, `maxMoveBps`, `maxOi`
    - `[296, 304)`: `minMm`
    - `[312, 352)`: `rewardRecipient`, `fundingCfg`
    - `[368, 400)`: `insuranceAuth`
    - `[408, 440)`: `bufferAuth` -/
def MktBirthFrozenOff (i : Nat) : Prop :=
  i < 4 ∨
  (6 ≤ i ∧ i < 8) ∨
  (8 ≤ i ∧ i < 80) ∨
  (104 ≤ i ∧ i < 120) ∨
  (128 ≤ i ∧ i < 176) ∨
  (296 ≤ i ∧ i < 304) ∨
  (312 ≤ i ∧ i < 352) ∨
  (368 ≤ i ∧ i < 400) ∨
  (408 ≤ i ∧ i < 440)

/-- Birth-frozen byte offsets of `Portfolio` (`magic`, `portfolioId`, `dex`, `owner`). -/
def PflBirthFrozenOff (i : Nat) : Prop :=
  i < 4 ∨ (8 ≤ i ∧ i < 16) ∨ (24 ≤ i ∧ i < 88)

theorem dexBirthFrozen_preserves_fields {a1 a2 : ChainAcct}
    (h : ∀ i, DexBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i) :
    acctMagic a2 = acctMagic a1 ∧
    acctDexVersion a2 = acctDexVersion a1 ∧
    acctDexVaultBump a2 = acctDexVaultBump a1 ∧
    acctDexDecimals a2 = acctDexDecimals a1 ∧
    acctDexAllowFreeze a2 = acctDexAllowFreeze a1 ∧
    acctDexQuoteMint a2 = acctDexQuoteMint a1 ∧
    acctDexVaultPda a2 = acctDexVaultPda a1 := by
  refine ⟨byteArrayReadU32_eq_of_bytes (fun j hj => by rw [Nat.zero_add]; exact h j (by unfold DexBirthFrozenOff; omega)),
    h 4 (by unfold DexBirthFrozenOff; omega),
    h 5 (by unfold DexBirthFrozenOff; omega),
    h 6 (by unfold DexBirthFrozenOff; omega),
    h 7 (by unfold DexBirthFrozenOff; omega),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (8 + j) (by unfold DexBirthFrozenOff; omega)),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (40 + j) (by unfold DexBirthFrozenOff; omega))⟩

theorem mktBirthFrozen_preserves_fields {a1 a2 : ChainAcct}
    (h : ∀ i, MktBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i) :
    acctMagic a2 = acctMagic a1 ∧
    acctMktMarketId a2 = acctMktMarketId a1 ∧
    acctMktDex a2 = acctMktDex a1 ∧
    acctMktOracleAuth a2 = acctMktOracleAuth a1 ∧
    acctMktExitWindow a2 = acctMktExitWindow a1 ∧
    acctMktMaxStaleness a2 = acctMktMaxStaleness a1 ∧
    acctMktImBps a2 = acctMktImBps a1 ∧
    acctMktMmBps a2 = acctMktMmBps a1 ∧
    acctMktLiqFeeBps a2 = acctMktLiqFeeBps a1 ∧
    acctMktTradeFeeBps a2 = acctMktTradeFeeBps a1 ∧
    acctMktMaxMoveBps a2 = acctMktMaxMoveBps a1 ∧
    acctMktMaxOi a2 = acctMktMaxOi a1 ∧
    acctMktMinMm a2 = acctMktMinMm a1 ∧
    acctMktRewardRecipient a2 = acctMktRewardRecipient a1 ∧
    acctMktFundingCfg a2 = acctMktFundingCfg a1 ∧
    acctMktMaxFrontBps a2 = acctMktMaxFrontBps a1 ∧
    acctMktInsuranceAuth a2 = acctMktInsuranceAuth a1 ∧
    acctMktBufferAuth a2 = acctMktBufferAuth a1 := by
  refine ⟨byteArrayReadU32_eq_of_bytes (fun j hj => by rw [Nat.zero_add]; exact h j (Or.inl (by omega))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (8 + j) (Or.inr (Or.inr (Or.inl (by omega))))),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (16 + j) (Or.inr (Or.inr (Or.inl (by omega))))),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (48 + j) (Or.inr (Or.inr (Or.inl (by omega))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (104 + j) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (112 + j) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (128 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (136 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (144 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (152 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (160 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (168 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (296 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (312 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (344 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))),
    byteArrayReadU16_eq_of_bytes (fun j hj => h (6 + j) (Or.inr (Or.inl (by omega)))),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (368 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (408 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))⟩

/-! ===========================================================================
    SECTION 4: CORE CHAIN INVARIANTS
    =========================================================================== -/

/-- **5-Bucket Global Solvency & SPL Vault Conservation (`ChainDexConserved`)**:
    - Live `Dex` at `df.dexKey` pinned to `df.quoteMintKey` & `df.vaultPdaKey`,
    - Exact 5-bucket equality `C_tot + I_tot + R_tot + F_tot + B_tot = V`,
    - Initialized SPL Token v1 vault at `df.vaultTokKey` owned by `df.vaultPdaKey` with no delegate,
    - Real SPL vault balance dominates internal liabilities: `V ≤ vaultAcct.splAmount`. -/
def ChainDexConserved (df : DeploymentFacts) (c : Chain) : Prop :=
  df.vaultTokKey = df.vaultPdaKey ∧
  ∃ dAcct vAcct : ChainAcct,
    c.accts df.dexKey = some dAcct ∧
    isLiveDexAcct df.percProgId dAcct ∧
    acctDexQuoteMint dAcct = df.quoteMintKey ∧
    acctDexVaultPda dAcct = df.vaultPdaKey ∧
    acctDexFiveBuckets dAcct = (acctDexVaultBalance dAcct).toNat ∧
    c.accts df.vaultTokKey = some vAcct ∧
    vAcct.isInitSplTokenV1 ∧
    vAcct.splMint = df.quoteMintKey ∧
    vAcct.splOwner = df.vaultPdaKey ∧
    vAcct.splDelegateOpt = 0 ∧
    (acctDexVaultBalance dAcct).toNat ≤ vAcct.splAmount.toNat

/-- **Pro-Rata Derived ADL Invariant (`ChainMktAdlProRataInv`)**:
    For every live market, `oi ≤ rawBasis`, `adl ≤ ADL_ONE`, the exact 1-ULP upper + lower
    derived-ADL bracket on both Long and Short sides:
      `adl * rawBasis ≤ ADL_ONE * oi` and `(0 < rawBasis → ADL_ONE * oi < (adl + 1) * rawBasis)`,
    AND flat-side ADL reset (`rawBasisSide = 0 → adlSide = ADL_ONE`). -/
def ChainMktAdlProRataInv (progId : Pubkey) (a : ChainAcct) : Prop :=
  isLiveMktAcct progId a →
    (acctMktOiLong a).toNat ≤ (acctMktRawBasisLong a).toNat ∧
    (acctMktOiShort a).toNat ≤ (acctMktRawBasisShort a).toNat ∧
    (acctMktAdlLong a).toNat ≤ ADL_ONE.toNat ∧
    (acctMktAdlShort a).toNat ≤ ADL_ONE.toNat ∧
    (acctMktAdlLong a).toNat * (acctMktRawBasisLong a).toNat ≤ ADL_ONE.toNat * (acctMktOiLong a).toNat ∧
    (acctMktAdlShort a).toNat * (acctMktRawBasisShort a).toNat ≤ ADL_ONE.toNat * (acctMktOiShort a).toNat ∧
    (0 < (acctMktRawBasisLong a).toNat →
      ADL_ONE.toNat * (acctMktOiLong a).toNat <
        ((acctMktAdlLong a).toNat + 1) * (acctMktRawBasisLong a).toNat) ∧
    (0 < (acctMktRawBasisShort a).toNat →
      ADL_ONE.toNat * (acctMktOiShort a).toNat <
        ((acctMktAdlShort a).toNat + 1) * (acctMktRawBasisShort a).toNat) ∧
    (acctMktRawBasisLong a = 0 → acctMktAdlLong a = ADL_ONE) ∧
    (acctMktRawBasisShort a = 0 → acctMktAdlShort a = ADL_ONE)

/-- **Item 5 / P4 Exact 1-ULP Derived-ADL Scale Bound (`AdlScaleBound`)**:
    Links `adlLong` / `adlShort` directly to `(oiLong, rawBasisLong)` and `(oiShort, rawBasisShort)`
    chain bytes on a `Market` account:
      - When `rawBasis = 0`: `oi = 0 ∧ adl = ADL_ONE`,
      - When `0 < rawBasis`: `oi ≤ rawBasis ∧ adl * rawBasis ≤ ADL_ONE * oi < (adl + 1) * rawBasis`. -/
def AdlScaleBound (a : ChainAcct) : Prop :=
  let oiL := (acctMktOiLong a).toNat
  let rL  := (acctMktRawBasisLong a).toNat
  let aL  := (acctMktAdlLong a).toNat
  let oiS := (acctMktOiShort a).toNat
  let rS  := (acctMktRawBasisShort a).toNat
  let aS  := (acctMktAdlShort a).toNat
  (rL = 0 → oiL = 0 ∧ aL = ADL_ONE.toNat) ∧
  (0 < rL → oiL ≤ rL ∧ aL * rL ≤ ADL_ONE.toNat * oiL ∧ ADL_ONE.toNat * oiL < (aL + 1) * rL) ∧
  (rS = 0 → oiS = 0 ∧ aS = ADL_ONE.toNat) ∧
  (0 < rS → oiS ≤ rS ∧ aS * rS ≤ ADL_ONE.toNat * oiS ∧ ADL_ONE.toNat * oiS < (aS + 1) * rS)

theorem adlScaleBound_of_inv {progId : Pubkey} {a : ChainAcct}
    (hLive : isLiveMktAcct progId a)
    (hAdl : ChainMktAdlProRataInv progId a) :
    AdlScaleBound a := by
  have ⟨hLeL, hLeS, _, _, hMulL, hMulS, hLoL, hLoS, hFlatL, hFlatS⟩ := hAdl hLive
  refine ⟨fun h0 => ?_, fun hPos => ⟨hLeL, hMulL, hLoL hPos⟩,
          fun h0 => ?_, fun hPos => ⟨hLeS, hMulS, hLoS hPos⟩⟩
  · have hEq0 : acctMktRawBasisLong a = 0 := UInt64.toNat_inj.mp h0
    exact ⟨by omega, by rw [hFlatL hEq0]⟩
  · have hEq0 : acctMktRawBasisShort a = 0 := UInt64.toNat_inj.mp h0
    exact ⟨by omega, by rw [hFlatS hEq0]⟩

/-- Chain-level corollary of `AdlScaleBound`: for any leg with `rawB` on a non-empty Long (resp. Short)
    side of market `m`, the user's on-chain effective quantity `mulDivNat rawB adl ADL_ONE` is
    tightly bracketed BOTH above and below relative to `mulDivNat rawB oi rawSide`. -/
theorem perUser_adl_chain_bounds {m : ChainAcct} (hBnd : AdlScaleBound m) (rawB : Nat) :
    (0 < (acctMktRawBasisLong m).toNat →
      let effL := mulDivNat rawB (acctMktAdlLong m).toNat ADL_ONE.toNat
      let idealL := mulDivNat rawB (acctMktOiLong m).toNat (acctMktRawBasisLong m).toNat
      effL ≤ idealL ∧ idealL ≤ effL + rawB / ADL_ONE.toNat + 1) ∧
    (0 < (acctMktRawBasisShort m).toNat →
      let effS := mulDivNat rawB (acctMktAdlShort m).toNat ADL_ONE.toNat
      let idealS := mulDivNat rawB (acctMktOiShort m).toNat (acctMktRawBasisShort m).toNat
      effS ≤ idealS ∧ idealS ≤ effS + rawB / ADL_ONE.toNat + 1) :=
  ⟨fun hPos => perUser_derivedAdl_effQty_bounds rawB _ _ _ hPos (hBnd.2.1 hPos).2.1 (hBnd.2.1 hPos).2.2,
   fun hPos => perUser_derivedAdl_effQty_bounds rawB _ _ _ hPos (hBnd.2.2.2 hPos).2.1 (hBnd.2.2.2 hPos).2.2⟩

/-- Portfolio leg hygiene invariant: any active leg with `rawBasis = 0` has `side = SIDE_FLAT`.
    Inductive from `InitPortfolio` and preserved by every Percolator instruction. -/
def PflLegsClean (a : ChainAcct) : Prop :=
  ∀ i : Nat, i < MAX_LEGS.toNat →
    acctLegActive a i ≠ 0 → acctLegRawBasis a i = 0 → acctLegSide a i = SIDE_FLAT

/-- Pre-state settlement loss of portfolio `a1`'s leg slot `i` against market `m1`. -/
def acctLegSettleLoss (m1 a1 : ChainAcct) (i : Nat) : Nat :=
  let side := acctLegSide a1 i
  let rawB := (acctLegRawBasis a1 i).toNat
  let entryK := (acctLegEntryK a1 i).toNat
  let kSide := (if side = SIDE_LONG then acctMktKLong m1 else acctMktKShort m1).toNat
  if acctLegActive a1 i ≠ 0 ∧ acctLegMarketId a1 i = acctMktMarketId m1 ∧
     side ≠ SIDE_FLAT ∧ 0 < rawB ∧ kSide < entryK
  then mulDivCeilSatNat rawB (entryK - kSide) (POS_SCALE * K_SCALE).toNat
  else 0

/-- Total pre-state settlement loss across all `MAX_LEGS = 8` leg slots of `a1` on market `m1`. -/
def acctPflMktLossSum (m1 a1 : ChainAcct) : Nat :=
  acctLegSettleLoss m1 a1 0 + acctLegSettleLoss m1 a1 1 +
  acctLegSettleLoss m1 a1 2 + acctLegSettleLoss m1 a1 3 +
  acctLegSettleLoss m1 a1 4 + acctLegSettleLoss m1 a1 5 +
  acctLegSettleLoss m1 a1 6 + acctLegSettleLoss m1 a1 7

/-- Pro-rata effective OI sum bound: for ANY list of leg raw bases `raws` with `∑ r_i ≤ rawSide`,
    the sum of floored effective leg sizes `∑ ⌊r_i * adlSide / ADL_ONE⌋` never exceeds `oiSide`. -/
theorem adlProRata_effOi_sum_le (raws : List Nat) (oiSide rawSide adlSide : Nat)
    (hAdlMul : adlSide * rawSide ≤ ADL_ONE.toNat * oiSide)
    (hSum : listSum raws ≤ rawSide) :
    listSum (raws.map (fun r => mulDivNat r adlSide ADL_ONE.toNat)) ≤ oiSide := by
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  suffices h : listSum (raws.map (fun r => mulDivNat r adlSide ADL_ONE.toNat)) * ADL_ONE.toNat ≤
      listSum raws * adlSide by
    have hBound : listSum raws * adlSide ≤ oiSide * ADL_ONE.toNat := by
      calc listSum raws * adlSide
          ≤ rawSide * adlSide := Nat.mul_le_mul_right adlSide hSum
        _ = adlSide * rawSide := Nat.mul_comm rawSide adlSide
        _ ≤ ADL_ONE.toNat * oiSide := hAdlMul
        _ = oiSide * ADL_ONE.toNat := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h hBound) hOnePos
  clear hAdlMul hSum
  induction raws with
  | nil => simp [listSum]
  | cons r rest ih =>
    simp only [List.map_cons, listSum, Nat.add_mul]
    exact Nat.add_le_add (mulDivNat_mul_le r adlSide ADL_ONE.toNat) ih

/-- **Market Max-Fronting Configuration Validity (`ChainMktMaxFrontValid`)**:
    For every live market, `maxFrontBps ≤ BPS_DEN` and whenever `maxFrontBps = 0`
    (fronting disabled), `insFronted = 0`. -/
def ChainMktMaxFrontValid (progId : Pubkey) (a : ChainAcct) : Prop :=
  isLiveMktAcct progId a →
    (acctMktMaxFrontBps a).toNat ≤ BPS_DEN.toNat ∧
    (acctMktMaxFrontBps a = 0 → acctMktInsFronted a = 0)

/-- **Pot Mutex Invariant (`ChainMktPotMutex` — Refactor #3 / Gap 7)**:
    `realizedPool` and `insFronted` are NEVER both nonzero on any live market:
    fronting drains `realizedPool` to `0` before incrementing `insFronted`, and
    loser repayments drain `insFronted` to `0` before a single atom enters `realizedPool`. -/
def ChainMktPotMutex (progId : Pubkey) (a : ChainAcct) : Prop :=
  isLiveMktAcct progId a →
    acctMktRealizedPool a = 0 ∨ acctMktInsFronted a = 0

/-- 1-line helper for `ChainMktPotMutex` preservation when `realizedPool` and `insFronted` are unchanged. -/
theorem chainMktPotMutex_of_unchanged {progId : Pubkey} {a1 a2 : ChainAcct}
    (hLive1 : isLiveMktAcct progId a1)
    (hR : acctMktRealizedPool a2 = acctMktRealizedPool a1)
    (hF : acctMktInsFronted a2 = acctMktInsFronted a1) :
    ChainMktPotMutex progId a1 → ChainMktPotMutex progId a2 := fun hInv _ => by
  rw [hR, hF]; exact hInv hLive1

/-- **Fronting Counter Invariant (`ChainMktFrontCounterInv`)**:
    On every active or winding-down market (until `STATUS_RESOLVED` / `STATUS_TOMBSTONED`),
    the exact wrapping `UInt64` counter identity holds unconditionally with ZERO overflow hypotheses:
      `insFronted + cumRepaid = cumFronted` (equivalently `insFronted = cumFronted - cumRepaid`). -/
def ChainMktFrontCounterInv (progId : Pubkey) (a : ChainAcct) : Prop :=
  isLiveMktAcct progId a →
    (acctMktStatus a = STATUS_ACTIVE ∨ acctMktStatus a = STATUS_WINDDOWN) →
    acctMktInsFronted a + acctMktCumRepaid a = acctMktCumFronted a

theorem u64_front_counter_eq_sub {f r c : UInt64} (h : f + r = c) : f = c - r := by
  apply UInt64.toBitVec_inj.mp
  have hbv : f.toBitVec + r.toBitVec = c.toBitVec := congrArg UInt64.toBitVec h
  rw [UInt64.toBitVec_sub, ← hbv, BitVec.add_sub_cancel]

theorem u64_front_counter_add {f r c d : UInt64} (h : f + r = c) : (f + d) + r = c + d := by
  apply UInt64.toBitVec_inj.mp
  have hbv : f.toBitVec + r.toBitVec = c.toBitVec := congrArg UInt64.toBitVec h
  simp only [UInt64.toBitVec_add, ← hbv]
  rw [BitVec.add_assoc, BitVec.add_comm d.toBitVec r.toBitVec, ← BitVec.add_assoc]

theorem u64_front_counter_repay {f r c rep : UInt64} (h : f + r = c) : (f - rep) + (r + rep) = c := by
  apply UInt64.toBitVec_inj.mp
  have hbv : f.toBitVec + r.toBitVec = c.toBitVec := congrArg UInt64.toBitVec h
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, ← hbv]
  rw [BitVec.add_comm r.toBitVec rep.toBitVec, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem u64_front_counter_step {f r c rep d : UInt64} (h : f + r = c) :
    ((f - rep) + d) + (r + rep) = c + d :=
  u64_front_counter_add (u64_front_counter_repay h)

theorem chainMktFrontCounterInv_eq_sub {progId : Pubkey} {a : ChainAcct}
    (hInv : ChainMktFrontCounterInv progId a) (hLive : isLiveMktAcct progId a)
    (hSt : acctMktStatus a = STATUS_ACTIVE ∨ acctMktStatus a = STATUS_WINDDOWN) :
    acctMktInsFronted a = acctMktCumFronted a - acctMktCumRepaid a :=
  u64_front_counter_eq_sub (hInv hLive hSt)

/-- 1-line helper for `ChainMktFrontCounterInv` preservation when counters & pre-resolution status are unchanged. -/
theorem chainMktFrontCounterInv_of_unchanged {progId : Pubkey} {a1 a2 : ChainAcct}
    (hLive1 : isLiveMktAcct progId a1)
    (hSt : (acctMktStatus a2 = STATUS_ACTIVE ∨ acctMktStatus a2 = STATUS_WINDDOWN) →
           (acctMktStatus a1 = STATUS_ACTIVE ∨ acctMktStatus a1 = STATUS_WINDDOWN))
    (hF : acctMktInsFronted a2 = acctMktInsFronted a1)
    (hR : acctMktCumRepaid a2 = acctMktCumRepaid a1)
    (hC : acctMktCumFronted a2 = acctMktCumFronted a1) :
    ChainMktFrontCounterInv progId a1 → ChainMktFrontCounterInv progId a2 := fun hInv _ hSt2 => by
  rw [hF, hR, hC]; exact hInv hLive1 (hSt hSt2)

/-- 1-line helper for `ChainMktFrontCounterInv` when post-state is `STATUS_RESOLVED` or `STATUS_TOMBSTONED`. -/
theorem chainMktFrontCounterInv_of_resolved_or_tombstoned {progId : Pubkey} {a2 : ChainAcct}
    (hSt : acctMktStatus a2 = STATUS_RESOLVED ∨ acctMktStatus a2 = STATUS_TOMBSTONED) :
    ChainMktFrontCounterInv progId a2 := fun _ hAct => by
  rcases hSt with hR | hT <;> rcases hAct with hA | hW
  · exact absurd (hR.symm.trans hA) (by decide)
  · exact absurd (hR.symm.trans hW) (by decide)
  · exact absurd (hT.symm.trans hA) (by decide)
  · exact absurd (hT.symm.trans hW) (by decide)

/-- 1-line helper for `ChainMktFrontCounterInv` on fronting (`insFronted += d`, `cumFronted += d`). -/
theorem chainMktFrontCounterInv_front {progId : Pubkey} {a1 a2 : ChainAcct} {d : UInt64}
    (hLive1 : isLiveMktAcct progId a1)
    (hSt : (acctMktStatus a2 = STATUS_ACTIVE ∨ acctMktStatus a2 = STATUS_WINDDOWN) →
           (acctMktStatus a1 = STATUS_ACTIVE ∨ acctMktStatus a1 = STATUS_WINDDOWN))
    (hF : acctMktInsFronted a2 = acctMktInsFronted a1 + d)
    (hR : acctMktCumRepaid a2 = acctMktCumRepaid a1)
    (hC : acctMktCumFronted a2 = acctMktCumFronted a1 + d) :
    ChainMktFrontCounterInv progId a1 → ChainMktFrontCounterInv progId a2 := fun hInv _ hSt2 => by
  rw [hF, hR, hC]; exact u64_front_counter_add (hInv hLive1 (hSt hSt2))

/-- 1-line helper for `ChainMktFrontCounterInv` on repayment (`insFronted -= rep`, `cumRepaid += rep`). -/
theorem chainMktFrontCounterInv_repay {progId : Pubkey} {a1 a2 : ChainAcct} {rep : UInt64}
    (hLive1 : isLiveMktAcct progId a1)
    (hSt : (acctMktStatus a2 = STATUS_ACTIVE ∨ acctMktStatus a2 = STATUS_WINDDOWN) →
           (acctMktStatus a1 = STATUS_ACTIVE ∨ acctMktStatus a1 = STATUS_WINDDOWN))
    (hF : acctMktInsFronted a2 = acctMktInsFronted a1 - rep)
    (hR : acctMktCumRepaid a2 = acctMktCumRepaid a1 + rep)
    (hC : acctMktCumFronted a2 = acctMktCumFronted a1) :
    ChainMktFrontCounterInv progId a1 → ChainMktFrontCounterInv progId a2 := fun hInv _ hSt2 => by
  rw [hF, hR, hC]; exact u64_front_counter_repay (hInv hLive1 (hSt hSt2))

/-- **Core Insurance Custody & Origination-Cap Step Law (`MktInsStepLaw`)**:
    Captures EVERY possible Core transition `(I₁, F₁) → (I₂, F₂)` on a live market `a1 → a2`:
    - Status monotonicity on resolved: `acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED`.
    - Zero fronted on resolved: once resolved from non-resolved (or already `F₁ = 0`), `F₂ = 0`.
    - **Case 1 (No `Op 9` withdrawal)**:
      - If `acctMktStatus a2 ≠ STATUS_RESOLVED`:
        combined `I + F` never drops (`I₁ + F₁ ≤ I₂ + F₂`), AND either `(I₁ ≤ I₂ ∧ F₂ ≤ F₁)`
        (e.g., untouched / deposit / repayment — no spontaneous fronting) OR fronting ran
        (`I₂ + F₂ = I₁ + F₁ ∧ F₂ * BPS_DEN ≤ (I₂ + F₂) * maxFrontBps`).
      - If `acctMktStatus a2 = STATUS_RESOLVED`:
        whenever `acctMktInsuranceAuth a1 ≠ Pubkey.zero` (an authorized custodian exists),
        resolution/dust-sweep NEVER reduces liquid cash `I` (`I₁ ≤ I₂`; only `F` may be swept to `0`).
    - **Case 2 (`Op 9` withdrawal by `insuranceAuth`)**:
      `acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧ F₂ = F₁ ∧ I₂ ≤ I₁`
      (withdraws ONLY up to unencumbered cash `I₁`, leaving `F` untouched!). -/
def MktInsStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let I1 := (acctMktInsurance a1).toNat
    let F1 := (acctMktInsFronted a1).toNat
    let I2 := (acctMktInsurance a2).toNat
    let F2 := (acctMktInsFronted a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED → (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ F1 = 0) → F2 = 0) ∧
    ((acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧
      F2 = F1 ∧ I2 ≤ I1) ∨
     ((acctMktStatus a2 ≠ STATUS_RESOLVED →
        I1 + F1 ≤ I2 + F2 ∧
        ((I1 ≤ I2 ∧ F2 ≤ F1) ∨
          (I2 + F2 = I1 + F1 ∧ F2 * BPS_DEN.toNat ≤ (I2 + F2) * (acctMktMaxFrontBps a1).toNat))) ∧
      (acctMktStatus a2 = STATUS_RESOLVED →
        acctMktInsuranceAuth a1 ≠ Pubkey.zero → I1 ≤ I2)))

/-- 1-line constructor for `MktInsStepLaw` when `(I, F)` and resolved status are unchanged. -/
theorem mktInsStepLaw_of_unchanged {progId : Pubkey} {signers : List Pubkey} {a1 a2 : ChainAcct}
    (hI : acctMktInsurance a2 = acctMktInsurance a1)
    (hF : acctMktInsFronted a2 = acctMktInsFronted a1)
    (hResIff : acctMktStatus a2 = STATUS_RESOLVED ↔ acctMktStatus a1 = STATUS_RESOLVED) :
    MktInsStepLaw progId signers a1 a2 := fun _ _ =>
  ⟨hResIff.mpr,
   fun h2 hDisj => hDisj.elim (fun hNe => absurd (hResIff.mp h2) hNe)
     (fun hF1 => by rw [hF]; exact hF1),
   Or.inr ⟨fun _ => by rw [hI, hF]; exact ⟨Nat.le_refl _, Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩,
           fun _ _ => by rw [hI]; exact Nat.le_refl _⟩⟩

/-- 1-line constructor for `MktInsStepLaw` on insurance deposits (`Op 8`: non-resolved, `I₁ ≤ I₂`, `F₂ = F₁`). -/
theorem mktInsStepLaw_of_deposit {progId : Pubkey} {signers : List Pubkey} {a1 a2 : ChainAcct}
    (hNotRes1 : acctMktStatus a1 ≠ STATUS_RESOLVED)
    (hNotRes2 : acctMktStatus a2 ≠ STATUS_RESOLVED)
    (hI : (acctMktInsurance a1).toNat ≤ (acctMktInsurance a2).toNat)
    (hF : acctMktInsFronted a2 = acctMktInsFronted a1) :
    MktInsStepLaw progId signers a1 a2 := fun _ _ =>
  let hF' : (acctMktInsFronted a2).toNat = (acctMktInsFronted a1).toNat :=
    congrArg UInt64.toNat hF
  ⟨fun h => absurd h hNotRes1, fun h => absurd h hNotRes2,
   Or.inr ⟨fun _ => ⟨by omega, Or.inl ⟨hI, by omega⟩⟩, fun h => absurd h hNotRes2⟩⟩

/-- 1-line constructor for `MktInsStepLaw` on `Op 9` (`WithdrawInsurance`). -/
theorem mktInsStepLaw_of_withdraw {progId : Pubkey} {signers : List Pubkey} {a1 a2 : ChainAcct}
    (hNZ : acctMktInsuranceAuth a1 ≠ Pubkey.zero)
    (hSig : acctMktInsuranceAuth a1 ∈ signers)
    (hF : acctMktInsFronted a2 = acctMktInsFronted a1)
    (hI : (acctMktInsurance a2).toNat ≤ (acctMktInsurance a1).toNat)
    (hSt : acctMktStatus a2 = acctMktStatus a1) :
    MktInsStepLaw progId signers a1 a2 := fun _ _ =>
  ⟨fun h => by rw [hSt]; exact h,
   fun h hDisj => hDisj.elim (fun hNe => absurd (hSt ▸ h) hNe)
     (fun hF1 => hF1.symm ▸ congrArg UInt64.toNat hF),
   Or.inl ⟨hNZ, hSig, by rw [hF], hI⟩⟩

/-- 1-line constructor for `MktInsStepLaw` on non-resolved settlement / fronting steps. -/
theorem mktInsStepLaw_of_settle {progId : Pubkey} {signers : List Pubkey} {a1 a2 : ChainAcct}
    (hNotRes : acctMktStatus a2 ≠ STATUS_RESOLVED)
    (hResMono : acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED)
    (hSum : (acctMktInsurance a2).toNat + (acctMktInsFronted a2).toNat =
            (acctMktInsurance a1).toNat + (acctMktInsFronted a1).toNat)
    (hCap : (acctMktInsurance a1).toNat ≤ (acctMktInsurance a2).toNat ∨
            (acctMktInsFronted a2).toNat * BPS_DEN.toNat ≤
              ((acctMktInsurance a2).toNat + (acctMktInsFronted a2).toNat) *
                (acctMktMaxFrontBps a1).toNat) :
    MktInsStepLaw progId signers a1 a2 := fun _ _ =>
  ⟨hResMono,
   fun hRes => absurd hRes hNotRes,
   Or.inr ⟨fun _ => ⟨by omega, hCap.elim (fun hI => Or.inl ⟨hI, by omega⟩) (fun h => Or.inr ⟨hSum, h⟩)⟩,
           fun hRes => absurd hRes hNotRes⟩⟩

/-- 1-line constructor for `MktInsStepLaw` on `Op 16` (`ResolveMarket`: `status2 = RESOLVED ∧ F₂ = 0`). -/
theorem mktInsStepLaw_of_resolve_zero_f {progId : Pubkey} {signers : List Pubkey} {a1 a2 : ChainAcct}
    (hRes2 : acctMktStatus a2 = STATUS_RESOLVED)
    (hF2 : acctMktInsFronted a2 = 0)
    (hCash : acctMktInsuranceAuth a1 ≠ Pubkey.zero →
             (acctMktInsurance a1).toNat ≤ (acctMktInsurance a2).toNat) :
    MktInsStepLaw progId signers a1 a2 := fun _ _ =>
  ⟨fun _ => hRes2,
   fun _ _ => by rw [hF2, UInt64.toNat_zero],
   Or.inr ⟨fun hNe => absurd hRes2 hNe, fun _ => hCash⟩⟩

/-- 1-line constructor for `MktInsStepLaw` on `Op 17` (`ClaimResolved`: `RESOLVED → RESOLVED`, `F₁ = 0 → F₂ = 0`). -/
theorem mktInsStepLaw_of_resolved_keep_zero_f {progId : Pubkey} {signers : List Pubkey} {a1 a2 : ChainAcct}
    (hRes1 : acctMktStatus a1 = STATUS_RESOLVED)
    (hRes2 : acctMktStatus a2 = STATUS_RESOLVED)
    (hFKeep : (acctMktInsFronted a1).toNat = 0 → (acctMktInsFronted a2).toNat = 0)
    (hCash : acctMktInsuranceAuth a1 ≠ Pubkey.zero →
             (acctMktInsurance a1).toNat ≤ (acctMktInsurance a2).toNat) :
    MktInsStepLaw progId signers a1 a2 := fun _ _ =>
  ⟨fun _ => hRes2,
   fun _ hDisj => Or.elim hDisj (fun hNe => absurd hRes1 hNe) (fun hF1 => hFKeep hF1),
   Or.inr ⟨fun h => absurd hRes2 h, fun _ hAuth => hCash hAuth⟩⟩

/-- Transitive composition of two settlement / fronting sub-steps on the same market
    (used by two-sided `Op 11` and multi-leg `Op 23` baskets!). -/
theorem mktInsStepLaw_settle_trans {I1 F1 Im Fm I2 F2 maxBps : Nat}
    (hSum1 : Im + Fm = I1 + F1) (hSum2 : I2 + F2 = Im + Fm)
    (hStep1 : I1 ≤ Im ∨ Fm * BPS_DEN.toNat ≤ (Im + Fm) * maxBps)
    (hStep2 : Im ≤ I2 ∨ F2 * BPS_DEN.toNat ≤ (I2 + F2) * maxBps) :
    I2 + F2 = I1 + F1 ∧ (I1 ≤ I2 ∨ F2 * BPS_DEN.toNat ≤ (I2 + F2) * maxBps) := by
  refine ⟨hSum2.trans hSum1, ?_⟩
  rcases hStep2 with hI2 | hF2
  · rcases hStep1 with hI1 | hF1
    · exact Or.inl (Nat.le_trans hI1 hI2)
    · right
      have hFLe : F2 ≤ Fm := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right BPS_DEN.toNat hFLe) (by rw [hSum2]; exact hF1)
  · exact Or.inr hF2

/-- Corollary: when `maxFrontBps = 0` and `insuranceAuth ∉ signers`, liquid cash `I` NEVER drops
    (either on any non-resolved step, or on any step whenever `insuranceAuth ≠ Pubkey.zero`)! -/
theorem mktInsStepLaw_maxFrontZero_cash_mono {progId : Pubkey} {signers : List Pubkey} {a1 a2 : ChainAcct}
    (hLaw : MktInsStepLaw progId signers a1 a2)
    (hL1 : isLiveMktAcct progId a1) (hL2 : isLiveMktAcct progId a2)
    (hMax0 : acctMktMaxFrontBps a1 = 0)
    (hNoSig : acctMktInsuranceAuth a1 ∉ signers)
    (hGuard : acctMktStatus a2 ≠ STATUS_RESOLVED ∨ acctMktInsuranceAuth a1 ≠ Pubkey.zero) :
    (acctMktInsurance a1).toNat ≤ (acctMktInsurance a2).toNat := by
  rcases hLaw hL1 hL2 with ⟨_, _, ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩⟩
  · exact absurd hSig hNoSig
  · by_cases hSt : acctMktStatus a2 = STATUS_RESOLVED
    · rcases hGuard with hNe | hAuthNZ
      · exact absurd hSt hNe
      · exact hRes hSt hAuthNZ
    · rcases (hNonRes hSt).2 with ⟨hLe, _⟩ | ⟨hSum, hCap⟩
      · exact hLe
      · have h0 : (0 : UInt16).toNat = 0 := rfl
        have hBps : BPS_DEN.toNat = 10_000 := rfl
        rw [hMax0, h0, hBps, Nat.mul_zero] at hCap
        omega

/-- Active live `Portfolio` owned by `u` under `df.dexKey`. -/
def ChainActivePflOk (df : DeploymentFacts) (u pKey : Pubkey) (c : Chain) : Prop :=
  ∃ a : ChainAcct,
    c.accts pKey = some a ∧
    isLivePflAcct df.percProgId a ∧
    acctPflDex a = df.dexKey ∧
    acctPflOwner a = u

/-- Permanently closed (`MAGIC_CLOSED`) `Portfolio` (or account) at `pKey`. -/
def ChainClosedPflOk (df : DeploymentFacts) (pKey : Pubkey) (c : Chain) : Prop :=
  ∃ a : ChainAcct,
    c.accts pKey = some a ∧
    isClosedAcct df.percProgId a

/-! ===========================================================================
    SECTION 5: UNIFIED SINGLE-PASS `StepEvent` & `ChainStepSummary`
               (SERVES P1, P2, P3, P4, P5, P6, P7, P9, P10, P11, P12!)
    =========================================================================== -/

/-- **P1 / P3 Byte-Linked Per-Leg Settlement Record (`SettleRecord`)**:
    Captures pre-state leg & market identity (`pflKey`, `mktKey`, `slotIdx`, `side`), exact
    `k`-move loss/gain formulas matching `Program.settleAndRefreshLeg`, and the per-leg `lockedMm`
    firewall inequality `shortfall ≤ loss - posPnl - lockedMm` (shared `freeCap` disappears
    completely, yielding true cross-market isolation P1 without `hNoMktB`!). -/
structure SettleRecord where
  pflKey    : Pubkey
  mktKey    : Pubkey
  slotIdx   : Nat
  side      : UInt8
  rawB      : Nat
  entryK    : Nat
  kSide     : Nat
  posPnl    : Nat
  freeCap   : Nat
  lockedMm  : Nat
  loss      : Nat
  gain      : Nat
  shortfall : Nat
  deriving DecidableEq, Repr

/-- Validity of a `SettleRecord`: exact `Program.settleAndRefreshLeg` `loss` formula,
    saturated `gain` upper bound, and per-leg `freeCap` + `lockedMm` firewall shortfall upper bound. -/
def SettleRecord.valid (r : SettleRecord) : Prop :=
  r.loss = (if r.side ≠ SIDE_FLAT ∧ 0 < r.rawB ∧ r.kSide < r.entryK
    then mulDivCeilSatNat r.rawB (r.entryK - r.kSide) (POS_SCALE * K_SCALE).toNat else 0) ∧
  r.gain ≤ (if r.side ≠ SIDE_FLAT ∧ 0 < r.rawB ∧ r.entryK < r.kSide
    then mulDivSatNat r.rawB (r.kSide - r.entryK) (POS_SCALE * K_SCALE).toNat else 0) ∧
  r.shortfall ≤ r.loss - r.posPnl - r.freeCap - r.lockedMm

theorem SettleRecord.shortfall_le_lockedMm {r : SettleRecord} (hv : r.valid) :
    r.shortfall ≤ r.loss - r.posPnl - r.lockedMm := by
  have := hv.2.2; omega

/-- **Item 1 Byte Linkage (`SettleRecord.linkedToChain`)**:
    Ties EVERY witness field of `SettleRecord` directly to pre-state chain bytes (`c1.accts`)
    of live `Portfolio` at `r.pflKey` (slot `r.slotIdx`) and live `Market` at `r.mktKey`.
    Note: `kLong`/`kShort` are strictly read-only in all settlement instructions (mutated ONLY
    by `CreateMarket` and `UpdateOracle`), so `r.kSide` equals `c1`'s `m1` byte value! -/
def SettleRecord.linkedToChain (progId : Pubkey) (c1 : Chain) (r : SettleRecord) : Prop :=
  r.slotIdx < MAX_LEGS.toNat ∧
  ∃ p1 m1,
    c1.accts r.pflKey = some p1 ∧
    c1.accts r.mktKey = some m1 ∧
    isLivePflAcct progId p1 ∧
    isLiveMktAcct progId m1 ∧
    acctLegActive p1 r.slotIdx ≠ 0 ∧
    acctLegMarket p1 r.slotIdx = r.mktKey ∧
    r.side = acctLegSide p1 r.slotIdx ∧
    r.rawB = (acctLegRawBasis p1 r.slotIdx).toNat ∧
    r.entryK = (acctLegEntryK p1 r.slotIdx).toNat ∧
    r.posPnl = (acctLegPosPnl p1 r.slotIdx).toNat ∧
    r.freeCap = (acctPflCapital p1).toNat ∧
    r.lockedMm = (acctLegLockedMm p1 r.slotIdx).toNat ∧
    r.kSide = (if r.side = SIDE_LONG then acctMktKLong m1 else acctMktKShort m1).toNat

/-- Zero (no-loss, no-gain) `SettleRecord` for flat or untouched legs. -/
def SettleRecord.zero (pflKey mktKey : Pubkey) (slotIdx : Nat) (side : UInt8)
    (rawB entryK kSide posPnl freeCap lockedMm : Nat) : SettleRecord :=
  ⟨pflKey, mktKey, slotIdx, side, rawB, entryK, kSide, posPnl, freeCap, lockedMm,
   if side ≠ SIDE_FLAT ∧ 0 < rawB ∧ kSide < entryK
     then mulDivCeilSatNat rawB (entryK - kSide) (POS_SCALE * K_SCALE).toNat else 0,
   0, 0⟩

theorem SettleRecord.zero_valid (pflKey mktKey : Pubkey) (slotIdx : Nat) (side : UInt8)
    (rawB entryK kSide posPnl freeCap lockedMm : Nat) :
    (SettleRecord.zero pflKey mktKey slotIdx side rawB entryK kSide posPnl freeCap lockedMm).valid := by
  unfold SettleRecord.valid SettleRecord.zero
  exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩

theorem SettleRecord.loss_le_absDiff {r : SettleRecord} (hv : r.valid) :
    r.loss ≤ mulDivCeilSatNat r.rawB (natAbsDiff r.kSide r.entryK) (POS_SCALE * K_SCALE).toNat := by
  rw [hv.1]
  split
  · next h =>
    have hDiff : natAbsDiff r.kSide r.entryK = r.entryK - r.kSide := by
      unfold natAbsDiff; split <;> omega
    rw [hDiff]; exact Nat.le_refl _
  · exact Nat.zero_le _

theorem SettleRecord.gain_le_absDiff {r : SettleRecord} (hv : r.valid) :
    r.gain ≤ mulDivSatNat r.rawB (natAbsDiff r.kSide r.entryK) (POS_SCALE * K_SCALE).toNat := by
  refine Nat.le_trans hv.2.1 ?_
  split
  · next h =>
    have hDiff : natAbsDiff r.kSide r.entryK = r.kSide - r.entryK := by
      unfold natAbsDiff; split <;> omega
    rw [hDiff]; exact Nat.le_refl _
  · exact Nat.zero_le _

/-- **Item 1 Oracle Mark-Price & `k`-Accumulator Clamp (`OracleMarkClamped`)**:
    For every non-empty live market (`oiLong ≠ 0 ∨ oiShort ≠ 0 ∨ rawBasisLong ≠ 0 ∨ rawBasisShort ≠ 0`)
    satisfying `ChainMktAdlProRataInv`, any single chain step `c₁ → c₂` bounds `|ΔmarkPrice|`
    by `maxMove := mulDivNat markPrice₁ (effOracleMaxMoveBps lastSlot₁ c₁.slot maxMoveBps) BPS_DEN`,
    and `|ΔkLong|`, `|ΔkShort|` by `maxMove * K_SCALE` (matching `K_SCALE = 10_000` in `applySidePay`),
    and whenever `markPrice`, `kLong`, or `kShort` changes, `lastOracleSlot` strictly advances to `c₁.slot`
    (1-update-per-slot rate limit). -/
def OracleMarkClamped (progId : Pubkey) (c1 c2 : Chain) : Prop :=
  ∀ mKey m1 m2,
    c1.accts mKey = some m1 → c2.accts mKey = some m2 →
    isLiveMktAcct progId m1 → isLiveMktAcct progId m2 →
    ChainMktAdlProRataInv progId m1 →
    (acctMktOiLong m1 ≠ 0 ∨ acctMktOiShort m1 ≠ 0 ∨
     acctMktRawBasisLong m1 ≠ 0 ∨ acctMktRawBasisShort m1 ≠ 0) →
    let effBps := effOracleMaxMoveBps (acctMktLastOracleSlot m1).toNat c1.slot.toNat (acctMktMaxMoveBps m1).toNat
    let maxMove := mulDivNat (acctMktMarkPrice m1).toNat effBps BPS_DEN.toNat
    natAbsDiff (acctMktMarkPrice m2).toNat (acctMktMarkPrice m1).toNat ≤ maxMove ∧
    natAbsDiff (acctMktKLong m2).toNat (acctMktKLong m1).toNat ≤ maxMove * K_SCALE.toNat ∧
    natAbsDiff (acctMktKShort m2).toNat (acctMktKShort m1).toNat ≤ maxMove * K_SCALE.toNat ∧
    ((acctMktMarkPrice m2 ≠ acctMktMarkPrice m1 ∨
      acctMktKLong m2 ≠ acctMktKLong m1 ∨
      acctMktKShort m2 ≠ acctMktKShort m1) →
      (acctMktLastOracleSlot m1).toNat < (acctMktLastOracleSlot m2).toNat ∧
      acctMktLastOracleSlot m2 = c1.slot)

theorem oracleMarkClamped_of_unchanged {progId : Pubkey} {c1 c2 : Chain}
    (hUnch : ∀ mKey m1 m2, c1.accts mKey = some m1 → c2.accts mKey = some m2 →
      isLiveMktAcct progId m1 → isLiveMktAcct progId m2 →
      acctMktMarkPrice m2 = acctMktMarkPrice m1 ∧
      acctMktKLong m2 = acctMktKLong m1 ∧
      acctMktKShort m2 = acctMktKShort m1) :
    OracleMarkClamped progId c1 c2 := fun mKey m1 m2 h1 h2 hL1 hL2 _ _ => by
  have ⟨hP, hKL, hKS⟩ := hUnch mKey m1 m2 h1 h2 hL1 hL2
  refine ⟨by rw [hP, natAbsDiff_self]; exact Nat.zero_le _,
          by rw [hKL, natAbsDiff_self]; exact Nat.zero_le _,
          by rw [hKS, natAbsDiff_self]; exact Nat.zero_le _,
          fun hNe => ?_⟩
  rcases hNe with h | h | h
  · exact absurd hP h
  · exact absurd hKL h
  · exact absurd hKS h

/-- **P4 Whole-Trace Market Value-Conservation Event (`MktValueEvent`)**:
    Pure-`Nat` value identity (ZERO `Int` casts!) including the bad-debt buffer charge `bufCharge`:
      `haircut + frontWriteOff + P⁺₂ + R₁ + F₂ + loss + bufCharge = P⁺₁ + R₂ + F₁ + dust + gain + shortfall`
    with `bufCharge ≤ shortfall`, **S1(a)** (`adlTriggered = true → 0 < shortfall`),
    and **Item 5** (`AdlScaleBound`)! -/
structure MktValueEvent where
  mktKey        : Pubkey
  gain          : Nat
  loss          : Nat
  shortfall     : Nat
  haircut       : Nat
  dust          : Nat
  adlTriggered  : Bool
  effRemoved    : Nat
  frontWriteOff : Nat := 0
  bufCharge     : Nat := 0
  deriving DecidableEq, Repr

/-- Zero (no-op) market value event for an untouched or pure-oracle market. -/
def MktValueEvent.zero (mktKey : Pubkey) : MktValueEvent :=
  ⟨mktKey, 0, 0, 0, 0, 0, false, 0, 0, 0⟩

/-- Sequential composition of two value events on the same market. -/
def MktValueEvent.compose (e1 e2 : MktValueEvent) : MktValueEvent :=
  ⟨e1.mktKey,
   e1.gain + e2.gain,
   e1.loss + e2.loss,
   e1.shortfall + e2.shortfall,
   e1.haircut + e2.haircut,
   e1.dust + e2.dust,
   e1.adlTriggered || e2.adlTriggered,
   e1.effRemoved + e2.effRemoved,
   e1.frontWriteOff + e2.frontWriteOff,
   e1.bufCharge + e2.bufCharge⟩

/-- Validity of `MktValueEvent` between pre/post market accounts `a₁ → a₂`:
    1. S1(a): `adlTriggered = true → 0 < shortfall`,
    2. Buffer charge bound: `bufCharge ≤ shortfall`,
    3. P4 pure-`Nat` value conservation identity (with buffer charge `bufCharge`),
    4. Item 5 `AdlScaleBound` preservation AND unconditional post-state 1-ULP bracket whenever
       `adlLong` or `adlShort` changes,
    5. `NoNonBankruptcyAdlDilution`: when `shortfall = 0` and `AdlScaleBound a1`, neither
       `adlLong` nor `adlShort` ever decreases (`adl₁ ≤ adl₂`). -/
def MktValueEvent.valid (e : MktValueEvent) (a1 a2 : ChainAcct) : Prop :=
  (e.adlTriggered = true → 0 < e.shortfall) ∧
  e.bufCharge ≤ e.shortfall ∧
  e.haircut + e.frontWriteOff + (acctMktTotalPosPnl a2).toNat + (acctMktRealizedPool a1).toNat +
    (acctMktInsFronted a2).toNat + e.loss + e.bufCharge =
    (acctMktTotalPosPnl a1).toNat + (acctMktRealizedPool a2).toNat +
      (acctMktInsFronted a1).toNat + e.dust + e.gain + e.shortfall ∧
  (AdlScaleBound a1 → AdlScaleBound a2) ∧
  ((acctMktAdlLong a2 ≠ acctMktAdlLong a1 ∨ acctMktAdlShort a2 ≠ acctMktAdlShort a1) →
    AdlScaleBound a2) ∧
  (e.shortfall = 0 → AdlScaleBound a1 →
    (acctMktAdlLong a1).toNat ≤ (acctMktAdlLong a2).toNat ∧
    (acctMktAdlShort a1).toNat ≤ (acctMktAdlShort a2).toNat) ∧
  (acctMktStatus a1 = STATUS_WINDDOWN →
    (acctMktStatus a2 = STATUS_WINDDOWN ∨ acctMktStatus a2 = STATUS_RESOLVED) ∧
    e.adlTriggered = false) ∧
  (acctMktStatus a1 = STATUS_RESOLVED →
    acctMktStatus a2 = STATUS_RESOLVED ∧ e.adlTriggered = false)

theorem MktValueEvent.zero_valid (mktKey : Pubkey) (a : ChainAcct) :
    (MktValueEvent.zero mktKey).valid a a := by
  unfold MktValueEvent.valid MktValueEvent.zero
  dsimp only
  refine ⟨(fun h => by cases h), Nat.le_refl _, by omega, fun h => h, fun h => ?_,
    fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩,
    fun hW => ⟨Or.inl hW, rfl⟩, fun hR => ⟨hR, rfl⟩⟩
  rcases h with hL | hS
  · exact absurd rfl hL
  · exact absurd rfl hS

theorem MktValueEvent.compose_valid {e1 e2 : MktValueEvent} {a1 a2 a3 : ChainAcct}
    (h1 : e1.valid a1 a2) (h2 : e2.valid a2 a3) :
    (e1.compose e2).valid a1 a3 := by
  unfold MktValueEvent.valid MktValueEvent.compose at *
  dsimp only at *
  rcases h1 with ⟨hAdl1, hBuf1, hEq1, hPres1, hChg1, hMono1, hWd1, hRes1⟩
  rcases h2 with ⟨hAdl2, hBuf2, hEq2, hPres2, hChg2, hMono2, hWd2, hRes2⟩
  refine ⟨fun hOr => ?_, Nat.add_le_add hBuf1 hBuf2, by omega, fun hB => hPres2 (hPres1 hB),
    fun hNe => ?_, fun hSf0 hB1 => ?_, fun hW1 => ?_, fun hR1 => ?_⟩
  · rw [Bool.or_eq_true] at hOr
    rcases hOr with h | h
    · have := hAdl1 h; omega
    · have := hAdl2 h; omega
  · by_cases h23 : acctMktAdlLong a3 ≠ acctMktAdlLong a2 ∨ acctMktAdlShort a3 ≠ acctMktAdlShort a2
    · exact hChg2 h23
    · have hL : acctMktAdlLong a3 = acctMktAdlLong a2 :=
        Classical.byContradiction fun h => h23 (Or.inl h)
      have hS : acctMktAdlShort a3 = acctMktAdlShort a2 :=
        Classical.byContradiction fun h => h23 (Or.inr h)
      rw [hL, hS] at hNe
      exact hPres2 (hChg1 hNe)
  · have hSf1 : e1.shortfall = 0 := by omega
    have hSf2 : e2.shortfall = 0 := by omega
    have ⟨hL1, hS1⟩ := hMono1 hSf1 hB1
    have ⟨hL2, hS2⟩ := hMono2 hSf2 (hPres1 hB1)
    exact ⟨Nat.le_trans hL1 hL2, Nat.le_trans hS1 hS2⟩
  · rcases hWd1 hW1 with ⟨hW2 | hR2, hA1⟩
    · rcases hWd2 hW2 with ⟨hSt3, hA2⟩
      exact ⟨hSt3, by simp [hA1, hA2]⟩
    · rcases hRes2 hR2 with ⟨hR3, hA2⟩
      exact ⟨Or.inr hR3, by simp [hA1, hA2]⟩
  · rcases hRes1 hR1 with ⟨hR2, hA1⟩
    rcases hRes2 hR2 with ⟨hR3, hA2⟩
    exact ⟨hR3, by simp [hA1, hA2]⟩

/-- **Core Bad-Debt Buffer Step Law (`MktBufferStepLaw`)**:
    Captures EVERY possible Core transition on a live market's bad-debt buffer `B₁ → B₂`:
    1. `bufferAuth` is birth-frozen (`acctMktBufferAuth a2 = acctMktBufferAuth a1`).
    2. Whenever `buffer` decreases (`B₂ < B₁`), ONE of three exhaustive cases holds:
       - **Case 1 (`Op 25 WithdrawBuffer`)**: `bufferAuth ≠ 0 ∧ bufferAuth ∈ signers`,
       - **Case 2 (`ResolveMarket` / `ClaimResolved` orphan sweep)**:
         `status₂ = STATUS_RESOLVED ∧ bufferAuth = 0`,
       - **Case 3 (Bad-debt charge on own market leg)**:
         there is a byte-linked settlement record `r ∈ settleRecords` on `mKey` (`r.mktKey = mKey`)
         such that `B₁ - B₂ = min r.shortfall B₁`, AND whenever the charge empties the buffer
         (`B₂ = 0`), the market immediately enters `STATUS_WINDDOWN` (`status₂ = STATUS_WINDDOWN`). -/
def MktBufferStepLaw (progId : Pubkey) (signers : List Pubkey)
    (settleRecords : List SettleRecord) (mKey : Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    acctMktBufferAuth a2 = acctMktBufferAuth a1 ∧
    (∀ r ∈ settleRecords, r.mktKey = mKey → 0 < r.shortfall →
      (acctMktBuffer a1).toNat - (acctMktBuffer a2).toNat =
        min r.shortfall (acctMktBuffer a1).toNat ∧
      (acctMktBuffer a2 = 0 → acctMktStatus a2 = STATUS_WINDDOWN)) ∧
    ((acctMktBuffer a2).toNat < (acctMktBuffer a1).toNat →
      (acctMktBufferAuth a1 ≠ Pubkey.zero ∧ acctMktBufferAuth a1 ∈ signers) ∨
      (acctMktStatus a2 = STATUS_RESOLVED ∧ acctMktBufferAuth a1 = Pubkey.zero) ∨
      (∃ r ∈ settleRecords,
        r.mktKey = mKey ∧
        (acctMktBuffer a1).toNat - (acctMktBuffer a2).toNat =
          min r.shortfall (acctMktBuffer a1).toNat ∧
        (acctMktBuffer a2 = 0 → acctMktStatus a2 = STATUS_WINDDOWN)))

/-- 1-line constructor for `MktBufferStepLaw` when `buffer` does not decrease (untouched or `Op 24 DepositBuffer`). -/
theorem mktBufferStepLaw_of_nondec {progId : Pubkey} {signers : List Pubkey}
    {rs : List SettleRecord} {mKey : Pubkey} {a1 a2 : ChainAcct}
    (hAuth : acctMktBufferAuth a2 = acctMktBufferAuth a1)
    (hGe : (acctMktBuffer a1).toNat ≤ (acctMktBuffer a2).toNat)
    (hNoSf : ∀ r ∈ rs, r.mktKey = mKey → r.shortfall = 0 := by intro _ h; cases h) :
    MktBufferStepLaw progId signers rs mKey a1 a2 := fun _ _ =>
  ⟨hAuth, fun r hr hm hPos => absurd (hNoSf r hr hm) (by omega), fun hLt => absurd hLt (Nat.not_lt.mpr hGe)⟩

/-- 1-line constructor for `MktBufferStepLaw` when `bufferAuth` and `buffer` are unchanged. -/
theorem mktBufferStepLaw_of_unchanged {progId : Pubkey} {signers : List Pubkey}
    {rs : List SettleRecord} {mKey : Pubkey} {a1 a2 : ChainAcct}
    (hAuth : acctMktBufferAuth a2 = acctMktBufferAuth a1)
    (hBuf : acctMktBuffer a2 = acctMktBuffer a1)
    (hNoSf : ∀ r ∈ rs, r.mktKey = mKey → r.shortfall = 0 := by intro _ h; cases h) :
    MktBufferStepLaw progId signers rs mKey a1 a2 :=
  mktBufferStepLaw_of_nondec hAuth (by rw [hBuf]; exact Nat.le_refl _) hNoSf

/-- 1-line constructor for `MktBufferStepLaw` on `Op 25 WithdrawBuffer`. -/
theorem mktBufferStepLaw_of_withdraw {progId : Pubkey} {signers : List Pubkey}
    {rs : List SettleRecord} {mKey : Pubkey} {a1 a2 : ChainAcct}
    (hAuth : acctMktBufferAuth a2 = acctMktBufferAuth a1)
    (hNZ : acctMktBufferAuth a1 ≠ Pubkey.zero)
    (hSig : acctMktBufferAuth a1 ∈ signers)
    (hNoSf : ∀ r ∈ rs, r.mktKey = mKey → r.shortfall = 0 := by intro _ h; cases h) :
    MktBufferStepLaw progId signers rs mKey a1 a2 := fun _ _ =>
  ⟨hAuth, fun r hr hm hPos => absurd (hNoSf r hr hm) (by omega), fun _ => Or.inl ⟨hNZ, hSig⟩⟩

/-- 1-line constructor for `MktBufferStepLaw` on `STATUS_RESOLVED` orphan buffer sweep (`Op 16` / `Op 17`). -/
theorem mktBufferStepLaw_of_resolved_orphan {progId : Pubkey} {signers : List Pubkey}
    {rs : List SettleRecord} {mKey : Pubkey} {a1 a2 : ChainAcct}
    (hAuth : acctMktBufferAuth a2 = acctMktBufferAuth a1)
    (hRes : acctMktStatus a2 = STATUS_RESOLVED)
    (hOrph : (acctMktBuffer a2).toNat < (acctMktBuffer a1).toNat → acctMktBufferAuth a1 = Pubkey.zero)
    (hNoSf : ∀ r ∈ rs, r.mktKey = mKey → r.shortfall = 0 := by intro _ h; cases h) :
    MktBufferStepLaw progId signers rs mKey a1 a2 := fun _ _ =>
  ⟨hAuth, fun r hr hm hPos => absurd (hNoSf r hr hm) (by omega), fun hLt => Or.inr (Or.inl ⟨hRes, hOrph hLt⟩)⟩

/-- 1-line constructor for `MktBufferStepLaw` on a bad-debt buffer charge (`Op 12` / `Op 13`). -/
theorem mktBufferStepLaw_of_charge {progId : Pubkey} {signers : List Pubkey}
    {rs : List SettleRecord} {mKey : Pubkey} {a1 a2 : ChainAcct}
    (hAuth : acctMktBufferAuth a2 = acctMktBufferAuth a1)
    (r : SettleRecord) (hMem : r ∈ rs) (hMkt : r.mktKey = mKey)
    (hOnly : ∀ r' ∈ rs, r'.mktKey = mKey → 0 < r'.shortfall → r' = r)
    (hSub : (acctMktBuffer a1).toNat - (acctMktBuffer a2).toNat =
              min r.shortfall (acctMktBuffer a1).toNat)
    (hDeath : ((acctMktBuffer a2).toNat < (acctMktBuffer a1).toNat ∨ 0 < r.shortfall) →
              acctMktBuffer a2 = 0 → acctMktStatus a2 = STATUS_WINDDOWN) :
    MktBufferStepLaw progId signers rs mKey a1 a2 := fun _ _ =>
  ⟨hAuth, fun r' hr' hm' hPos' => by
     have hEq := hOnly r' hr' hm' hPos'; subst hEq
     exact ⟨hSub, hDeath (Or.inr hPos')⟩,
   fun hLt => Or.inr (Or.inr ⟨r, hMem, hMkt, hSub, hDeath (Or.inl hLt)⟩)⟩

/-- Corollary: if `bufferAuth ∉ signers`, `mKey` is not resolved (or `bufferAuth ≠ 0`), and no
    settlement record on `mKey` has positive shortfall, then `mKey`'s buffer NEVER decreases! -/
theorem mktBufferStepLaw_nondec_of_no_auth_no_sf
    {progId : Pubkey} {signers : List Pubkey} {rs : List SettleRecord} {mKey : Pubkey}
    {a1 a2 : ChainAcct}
    (hLaw : MktBufferStepLaw progId signers rs mKey a1 a2)
    (hL1 : isLiveMktAcct progId a1) (hL2 : isLiveMktAcct progId a2)
    (hNoSig : acctMktBufferAuth a1 ∉ signers)
    (hGuard : acctMktStatus a2 ≠ STATUS_RESOLVED ∨ acctMktBufferAuth a1 ≠ Pubkey.zero)
    (hNoSf : ∀ r ∈ rs, r.mktKey = mKey → r.shortfall = 0) :
    (acctMktBuffer a1).toNat ≤ (acctMktBuffer a2).toNat :=
  Classical.byContradiction fun hNotLe => by
    have hLt : (acctMktBuffer a2).toNat < (acctMktBuffer a1).toNat := Nat.lt_of_not_ge hNotLe
    rcases (hLaw hL1 hL2).2.2 hLt with ⟨_, hSig⟩ | ⟨hRes, hZero⟩ | ⟨r, hMem, hMkt, hSub, _⟩
    · exact hNoSig hSig
    · rcases hGuard with hNe | hNZ
      · exact hNe hRes
      · exact hNZ hZero
    · have hSf0 := hNoSf r hMem hMkt
      rw [hSf0, Nat.zero_min] at hSub
      omega

/-- **P2 Compiled Liquidation Trigger & Fee Spec (`CompiledLiqTriggerAndFee`)**:
    Matches `handleLiquidate` lines 1767–1787 verbatim:
    - trigger: `0 < shortfall ∨ freeCap + legLock + posPnl < legMm`,
    - S1(a): `mode = 1 ∨ 0 < shortfall` (so `mode = 0 → 0 < shortfall`),
    - gradual deficit-scaled fee: `liqFee ≤ maxFee ∧ liqFee ≤ freeCap + legLock`! -/
structure CompiledLiqTriggerAndFee where
  mode      : UInt8
  rawClose  : Nat
  adlSide   : Nat
  markPrice : Nat
  liqFeeBps : Nat
  freeCap   : Nat
  legLock   : Nat
  posPnl    : Nat
  legMm     : Nat
  shortfall : Nat
  liqFee    : Nat
  deriving DecidableEq, Repr

def CompiledLiqTriggerAndFee.valid (l : CompiledLiqTriggerAndFee) : Prop :=
  let eq := l.freeCap + l.legLock + l.posPnl
  let closeEff := mulDivNat l.rawClose l.adlSide ADL_ONE.toNat
  let notional := mulDivCeilNat closeEff l.markPrice POS_SCALE.toNat
  let maxFee := mulDivNat notional l.liqFeeBps BPS_DEN.toNat
  (l.mode = 0 ∨ l.mode = 1) ∧
  (0 < l.shortfall ∨ eq < l.legMm) ∧
  (l.mode = 1 ∨ 0 < l.shortfall) ∧
  (l.mode = 1 → l.shortfall = 0) ∧
  l.liqFee = min maxFee (l.freeCap + l.legLock) ∧
  l.liqFee ≤ maxFee ∧
  l.liqFee ≤ l.freeCap + l.legLock

/-- **Issue #26 Byte Linkage (`CompiledLiqTriggerAndFee.linkedToChain`)**:
    Ties EVERY chain-linked field of `CompiledLiqTriggerAndFee` (`rawClose`, `adlSide`,
    `markPrice`, `liqFeeBps`, `shortfall`, `legMm`, `legLock`, `posPnl`, `freeCap`)
    directly to `rec` and `c1.accts pKey` / `c1.accts mktKey` (matching
    `handleLiquidate` after `settleAndRefreshLeg`). -/
def CompiledLiqTriggerAndFee.linkedToChain (progId : Pubkey) (c1 : Chain)
    (pKey mktKey : Pubkey) (slotIdx : Nat) (rec : SettleRecord)
    (l : CompiledLiqTriggerAndFee) : Prop :=
  slotIdx < MAX_LEGS.toNat ∧
  ∃ p1 m1,
    c1.accts pKey = some p1 ∧
    c1.accts mktKey = some m1 ∧
    isLivePflAcct progId p1 ∧
    isLiveMktAcct progId m1 ∧
    acctLegActive p1 slotIdx ≠ 0 ∧
    acctLegMarket p1 slotIdx = mktKey ∧
    0 < l.rawClose ∧ l.rawClose ≤ (acctLegRawBasis p1 slotIdx).toNat ∧
    (0 < l.shortfall ∨ (l.freeCap = 0 ∧ l.legLock = 0) →
      l.rawClose = (acctLegRawBasis p1 slotIdx).toNat) ∧
    l.adlSide = (if acctLegSide p1 slotIdx = SIDE_LONG then acctMktAdlLong m1 else acctMktAdlShort m1).toNat ∧
    l.markPrice = (acctMktMarkPrice m1).toNat ∧
    l.liqFeeBps = (acctMktLiqFeeBps m1).toNat ∧
    l.shortfall = rec.shortfall ∧
    l.legMm = marginWithFloorActiveNat (acctLegSide p1 slotIdx) (acctLegRawBasis p1 slotIdx).toNat
      (mulDivNat (acctLegRawBasis p1 slotIdx).toNat l.adlSide ADL_ONE.toNat)
      l.markPrice (acctMktMmBps m1).toNat (acctMktMinMm m1).toNat ∧
    l.legLock ≤ l.legMm ∧ (l.legLock = l.legMm ∨ l.freeCap = 0) ∧
    (0 < l.shortfall → l.freeCap = 0 ∧ l.legLock = 0 ∧ l.posPnl = 0) ∧
    l.posPnl ≤ rec.posPnl + rec.gain ∧
    (acctPflCapital p1).toNat + rec.lockedMm ≤ l.freeCap + l.legLock + rec.loss ∧
    l.freeCap + l.legLock + l.posPnl + rec.loss ≤
      (acctPflCapital p1).toNat + rec.lockedMm + rec.posPnl + rec.gain + l.shortfall

/-- Exact net-opening / side-flip predicate on market `m1` for portfolio transition `a1 → a2`
    (faithful to `tradeCore` `mode ∈ {2,3}` and `tradeNettedCore` `mode = 4`):
    true whenever post-state `a2` holds a non-flat leg on `m1.marketId` that was NOT
    solely a strict same-side position reduction from pre-state `a1`. -/
def MktTradeNetOpened (m1 a1 a2 : ChainAcct) : Prop :=
  ∃ j < MAX_LEGS.toNat,
    acctLegActive a2 j ≠ 0 ∧ acctLegMarketId a2 j = acctMktMarketId m1 ∧
    acctLegSide a2 j ≠ SIDE_FLAT ∧
    (∀ slot < MAX_LEGS.toNat,
      acctLegActive a1 slot ≠ 0 → acctLegMarketId a1 slot = acctMktMarketId m1 →
      (∀ k < slot, acctLegActive a1 k ≠ 0 → acctLegMarketId a1 k ≠ acctMktMarketId m1) →
      (j = slot ∨ acctLegActive a1 j = 0 ∨ acctLegMarketId a1 j ≠ acctMktMarketId m1) ∧
      (acctLegSide a1 slot = SIDE_FLAT ∨
       acctLegSide a2 j ≠ acctLegSide a1 slot ∨
       (acctLegRawBasis a1 slot).toNat ≤ (acctLegRawBasis a2 j).toNat))

/-- **M1–M3 Compiled External Matcher Fill Bounds (`MatcherFillBounds`)**:
    Matches `validateMatcherLeg` + `applyExecSpread` verbatim. -/
structure MatcherFillBounds where
  execPrice     : Nat
  fillQty       : Nat
  maxQty        : Nat
  limitPrice    : Nat
  markPrice     : Nat
  openCapBps    : Nat
  takerIsBuying : Bool
  clampSpread   : Bool
  deriving DecidableEq, Repr

def MatcherFillBounds.valid (m : MatcherFillBounds) : Prop :=
  0 < m.execPrice ∧ m.execPrice ≤ MAX_PRICE.toNat ∧
  0 < m.fillQty ∧ m.fillQty ≤ m.maxQty ∧
  (m.limitPrice ≠ 0 →
    (m.takerIsBuying = true → m.execPrice ≤ m.limitPrice) ∧
    (m.takerIsBuying = false → m.limitPrice ≤ m.execPrice)) ∧
  (m.clampSpread = true →
    natAbsDiff m.execPrice m.markPrice ≤ mulDivNat m.markPrice m.openCapBps BPS_DEN.toNat)

/-- **Item 2 Per-Leg External Matcher Trade Record (`MatcherTradeLeg`)**:
    Supports both single-market (`k = 1`) and multi-market basket (`k ∈ [1..8]`)
    `TradeWithMatcher` fills, tying every leg's `fee`, `spreadPaid`, `spreadRecv`,
    `settleLoss`, `markPrice`, and `openCapBps` directly to `c1.accts mktKey`, plus
    mandatory `clampSpread` on `mode = 0 ∨ limitPrice = 0` and net-open spread cap on `mode = 4`. -/
structure MatcherTradeLeg where
  mktKey     : Pubkey
  mode       : UInt8
  bounds     : MatcherFillBounds
  settleLoss : Nat
  fee        : Nat
  spreadPaid : Nat
  spreadRecv : Nat
  deriving DecidableEq, Repr

def MatcherTradeLeg.valid (df : DeploymentFacts) (c1 : Chain) (a1 a2 : ChainAcct) (l : MatcherTradeLeg) : Prop :=
  (l.mode = 0 ∨ l.mode = 1 ∨ l.mode = 4) ∧
  ((l.mode = 0 ∨ l.bounds.limitPrice = 0) → l.bounds.clampSpread = true) ∧
  l.bounds.valid ∧
  ∃ m1, c1.accts l.mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧ acctMktDex m1 = df.dexKey ∧
    l.bounds.markPrice = (acctMktMarkPrice m1).toNat ∧
    l.bounds.openCapBps = (acctMktOpenSpreadCapBps m1).toNat ∧
    (l.mode = 4 → MktTradeNetOpened m1 a1 a2 → l.bounds.execPrice ≠ 0 →
      natAbsDiff l.bounds.execPrice (acctMktMarkPrice m1).toNat ≤
        mulDivNat (acctMktMarkPrice m1).toNat (acctMktOpenSpreadCapBps m1).toNat BPS_DEN.toNat) ∧
    l.fee ≤ maxTradeFeeNat l.mode l.bounds.fillQty (acctMktMarkPrice m1).toNat (acctMktTradeFeeBps m1).toNat ∧
    l.spreadPaid ≤ maxTradeSpreadNat l.mode l.bounds.fillQty l.bounds.execPrice (acctMktMarkPrice m1).toNat ∧
    l.spreadRecv ≤ maxTradeSpreadNat l.mode l.bounds.fillQty l.bounds.execPrice (acctMktMarkPrice m1).toNat ∧
    ((l.mode ≠ 4 ∨ PflLegsClean a1) → l.settleLoss ≤ acctPflMktLossSum m1 a1)

/-- Bit-for-bit equality of every active leg slot whose `marketId` is distinct from every
    market in a `TradeWithMatcher` batch `legs` (Proof B batch-trade isolation). -/
def otherMktIdsLegsBytesEq (c1 : Chain) (a1 a2 : ChainAcct) (legs : List MatcherTradeLeg) : Prop :=
  ∀ j : Nat, j < MAX_LEGS.toNat →
    acctLegActive a1 j ≠ 0 →
    (∀ l ∈ legs, ∀ m1, c1.accts l.mktKey = some m1 → acctLegMarketId a1 j ≠ acctMktMarketId m1) →
    legBytesEq a1 a2 j

/-- **11-Constructor Bounded Per-Portfolio Step Event (`BoundedStepEvent`)**:
    ZERO arbitrary `capDelta : Int` — every capital/leg transition (including trades!) is
    bounded by an explicit, byte-linked, compiled-verified protocol mechanism! -/
inductive BoundedStepEvent where
  | noop
  | deposit (amount : Nat)
  | withdraw (amount : Nat)
  | refreshLeg (mktKey : Pubkey) (slotIdx : Nat) (rec : SettleRecord) (realizedPay : Nat)
  | signedTrade (mktKey : Pubkey) (mode : UInt8) (qty execPrice settleLoss fee spreadPaid spreadRecv : Nat)
  | matcherTrade (matcherCtx matcherProg : Pubkey) (legs : List MatcherTradeLeg) (isTaker : Bool)
  | liquidation (mktKey : Pubkey) (slotIdx : Nat) (rec : SettleRecord) (liq : CompiledLiqTriggerAndFee)
  | clearDeadLeg (mktKey : Pubkey) (slotIdx : Nat) (rec : SettleRecord) (realizedPay : Nat)
  | claimResolved (mktKey : Pubkey) (slotIdx : Nat) (posPnl resNum resDen payout : Nat)
  | closedFlat
  deriving DecidableEq, Repr

/-- **Exact Per-Portfolio Event Validity (`BoundedEventValid`)** over `c₁ → c₂` with `signers`. -/
def BoundedEventValid (df : DeploymentFacts) (u pKey : Pubkey)
    (c1 c2 : Chain) (signers : List Pubkey) (ev : BoundedStepEvent) : Prop :=
  match ev with
  | .noop =>
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctPflCapital a2 = acctPflCapital a1 ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧
      allLegsBytesEq a1 a2
  | .deposit amount =>
    0 < amount ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      (acctPflCapital a2).toNat = (acctPflCapital a1).toNat + amount ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧
      allLegsBytesEq a1 a2
  | .withdraw amount =>
    u ∈ signers ∧ 0 < amount ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      (acctPflCapital a2).toNat + amount = (acctPflCapital a1).toNat ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧
      allLegsBytesEq a1 a2
  | .refreshLeg mktKey slotIdx rec realizedPay =>
    slotIdx < MAX_LEGS.toNat ∧ rec.pflKey = pKey ∧ rec.mktKey = mktKey ∧ rec.slotIdx = slotIdx ∧
    rec.valid ∧ rec.linkedToChain df.percProgId c1 ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      -- P1 firewall bound: totalCap loss bounded by `min(loss, freeCap + legLock)` plus realizedPay
      acctPflTotalCap a1 + realizedPay ≤ acctPflTotalCap a2 + rec.loss ∧
      acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤ acctPflTotalCap a2 ∧
      -- Issue #26: post-state touched leg bytes (live settle / probeBankrupt vs `freeLegIfEmpty`)
      ((acctLegActive a2 slotIdx = 0 ∧
        acctLegSide a1 slotIdx = SIDE_FLAT ∧ acctLegRawBasis a1 slotIdx = 0 ∧
        acctLegSide a2 slotIdx = SIDE_FLAT ∧ acctLegRawBasis a2 slotIdx = 0 ∧
        acctLegPosPnl a2 slotIdx = 0 ∧ acctLegLockedMm a2 slotIdx = 0) ∨
       (acctLegActive a2 slotIdx ≠ 0 ∧
        acctLegMarket a2 slotIdx = mktKey ∧
        acctLegSide a2 slotIdx = acctLegSide a1 slotIdx ∧
        acctLegRawBasis a2 slotIdx = acctLegRawBasis a1 slotIdx ∧
        (acctLegEntryK a2 slotIdx = acctLegEntryK a1 slotIdx ∨
         (acctLegSide a1 slotIdx ≠ SIDE_FLAT ∧ 0 < (acctLegRawBasis a1 slotIdx).toNat ∧
          (acctLegEntryK a2 slotIdx).toNat = rec.kSide)))) ∧
      (PflTotalLockedMmExact a1 → PflTotalLockedMmExact a2)
  | .signedTrade mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv =>
    u ∈ signers ∧ 0 < qty ∧
    (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      ∃ m1, c1.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧ acctMktDex m1 = df.dexKey ∧
        fee ≤ maxTradeFeeNat mode qty (acctMktMarkPrice m1).toNat (acctMktTradeFeeBps m1).toNat ∧
        spreadPaid ≤ maxTradeSpreadNat mode qty execPrice (acctMktMarkPrice m1).toNat ∧
        spreadRecv ≤ maxTradeSpreadNat mode qty execPrice (acctMktMarkPrice m1).toNat ∧
        ((mode = 0 ∨ mode = 2 ∨ mode = 3 ∨ (mode = 4 ∧ MktTradeNetOpened m1 a1 a2)) →
          execPrice ≠ 0 →
          natAbsDiff execPrice (acctMktMarkPrice m1).toNat ≤
            mulDivNat (acctMktMarkPrice m1).toNat (acctMktOpenSpreadCapBps m1).toNat BPS_DEN.toNat) ∧
        ((mode = 0 ∨ ((mode = 2 ∨ mode = 3 ∨ mode = 4) ∧ MktTradeNetOpened m1 a1 a2)) →
          (acctPflTotalIm a2).toNat ≤ acctPflTotalCap a2) ∧
        acctPflTotalCap a1 ≤ acctPflTotalCap a2 + settleLoss + fee + spreadPaid ∧
        ((mode ≠ 4 ∨ PflLegsClean a1) → settleLoss ≤ acctPflMktLossSum m1 a1) ∧
        otherMktIdLegsBytesEq a1 a2 (acctMktMarketId m1) ∧
        (PflTotalLockedMmExact a1 → PflTotalLockedMmExact a2)
  | .matcherTrade matcherCtx matcherProg legs isTaker =>
    legs ≠ [] ∧ legs.length ≤ MAX_LEGS.toNat ∧
    matcherProg ≠ df.percProgId ∧
    (∃ mp, c1.accts matcherProg = some mp ∧ mp.executable = true) ∧
    (∃ mc, c1.accts matcherCtx = some mc ∧ mc.owner = matcherProg) ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      (isTaker = true → u ∈ signers) ∧
      (isTaker = false → matcherCtx = acctPflMatcherCtx a1 ∧ acctPflMatcherCtx a1 ≠ Pubkey.zero) ∧
      (∀ l ∈ legs, l.valid df c1 a1 a2) ∧
      (∀ lLast, legs.getLast? = some lLast → ∀ mLast, c1.accts lLast.mktKey = some mLast →
        (lLast.mode = 0 ∨ ((lLast.mode = 2 ∨ lLast.mode = 3 ∨ lLast.mode = 4) ∧ MktTradeNetOpened mLast a1 a2)) →
        (acctPflTotalIm a2).toNat ≤ acctPflTotalCap a2) ∧
      acctPflTotalCap a1 ≤ acctPflTotalCap a2 +
        listSum (legs.map (·.settleLoss)) +
        listSum (legs.map (·.fee)) +
        listSum (legs.map (·.spreadPaid)) ∧
      otherMktIdsLegsBytesEq c1 a1 a2 legs ∧
      (PflTotalLockedMmExact a1 → PflTotalLockedMmExact a2)
  | .liquidation mktKey slotIdx rec liq =>
    slotIdx < MAX_LEGS.toNat ∧ rec.pflKey = pKey ∧ rec.mktKey = mktKey ∧ rec.slotIdx = slotIdx ∧
    rec.valid ∧ rec.linkedToChain df.percProgId c1 ∧
    liq.valid ∧ liq.linkedToChain df.percProgId c1 pKey mktKey slotIdx rec ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤ acctPflTotalCap a2 ∧
      (PflTotalLockedMmExact a1 → PflTotalLockedMmExact a2)
  | .clearDeadLeg mktKey slotIdx rec realizedPay =>
    slotIdx < MAX_LEGS.toNat ∧ rec.pflKey = pKey ∧ rec.mktKey = mktKey ∧ rec.slotIdx = slotIdx ∧
    rec.valid ∧ rec.linkedToChain df.percProgId c1 ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      acctPflTotalCap a1 + realizedPay ≤ acctPflTotalCap a2 + rec.loss ∧
      acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤ acctPflTotalCap a2 ∧
      (∃ m1, c1.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧ acctMktDex m1 = df.dexKey ∧
        (acctMktStatus m1 = STATUS_WINDDOWN ∨
         (acctMktStatus m1 = STATUS_ACTIVE ∧
          (if acctLegSide a1 slotIdx = SIDE_LONG then acctMktOiLong m1 else acctMktOiShort m1) = 0))) ∧
      acctLegSide a2 slotIdx = SIDE_FLAT ∧ acctLegRawBasis a2 slotIdx = 0 ∧
      acctLegLockedMm a2 slotIdx = 0 ∧
      (acctLegActive a2 slotIdx ≠ 0 → acctLegMarket a2 slotIdx = mktKey) ∧
      (PflTotalLockedMmExact a1 → PflTotalLockedMmExact a2)
  | .claimResolved mktKey slotIdx posPnl resNum resDen payout =>
    slotIdx < MAX_LEGS.toNat ∧
    payout = (if resDen = 0 ∨ posPnl = 0 then 0 else mulDivNat posPnl resNum resDen) ∧
    ∃ m1, c1.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧
      acctMktStatus m1 = STATUS_RESOLVED ∧
      (acctMktResolvedNum m1).toNat = resNum ∧
      (acctMktResolvedDen m1).toNat = resDen ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      acctLegSide a1 slotIdx = SIDE_FLAT ∧ acctLegRawBasis a1 slotIdx = 0 ∧
      (acctLegPosPnl a1 slotIdx).toNat = posPnl ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      (acctPflCapital a2).toNat = (acctPflCapital a1).toNat + payout ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧
      acctLegPosPnl a2 slotIdx = 0 ∧ acctLegSide a2 slotIdx = SIDE_FLAT ∧
      acctLegRawBasis a2 slotIdx = 0 ∧
      ((acctLegActive a2 slotIdx = 0 ∧ acctLegLockedMm a1 slotIdx = 0 ∧ acctLegLockedMm a2 slotIdx = 0) ∨
       (acctLegActive a2 slotIdx = acctLegActive a1 slotIdx ∧ acctLegMarket a2 slotIdx = mktKey ∧
        acctLegLockedMm a2 slotIdx ≠ 0)) ∧
      (PflTotalLockedMmExact a1 → PflTotalLockedMmExact a2)
  | .closedFlat =>
    u ∈ signers ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧
      acctPflCapital a1 = 0 ∧ acctPflTotalLockedMm a1 = 0 ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → acctLegActive a1 j = 0 ∧ acctLegSide a1 j = SIDE_FLAT) ∧
      isClosedAcct df.percProgId a2

/-- **Active-Status Transition Law (`MktActiveTransitionLaw`)**:
    a live `STATUS_ACTIVE` market remains live and `STATUS_ACTIVE` unless either a
    settlement record on `mKey` incurs positive bad-debt shortfall (`0 < r.shortfall`)
    or the oracle is stale (`lastOracleSlot + maxStaleness < slot1`, enabling `Op 14`). -/
def MktActiveTransitionLaw (progId : Pubkey) (slot1 : UInt64)
    (settleRecords : List SettleRecord) (mKey : Pubkey) (a1 : ChainAcct) (c2 : Chain) : Prop :=
  isLiveMktAcct progId a1 →
  acctMktStatus a1 = STATUS_ACTIVE →
  ∃ a2 : ChainAcct,
    c2.accts mKey = some a2 ∧
    isLiveMktAcct progId a2 ∧
    (acctMktStatus a2 = STATUS_ACTIVE ∨
      (∃ r ∈ settleRecords, r.mktKey = mKey ∧ 0 < r.shortfall) ∨
      (acctMktLastOracleSlot a1).toNat + (acctMktMaxStaleness a1).toNat < slot1.toNat)

theorem mktActiveTransitionLaw_of_not_active_pre
    {progId : Pubkey} {slot1 : UInt64} {rs : List SettleRecord} {mKey : Pubkey}
    {a1 : ChainAcct} {c2 : Chain}
    (hNotAct : acctMktStatus a1 ≠ STATUS_ACTIVE) :
    MktActiveTransitionLaw progId slot1 rs mKey a1 c2 :=
  fun _ hAct1 => absurd hAct1 hNotAct

theorem mktActiveTransitionLaw_of_status_eq
    {progId : Pubkey} {slot1 : UInt64} {rs : List SettleRecord} {mKey : Pubkey}
    {a1 a2 : ChainAcct} {c2 : Chain}
    (hC2 : c2.accts mKey = some a2)
    (hL2 : isLiveMktAcct progId a2)
    (hSt : acctMktStatus a2 = acctMktStatus a1) :
    MktActiveTransitionLaw progId slot1 rs mKey a1 c2 :=
  fun _ hAct1 => ⟨a2, hC2, hL2, Or.inl (hSt.trans hAct1)⟩

theorem mktActiveTransitionLaw_of_untouched
    {progId : Pubkey} {slot1 : UInt64} {rs : List SettleRecord} {mKey : Pubkey}
    {a1 : ChainAcct} {c1 c2 : Chain}
    (hC1 : c1.accts mKey = some a1)
    (hUnch : c2.accts mKey = c1.accts mKey) :
    MktActiveTransitionLaw progId slot1 rs mKey a1 c2 :=
  fun hL1 hAct1 => ⟨a1, hUnch.trans hC1, hL1, Or.inl hAct1⟩

theorem mktActiveTransitionLaw_of_shortfall_pos
    {progId : Pubkey} {slot1 : UInt64} {rs : List SettleRecord} {mKey : Pubkey}
    {a1 a2 : ChainAcct} {c2 : Chain}
    (hC2 : c2.accts mKey = some a2)
    (hL2 : isLiveMktAcct progId a2)
    (hDisj : acctMktStatus a2 = STATUS_ACTIVE ∨ ∃ r ∈ rs, r.mktKey = mKey ∧ 0 < r.shortfall) :
    MktActiveTransitionLaw progId slot1 rs mKey a1 c2 := fun _ _ =>
  ⟨a2, hC2, hL2, hDisj.elim Or.inl (Or.inr ∘ Or.inl)⟩

theorem mktActiveTransitionLaw_of_op14_stale_bound
    {progId : Pubkey} {slot1 : UInt64} {rs : List SettleRecord} {mKey : Pubkey}
    {a1 a2 : ChainAcct} {c2 : Chain}
    (hC2 : c2.accts mKey = some a2)
    (hL2 : isLiveMktAcct progId a2)
    (hAge : (acctMktMaxStaleness a1).toNat <
      (if slot1 ≥ acctMktLastOracleSlot a1 then slot1 - acctMktLastOracleSlot a1 else 0).toNat) :
    MktActiveTransitionLaw progId slot1 rs mKey a1 c2 := by
  intro _ _
  by_cases h : slot1 ≥ acctMktLastOracleSlot a1
  · refine ⟨a2, hC2, hL2, Or.inr (Or.inr ?_)⟩
    have hsub : (if slot1 ≥ acctMktLastOracleSlot a1 then slot1 - acctMktLastOracleSlot a1 else 0).toNat
        = slot1.toNat - (acctMktLastOracleSlot a1).toNat := by
      rw [ite_eq_left h, UInt64.toNat_sub_of_le]
      exact UInt64.le_iff_toNat_le.mp h
    rw [hsub] at hAge
    omega
  · rw [ite_eq_right h] at hAge
    simp [UInt64.toNat_zero] at hAge

/-- **Unified Single-Pass Chain Step Summary (`ChainStepSummary`)**:
    Captures ALL core invariants & per-step event guarantees in ONE structure for
    any `Chain` transition `c₁ → c₂` with top-level `signers`:
      1. Global 5-bucket conservation (`ChainDexConserved`).
      2. Explicit `dirtyKeys` write-set and untouched-account preservation.
      3. Birth-frozen bytes preservation for live `Dex` & `Market` (including `bufferAuth`)
         + `MAGIC_CLOSED` absorbing.
      4. Owner-gating for `Portfolio` (`owner`, `dex`, `matcherCtx`).
      5. Core Insurance Custody, Origination-Cap Law, Pot Mutex & Wrapping Fronting Counters
         (`mktMaxFrontPres`, `mktPotMutexPres`, `mktFrontCounterPres`, `mktInsStep`).
      6. P1 byte-linked `settleRecords` (`r.valid ∧ r.linkedToChain` + cross-market isolation),
         Core Bad-Debt Buffer Step Law (`mktBufferStep`),
         + `oracleMarkClamped` (`|ΔmarkPrice|, |ΔkLong|, |ΔkShort| ≤ maxMove` + 1-slot rate limit).
      7. P4 `mktEvents` (pure-`Nat` value identity with `bufCharge` + S1(a) + `AdlScaleBound`
         + `ChainMktAdlProRataInv`).
      8. P10/P12 per-portfolio `BoundedStepEvent` classification with exact trade capital bounds. -/
structure ChainStepSummary (df : DeploymentFacts) (c1 c2 : Chain) (signers : List Pubkey) where
  -- 1. Core global invariant preservation
  dexConservedPres    : ChainDexConserved df c1 → ChainDexConserved df c2
  -- 2. Dirty-key frame
  dirtyKeys           : Pubkey → Prop
  untouchedPres       : ∀ k, ¬ dirtyKeys k → c2.accts k = c1.accts k
  -- 3. Birth-frozen byte immutability & permanent tombstone absorption
  dexBirthFrozen :
    ∀ a1 a2, c1.accts df.dexKey = some a1 → c2.accts df.dexKey = some a2 →
      isLiveDexAcct df.percProgId a1 →
      isLiveDexAcct df.percProgId a2 ∧
      ∀ i, DexBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i
  mktBirthFrozen :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      ∀ i, MktBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i
  closedAbsorbing :
    ∀ k a1, c1.accts k = some a1 → isClosedAcct df.percProgId a1 →
      ∃ a2, c2.accts k = some a2 ∧ isClosedAcct df.percProgId a2
  -- 4. Owner-gating for Portfolio
  pflOwnerGated :
    ∀ pKey a1, c1.accts pKey = some a1 → isLivePflAcct df.percProgId a1 →
      acctPflOwner a1 ∉ signers →
      ∃ a2, c2.accts pKey = some a2 ∧ isLivePflAcct df.percProgId a2 ∧
        acctPflOwner a2 = acctPflOwner a1 ∧
        acctPflDex a2 = acctPflDex a1 ∧
        acctPflMatcherCtx a2 = acctPflMatcherCtx a1
  -- 5. Core Insurance Custody, Origination-Cap Law, Pot Mutex & Fronting Counters
  mktMaxFrontPres :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      ChainMktMaxFrontValid df.percProgId a1 →
      ChainMktMaxFrontValid df.percProgId a2
  mktPotMutexPres :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      ChainMktPotMutex df.percProgId a1 →
      ChainMktPotMutex df.percProgId a2
  mktFrontCounterPres :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      ChainMktFrontCounterInv df.percProgId a1 →
      ChainMktFrontCounterInv df.percProgId a2
  mktInsStep :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      ChainMktMaxFrontValid df.percProgId a1 →
      MktInsStepLaw df.percProgId signers a1 a2
  -- 6. P1 byte-linked settlement records + buffer step law + oracle/funding clamp bounds
  settleRecords      : List SettleRecord
  settleRecordsValid : ∀ r ∈ settleRecords, r.valid ∧ r.linkedToChain df.percProgId c1
  settleCrossMktIso  : ∀ r ∈ settleRecords, ∀ bKey, r.mktKey ≠ bKey → ¬ dirtyKeys bKey → c2.accts bKey = c1.accts bKey
  mktBufferStep :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      MktBufferStepLaw df.percProgId signers settleRecords mKey a1 a2
  mktActiveTransition :
    ∀ (mktKey : Pubkey) (m1 : ChainAcct),
      c1.accts mktKey = some m1 → isLiveMktAcct df.percProgId m1 → acctMktStatus m1 = STATUS_ACTIVE →
      ∃ m2 : ChainAcct, c2.accts mktKey = some m2 ∧ isLiveMktAcct df.percProgId m2 ∧
        (acctMktStatus m2 = STATUS_ACTIVE ∨
          (∃ r ∈ settleRecords, r.mktKey = mktKey ∧ 0 < r.shortfall) ∨
          (acctMktLastOracleSlot m1).toNat + (acctMktMaxStaleness m1).toNat < c1.slot.toNat)
  oracleMarkClamped  : OracleMarkClamped df.percProgId c1 c2
  -- 7. P4 market value events + ADL pro-rata preservation + P1/P4 shortfall coupling
  mktEvents          : List MktValueEvent
  mktShortfallFromSettle :
    ∀ e ∈ mktEvents,
      e.shortfall ≤ (settleRecords.filter (fun r => r.mktKey == e.mktKey)).foldl (fun acc r => acc + r.shortfall) 0
  mktAdlProRataPres :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      ChainMktAdlProRataInv df.percProgId a1 →
      ChainMktAdlProRataInv df.percProgId a2
  mktValueConserved :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDex a1 = df.dexKey →
      ChainMktAdlProRataInv df.percProgId a1 →
      ChainMktMaxFrontValid df.percProgId a1 →
      ∃ e : MktValueEvent, (e ∈ mktEvents ∨ e = MktValueEvent.zero mKey) ∧
        e.mktKey = mKey ∧ e.valid a1 a2 ∧
        (acctMktStatus a2 = STATUS_WINDDOWN → e.adlTriggered = false) ∧
        (0 < e.shortfall →
          e.bufCharge = (acctMktBuffer a1).toNat - (acctMktBuffer a2).toNat ∧
          e.bufCharge = min e.shortfall (acctMktBuffer a1).toNat ∧
          (acctMktBuffer a2 = 0 → acctMktStatus a2 = STATUS_WINDDOWN ∧ e.adlTriggered = false))
  -- 8. P10 / P12 per-portfolio bounded step event + Issue #41 `totalLockedMm` exactness
  pflBoundedEvent :
    ∀ u pKey, ChainActivePflOk df u pKey c1 →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey c1 c2 signers ev
  pflTotalLockedMmPres :
    ∀ pKey a2, c2.accts pKey = some a2 → isLivePflAcct df.percProgId a2 →
      (∀ a1, c1.accts pKey = some a1 → isLivePflAcct df.percProgId a1 → PflTotalLockedMmExact a1) →
      PflTotalLockedMmExact a2

/-- Reflexive (no-op / tick) `ChainStepSummary` for any state `c` whose accounts did not change. -/
def ChainStepSummary.ofAcctsEq (df : DeploymentFacts) {c1 c2 : Chain} (signers : List Pubkey)
    (hAccts : ∀ k, c2.accts k = c1.accts k) : ChainStepSummary df c1 c2 signers where
  dexConservedPres := fun h => by
    rcases h with ⟨hVt, d, v, hd, hlive, hm, hp, h5, hv, hinit, hvm, hvo, hdel, hle⟩
    exact ⟨hVt, d, v, by rw [hAccts]; exact hd, hlive, hm, hp, h5,
      by rw [hAccts]; exact hv, hinit, hvm, hvo, hdel, hle⟩
  dirtyKeys := fun _ => False
  untouchedPres := fun k _ => hAccts k
  dexBirthFrozen := fun a1 a2 h1 h2 hlive => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2
    exact ⟨hlive, fun _ _ => rfl⟩
  mktBirthFrozen := fun mKey a1 a2 h1 h2 _ _ => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2
    exact fun _ _ => rfl
  closedAbsorbing := fun k a1 h1 hcl => ⟨a1, by rw [hAccts]; exact h1, hcl⟩
  pflOwnerGated := fun pKey a1 h1 hlive _ =>
    ⟨a1, by rw [hAccts]; exact h1, hlive, rfl, rfl, rfl⟩
  mktMaxFrontPres := fun mKey a1 a2 h1 h2 hInv => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact hInv
  mktPotMutexPres := fun mKey a1 a2 h1 h2 hInv => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact hInv
  mktFrontCounterPres := fun mKey a1 a2 h1 h2 hInv => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact hInv
  mktInsStep := fun mKey a1 a2 h1 h2 _ => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2
    exact mktInsStepLaw_of_unchanged rfl rfl Iff.rfl
  settleRecords := []
  settleRecordsValid := fun _ h => by cases h
  settleCrossMktIso := fun _ h => by cases h
  mktBufferStep := fun mKey a1 a2 h1 h2 => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2
    exact mktBufferStepLaw_of_unchanged rfl rfl
  mktActiveTransition := fun mktKey m1 h1 hLive1 hSt1 =>
    ⟨m1, by rw [hAccts]; exact h1, hLive1, Or.inl hSt1⟩
  oracleMarkClamped := oracleMarkClamped_of_unchanged fun mKey m1 m2 h1 h2 _ _ => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
  mktEvents := []
  mktShortfallFromSettle := fun _ h => by cases h
  mktAdlProRataPres := fun mKey a1 a2 h1 h2 hInv => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact hInv
  mktValueConserved := fun mKey a1 a2 h1 h2 _ _ _ _ _ => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2
    exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1,
      fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  pflBoundedEvent := fun u pKey hOk => by
    rcases hOk with ⟨a1, h1, hlive, hdex, hown⟩
    exact ⟨.noop, ⟨a1, a1, h1, by rw [hAccts]; exact h1, hlive, hlive, hdex, hown, rfl, rfl, allLegsBytesEq_refl a1⟩⟩
  pflTotalLockedMmPres := fun pKey a2 h2 hLive2 hPre =>
    hPre a2 ((hAccts pKey).symm.trans h2) hLive2

/-- **Idle Non-Signer Portfolio Monotonicity (Prize 3 / U5)**:
    If `u ∉ signers`, `matcherCtx = 0`, and all 8 leg slots are inactive (`active = 0`),
    then EVERY `BoundedStepEvent` leaves the portfolio's capital non-decreasing and ALL 8
    leg slots bit-for-bit identical! -/
theorem boundedEvent_idle_nonSigner_capital_mono
    {df : DeploymentFacts} {u pKey : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    {ev : BoundedStepEvent}
    (hNoSig : u ∉ signers)
    (hNoMatcher : chainPflMatcherCtx c1 pKey = Pubkey.zero)
    (hNoLegs : ∀ i < MAX_LEGS.toNat, chainLegActive c1 pKey i = 0)
    (hValid : BoundedEventValid df u pKey c1 c2 signers ev) :
    (chainPflCapital c1 pKey).toNat ≤ (chainPflCapital c2 pKey).toNat ∧
    ∀ i < MAX_LEGS.toNat, chainLegActive c2 pKey i = 0 := by
  have hIdleAt : ∀ a1 slotIdx, c1.accts pKey = some a1 → slotIdx < MAX_LEGS.toNat →
      acctLegActive a1 slotIdx ≠ 0 → False := fun a1 slotIdx h1 hLt hNe => by
    have h0 := hNoLegs slotIdx hLt
    unfold chainLegActive Chain.acctOrEmpty at h0
    rw [h1] at h0
    exact hNe h0
  cases ev with
  | noop =>
    rcases hValid with ⟨a1, a2, h1, h2, _, _, _, _, hCap, _, hLegs⟩
    refine ⟨by unfold chainPflCapital Chain.acctOrEmpty; rw [h1, h2, hCap]; exact Nat.le_refl _,
      fun i hi => ?_⟩
    have h0 := hNoLegs i hi
    unfold chainLegActive Chain.acctOrEmpty at h0 ⊢
    rw [h1] at h0; rw [h2, ← (legBytesEq_preserves_fields (hLegs i hi)).1]; exact h0
  | deposit amount =>
    rcases hValid with ⟨_, a1, a2, h1, h2, _, _, _, _, hCap, _, hLegs⟩
    refine ⟨by unfold chainPflCapital Chain.acctOrEmpty; rw [h1, h2]; dsimp only; omega, fun i hi => ?_⟩
    have h0 := hNoLegs i hi
    unfold chainLegActive Chain.acctOrEmpty at h0 ⊢
    rw [h1] at h0; rw [h2, ← (legBytesEq_preserves_fields (hLegs i hi)).1]; exact h0
  | withdraw _ => exact absurd hValid.1 hNoSig
  | refreshLeg _ slotIdx _ _ =>
    rcases hValid with ⟨hLt, _, _, _, _, _, a1, _, h1, _, _, _, _, _, hAct, _, _, _, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | signedTrade _ _ _ _ _ _ _ _ => exact absurd hValid.1 hNoSig
  | matcherTrade _ _ _ isTaker =>
    rcases hValid with ⟨_, _, _, _, _, a1, _, h1, _, _, _, _, _, hTak, hLp, _⟩
    cases isTaker
    · have hNe := (hLp rfl).2
      unfold chainPflMatcherCtx Chain.acctOrEmpty at hNoMatcher
      rw [h1] at hNoMatcher; exact absurd hNoMatcher hNe
    · exact absurd (hTak rfl) hNoSig
  | liquidation _ slotIdx _ _ =>
    rcases hValid with ⟨hLt, _, _, _, _, _, _, _, a1, _, h1, _, _, _, _, _, hAct, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | clearDeadLeg _ slotIdx _ _ =>
    rcases hValid with ⟨hLt, _, _, _, _, _, a1, _, h1, _, _, _, _, _, hAct, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | claimResolved _ slotIdx _ _ _ _ =>
    rcases hValid with ⟨hLt, _, _, _, _, _, _, _, a1, _, h1, _, _, _, _, _, hAct, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | closedFlat => exact absurd hValid.1 hNoSig

/-! ===========================================================================
    SECTION 6: SHARED HANDLER ACCOUNT-CHECK & GENERIC `listSum` HELPER LIBRARY
    =========================================================================== -/

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.map_cons, listSum]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem listSum_eq_zero_of_all_zero (xs : List Nat) (h : ∀ x ∈ xs, x = 0) :
    listSum xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSum]
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem all_zero_of_listSum_eq_zero (xs : List Nat) (h : listSum xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x rest ih =>
    simp only [listSum] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact ih (by omega) y hy'

theorem foldl_shortfall_eq_listSum (rs : List SettleRecord) (init : Nat) :
    rs.foldl (fun acc r => acc + r.shortfall) init = init + listSum (rs.map (·.shortfall)) := by
  induction rs generalizing init with
  | nil => simp [listSum]
  | cons r rest ih =>
    simp only [List.foldl_cons, List.map_cons, listSum]
    rw [ih (init + r.shortfall)]; omega

private theorem mem_eq_readU32 {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    s1.readU32 p = s2.readU32 p := by
  unfold SvmState.readU32; rw [h]

private theorem mem_eq_readU64 {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    s1.readU64 p = s2.readU64 p := by
  unfold SvmState.readU64 SvmState.readU32; rw [h]

private theorem mem_eq_readPubkey {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    readPubkey s1 p = readPubkey s2 p := by
  unfold readPubkey; simp only [mem_eq_readU64 h]

private theorem exists_acct_of_dataSize_pos {c : Chain} {k : Pubkey}
    (hPos : 0 < (c.acctOrEmpty k).data.size) :
    ∃ a : ChainAcct, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty at hPos ⊢
  cases h : c.accts k with
  | none => rw [h] at hPos; simp at hPos
  | some a => exact ⟨a, rfl, rfl⟩

/-- Generic 1-line unpacker for `Program.checkOwnedMagic` on any non-dup slot `j` of a
    serialized transaction (`serializeTx` via `hMem := rfl`, or `serializeTxWithCpi` via
    `hMem := serializeTxWithCpi_mem ..`): yields the live `ChainAcct`, `owner`, `data.size`,
    `acctMagic`, data-pointer bounds (`STACK_MEM_HI ≤ dataPtr ∧ dataPtr + exactLen < 2^64`),
    slot bounds, and `accKey` in ONE call. -/
theorem requireOwnedMagicAcct_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {exactLen : UInt64} {magic : UInt32} (hLenGe4 : 4 ≤ exactLen.toNat)
    (hChk : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
        exactLen magic s = .ok () s) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    let k := (metas[j]'hj).key
    ∃ a : ChainAcct,
      c.accts k = some a ∧
      a.owner = progId ∧
      a.data.size = exactLen.toNat ∧
      acctMagic a = magic ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr p).toNat ∧
        (AccountView.dataPtr p).toNat + exactLen.toNat < 2 ^ 64) ∧
      ACC_MEM_LO.toNat ≤ p.toNat ∧
      p.toNat + 88 + exactLen.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      accKey s p = k := by
  intro p k
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ s s).mp hChk with ⟨hOwn, hLen, hMag, _⟩
  have hPid := serializeTx_progId_eq c metas signers ix progId hB
  rw [mem_eq_readPubkey hMem] at hOwn
  have hOwn' : accOwner (serializeTx c metas signers ix progId) p = progId := by
    unfold accOwner at hOwn ⊢; rw [mem_eq_readPubkey hMem] at hOwn; exact hOwn.trans hPid
  rw [mem_eq_readU64 hMem] at hLen
  rw [mem_eq_readU32 hMem] at hMag
  have hOwnEq : (c.acctOrEmpty k).owner = progId := by
    have hO := hI.2.2.2.2.1; change accOwner (serializeTx c metas signers ix progId) p = _ at hO
    rw [← hO]; exact hOwn'
  have hSzEq : (c.acctOrEmpty k).data.size = exactLen.toNat := by
    have hD := hI.2.2.2.2.2.2.1; rw [hLen] at hD
    have hBound := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
    have h10343 : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hNat := congrArg UInt64.toNat hD
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hNat
    exact hNat.symm
  obtain ⟨a, ha, hOr⟩ := exists_acct_of_dataSize_pos (by omega : 0 < (c.acctOrEmpty k).data.size)
  have hSzA : a.data.size = exactLen.toNat := by rw [← hOr]; exact hSzEq
  have hOwnA : a.owner = progId := by rw [← hOr]; exact hOwnEq
  have hMagA : acctMagic a = magic := by
    unfold acctMagic
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd (off := 0) (by rw [hSzEq]; omega)
    rw [hOr] at hR; exact hR.symm.trans hMag
  have hBounds : p.toNat + 88 + (c.acctOrEmpty k).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hI.2.1
  have hLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
  have hLoStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hDP : (AccountView.dataPtr p).toNat = p.toNat + 88 := by
    change (p + 88).toNat = p.toNat + 88
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hKey : accKey s p = k := by
    unfold accKey; rw [mem_eq_readPubkey hMem]; exact hI.2.2.2.1
  refine ⟨a, ha, hOwnA, hSzA, hMagA, ⟨by rw [hDP]; omega, by rw [hDP]; omega⟩, hLo, by omega, hKey⟩

/-- 1-line unpacker for a live `Dex` account header check (`checkOwnedMagic dex progId DexOff.size MAGIC_DEX`). -/
theorem requireDexAcct_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hChk : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
        DexOff.size MAGIC_DEX s = .ok () s) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    let k := (metas[j]'hj).key
    ∃ a : ChainAcct,
      c.accts k = some a ∧
      isLiveDexAcct progId a ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr p).toNat ∧
        (AccountView.dataPtr p).toNat + DexOff.size.toNat < 2 ^ 64) ∧
      ACC_MEM_LO.toNat ≤ p.toNat ∧
      p.toNat + 88 + DexOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      accKey s p = k := by
  obtain ⟨a, ha, hOwn, hSz, hMag, hSv, hLo, hNW, hKey⟩ :=
    requireOwnedMagicAcct_ok hMem hB hj hnd (by decide) hChk
  exact ⟨a, ha, ⟨hOwn, hSz, hMag⟩, hSv, hLo, hNW, hKey⟩

/-- 1-line unpacker for a live `Market` account header check (`checkOwnedMagic mkt` + `mkt.dex == dex.key`). -/
theorem requireMktAcct_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (hB : AgaveTxBounds c metas signers ix)
    {jDex jMkt : Nat} (hjDex : jDex < metas.length) (hjMkt : jMkt < metas.length)
    (hndDex : ((txAccSpecs c metas signers)[jDex]'(by rw [txAccSpecs_length]; exact hjDex)).isDup = false)
    (hndMkt : ((txAccSpecs c metas signers)[jMkt]'(by rw [txAccSpecs_length]; exact hjMkt)).isDup = false)
    (hChk : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jMkt)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
        MktOff.size MAGIC_MARKET s = .ok () s)
    (hDexEq : Program.requireKeyEq
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDex))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jMkt) + MktOff.dex)
        PErr.dexMismatch s = .ok () s) :
    let pMkt := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jMkt
    let kMkt := (metas[jMkt]'hjMkt).key
    ∃ a : ChainAcct,
      c.accts kMkt = some a ∧
      isLiveMktAcct progId a ∧
      acctMktDex a = (metas[jDex]'hjDex).key ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pMkt).toNat ∧
        (AccountView.dataPtr pMkt).toNat + MktOff.size.toNat < 2 ^ 64) ∧
      ACC_MEM_LO.toNat ≤ pMkt.toNat ∧
      pMkt.toNat + 88 + MktOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      accKey s pMkt = kMkt := by
  obtain ⟨a, ha, hOwn, hSz, hMag, hSv, hLo, hNW, hKey⟩ :=
    requireOwnedMagicAcct_ok hMem hB hjMkt hndMkt (by decide) hChk
  have hIDex := serializeTx_slot_info c metas signers ix progId hB hjDex hndDex
  have hEq := ((prog_requireKeyEq_ok_iff _ _ _ s s).mp hDexEq).1
  rw [mem_eq_readPubkey hMem, mem_eq_readPubkey hMem] at hEq
  have hOr : c.acctOrEmpty (metas[jMkt]'hjMkt).key = a := by
    unfold Chain.acctOrEmpty; rw [ha]
  have hRD := serializeTx_slot_readPubkey c metas signers ix progId hB hjMkt hndMkt
    (off := MktOff.dex.toNat) (by rw [hOr, hSz]; decide)
  rw [hOr] at hRD
  have hDexField : acctMktDex a = (metas[jDex]'hjDex).key := by
    unfold acctMktDex
    rw [← hRD, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl, ← hEq]
    exact hIDex.2.2.2.1
  exact ⟨a, ha, ⟨hOwn, hSz, hMag⟩, hDexField, hSv, hLo, hNW, hKey⟩

/-- 1-line unpacker for a live `Portfolio` account header check (`checkOwnedMagic pfl` + `pfl.dex == dex.key`). -/
theorem requirePflAcct_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (hB : AgaveTxBounds c metas signers ix)
    {jDex jPfl : Nat} (hjDex : jDex < metas.length) (hjPfl : jPfl < metas.length)
    (hndDex : ((txAccSpecs c metas signers)[jDex]'(by rw [txAccSpecs_length]; exact hjDex)).isDup = false)
    (hndPfl : ((txAccSpecs c metas signers)[jPfl]'(by rw [txAccSpecs_length]; exact hjPfl)).isDup = false)
    (hChk : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jPfl)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
        PflOff.size MAGIC_PORTFOLIO s = .ok () s)
    (hDexEq : Program.requireKeyEq
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDex))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jPfl) + PflOff.dex)
        PErr.dexMismatch s = .ok () s) :
    let pPfl := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jPfl
    let kPfl := (metas[jPfl]'hjPfl).key
    ∃ a : ChainAcct,
      c.accts kPfl = some a ∧
      isLivePflAcct progId a ∧
      acctPflDex a = (metas[jDex]'hjDex).key ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pPfl).toNat ∧
        (AccountView.dataPtr pPfl).toNat + PflOff.size.toNat < 2 ^ 64) ∧
      ACC_MEM_LO.toNat ≤ pPfl.toNat ∧
      pPfl.toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      accKey s pPfl = kPfl := by
  obtain ⟨a, ha, hOwn, hSz, hMag, hSv, hLo, hNW, hKey⟩ :=
    requireOwnedMagicAcct_ok hMem hB hjPfl hndPfl (by decide) hChk
  have hIDex := serializeTx_slot_info c metas signers ix progId hB hjDex hndDex
  have hEq := ((prog_requireKeyEq_ok_iff _ _ _ s s).mp hDexEq).1
  rw [mem_eq_readPubkey hMem, mem_eq_readPubkey hMem] at hEq
  have hOr : c.acctOrEmpty (metas[jPfl]'hjPfl).key = a := by
    unfold Chain.acctOrEmpty; rw [ha]
  have hRD := serializeTx_slot_readPubkey c metas signers ix progId hB hjPfl hndPfl
    (off := PflOff.dex.toNat) (by rw [hOr, hSz]; decide)
  rw [hOr] at hRD
  have hDexField : acctPflDex a = (metas[jDex]'hjDex).key := by
    unfold acctPflDex
    rw [← hRD, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl, ← hEq]
    exact hIDex.2.2.2.1
  exact ⟨a, ha, ⟨hOwn, hSz, hMag⟩, hDexField, hSv, hLo, hNW, hKey⟩

end Percolator.Verify.Spec
