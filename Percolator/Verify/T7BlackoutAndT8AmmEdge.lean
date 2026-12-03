/-
  Percolator.Verify.T7BlackoutAndT8AmmEdge
  **T7 (`kslot_blackout_no_bad_debt` & `multi_window_collusion_bound`)** AND
  **T8 (`amm_nonreducing_full_edge`, `amm_informed_edge_bounded`, `amm_zero_edge_when_spread_covers_drift`)**:

  Directly formalizes the two minority-adversarial-leader economic bounds from `/tmp/perc.md`:
    1. **T7 (`K`-slot Minority-Leader Censorship / Blackout Bound)**:
       - Exact integer compounding bound across `n` consecutive `maxMoveBps`-clamped oracle updates
         (`P_n * 10_000^n ≤ P_0 * (10_000 + maxMoveBps)^n`).
       - For `K = 4` consecutive adversarial leader slots (at most `K + 1 = 5` oracle steps before
         an honest leader lands a liquidation/crank): whenever `moveBps + liqFeeBps ≤ imBps`,
         an IM-healthy position produces **ZERO bad debt (`shortfall = 0`)** AND its liquidation
         penalty `liqFee` is 100% funded by the victim's own collateral (zero insurance draw!).
       - Multi-window collusion compounding bound across `m` independent `K`-slot windows.
    2. **T8 (`OracleAmmMatcher` Worst-of-Two Full-Edge & Informed-Flow Bound, Issue #14 Finding 1)**:
       - Proves directly on the fail-closed `!isReducing` quote formulas of `OracleAmmMatcher`:
         * Buy:  `ask = refP + ⌊refP * edgeBps / 10_000⌋` guarded by `ask ≤ markHi` (ZERO silent
                 clamping/stripping of `baseSpread`, `skew`, `imp`, `quadImp`, `volPad`, `toxicPad`,
                 `basisPad`, or `mktFeeBps`!).
         * Sell: `bid = max(1, refP - ⌊refP * edgeBps / 10_000⌋)` guarded by `bid ≥ markLo`.
       - Per-unit and per-window inventory-capped (`maxInv`) informed-taker edge bound:
         `takerEdge ≤ maxInv * max(0, Δ_max(maxFeedAge + K) - confPad - dlt) / POS_SCALE`.
       - Zero-edge theorem: whenever `Δ_max ≤ confPad + dlt`, EVERY informed taker's edge is
         strictly `0` (`P_true ≤ ask` on buys, `bid ≤ P_true` on sells)!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import LeanSVM.Verify
import Percolator.Layout
import Percolator.OracleAmmMatcher

namespace Percolator.Verify.T7T8

open LeanSVM
open LeanSVM.Verify
open Percolator
open Percolator.OracleAmmMatcher

/-! ===========================================================================
    SECTION 1: T7 — K-SLOT MINORITY-LEADER BLACKOUT & COMPOUNDING BOUNDS
    =========================================================================== -/

/-- Exact integer ceiling division `⌈a / b⌉` (`0` if `a = 0` or `b = 0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b = 0 || a = 0 then 0 else (a + b - 1) / b

theorem mul_le_ceilDiv_mul {a b : Nat} (hb : 0 < b) :
    a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  by_cases ha : a = 0
  · simp [ha]
  · have hb0 : b ≠ 0 := by omega
    simp only [hb0, ha, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hmod
    omega

theorem ceilDiv_mul_le {a b : Nat} (hb : 0 < b) :
    ceilDiv a b * b ≤ a + b - 1 := by
  unfold ceilDiv
  by_cases ha : a = 0
  · simp [ha]
  · have hb0 : b ≠ 0 := by omega
    simp only [hb0, ha, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmod := Nat.div_add_mod (a + b - 1) b
    rw [Nat.mul_comm] at hmod
    omega

/-- **T7A (`oracle_clamp_step_compound`)**:
    Across `n` consecutive oracle updates where each step satisfies the `maxMoveBps` clamp
    `P_{i+1} * 10_000 ≤ P_i * (10_000 + maxMoveBps)`, the total upward price ratio after `n`
    steps satisfies the exact integer compounding bound:
      `P_n * 10_000^n ≤ P_0 * (10_000 + maxMoveBps)^n`. -/
theorem oracle_clamp_step_compound (P : Nat → Nat) (maxMoveBps : Nat) :
    (∀ i, P (i + 1) * BPS_DEN.toNat ≤ P i * (BPS_DEN.toNat + maxMoveBps)) →
    ∀ n : Nat, P n * BPS_DEN.toNat ^ n ≤ P 0 * (BPS_DEN.toNat + maxMoveBps) ^ n := by
  intro hStep n
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 := hStep k
    calc P (k + 1) * BPS_DEN.toNat ^ (k + 1)
        = (P (k + 1) * BPS_DEN.toNat) * BPS_DEN.toNat ^ k := by
            rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (BPS_DEN.toNat ^ k) BPS_DEN.toNat, ← Nat.mul_assoc]
      _ ≤ (P k * (BPS_DEN.toNat + maxMoveBps)) * BPS_DEN.toNat ^ k :=
            Nat.mul_le_mul_right _ h1
      _ = (P k * BPS_DEN.toNat ^ k) * (BPS_DEN.toNat + maxMoveBps) := by
            rw [Nat.mul_assoc, Nat.mul_comm (BPS_DEN.toNat + maxMoveBps), ← Nat.mul_assoc]
      _ ≤ (P 0 * (BPS_DEN.toNat + maxMoveBps) ^ k) * (BPS_DEN.toNat + maxMoveBps) :=
            Nat.mul_le_mul_right _ ih
      _ = P 0 * (BPS_DEN.toNat + maxMoveBps) ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.mul_assoc]

/-- Symmetric downward compounding bound across `n` consecutive `maxMoveBps`-clamped drops:
    if `P_i * (10_000 - maxMoveBps) ≤ P_{i+1} * 10_000` at every step, then
    `P_0 * (10_000 - maxMoveBps)^n ≤ P_n * 10_000^n`. -/
theorem oracle_clamp_down_compound (P : Nat → Nat) (maxMoveBps : Nat) :
    (∀ i, P i * (BPS_DEN.toNat - maxMoveBps) ≤ P (i + 1) * BPS_DEN.toNat) →
    ∀ n : Nat, P 0 * (BPS_DEN.toNat - maxMoveBps) ^ n ≤ P n * BPS_DEN.toNat ^ n := by
  intro hStep n
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 := hStep k
    calc P 0 * (BPS_DEN.toNat - maxMoveBps) ^ (k + 1)
        = (P 0 * (BPS_DEN.toNat - maxMoveBps) ^ k) * (BPS_DEN.toNat - maxMoveBps) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (P k * BPS_DEN.toNat ^ k) * (BPS_DEN.toNat - maxMoveBps) :=
            Nat.mul_le_mul_right _ ih
      _ = (P k * (BPS_DEN.toNat - maxMoveBps)) * BPS_DEN.toNat ^ k := by
            rw [Nat.mul_assoc, Nat.mul_comm (BPS_DEN.toNat ^ k), ← Nat.mul_assoc]
      _ ≤ (P (k + 1) * BPS_DEN.toNat) * BPS_DEN.toNat ^ k :=
            Nat.mul_le_mul_right _ h1
      _ = P (k + 1) * BPS_DEN.toNat ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (BPS_DEN.toNat ^ k) BPS_DEN.toNat, ← Nat.mul_assoc]

/-- **T7B (`kslot_blackout_no_bad_debt` — K=4 Minority-Leader Blackout Solvency)**:
    Suppose a position of size `qty` at entry/last-honest-slot price `P₀` satisfies IM:
      `eq₀ ≥ (notional₀ * imBps) / 10_000`, where `notional₀ = ⌈qty * P₀ / 10^6⌉`.
    During a `K`-slot minority-leader blackout (at most `K + 1` oracle steps, e.g. `K = 4 ⇒ 5`
    steps), suppose the net adverse move is bounded by `moveBps`:
      `ΔP * 10_000 ≤ P₀ * moveBps` (so `loss = ⌊qty * ΔP / 10^6⌋`),
    and the liquidation fee at post-blackout price `P_end` satisfies:
      `liqFee ≤ ⌊notional₀ * liqFeeBps / 10_000⌋` (or using `P_end ≤ P₀ * (10_000 + moveBps) / 10_000`,
      `moveBps + liqFeeEffBps ≤ imBps`).
    Then:
      1. `loss ≤ eq₀` (**ZERO bad debt: `shortfall = 0`**, zero insurance draw, zero ADL!),
      2. `loss + liqFee ≤ eq₀` (liquidation fee is 100% covered by the victim's own collateral!). -/
theorem kslot_blackout_no_bad_debt
    (qty P₀ ΔP imBps moveBps liqFeeEffBps eq₀ liqFee : Nat)
    (hMove : ΔP * BPS_DEN.toNat ≤ P₀ * moveBps)
    (hBuf  : moveBps + liqFeeEffBps ≤ imBps)
    (hIm   : (ceilDiv (qty * P₀) POS_SCALE.toNat * imBps) / BPS_DEN.toNat ≤ eq₀)
    (hFee  : liqFee ≤ (ceilDiv (qty * P₀) POS_SCALE.toNat * liqFeeEffBps) / BPS_DEN.toNat) :
    let loss := (qty * ΔP) / POS_SCALE.toNat
    loss ≤ eq₀ ∧
    loss + liqFee ≤ eq₀ := by
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hScalePos : 0 < POS_SCALE.toNat := by decide
  have hNotGe : qty * P₀ ≤ ceilDiv (qty * P₀) POS_SCALE.toNat * POS_SCALE.toNat :=
    mul_le_ceilDiv_mul hScalePos
  -- Prove `loss ≤ (notional₀ * moveBps) / BPS_DEN`:
  have hLossLe : (qty * ΔP) / POS_SCALE.toNat ≤
      (ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps) / BPS_DEN.toNat := by
    have hMul : (qty * ΔP) * BPS_DEN.toNat ≤
        (ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps) * POS_SCALE.toNat := by
      calc (qty * ΔP) * BPS_DEN.toNat
          = qty * (ΔP * BPS_DEN.toNat) := Nat.mul_assoc _ _ _
        _ ≤ qty * (P₀ * moveBps) := Nat.mul_le_mul_left qty hMove
        _ = (qty * P₀) * moveBps := (Nat.mul_assoc _ _ _).symm
        _ ≤ (ceilDiv (qty * P₀) POS_SCALE.toNat * POS_SCALE.toNat) * moveBps :=
              Nat.mul_le_mul_right moveBps hNotGe
        _ = (ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps) * POS_SCALE.toNat := by
              rw [Nat.mul_assoc, Nat.mul_comm POS_SCALE.toNat moveBps, ← Nat.mul_assoc]
    -- Divide both sides by `POS_SCALE * BPS_DEN`:
    have hDiv1 : (qty * ΔP) / POS_SCALE.toNat * BPS_DEN.toNat ≤
        ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps := by
      have h1 : (qty * ΔP) / POS_SCALE.toNat * POS_SCALE.toNat ≤ qty * ΔP :=
        Nat.div_mul_le_self _ _
      have h2 : ((qty * ΔP) / POS_SCALE.toNat * BPS_DEN.toNat) * POS_SCALE.toNat ≤
          (ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps) * POS_SCALE.toNat := by
        calc ((qty * ΔP) / POS_SCALE.toNat * BPS_DEN.toNat) * POS_SCALE.toNat
            = ((qty * ΔP) / POS_SCALE.toNat * POS_SCALE.toNat) * BPS_DEN.toNat := by
                rw [Nat.mul_assoc, Nat.mul_comm BPS_DEN.toNat POS_SCALE.toNat, ← Nat.mul_assoc]
          _ ≤ (qty * ΔP) * BPS_DEN.toNat := Nat.mul_le_mul_right _ h1
          _ ≤ (ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps) * POS_SCALE.toNat := hMul
      exact Nat.le_of_mul_le_mul_right h2 hScalePos
    exact (Nat.le_div_iff_mul_le hBpsPos).mpr hDiv1
  -- Floor-division sum bound: `⌊A / D⌋ + ⌊B / D⌋ ≤ ⌊(A + B) / D⌋`:
  have hSumDiv :
      (ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps) / BPS_DEN.toNat +
      (ceilDiv (qty * P₀) POS_SCALE.toNat * liqFeeEffBps) / BPS_DEN.toNat ≤
      (ceilDiv (qty * P₀) POS_SCALE.toNat * imBps) / BPS_DEN.toNat := by
    apply (Nat.le_div_iff_mul_le hBpsPos).mpr
    rw [Nat.add_mul]
    have hA := Nat.div_mul_le_self (ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps) BPS_DEN.toNat
    have hB := Nat.div_mul_le_self (ceilDiv (qty * P₀) POS_SCALE.toNat * liqFeeEffBps) BPS_DEN.toNat
    have hDist : ceilDiv (qty * P₀) POS_SCALE.toNat * moveBps +
        ceilDiv (qty * P₀) POS_SCALE.toNat * liqFeeEffBps ≤
        ceilDiv (qty * P₀) POS_SCALE.toNat * imBps := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hBuf
    omega
  exact ⟨by omega, by omega⟩

/-- **T7C (`multi_window_collusion_bound`)**:
    Across `m` consecutive `K`-slot minority-leader windows (`m * (K + 1)` total clamped oracle
    steps), the total compounded upward ratio is strictly bounded by
    `(10_000 + maxMoveBps)^(m * (K + 1)) / 10_000^(m * (K + 1))`. -/
theorem multi_window_collusion_bound (P : Nat → Nat) (maxMoveBps m K : Nat)
    (hStep : ∀ i, P (i + 1) * BPS_DEN.toNat ≤ P i * (BPS_DEN.toNat + maxMoveBps)) :
    P (m * (K + 1)) * BPS_DEN.toNat ^ (m * (K + 1)) ≤
      P 0 * (BPS_DEN.toNat + maxMoveBps) ^ (m * (K + 1)) :=
  oracle_clamp_step_compound P maxMoveBps hStep (m * (K + 1))

/-- Concrete K=4 mainnet parameter check (`maxMoveBps = 75`, `K = 4 ⇒ 5` steps):
    `(10_075)^5 ≤ 10_381 * (10_000)^4` (at most 3.81% 5-slot move < 5% = 500 bps IM-MM buffer!). -/
theorem concrete_k4_five_slot_compound_under_381bps :
    (10_000 + 75) ^ 5 ≤ 10_381 * 10_000 ^ 4 := by
  decide

/-! ===========================================================================
    SECTION 2: T8 — `OracleAmmMatcher` PROOF-DRIVEN COUNTEREXAMPLES & FULL-EDGE
    =========================================================================== -/

/-- **BEFORE-FIX (Unfixed) Buy Quote (`OracleAmmMatcher.lean` pre-fix lines 1031–1036)**:
    Only checked `refP ≤ markHi` and silently clamped `ask` down to `min ask markHi`! -/
def ammUnfixedBuyQuote (markP feedP confPad edgeBps markHi : Nat) : Option Nat :=
  let refP := max markP feedP + confPad
  let dlt  := (refP * edgeBps) / BPS_DEN.toNat
  let ask  := refP + dlt
  if refP ≤ markHi then some (min ask markHi) else none

/-- **BEFORE-FIX (Unfixed) Sell Quote (`OracleAmmMatcher.lean` pre-fix lines 1037–1043)**:
    Only checked `refP ≥ markLo` and silently clamped `bid` up to `max bid markLo`! -/
def ammUnfixedSellQuote (markP feedP confPad edgeBps markLo : Nat) : Option Nat :=
  let lo   := min markP feedP
  let refP := if lo > confPad then lo - confPad else 1
  let dlt  := (refP * edgeBps) / BPS_DEN.toNat
  let bid  := if refP > dlt then refP - dlt else 1
  if refP ≥ markLo then some (max bid markLo) else none

/-- **Reporter's Partial Sell Fix (WITHOUT `refP > dlt` guard)**:
    Still floors `bid := if refP > dlt then refP - dlt else 1`, which STILL passes when
    `dlt ≥ refP` and `markLo = 1`! -/
def ammPartialSellFixQuote (markP feedP confPad edgeBps markLo : Nat) : Option Nat :=
  let lo   := min markP feedP
  let refP := if lo > confPad then lo - confPad else 1
  let dlt  := (refP * edgeBps) / BPS_DEN.toNat
  let bid  := if refP > dlt then refP - dlt else 1
  if bid ≥ markLo then some bid else none

/-- **BEFORE-FIX COUNTEREXAMPLE 1 (Issue #14 Finding 1 — Buy Clamping Strips `edgeBps` & `mktFeeBps`)**:
    With the exact LiteSVM exploit parameters (`markP = 100_000_000`, `feedP = 100_700_000`,
    `confPad = 0`, `edgeBps = 45` (`20 bps base + 25 bps mktFee`), `markHi = 100_750_000`):
    the unfixed Buy quote SUCCEEDS and returns `execPrice = 100_750_000 < 101_153_150`
    (stripping `403_150` = ~40 bps of `baseSpread + mktFeeBps`, below the AMM's own `mktFeeBps` cost!). -/
theorem amm_unfixed_buy_clamping_counterexample :
    ∃ execP,
      ammUnfixedBuyQuote 100000000 100700000 0 45 100750000 = some execP ∧
      execP = 100750000 ∧
      execP < 100700000 + (100700000 * 45) / BPS_DEN.toNat ∧
      execP < 100700000 + (100700000 * 25) / BPS_DEN.toNat := by
  exact ⟨100750000, by decide, rfl, by decide, by decide⟩

/-- **BEFORE-FIX COUNTEREXAMPLE 2 (Issue #14 Finding 1 — Sell Clamping Strips `edgeBps` & `mktFeeBps`)**:
    Symmetric sell-side witness (`markP = 100_000_000`, `feedP = 99_300_000`, `confPad = 0`,
    `edgeBps = 45`, `markLo = 99_250_000`): unfixed Sell quote SUCCEEDS at `99_250_000 > 98_853_150`! -/
theorem amm_unfixed_sell_clamping_counterexample :
    ∃ execP,
      ammUnfixedSellQuote 100000000 99300000 0 45 99250000 = some execP ∧
      execP = 99250000 ∧
      99300000 - (99300000 * 45) / BPS_DEN.toNat < execP ∧
      99300000 - (99300000 * 25) / BPS_DEN.toNat < execP := by
  exact ⟨99250000, by decide, rfl, by decide, by decide⟩

/-- **ADVERSARIAL COUNTEREXAMPLE 3 (Why our clean-room fix ALSO adds `lo > confPad` & `refP > dlt`)**:
    With `markP = 100`, `feedP = 100`, `confPad = 0`, `edgeBps = 10_000` (100% spread), `markLo = 1`,
    the reporter's partial fix `if bid ≥ markLo` STILL passes with `bid = 1` despite `dlt ≥ refP`! -/
theorem amm_partial_sell_fix_floor1_counterexample :
    ammPartialSellFixQuote 100 100 0 10000 1 = some 1 := by
  decide

/-- Exact fail-closed inventory-increasing Buy quote of `OracleAmmMatcher` (lines 1031–1038 after
    Issue #14 Finding 1 clean-room fix): returns `some ask` iff `ask ≤ markHi`, otherwise `none`
    (`AErr.oracleDiverged`)! -/
def ammNonReducingBuyQuote (markP feedP confPad edgeBps markHi : Nat) : Option Nat :=
  let refP := max markP feedP + confPad
  let dlt  := (refP * edgeBps) / BPS_DEN.toNat
  let ask  := refP + dlt
  if ask ≤ markHi then some ask else none

/-- Exact fail-closed inventory-increasing Sell quote of `OracleAmmMatcher` (lines 1039–1050 after
    Issue #14 Finding 1 hardened clean-room fix): requires `lo > confPad`, `refP > dlt`, AND
    `bid ≥ markLo` — ZERO silent clamping up to `markLo` and ZERO silent floor-at-1 underflow! -/
def ammNonReducingSellQuote (markP feedP confPad edgeBps markLo : Nat) : Option Nat :=
  let lo := min markP feedP
  if lo > confPad then
    let refP := lo - confPad
    let dlt  := (refP * edgeBps) / BPS_DEN.toNat
    if refP > dlt then
      let bid := refP - dlt
      if bid ≥ markLo then some bid else none
    else none
  else none

/-- **T8A (`amm_nonreducing_buy_full_edge` — Issue #14 Finding 1 Fail-Closed Guarantee)**:
    1. Every succeeding Buy quote preserves 100% of `edgeBps` (`ask = refP + ⌊refP * edgeBps / 10_000⌋`)
       AND satisfies `ask ≤ markHi` — ZERO silent truncation of `baseSpread`, `skew`, `imp`,
       `quadImp`, `volPad`, `toxicPad`, `basisPad`, or `mktFeeBps`!
    2. Whenever `refP ≤ markHi < ask` (the exact Finding 1 divergence regime), the matcher
       strictly rejects (`none` = `AErr.oracleDiverged`) instead of silently clamping to `markHi`! -/
theorem amm_nonreducing_buy_full_edge (markP feedP confPad edgeBps markHi ask : Nat)
    (hOk : ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask) :
    let refP := max markP feedP + confPad
    let dlt  := (refP * edgeBps) / BPS_DEN.toNat
    ask = refP + dlt ∧
    ask ≤ markHi ∧
    feedP + confPad + dlt ≤ ask ∧
    markP + confPad + dlt ≤ ask := by
  unfold ammNonReducingBuyQuote at hOk
  dsimp only at hOk
  split at hOk
  · rename_i hLe
    injection hOk with hEq
    subst hEq
    refine ⟨rfl, hLe, ?_, ?_⟩ <;> omega
  · cases hOk

theorem amm_nonreducing_buy_rejects_truncated_spread (markP feedP confPad edgeBps markHi : Nat)
    (hTrunc : markHi < (max markP feedP + confPad) + ((max markP feedP + confPad) * edgeBps) / BPS_DEN.toNat) :
    ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = none := by
  unfold ammNonReducingBuyQuote
  dsimp only
  have hNot : ¬ ((max markP feedP + confPad) + ((max markP feedP + confPad) * edgeBps) / BPS_DEN.toNat ≤ markHi) := by
    omega
  simp [hNot]

/-- **T8B (`amm_nonreducing_sell_full_edge` — Issue #14 Finding 1 Hardened Sell Guarantee)**:
    Unconditional sell-side preservation (ZERO `hNoFloor` gap!):
    1. Every succeeding Sell quote satisfies `confPad < min markP feedP`, `dlt < refP`,
       `bid = min markP feedP - confPad - dlt > 0`, `markLo ≤ bid`, AND
       `bid + confPad + dlt ≤ feedP ∧ bid + confPad + dlt ≤ markP`!
    2. Whenever `bid < markLo` OR `lo ≤ confPad` OR `refP ≤ dlt` (including the `markLo = 1`,
       `edgeBps = 10_000` floor-1 edge case!), the hardened matcher strictly rejects (`none`)! -/
theorem amm_nonreducing_sell_full_edge (markP feedP confPad edgeBps markLo bid : Nat)
    (hOk : ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid) :
    let lo   := min markP feedP
    let refP := lo - confPad
    let dlt  := (refP * edgeBps) / BPS_DEN.toNat
    confPad < lo ∧
    dlt < refP ∧
    bid = refP - dlt ∧
    0 < bid ∧
    markLo ≤ bid ∧
    bid + confPad + dlt ≤ feedP ∧
    bid + confPad + dlt ≤ markP := by
  unfold ammNonReducingSellQuote at hOk
  dsimp only at hOk
  split at hOk
  · rename_i h1
    split at hOk
    · rename_i h2
      split at hOk
      · rename_i h3
        injection hOk with hEq
        subst hEq
        have hLoF : min markP feedP ≤ feedP := Nat.min_le_right markP feedP
        have hLoM : min markP feedP ≤ markP := Nat.min_le_left markP feedP
        refine ⟨h1, h2, rfl, by omega, h3, by omega, by omega⟩
      · cases hOk
    · cases hOk
  · cases hOk

theorem amm_nonreducing_sell_rejects_truncated_spread (markP feedP confPad edgeBps markLo : Nat)
    (hTrunc : (min markP feedP - confPad) - ((min markP feedP - confPad) * edgeBps) / BPS_DEN.toNat < markLo) :
    ammNonReducingSellQuote markP feedP confPad edgeBps markLo = none := by
  unfold ammNonReducingSellQuote
  dsimp only
  by_cases h1 : min markP feedP > confPad
  · simp only [h1, ↓reduceIte]
    by_cases h2 : min markP feedP - confPad > (min markP feedP - confPad) * edgeBps / BPS_DEN.toNat
    · simp only [h2, ↓reduceIte]
      have hNot : ¬ ((min markP feedP - confPad) - (min markP feedP - confPad) * edgeBps / BPS_DEN.toNat ≥ markLo) := by
        omega
      simp [hNot]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

theorem amm_nonreducing_sell_rejects_floor1_underflow :
    ammNonReducingSellQuote 100 100 0 10000 1 = none := by
  decide

/-- **T8C (`amm_informed_edge_bounded` — Unconditional Per-Fill & Per-Window Informed-Flow Bound)**:
    Suppose an informed taker knows the true off-chain price `P_true` with drift at most `Δ_max`
    from `feedP` (accumulated over at most `maxFeedAge + K` slots of minority-leader censorship):
      - On ANY Buy fill (`ammNonReducingBuyQuote ... = some ask`) with `P_true ≤ feedP + Δ_max`:
        `P_true - ask ≤ Δ_max - (confPad + dlt)` and fill edge `≤ ((Δ_max - (confPad + dlt)) * maxInv) / POS_SCALE`.
      - On ANY Sell fill (`ammNonReducingSellQuote ... = some bid`) with `feedP ≤ P_true + Δ_max`:
        UNCONDITIONALLY (ZERO `hNoFloor` hypothesis!),
        `bid - P_true ≤ Δ_max - (confPad + dlt)` and fill edge `≤ ((Δ_max - (confPad + dlt)) * maxInv) / POS_SCALE`! -/
theorem amm_informed_buy_edge_bounded
    (markP feedP confPad edgeBps markHi ask P_true Δ_max fillQty maxInv : Nat)
    (hOk    : ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask)
    (hDrift : P_true ≤ feedP + Δ_max)
    (hQty   : fillQty ≤ maxInv) :
    let refP := max markP feedP + confPad
    let dlt  := (refP * edgeBps) / BPS_DEN.toNat
    P_true - ask ≤ Δ_max - (confPad + dlt) ∧
    ((P_true - ask) * fillQty) / POS_SCALE.toNat ≤
      ((Δ_max - (confPad + dlt)) * maxInv) / POS_SCALE.toNat := by
  have ⟨_, _, hFeedGe, _⟩ := amm_nonreducing_buy_full_edge markP feedP confPad edgeBps markHi ask hOk
  have hUnit : P_true - ask ≤ Δ_max - (confPad + (max markP feedP + confPad) * edgeBps / BPS_DEN.toNat) := by
    omega
  refine ⟨hUnit, ?_⟩
  exact Nat.div_le_div_right (Nat.mul_le_mul hUnit hQty)

theorem amm_informed_sell_edge_bounded
    (markP feedP confPad edgeBps markLo bid P_true Δ_max fillQty maxInv : Nat)
    (hOk    : ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid)
    (hDrift : feedP ≤ P_true + Δ_max)
    (hQty   : fillQty ≤ maxInv) :
    let refP := min markP feedP - confPad
    let dlt  := (refP * edgeBps) / BPS_DEN.toNat
    bid - P_true ≤ Δ_max - (confPad + dlt) ∧
    ((bid - P_true) * fillQty) / POS_SCALE.toNat ≤
      ((Δ_max - (confPad + dlt)) * maxInv) / POS_SCALE.toNat := by
  have ⟨_, _, _, _, _, hFeedLe, _⟩ := amm_nonreducing_sell_full_edge markP feedP confPad edgeBps markLo bid hOk
  have hUnit : bid - P_true ≤ Δ_max - (confPad + (min markP feedP - confPad) * edgeBps / BPS_DEN.toNat) := by
    omega
  refine ⟨hUnit, ?_⟩
  exact Nat.div_le_div_right (Nat.mul_le_mul hUnit hQty)

/-- **T8D (`amm_zero_edge_when_spread_covers_drift` — Zero Informed Edge Corollary, Both Sides)**:
    Whenever `confPad + dlt` covers the `maxFeedAge + K` oracle drift (`Δ_max ≤ confPad + dlt`),
    EVERY informed taker's profit is **STRICTLY ZERO** (`P_true ≤ ask` on buys; `bid ≤ P_true` on sells)! -/
theorem amm_zero_edge_when_spread_covers_drift_buy
    (markP feedP confPad edgeBps markHi ask P_true Δ_max : Nat)
    (hOk     : ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask)
    (hDrift  : P_true ≤ feedP + Δ_max)
    (hCovers : Δ_max ≤ confPad + ((max markP feedP + confPad) * edgeBps) / BPS_DEN.toNat) :
    P_true ≤ ask ∧ P_true - ask = 0 := by
  have ⟨_, _, hFeedGe, _⟩ := amm_nonreducing_buy_full_edge markP feedP confPad edgeBps markHi ask hOk
  exact ⟨by omega, by omega⟩

theorem amm_zero_edge_when_spread_covers_drift_sell
    (markP feedP confPad edgeBps markLo bid P_true Δ_max : Nat)
    (hOk     : ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid)
    (hDrift  : feedP ≤ P_true + Δ_max)
    (hCovers : Δ_max ≤ confPad + ((min markP feedP - confPad) * edgeBps) / BPS_DEN.toNat) :
    bid ≤ P_true ∧ bid - P_true = 0 := by
  have ⟨_, _, _, _, _, hFeedLe, _⟩ := amm_nonreducing_sell_full_edge markP feedP confPad edgeBps markLo bid hOk
  exact ⟨by omega, by omega⟩

/-! ===========================================================================
    SECTION 3: S3 — ANY-TAKER PYTH-V2 STALENESS BOUND (NO LEADER REQUIRED)
    =========================================================================== -/

/-- **T8E (`amm_any_taker_pyth_staleness_buy_edge_bounded` — S3 Any-Taker Adversary)**:
    On Pyth V2 (`feedType`, `maxFeedAge` in seconds), ANY non-leader taker can trade against an
    on-chain feed up to `maxFeedAge` seconds old (without being a leader) whenever the true
    off-chain price drifted by at most `Δ_age` (`P_true ≤ feedP + Δ_age`), and pays at least
    core `takerFeeBps` on the trade (`takerFee = ⌊ask * takerFeeBps / 10_000⌋`).
    Proves that on ANY succeeding Buy fill (`fillQty ≤ maxInv`):
      1. Net per-unit taker edge after core `takerFee` is bounded by:
         `P_true - (ask + takerFee) ≤ Δ_age - (confPad + dlt + takerFee)`.
      2. Total fill edge is bounded by `((Δ_age - (confPad + dlt + takerFee)) * maxInv) / POS_SCALE`.
      3. **Zero-edge condition**: whenever `Δ_age ≤ confPad + dlt + takerFee`, EVERY non-leader
         taker's net profit is **STRICTLY ZERO** (`P_true ≤ ask + takerFee`)!
    (Residual skilled flow when `Δ_age > confPad + dlt + takerFee` is explicitly classified as
    a bounded product-risk term in `Composition.lean`.) -/
theorem amm_any_taker_pyth_staleness_buy_edge_bounded
    (markP feedP confPad edgeBps markHi ask P_true Δ_age takerFee fillQty maxInv : Nat)
    (hOk    : ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask)
    (hDrift : P_true ≤ feedP + Δ_age)
    (hQty   : fillQty ≤ maxInv) :
    let refP := max markP feedP + confPad
    let dlt  := (refP * edgeBps) / BPS_DEN.toNat
    P_true - (ask + takerFee) ≤ Δ_age - (confPad + dlt + takerFee) ∧
    ((P_true - (ask + takerFee)) * fillQty) / POS_SCALE.toNat ≤
      ((Δ_age - (confPad + dlt + takerFee)) * maxInv) / POS_SCALE.toNat ∧
    (Δ_age ≤ confPad + dlt + takerFee → P_true ≤ ask + takerFee ∧ P_true - (ask + takerFee) = 0) := by
  have ⟨_, _, hFeedGe, _⟩ := amm_nonreducing_buy_full_edge markP feedP confPad edgeBps markHi ask hOk
  have hUnit : P_true - (ask + takerFee) ≤
      Δ_age - (confPad + (max markP feedP + confPad) * edgeBps / BPS_DEN.toNat + takerFee) := by
    omega
  refine ⟨hUnit, Nat.div_le_div_right (Nat.mul_le_mul hUnit hQty), fun hCov => ⟨by omega, by omega⟩⟩

/-- **T8F (`amm_any_taker_pyth_staleness_sell_edge_bounded` — S3 Any-Taker Sell Side)**:
    Symmetric unconditional any-taker Pyth-staleness bound on Sell fills (`feedP ≤ P_true + Δ_age`,
    ZERO `hNoFloor` hypothesis thanks to our hardened `lo > confPad` and `refP > dlt` guards!). -/
theorem amm_any_taker_pyth_staleness_sell_edge_bounded
    (markP feedP confPad edgeBps markLo bid P_true Δ_age takerFee fillQty maxInv : Nat)
    (hOk    : ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid)
    (hDrift : feedP ≤ P_true + Δ_age)
    (hQty   : fillQty ≤ maxInv) :
    let refP := min markP feedP - confPad
    let dlt  := (refP * edgeBps) / BPS_DEN.toNat
    (bid - takerFee) - P_true ≤ Δ_age - (confPad + dlt + takerFee) ∧
    (((bid - takerFee) - P_true) * fillQty) / POS_SCALE.toNat ≤
      ((Δ_age - (confPad + dlt + takerFee)) * maxInv) / POS_SCALE.toNat ∧
    (Δ_age ≤ confPad + dlt + takerFee → bid ≤ P_true + takerFee ∧ (bid - takerFee) - P_true = 0) := by
  have ⟨_, _, _, _, _, hFeedLe, _⟩ := amm_nonreducing_sell_full_edge markP feedP confPad edgeBps markLo bid hOk
  have hUnit : (bid - takerFee) - P_true ≤
      Δ_age - (confPad + (min markP feedP - confPad) * edgeBps / BPS_DEN.toNat + takerFee) := by
    omega
  refine ⟨hUnit, Nat.div_le_div_right (Nat.mul_le_mul hUnit hQty), fun hCov => ⟨by omega, by omega⟩⟩

/-! ===========================================================================
    SECTION 4: DEPLOYED-HANDLER REFINEMENT OF `OracleAmmMatcher.oracleAmmQuoteBody`
    (Direct compiled `SolanaM` link from deployed `OracleAmmMatcher.lean` to T8 & S3!)
    =========================================================================== -/

/-- Zero-admin immutability of deployed `OracleAmmMatcher`: Op 1 (`UpdateOracleAmm`) and
    Op 3 (`BurnAmmOwner`) unconditionally fail with `PErr.unauthorized`. -/
theorem compiled_amm_op1_update_fails (input : Ptr) (s : SvmState) :
    OracleAmmMatcher.handleUpdateOracleAmm input s = .err PErr.unauthorized s := rfl

theorem compiled_amm_op3_burn_fails (input : Ptr) (s : SvmState) :
    OracleAmmMatcher.handleBurnAmmOwner input s = .err PErr.unauthorized s := rfl

/-- Stack-only state transition: drops `stackSp` by at most `k` bytes, never raises `stackSp`,
    and preserves EVERY byte at or above `ACC_MEM_LO` (`0x400000000`, all account memory!). -/
private def StackDropLe {α : Type} (k : Nat) (m : SolanaM α) : Prop :=
  ∀ s r s', k ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    m s = .ok r s' →
    s.stackSp.toNat - k ≤ s'.stackSp.toNat ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s'.mem a = s.mem a)

private theorem stackDrop_of_pureM {α : Type} {m : SolanaM α} (hP : PureM m) : StackDropLe 0 m := by
  intro s r s' _ _ h; rw [hP s r s' h]; exact ⟨by omega, Nat.le_refl _, fun _ _ => rfl⟩

private theorem stackDrop_mulDiv64 (a b d : UInt64) : StackDropLe 8 (Math.mulDiv64 a b d) := by
  intro s r s' hSp hHi h
  have ⟨_, _, hsp, hmem⟩ := Math.mulDiv64_ok_spec a b d r s s' hSp h
  have hAccGtStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  refine ⟨?_, ?_, fun x hx => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
  · rcases hsp with hEq | hEq <;> rw [hEq]
    · omega
    · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]; change s.stackSp.toNat - 8 ≤ s.stackSp.toNat - 8; omega
  · rcases hsp with hEq | hEq <;> rw [hEq]
    · exact Nat.le_refl _
    · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]; change s.stackSp.toNat - 8 ≤ s.stackSp.toNat; omega

private theorem stackDrop_mulDiv64Ceil (a b d : UInt64) : StackDropLe 8 (Math.mulDiv64Ceil a b d) := by
  intro s r s' hSp hHi h
  have ⟨_, _, hsp, hmem⟩ := Math.mulDiv64Ceil_ok_spec a b d r s s' hSp h
  have hAccGtStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  refine ⟨?_, ?_, fun x hx => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
  · rcases hsp with hEq | hEq <;> rw [hEq]
    · omega
    · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]; change s.stackSp.toNat - 8 ≤ s.stackSp.toNat - 8; omega
  · rcases hsp with hEq | hEq <;> rw [hEq]
    · exact Nat.le_refl _
    · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]; change s.stackSp.toNat - 8 ≤ s.stackSp.toNat; omega

/-- Full spec of `OracleAdapter.getClockSlotAndTs`: returns `(s.slot, s.unixTimestamp)`,
    drops `stackSp` by 40 bytes, and preserves EVERY byte `≥ ACC_MEM_LO`! -/
private theorem getClockSlotAndTs_spec (s : SvmState) (r : UInt64 × UInt64) (s' : SvmState)
    (hSp : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : OracleAdapter.getClockSlotAndTs s = .ok r s') :
    r = (s.slot, s.unixTimestamp) ∧
    s.stackSp.toNat - 40 ≤ s'.stackSp.toNat ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s'.mem a = s.mem a) := by
  unfold OracleAdapter.getClockSlotAndTs stackAlloc rawStackAlloc sysGetClock at h
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, pure_ok_iff] at h
  rcases h with ⟨buf, sA, hA, rc, sC, hC, _, _, ⟨hRc0, rfl⟩, sl, _, ⟨hSl, rfl⟩, ts, _, ⟨hTs, rfl⟩, hR, rfl⟩
  cases hA
  have h40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have hBufNat : (s.stackSp - ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)).toNat = s.stackSp.toNat - 40 := by
    rw [h40, u64_sub_toNat_noWrap (by change 40 ≤ s.stackSp.toNat; omega)]; rfl
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt64 : STACK_MEM_HI.toNat + 40 < 2 ^ 64 := by decide
  have hBufLeHi : (s.stackSp - ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)).toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  split at hC
  · cases hC; simp at hRc0
  · cases hC
    let b := s.stackSp - ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)
    have hbNat : b.toNat = s.stackSp.toNat - 40 := hBufNat
    have hbLeHi : b.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
    have hb8  : (b + 8).toNat = b.toNat + 8 := by
      rw [UInt64.toNat_add]; change (b.toNat + 8) % 2 ^ 64 = b.toNat + 8; omega
    have hb16 : (b + 16).toNat = b.toNat + 16 := by
      rw [UInt64.toNat_add]; change (b.toNat + 16) % 2 ^ 64 = b.toNat + 16; omega
    have hb24 : (b + 24).toNat = b.toNat + 24 := by
      rw [UInt64.toNat_add]; change (b.toNat + 24) % 2 ^ 64 = b.toNat + 24; omega
    have hb32 : (b + 32).toNat = b.toNat + 32 := by
      rw [UInt64.toNat_add]; change (b.toNat + 32) % 2 ^ 64 = b.toNat + 32; omega
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hSlEq : sl = s.slot := by
      rw [hSl, u64_add_0]
      change (((((({ s with stackSp := b }.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64 (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).readU64 b) = s.slot
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          SvmState.readU64_writeU64_same]
    have hTsEq : ts = s.unixTimestamp := by
      rw [hTs]; exact SvmState.readU64_writeU64_same _ _ _
    have hMemEq : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ((((({ s with stackSp := b }.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64 (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).mem a = s.mem a := by
      intro a ha
      rw [mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega)]
    exact ⟨by rw [hR, hSlEq, hTsEq], by change s.stackSp.toNat - 40 ≤ b.toNat; omega,
           by change b.toNat ≤ s.stackSp.toNat; omega, hMemEq⟩

private theorem readU8_eq_of_memAbove {sA sB : SvmState}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sB.mem x)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) : sA.readU8 a = sB.readU8 a :=
  hMem a ha

private theorem readU16_eq_of_memAbove {sA sB : SvmState}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sB.mem x)
    {a : UInt64} (haLo : ACC_MEM_LO.toNat ≤ a.toNat) (haHi : a.toNat + 2 ≤ 2 ^ 64) :
    sA.readU16 a = sB.readU16 a := by
  have h1 : (a + 1).toNat = a.toNat + 1 := by
    rw [UInt64.toNat_add]; change (a.toNat + 1) % 2 ^ 64 = a.toNat + 1; omega
  unfold SvmState.readU16
  rw [hMem a haLo, hMem (a + 1) (by omega)]

private theorem readU32_eq_of_memAbove {sA sB : SvmState}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sB.mem x)
    {a : UInt64} (haLo : ACC_MEM_LO.toNat ≤ a.toNat) (haHi : a.toNat + 4 ≤ 2 ^ 64) :
    sA.readU32 a = sB.readU32 a := by
  have h1 : (a + 1).toNat = a.toNat + 1 := by
    rw [UInt64.toNat_add]; change (a.toNat + 1) % 2 ^ 64 = a.toNat + 1; omega
  have h2 : (a + 2).toNat = a.toNat + 2 := by
    rw [UInt64.toNat_add]; change (a.toNat + 2) % 2 ^ 64 = a.toNat + 2; omega
  have h3 : (a + 3).toNat = a.toNat + 3 := by
    rw [UInt64.toNat_add]; change (a.toNat + 3) % 2 ^ 64 = a.toNat + 3; omega
  unfold SvmState.readU32
  rw [hMem a haLo, hMem (a + 1) (by omega), hMem (a + 2) (by omega), hMem (a + 3) (by omega)]

private theorem readU64_eq_of_memAbove {sA sB : SvmState}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sB.mem x)
    {a : UInt64} (haLo : ACC_MEM_LO.toNat ≤ a.toNat) (haHi : a.toNat + 8 ≤ 2 ^ 64) :
    sA.readU64 a = sB.readU64 a :=
  readU64_eq_of_memEqRange haHi fun x hx => hMem x (by unfold inSpan at hx; omega)

private theorem pubkeyEq_of_memAbove {sA sB : SvmState}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sB.mem x)
    {p q : Ptr} (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpHi : p.toNat + 32 ≤ 2 ^ 64)
    (hqLo : ACC_MEM_LO.toNat ≤ q.toNat) (hqHi : q.toNat + 32 ≤ 2 ^ 64)
    {b : Bool} (h : pubkeyEq p q sA = .ok b sA) :
    pubkeyEq p q sB = .ok b sB := by
  rw [pubkeyEq_ok_iff] at h ⊢
  refine ⟨?_, rfl⟩
  have hEq : ∀ k : UInt64, k.toNat + 8 ≤ 32 →
      sA.readU64 (p + k) = sB.readU64 (p + k) ∧ sA.readU64 (q + k) = sB.readU64 (q + k) := fun k hk => by
    have hpK : (p + k).toNat = p.toNat + k.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hqK : (q + k).toNat = q.toNat + k.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨readU64_eq_of_memAbove hMem (by omega) (by omega), readU64_eq_of_memAbove hMem (by omega) (by omega)⟩
  have h0 := hEq 0 (by decide); have h8 := hEq 8 (by decide)
  have h16 := hEq 16 (by decide); have h24 := hEq 24 (by decide)
  simp only [UInt64.add_zero] at h0
  rw [h.1]; unfold readPubkey
  rw [h0.1, h0.2, h8.1, h8.2, h16.1, h16.2, h24.1, h24.2]

private theorem divU128By64_indep {hi lo denom r : UInt64} {sA sB : SvmState}
    (h : OracleAdapter.divU128By64 hi lo denom sA = .ok r sA) :
    OracleAdapter.divU128By64 hi lo denom sB = .ok r sB := by
  unfold OracleAdapter.divU128By64 at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩
  rw [require_ok_iff] at h1; rcases h1 with ⟨hd, rfl⟩
  rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hd, rfl⟩, ?_⟩
  by_cases h0 : (hi == 0) = true
  · simp only [h0, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, h2, h⟩
    rw [require_ok_iff] at h2; rcases h2 with ⟨h2c, rfl⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨h2c, rfl⟩, ?_⟩
    rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩

private theorem scaleU64ToE6_indep {val negExp r : UInt64} {sA sB : SvmState}
    (h : OracleAdapter.scaleU64ToE6 val negExp sA = .ok r sA) :
    OracleAdapter.scaleU64ToE6 val negExp sB = .ok r sB := by
  unfold OracleAdapter.scaleU64ToE6 at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩
  rw [require_ok_iff] at h1; rcases h1 with ⟨hc, rfl⟩
  rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc, rfl⟩, ?_⟩
  by_cases h1 : (negExp == 6) = true
  · simp only [h1, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h2 : negExp > 6
    · simp only [h2, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
    · simp only [h2, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨_, _, h3, h⟩
      rw [require_ok_iff] at h3; rcases h3 with ⟨hc2, rfl⟩
      rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc2, rfl⟩, ?_⟩
      rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩

private theorem scaleU128ToE6_indep {hi lo dec r : UInt64} {sA sB : SvmState}
    (h : OracleAdapter.scaleU128ToE6 hi lo dec sA = .ok r sA) :
    OracleAdapter.scaleU128ToE6 hi lo dec sB = .ok r sB := by
  unfold OracleAdapter.scaleU128ToE6 at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩
  rw [require_ok_iff] at h1; rcases h1 with ⟨hc, rfl⟩
  rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc, rfl⟩, ?_⟩
  by_cases h1 : dec ≥ 6
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : (dec == 6) = true
    · simp only [h2, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨_, _, h3, h⟩
      rw [require_ok_iff] at h3; rcases h3 with ⟨hc2, rfl⟩
      rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc2, rfl⟩, ?_⟩
      rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact divU128By64_indep h
  · simp only [h1, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, h2, h⟩
    rw [require_ok_iff] at h2; rcases h2 with ⟨hc2, rfl⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc2, rfl⟩, ?_⟩
    exact scaleU64ToE6_indep h

private theorem pureM_divU128By64 (hi lo denom : UInt64) :
    PureM (OracleAdapter.divU128By64 hi lo denom) := by
  intro s r s' h; unfold OracleAdapter.divU128By64 at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩
  rw [require_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
  split at h
  · rw [pure_ok_iff] at h; exact h.2
  · rw [bind_ok_iff] at h; rcases h with ⟨_, _, h2, h⟩
    rw [require_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩
    rw [pure_ok_iff] at h; exact h.2

private theorem pureM_scaleU64ToE6 (val negExp : UInt64) :
    PureM (OracleAdapter.scaleU64ToE6 val negExp) := by
  intro s r s' h; unfold OracleAdapter.scaleU64ToE6 at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩
  rw [require_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
  split at h
  · rw [pure_ok_iff] at h; exact h.2
  · split at h
    · rw [pure_ok_iff] at h; exact h.2
    · rw [bind_ok_iff] at h; rcases h with ⟨_, _, h2, h⟩
      rw [require_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩
      rw [pure_ok_iff] at h; exact h.2

private theorem pureM_scaleU128ToE6 (hi lo dec : UInt64) :
    PureM (OracleAdapter.scaleU128ToE6 hi lo dec) := by
  intro s r s' h; unfold OracleAdapter.scaleU128ToE6 at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩
  rw [require_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
  split at h
  · split at h
    · rw [bind_ok_iff] at h; rcases h with ⟨_, _, h2, h⟩
      rw [require_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩
      rw [pure_ok_iff] at h; exact h.2
    · exact pureM_divU128By64 hi lo _ _ r s' h
  · rw [bind_ok_iff] at h; rcases h with ⟨_, _, h2, h⟩
    rw [require_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩
    exact pureM_scaleU64ToE6 lo dec _ r s' h

/-- `OracleAdapter.parseOracleFeed` depends ONLY on account memory `≥ ACC_MEM_LO` (never on stack!). -/
private theorem parseOracleFeed_of_memAbove
    {sA sB : SvmState}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sB.mem x)
    (feed : AccountView) (expKeyPtr expOwnerPtr expFidPtr : Ptr)
    (feedType : UInt8) (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64)
    (hFeedLo : ACC_MEM_LO.toNat ≤ feed.toNat)
    (hFeedHi : feed.toNat + 88 + (sB.readU64 (feed + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hKeyLo : ACC_MEM_LO.toNat ≤ expKeyPtr.toNat) (hKeyHi : expKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ expOwnerPtr.toNat) (hOwnHi : expOwnerPtr.toNat + 32 ≤ 2 ^ 64)
    (hFidLo : ACC_MEM_LO.toNat ≤ expFidPtr.toNat) (hFidHi : expFidPtr.toNat + 32 ≤ 2 ^ 64)
    {r : UInt64 × UInt64}
    (h : OracleAdapter.parseOracleFeed feed expKeyPtr expOwnerPtr expFidPtr
           feedType pinFid allowStale maxAge curSlot curTs sA = .ok r sA) :
    OracleAdapter.parseOracleFeed feed expKeyPtr expOwnerPtr expFidPtr
      feedType pinFid allowStale maxAge curSlot curTs sB = .ok r sB := by
  have hAddNW : ∀ (base off : UInt64), base.toNat + off.toNat < 2 ^ 64 →
      (base + off).toNat = base.toNat + off.toNat := fun base off hlt => by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hlt
  have hKP : (AccountView.keyPtr feed).toNat = feed.toNat + 8 := by
    change (feed + 8).toNat = feed.toNat + 8; exact hAddNW feed 8 (by change feed.toNat + 8 < 2 ^ 64; omega)
  have hOP : (AccountView.ownerPtr feed).toNat = feed.toNat + 40 := by
    change (feed + 40).toNat = feed.toNat + 40; exact hAddNW feed 40 (by change feed.toNat + 40 < 2 ^ 64; omega)
  have hLP : (feed + ABI.accDataLenOffset).toNat = feed.toNat + 80 := by
    change (feed + 80).toNat = feed.toNat + 80; exact hAddNW feed 80 (by change feed.toNat + 80 < 2 ^ 64; omega)
  have hDP : (AccountView.dataPtr feed).toNat = feed.toNat + 88 := by
    change (feed + 88).toNat = feed.toNat + 88; exact hAddNW feed 88 (by change feed.toNat + 88 < 2 ^ 64; omega)
  have hdLenEq : sA.readU64 (feed + ABI.accDataLenOffset) = sB.readU64 (feed + ABI.accDataLenOffset) :=
    readU64_eq_of_memAbove hMem (by omega) (by omega)
  have hRd8 : ∀ (off : UInt64), off.toNat + 1 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat →
      sA.readU8 (AccountView.dataPtr feed + off) = sB.readU8 (AccountView.dataPtr feed + off) := fun off ho => by
    have := hAddNW (AccountView.dataPtr feed) off (by omega)
    exact readU8_eq_of_memAbove hMem (by omega)
  have hRd32 : ∀ (off : UInt64), off.toNat + 4 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat →
      sA.readU32 (AccountView.dataPtr feed + off) = sB.readU32 (AccountView.dataPtr feed + off) := fun off ho => by
    have := hAddNW (AccountView.dataPtr feed) off (by omega)
    exact readU32_eq_of_memAbove hMem (by omega) (by omega)
  have hRd64 : ∀ (off : UInt64), off.toNat + 8 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat →
      sA.readU64 (AccountView.dataPtr feed + off) = sB.readU64 (AccountView.dataPtr feed + off) := fun off ho => by
    have := hAddNW (AccountView.dataPtr feed) off (by omega)
    exact readU64_eq_of_memAbove hMem (by omega) (by omega)
  unfold OracleAdapter.parseOracleFeed AccountView.dataLen at h ⊢
  rw [bind_ok_iff] at h; rcases h with ⟨bK, st, hK, h⟩
  rw [pubkeyEq_ok_iff] at hK; rcases hK with ⟨hKb, hst⟩; subst st
  have hK' := pubkeyEq_of_memAbove hMem (by omega) (by omega) hKeyLo hKeyHi ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨hKb, rfl⟩)
  rw [bind_ok_iff] at h; rcases h with ⟨_, st, hRK, h⟩; rw [require_ok_iff] at hRK; rcases hRK with ⟨hRKc, hst⟩; subst st
  rw [bind_ok_iff] at h; rcases h with ⟨bO, st, hO, h⟩
  rw [pubkeyEq_ok_iff] at hO; rcases hO with ⟨hOb, hst⟩; subst st
  have hO' := pubkeyEq_of_memAbove hMem (by omega) (by omega) hOwnLo hOwnHi ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨hOb, rfl⟩)
  rw [bind_ok_iff] at h; rcases h with ⟨_, st, hRO, h⟩; rw [require_ok_iff] at hRO; rcases hRO with ⟨hROc, hst⟩; subst st
  rw [bind_ok_iff] at h; rcases h with ⟨dLen, st, hDL, h⟩; rw [rawLoadU64_ok_iff] at hDL; rcases hDL with ⟨hdLenA, hst⟩; subst st
  rw [bind_ok_iff]; refine ⟨bK, sB, hK', ?_⟩
  rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hRKc, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨bO, sB, hO', ?_⟩
  rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hROc, rfl⟩, ?_⟩
  rw [bind_ok_iff]; refine ⟨dLen, sB, (rawLoadU64_ok_iff _ _ _ _).mpr ⟨by rw [← hdLenEq, hdLenA], rfl⟩, ?_⟩
  have hdLenB : dLen = sB.readU64 (feed + ABI.accDataLenOffset) := by rw [← hdLenEq, hdLenA]
  by_cases hC : (feedType == OracleAdapter.FEED_CUSTOM) = true
  · simp only [hC, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h1, h⟩; rw [require_ok_iff] at h1; rcases h1 with ⟨hc1, hst⟩; subst st
    have hSz : 32 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      have h32 : OracleAdapter.FeedOff.size.toNat = 32 := rfl
      rw [← h32, ← hdLenB]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hc1)
    rw [bind_ok_iff] at h; rcases h with ⟨mg, st, h2, h⟩; rw [loadU32_ok_iff] at h2; rcases h2 with ⟨hmg, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h3, h⟩; rw [require_ok_iff] at h3; rcases h3 with ⟨hc3, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨pr, st, h4, h⟩; rw [loadU64_ok_iff] at h4; rcases h4 with ⟨hpr, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨cf, st, h5, h⟩; rw [loadU64_ok_iff] at h5; rcases h5 with ⟨hcf, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨ps, st, h6, h⟩; rw [loadU64_ok_iff] at h6; rcases h6 with ⟨hps, hst⟩; subst st
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc1, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨mg, sB, (loadU32_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd32 _ (by change 0 + 4 ≤ _; omega), hmg], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc3, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨pr, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 8 + 8 ≤ _; omega), hpr], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨cf, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 16 + 8 ≤ _; omega), hcf], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨ps, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 24 + 8 ≤ _; omega), hps], rfl⟩, ?_⟩
    by_cases hFr : (!((decide (curSlot ≥ ps) && decide (curSlot - ps ≤ maxAge)))) = true
    · simp only [hFr, ↓reduceIte] at h ⊢
      by_cases hAl : allowStale = true
      · simp only [hAl, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
      · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h
    · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨_, st, h7, h⟩; rw [require_ok_iff] at h7; rcases h7 with ⟨hc7, hst⟩; subst st
      rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc7, rfl⟩, ?_⟩
      rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
  simp only [hC, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hP : (feedType == OracleAdapter.FEED_PYTH_V2) = true
  · simp only [hP, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h1, h⟩; rw [require_ok_iff] at h1; rcases h1 with ⟨hc1, hst⟩; subst st
    have hSz : 133 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      have h133 : OracleAdapter.PythOff.minSize.toNat = 133 := rfl
      rw [← h133, ← hdLenB]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hc1)
    rw [bind_ok_iff] at h; rcases h with ⟨dc, st, h2, h⟩; rw [loadU64_ok_iff] at h2; rcases h2 with ⟨hdc, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h3, h⟩; rw [require_ok_iff] at h3; rcases h3 with ⟨hc3, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨vl, st, h4, h⟩; rw [loadU8_ok_iff] at h4; rcases h4 with ⟨hvl, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h5, h⟩; rw [require_ok_iff] at h5; rcases h5 with ⟨hc5, hst⟩; subst st
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc1, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨dc, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 0 + 8 ≤ _; omega), hdc], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc3, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨vl, sB, (loadU8_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd8 _ (by change 40 + 1 ≤ _; omega), hvl], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc5, rfl⟩, ?_⟩
    by_cases hp : pinFid = true
    · simp only [hp, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨bf, st, hbf, h⟩
      rw [pubkeyEq_ok_iff] at hbf; rcases hbf with ⟨hbfE, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨_, st, hrf, h⟩; rw [require_ok_iff] at hrf; rcases hrf with ⟨hrfc, hst⟩; subst st
      have hFOff : (AccountView.dataPtr feed + OracleAdapter.PythOff.feedId).toNat = (AccountView.dataPtr feed).toNat + 41 :=
        hAddNW _ _ (by have : OracleAdapter.PythOff.feedId.toNat = 41 := rfl; omega)
      have hbf' := pubkeyEq_of_memAbove hMem (by omega) (by omega) hFidLo hFidHi ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨hbfE, rfl⟩)
      rw [bind_ok_iff]; refine ⟨bf, sB, hbf', ?_⟩
      rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hrfc, rfl⟩, ?_⟩
      rw [bind_ok_iff] at h; rcases h with ⟨rp, st, h6, h⟩; rw [loadU64_ok_iff] at h6; rcases h6 with ⟨hrp, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨rc, st, h7, h⟩; rw [loadU64_ok_iff] at h7; rcases h7 with ⟨hrc, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨re, st, h8, h⟩; rw [loadU32_ok_iff] at h8; rcases h8 with ⟨hre, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨pt, st, h9, h⟩; rw [loadU64_ok_iff] at h9; rcases h9 with ⟨hpt, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨ps, st, h10, h⟩; rw [loadU64_ok_iff] at h10; rcases h10 with ⟨hps, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨_, st, h11, h⟩; rw [require_ok_iff] at h11; rcases h11 with ⟨hc11, hst⟩; subst st
      rw [bind_ok_iff]; refine ⟨rp, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 73 + 8 ≤ _; omega), hrp], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨rc, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 81 + 8 ≤ _; omega), hrc], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨re, sB, (loadU32_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd32 _ (by change 89 + 4 ≤ _; omega), hre], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨pt, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 93 + 8 ≤ _; omega), hpt], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨ps, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 125 + 8 ≤ _; omega), hps], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc11, rfl⟩, ?_⟩
      by_cases hFr : (!((pt >>> 63 == 0) && (curTs >>> 63 == 0) &&
          ((decide (curTs ≥ pt) && decide (curTs - pt ≤ maxAge)) ||
           (decide (pt > curTs) && decide (pt - curTs ≤ 30))) && decide (ps ≤ curSlot))) = true
      · simp only [hFr, ↓reduceIte] at h ⊢
        by_cases hAl : allowStale = true
        · simp only [hAl, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
        · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h
      · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hNeg : ((re &&& 0x80000000) != 0) = true
        · simp only [hNeg, ↓reduceIte] at h ⊢
          rw [bind_ok_iff] at h; rcases h with ⟨pE, sP1, hP1, h⟩
          have hsP1 := pureM_scaleU64ToE6 _ _ _ _ _ hP1; subst sP1
          rw [bind_ok_iff] at h; rcases h with ⟨cE, sP2, hP2, h⟩
          have hsP2 := pureM_scaleU64ToE6 _ _ _ _ _ hP2; subst sP2
          rw [bind_ok_iff] at h; rcases h with ⟨_, st, h12, h⟩; rw [require_ok_iff] at h12; rcases h12 with ⟨hc12, hst⟩; subst st
          rw [bind_ok_iff]; refine ⟨pE, sB, scaleU64ToE6_indep hP1, ?_⟩
          rw [bind_ok_iff]; refine ⟨cE, sB, scaleU64ToE6_indep hP2, ?_⟩
          rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc12, rfl⟩, ?_⟩
          rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
        · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [bind_ok_iff] at h; rcases h with ⟨_, st, h12, h⟩; rw [require_ok_iff] at h12; rcases h12 with ⟨hc12, hst⟩; subst st
          rw [bind_ok_iff] at h; rcases h with ⟨_, st, h13, h⟩; rw [require_ok_iff] at h13; rcases h13 with ⟨hc13, hst⟩; subst st
          rw [bind_ok_iff] at h; rcases h with ⟨_, st, h14, h⟩; rw [require_ok_iff] at h14; rcases h14 with ⟨hc14, hst⟩; subst st
          rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc12, rfl⟩, ?_⟩
          rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc13, rfl⟩, ?_⟩
          rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc14, rfl⟩, ?_⟩
          rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨rp, st, h6, h⟩; rw [loadU64_ok_iff] at h6; rcases h6 with ⟨hrp, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨rc, st, h7, h⟩; rw [loadU64_ok_iff] at h7; rcases h7 with ⟨hrc, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨re, st, h8, h⟩; rw [loadU32_ok_iff] at h8; rcases h8 with ⟨hre, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨pt, st, h9, h⟩; rw [loadU64_ok_iff] at h9; rcases h9 with ⟨hpt, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨ps, st, h10, h⟩; rw [loadU64_ok_iff] at h10; rcases h10 with ⟨hps, hst⟩; subst st
      rw [bind_ok_iff] at h; rcases h with ⟨_, st, h11, h⟩; rw [require_ok_iff] at h11; rcases h11 with ⟨hc11, hst⟩; subst st
      rw [bind_ok_iff]; refine ⟨rp, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 73 + 8 ≤ _; omega), hrp], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨rc, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 81 + 8 ≤ _; omega), hrc], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨re, sB, (loadU32_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd32 _ (by change 89 + 4 ≤ _; omega), hre], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨pt, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 93 + 8 ≤ _; omega), hpt], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨ps, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 125 + 8 ≤ _; omega), hps], rfl⟩, ?_⟩
      rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc11, rfl⟩, ?_⟩
      by_cases hFr : (!((pt >>> 63 == 0) && (curTs >>> 63 == 0) &&
          ((decide (curTs ≥ pt) && decide (curTs - pt ≤ maxAge)) ||
           (decide (pt > curTs) && decide (pt - curTs ≤ 30))) && decide (ps ≤ curSlot))) = true
      · simp only [hFr, ↓reduceIte] at h ⊢
        by_cases hAl : allowStale = true
        · simp only [hAl, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
        · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h
      · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hNeg : ((re &&& 0x80000000) != 0) = true
        · simp only [hNeg, ↓reduceIte] at h ⊢
          rw [bind_ok_iff] at h; rcases h with ⟨pE, sP1, hP1, h⟩
          have hsP1 := pureM_scaleU64ToE6 _ _ _ _ _ hP1; subst sP1
          rw [bind_ok_iff] at h; rcases h with ⟨cE, sP2, hP2, h⟩
          have hsP2 := pureM_scaleU64ToE6 _ _ _ _ _ hP2; subst sP2
          rw [bind_ok_iff] at h; rcases h with ⟨_, st, h12, h⟩; rw [require_ok_iff] at h12; rcases h12 with ⟨hc12, hst⟩; subst st
          rw [bind_ok_iff]; refine ⟨pE, sB, scaleU64ToE6_indep hP1, ?_⟩
          rw [bind_ok_iff]; refine ⟨cE, sB, scaleU64ToE6_indep hP2, ?_⟩
          rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc12, rfl⟩, ?_⟩
          rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
        · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [bind_ok_iff] at h; rcases h with ⟨_, st, h12, h⟩; rw [require_ok_iff] at h12; rcases h12 with ⟨hc12, hst⟩; subst st
          rw [bind_ok_iff] at h; rcases h with ⟨_, st, h13, h⟩; rw [require_ok_iff] at h13; rcases h13 with ⟨hc13, hst⟩; subst st
          rw [bind_ok_iff] at h; rcases h with ⟨_, st, h14, h⟩; rw [require_ok_iff] at h14; rcases h14 with ⟨hc14, hst⟩; subst st
          rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc12, rfl⟩, ?_⟩
          rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc13, rfl⟩, ?_⟩
          rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc14, rfl⟩, ?_⟩
          rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
  simp only [hP, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hCL : (feedType == OracleAdapter.FEED_CHAINLINK) = true
  · simp only [hCL, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h1, h⟩; rw [require_ok_iff] at h1; rcases h1 with ⟨hc1, hst⟩; subst st
    have hSz : 248 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      have h248 : (OracleAdapter.ChainlinkOff.headerTotal + OracleAdapter.ChainlinkOff.entrySize).toNat = 248 := rfl
      rw [← h248, ← hdLenB]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hc1)
    rw [bind_ok_iff] at h; rcases h with ⟨dc, st, h2, h⟩; rw [loadU64_ok_iff] at h2; rcases h2 with ⟨hdc, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h3, h⟩; rw [require_ok_iff] at h3; rcases h3 with ⟨hc3, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨vr, st, h4, h⟩; rw [loadU8_ok_iff] at h4; rcases h4 with ⟨hvr, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h5, h⟩; rw [require_ok_iff] at h5; rcases h5 with ⟨hc5, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨dec, st, h6, h⟩; rw [loadU8_ok_iff] at h6; rcases h6 with ⟨hdec, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨rid, st, h7, h⟩; rw [loadU32_ok_iff] at h7; rcases h7 with ⟨hrid, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨ll, st, h8, h⟩; rw [loadU32_ok_iff] at h8; rcases h8 with ⟨hll, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨lc, st, h9, h⟩; rw [loadU32_ok_iff] at h9; rcases h9 with ⟨hlc, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h10, h⟩; rw [require_ok_iff] at h10; rcases h10 with ⟨hc10, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h11, h⟩; rw [require_ok_iff] at h11; rcases h11 with ⟨hc11, hst⟩; subst st
    have hEntLe : (OracleAdapter.ChainlinkOff.headerTotal +
        ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64) * OracleAdapter.ChainlinkOff.entrySize +
        OracleAdapter.ChainlinkOff.entrySize).toNat ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      rw [← hdLenB]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hc11)
    let eOff := OracleAdapter.ChainlinkOff.headerTotal +
        ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64) * OracleAdapter.ChainlinkOff.entrySize
    have hEOffNW : eOff.toNat + 48 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      have hModLe : ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64).toNat < 2 ^ 32 := by
        have hlt : ll.toUInt64.toNat < 2 ^ 32 := ll.toNat_lt
        have hpos : 0 < ll.toUInt64.toNat := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc10
          exact UInt64.lt_iff_toNat_lt.mp hc10.2
        exact Nat.lt_trans (Nat.mod_lt _ hpos) hlt
      have hMul : (((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64) * OracleAdapter.ChainlinkOff.entrySize).toNat =
          ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64).toNat * 48 := by
        rw [UInt64.toNat_mul]; change (((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64).toNat * 48) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have hEOffVal : eOff.toNat = 200 + ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64).toNat * 48 := by
        dsimp only [eOff]; rw [UInt64.toNat_add, hMul]; change (200 + _) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
      have hSum : (eOff + OracleAdapter.ChainlinkOff.entrySize).toNat = eOff.toNat + 48 := by
        rw [UInt64.toNat_add]; change (eOff.toNat + 48) % 2 ^ 64 = eOff.toNat + 48; exact Nat.mod_eq_of_lt (by omega)
      have hEntLe' : (eOff + OracleAdapter.ChainlinkOff.entrySize).toNat ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := hEntLe
      omega
    have hCLSlot : (eOff + OracleAdapter.ChainlinkOff.entrySlot).toNat + 8 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      have : OracleAdapter.ChainlinkOff.entrySlot.toNat = 0 := rfl
      rw [hAddNW eOff _ (by omega), this]; omega
    have hCLLo : (eOff + OracleAdapter.ChainlinkOff.entryAnswerLo).toNat + 8 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      have : OracleAdapter.ChainlinkOff.entryAnswerLo.toNat = 16 := rfl
      rw [hAddNW eOff _ (by omega), this]; omega
    have hCLHi : (eOff + OracleAdapter.ChainlinkOff.entryAnswerHi).toNat + 8 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      have : OracleAdapter.ChainlinkOff.entryAnswerHi.toNat = 24 := rfl
      rw [hAddNW eOff _ (by omega), this]; omega
    rw [bind_ok_iff] at h; rcases h with ⟨sl, st, h12, h⟩; rw [loadU64_ok_iff] at h12; rcases h12 with ⟨hsl, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨aL, st, h13, h⟩; rw [loadU64_ok_iff] at h13; rcases h13 with ⟨haL, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨aH, st, h14, h⟩; rw [loadU64_ok_iff] at h14; rcases h14 with ⟨haH, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h15, h⟩; rw [require_ok_iff] at h15; rcases h15 with ⟨hc15, hst⟩; subst st
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc1, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨dc, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 0 + 8 ≤ _; omega), hdc], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc3, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨vr, sB, (loadU8_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd8 _ (by change 8 + 1 ≤ _; omega), hvr], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc5, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨dec, sB, (loadU8_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd8 _ (by change 138 + 1 ≤ _; omega), hdec], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨rid, sB, (loadU32_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd32 _ (by change 143 + 4 ≤ _; omega), hrid], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨ll, sB, (loadU32_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd32 _ (by change 148 + 4 ≤ _; omega), hll], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨lc, sB, (loadU32_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd32 _ (by change 152 + 4 ≤ _; omega), hlc], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc10, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc11, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨sl, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ hCLSlot, hsl], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨aL, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ hCLLo, haL], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨aH, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ hCLHi, haH], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc15, rfl⟩, ?_⟩
    by_cases hFr : (!(decide (curSlot ≥ sl) && decide (curSlot - sl ≤ maxAge))) = true
    · simp only [hFr, ↓reduceIte] at h ⊢
      by_cases hAl : allowStale = true
      · simp only [hAl, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
      · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h
    · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨pE, sP1, hP1, h⟩
      have hsP1 := pureM_scaleU128ToE6 _ _ _ _ _ _ hP1; subst sP1
      rw [bind_ok_iff] at h; rcases h with ⟨_, st, h16, h⟩; rw [require_ok_iff] at h16; rcases h16 with ⟨hc16, hst⟩; subst st
      rw [bind_ok_iff]; refine ⟨pE, sB, scaleU128ToE6_indep hP1, ?_⟩
      rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc16, rfl⟩, ?_⟩
      rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
  simp only [hCL, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hSB : (feedType == OracleAdapter.FEED_SWITCHBOARD) = true
  · simp only [hSB, ↓reduceIte] at h ⊢
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h1, h⟩; rw [require_ok_iff] at h1; rcases h1 with ⟨hc1, hst⟩; subst st
    have hSz : OracleAdapter.SwitchboardOff.minSize.toNat ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      rw [← hdLenB]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hc1)
    have hMinSz : OracleAdapter.SwitchboardOff.minSize.toNat = 2392 := rfl
    rw [bind_ok_iff] at h; rcases h with ⟨dc, st, h2, h⟩; rw [loadU64_ok_iff] at h2; rcases h2 with ⟨hdc, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h3, h⟩; rw [require_ok_iff] at h3; rcases h3 with ⟨hc3, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨vL, st, h4, h⟩; rw [loadU64_ok_iff] at h4; rcases h4 with ⟨hvL, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨vH, st, h5, h⟩; rw [loadU64_ok_iff] at h5; rcases h5 with ⟨hvH, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨sL, st, h6, h⟩; rw [loadU64_ok_iff] at h6; rcases h6 with ⟨hsL, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨sH, st, h7, h⟩; rw [loadU64_ok_iff] at h7; rcases h7 with ⟨hsH, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨sm, st, h8, h⟩; rw [loadU8_ok_iff] at h8; rcases h8 with ⟨hsm, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨rs, st, h9, h⟩; rw [loadU64_ok_iff] at h9; rcases h9 with ⟨hrs, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h10, h⟩; rw [require_ok_iff] at h10; rcases h10 with ⟨hc10, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h11, h⟩; rw [require_ok_iff] at h11; rcases h11 with ⟨hc11, hst⟩; subst st
    rw [bind_ok_iff] at h; rcases h with ⟨_, st, h12, h⟩; rw [require_ok_iff] at h12; rcases h12 with ⟨hc12, hst⟩; subst st
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc1, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨dc, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 0 + 8 ≤ _; omega), hdc], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc3, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨vL, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 2264 + 8 ≤ _; omega), hvL], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨vH, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 2272 + 8 ≤ _; omega), hvH], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨sL, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 2280 + 8 ≤ _; omega), hsL], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨sH, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 2288 + 8 ≤ _; omega), hsH], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨sm, sB, (loadU8_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd8 _ (by change 2360 + 1 ≤ _; omega), hsm], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨rs, sB, (loadU64_ok_iff _ _ _ _ _).mpr ⟨by rw [← hRd64 _ (by change 2368 + 8 ≤ _; omega), hrs], rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc10, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc11, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc12, rfl⟩, ?_⟩
    by_cases hFr : (!(decide (curSlot ≥ rs) && decide (curSlot - rs ≤ maxAge))) = true
    · simp only [hFr, ↓reduceIte] at h ⊢
      by_cases hAl : allowStale = true
      · simp only [hAl, ↓reduceIte] at h ⊢; rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
      · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h
    · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [bind_ok_iff] at h; rcases h with ⟨pE, sP1, hP1, h⟩
      have hsP1 := pureM_divU128By64 _ _ _ _ _ _ hP1; subst sP1
      rw [bind_ok_iff] at h; rcases h with ⟨cE, sP2, hP2, h⟩
      have hsP2 := pureM_divU128By64 _ _ _ _ _ _ hP2; subst sP2
      rw [bind_ok_iff] at h; rcases h with ⟨_, st, h13, h⟩; rw [require_ok_iff] at h13; rcases h13 with ⟨hc13, hst⟩; subst st
      rw [bind_ok_iff]; refine ⟨pE, sB, divU128By64_indep hP1, ?_⟩
      rw [bind_ok_iff]; refine ⟨cE, sB, divU128By64_indep hP2, ?_⟩
      rw [bind_ok_iff]; refine ⟨(), sB, (require_ok_iff _ _ _ _ _).mpr ⟨hc13, rfl⟩, ?_⟩
      rw [pure_ok_iff] at h ⊢; exact ⟨h.1, rfl⟩
  · simp only [hSB, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem sp_step {a b k m : Nat} (h1 : m + k ≤ a) (h2 : a - k ≤ b) : m ≤ b := by
  omega

private theorem sp_ge {a k m : Nat} (h1 : m + k ≤ a) : k ≤ a := by
  omega

private theorem pureM_findPflLegSlotLoop (fData mid i : UInt64) :
    PureM (OracleAmmMatcher.findPflLegSlotLoop fData mid i) := by
  intro s r s' h
  unfold OracleAmmMatcher.findPflLegSlotLoop at h
  split at h
  · rw [bind_ok_iff] at h; rcases h with ⟨act, s1, h1, h⟩
    rw [loadU8_ok_iff] at h1; rcases h1 with ⟨rfl, rfl⟩
    rw [bind_ok_iff] at h; rcases h with ⟨lmid, s2, h2, h⟩
    rw [loadU64_ok_iff] at h2; rcases h2 with ⟨rfl, rfl⟩
    split at h
    · rw [pure_ok_iff] at h; exact h.2
    · exact pureM_findPflLegSlotLoop fData mid (i + 1) _ r s' h
  · rw [pure_ok_iff] at h; exact h.2
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have hMax : MAX_LEGS.toNat = 8 := rfl
  have hLtNat : i.toNat < 8 := by rw [← hMax]; exact UInt64.lt_iff_toNat_lt.mp ‹i < MAX_LEGS›
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAdd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem pureM_sumCorrGroupMmSideLoop (d fData skipSlot nAllowed : UInt64) (grp side : UInt8) (i acc : UInt64) :
    PureM (OracleAmmMatcher.sumCorrGroupMmSideLoop d fData skipSlot nAllowed grp side i acc) := by
  intro s r s' h
  unfold OracleAmmMatcher.sumCorrGroupMmSideLoop at h
  split at h
  · have hRec : ∀ nextAcc s0, OracleAmmMatcher.sumCorrGroupMmSideLoop d fData skipSlot nAllowed grp side (i + 1) nextAcc s0 = .ok r s' → s' = s0 :=
      fun nextAcc s0 hr => pureM_sumCorrGroupMmSideLoop d fData skipSlot nAllowed grp side (i + 1) nextAcc s0 r s' hr
    split at h
    · rw [bind_ok_iff] at h; rcases h with ⟨g, s1, h1, h⟩
      rw [loadU8_ok_iff] at h1; rcases h1 with ⟨rfl, rfl⟩
      split at h
      · rw [bind_ok_iff] at h; rcases h with ⟨othMid, s2, h2, h⟩
        rw [loadU64_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩
        rw [bind_ok_iff] at h; rcases h with ⟨ls, s3, h3, h⟩
        have hs3 := pureM_findPflLegSlotLoop fData othMid 0 _ ls s3 h3; subst hs3
        split at h
        · rw [bind_ok_iff] at h; rcases h with ⟨lSide, s4, h4, h⟩
          rw [loadU8_ok_iff] at h4; rcases h4 with ⟨rfl, rfl⟩
          split at h
          · rw [bind_ok_iff] at h; rcases h with ⟨mm, s5, h5, h⟩
            rw [loadU64_ok_iff] at h5; rcases h5 with ⟨rfl, rfl⟩
            rw [bind_ok_iff] at h; rcases h with ⟨nextAcc, s6, h6, h⟩
            rw [checkedAdd64_ok_iff] at h6; rcases h6 with ⟨_, _, _, rfl⟩
            exact hRec nextAcc _ h
          · exact hRec acc _ h
        · exact hRec acc _ h
      · exact hRec acc _ h
    · exact hRec acc _ h
  · rw [pure_ok_iff] at h; exact h.2
termination_by nAllowed.toNat - i.toNat
decreasing_by
  have hLtNat : i.toNat < nAllowed.toNat := UInt64.lt_iff_toNat_lt.mp ‹i < nAllowed›
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAdd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by have := nAllowed.toNat_lt; omega)
  omega

private theorem pureM_parseOracleFeed (feedAcc : AccountView)
    (expKeyPtr expOwnerPtr expFeedIdPtr : Ptr) (feedType : UInt8)
    (pinFeedId allowStale : Bool) (maxAge curSlot curTs : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feedAcc expKeyPtr expOwnerPtr expFeedIdPtr
      feedType pinFeedId allowStale maxAge curSlot curTs) := by
  intro s r s' h
  unfold OracleAdapter.parseOracleFeed AccountView.dataLen at h
  -- Peel every pure read/require/branch automatically:
  repeat (first
    | (rw [bind_ok_iff] at h; rcases h with ⟨_, _, hSub, h⟩;
       first
       | (rw [pubkeyEq_ok_iff] at hSub; rcases hSub with ⟨_, rfl⟩)
       | (rw [require_ok_iff] at hSub; rcases hSub with ⟨_, rfl⟩)
       | (rw [rawLoadU64_ok_iff] at hSub; rcases hSub with ⟨_, rfl⟩)
       | (rw [loadU64_ok_iff] at hSub; rcases hSub with ⟨_, rfl⟩)
       | (rw [loadU32_ok_iff] at hSub; rcases hSub with ⟨_, rfl⟩)
       | (rw [loadU8_ok_iff] at hSub; rcases hSub with ⟨_, rfl⟩)
       | (have := pureM_scaleU64ToE6 _ _ _ _ _ hSub; subst this)
       | (have := pureM_scaleU128ToE6 _ _ _ _ _ _ hSub; subst this)
       | (have := pureM_divU128By64 _ _ _ _ _ _ hSub; subst this)
       | (rw [pure_ok_iff] at hSub; rcases hSub with ⟨_, rfl⟩)
       | (split at hSub <;>
          first
          | (rw [bind_ok_iff] at hSub; rcases hSub with ⟨_, _, hA, hB⟩;
             rw [pubkeyEq_ok_iff] at hA; rcases hA with ⟨_, rfl⟩;
             rw [require_ok_iff] at hB; rcases hB with ⟨_, rfl⟩)
          | (rw [pure_ok_iff] at hSub; rcases hSub with ⟨_, rfl⟩)
          | (cases hSub)))
    | (rw [pure_ok_iff] at h; exact h.2)
    | (cases h)
    | split at h)

private theorem readU64_writeU32_disjoint (s : SvmState) (a b : UInt64) (v : UInt32)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hDisj : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU32 a v).readU64 b = s.readU64 b :=
  readU64_eq_of_memEqRange hb
    (memEqRange_of_memEqOutside_span (fun x hx => mem_writeU32_outside s a x v ha hx) hDisj)

private theorem body_ite_bind_val {α β : Type} {c : Prop} [Decidable c] {k : Nat}
    {A B : SolanaM α} {P : α → Prop} (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA : c → StackDropLe k A ∧ ∀ x s1, A s0 = .ok x s1 → P x)
    (hB : ¬ c → StackDropLe k B ∧ ∀ x s1, B s0 = .ok x s1 → P x)
    (h : (if c then (A >>= K) else (B >>= K)) s0 = .ok r s') :
    ∃ x s1, P x ∧ s0.stackSp.toNat - k ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧ K x s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h
  · rcases h with ⟨x, s1, ha, hK⟩
    have ⟨h1, h2, h3⟩ := (hA hc).1 s0 x s1 hSp hHi ha
    exact ⟨x, s1, (hA hc).2 x s1 ha, h1, h2, h3, hK⟩
  · rcases h with ⟨x, s1, hb, hK⟩
    have ⟨h1, h2, h3⟩ := (hB hc).1 s0 x s1 hSp hHi hb
    exact ⟨x, s1, (hB hc).2 x s1 hb, h1, h2, h3, hK⟩

private theorem body_ite_pure_val {α β : Type} {c : Prop} [Decidable c]
    {A B : SolanaM α} {vA vB : α} (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hA : ∀ x s1, A s0 = .ok x s1 → x = vA ∧ s1 = s0)
    (hB : ∀ x s1, B s0 = .ok x s1 → x = vB ∧ s1 = s0)
    (h : (if c then (A >>= K) else (B >>= K)) s0 = .ok r s') :
    K (if c then vA else vB) s0 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
  · rcases h with ⟨x, s1, ha, hK⟩; rcases hA x s1 ha with ⟨rfl, rfl⟩; exact hK
  · rcases h with ⟨x, s1, hb, hK⟩; rcases hB x s1 hb with ⟨rfl, rfl⟩; exact hK

private theorem body_ite_bind_sp {α β : Type} {c : Prop} [Decidable c] {k : Nat}
    {A B : SolanaM α} (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA : StackDropLe k A) (hB : StackDropLe k B)
    (h : (if c then (A >>= K) else (B >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - k ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧ K x s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h
  · rcases h with ⟨x, s1, ha, hK⟩
    have ⟨h1, h2, h3⟩ := hA s0 x s1 hSp hHi ha
    exact ⟨x, s1, h1, h2, h3, hK⟩
  · rcases h with ⟨x, s1, hb, hK⟩
    have ⟨h1, h2, h3⟩ := hB s0 x s1 hSp hHi hb
    exact ⟨x, s1, h1, h2, h3, hK⟩

private theorem body_ite_bind2_sp {α₁ α β : Type} {c : Prop} [Decidable c] {k1 k2 : Nat}
    {A : SolanaM α₁} {B : α₁ → SolanaM α} {E : SolanaM α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k1 + k2 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA : StackDropLe k1 A) (hB : ∀ x, StackDropLe k2 (B x)) (hE : StackDropLe (k1 + k2) E)
    (h : (if c then (A >>= fun x => B x >>= K) else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - (k1 + k2) ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧ K x s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h
  · rcases h with ⟨a, s1, ha, x, s2, hb, hK⟩
    have ⟨h1a, h1b, h1m⟩ := hA s0 a s1 (by omega) hHi ha
    have ⟨h2a, h2b, h2m⟩ := hB a s1 x s2 (by omega) (by omega) hb
    exact ⟨x, s2, by omega, by omega, fun u hu => (h2m u hu).trans (h1m u hu), hK⟩
  · rcases h with ⟨x, s1, he, hK⟩
    have ⟨h1, h2, h3⟩ := hE s0 x s1 hSp hHi he
    exact ⟨x, s1, h1, h2, h3, hK⟩

private theorem body_ite_bind3_sp {α₁ α₂ α β : Type} {c : Prop} [Decidable c] {k1 k2 k3 : Nat}
    {A : SolanaM α₁} {B : α₁ → SolanaM α₂} {D : α₁ → α₂ → SolanaM α} {E : SolanaM α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k1 + k2 + k3 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA : StackDropLe k1 A) (hB : ∀ x, StackDropLe k2 (B x))
    (hD : ∀ x y, StackDropLe k3 (D x y)) (hE : StackDropLe (k1 + k2 + k3) E)
    (h : (if c then (A >>= fun x => B x >>= fun y => D x y >>= K) else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - (k1 + k2 + k3) ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧ K x s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h
  · rcases h with ⟨a, s1, ha, b, s2, hb, x, s3, hd, hK⟩
    have ⟨h1a, h1b, h1m⟩ := hA s0 a s1 (by omega) hHi ha
    have ⟨h2a, h2b, h2m⟩ := hB a s1 b s2 (by omega) (by omega) hb
    have ⟨h3a, h3b, h3m⟩ := hD a b s2 x s3 (by omega) (by omega) hd
    exact ⟨x, s3, by omega, by omega, fun u hu => ((h3m u hu).trans (h2m u hu)).trans (h1m u hu), hK⟩
  · rcases h with ⟨x, s1, he, hK⟩
    have ⟨h1, h2, h3⟩ := hE s0 x s1 hSp hHi he
    exact ⟨x, s1, h1, h2, h3, hK⟩

private theorem body_ite_unit3_sp {α₁ α₂ β : Type} {c : Prop} [Decidable c] {k1 k2 k3 : Nat}
    {A : SolanaM α₁} {B : α₁ → SolanaM α₂} {D : α₁ → α₂ → SolanaM Unit}
    (K : Unit → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k1 + k2 + k3 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA : StackDropLe k1 A) (hB : ∀ x, StackDropLe k2 (B x)) (hD : ∀ x y, StackDropLe k3 (D x y))
    (h : (if c then (A >>= fun x => B x >>= fun y => D x y >>= K) else K ()) s0 = .ok r s') :
    ∃ u s1, s0.stackSp.toNat - (k1 + k2 + k3) ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧ K u s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨a, s1, ha, b, s2, hb, u, s3, hd, hK⟩
    have ⟨h1a, h1b, h1m⟩ := hA s0 a s1 (by omega) hHi ha
    have ⟨h2a, h2b, h2m⟩ := hB a s1 b s2 (by omega) (by omega) hb
    have ⟨h3a, h3b, h3m⟩ := hD a b s2 u s3 (by omega) (by omega) hd
    exact ⟨u, s3, by omega, by omega, fun x hx => ((h3m x hx).trans (h2m x hx)).trans (h1m x hx), hK⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨(), s0, by omega, Nat.le_refl _, fun _ _ => rfl, h⟩

private theorem body_ite_unit6 {β : Type} {c : Prop} [Decidable c]
    {A B C D E F : SolanaM Unit} (K : Unit → SolanaM β) {s0 s' : SvmState} {r : β}
    (h : (if c then (A >>= fun _ => B >>= fun _ => C >>= fun _ => D >>= fun _ => E >>= fun _ => F >>= K)
          else K ()) s0 = .ok r s') :
    ∃ u s1, K u s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, u, s1, _, hK⟩; exact ⟨u, s1, hK⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨(), s0, h⟩

private theorem body_curVol_sp {α₁ α₂ α β : Type} {c c1 c2 : Prop} [Decidable c] [Decidable c1] [Decidable c2]
    {A1 A2 : SolanaM α₁} {B1 : SolanaM α₂} {B2 : α₂ → SolanaM α₁} {B3 : SolanaM α₁}
    {F : α₁ → α₁ → SolanaM α} {E : SolanaM α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : 16 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA1 : StackDropLe 8 A1) (hA2 : StackDropLe 8 A2)
    (hB1 : StackDropLe 8 B1) (hB2 : ∀ x, StackDropLe 0 (B2 x)) (hB3 : StackDropLe 8 B3)
    (hF : ∀ x y, StackDropLe 0 (F x y)) (hE : StackDropLe 16 E)
    (h : (if c then
            have jp1 := fun decVol =>
              have jp2 := fun instVol => F decVol instVol >>= K
              if c2 then (B1 >>= fun x => B2 x >>= jp2) else (B3 >>= jp2)
            if c1 then (A1 >>= jp1) else (A2 >>= jp1)
          else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - 16 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧ K x s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    rcases body_ite_bind_sp _ (by omega) hHi hA1 hA2 h with ⟨decVol, s1, h1a, h1b, h1m, h1k⟩
    rcases body_ite_bind2_sp _ (by omega) (by omega) hB1 hB2 hB3 h1k with ⟨instVol, s2, h2a, h2b, h2m, h2k⟩
    rw [bind_ok_iff] at h2k; rcases h2k with ⟨x, s3, hf, hK⟩
    have ⟨h3a, h3b, h3m⟩ := hF decVol instVol s2 x s3 (by omega) (by omega) hf
    exact ⟨x, s3, by omega, by omega, fun u hu => ((h3m u hu).trans (h2m u hu)).trans (h1m u hu), hK⟩
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨x, s1, he, hK⟩
    have ⟨h1, h2, h3⟩ := hE s0 x s1 hSp hHi he
    exact ⟨x, s1, h1, h2, h3, hK⟩

private theorem body_curFlow_sp {α₁ α₂ α β : Type} {c c1 c2 c3 c4 : Prop}
    [Decidable c] [Decidable c1] [Decidable c2] [Decidable c3] [Decidable c4]
    {A1 : SolanaM α₁} {A2a A3a : SolanaM α₂} {A2b A3b : α₂ → SolanaM α₁}
    {S1 : SolanaM α₂} {S2 S3 : α₁ → α₂ → SolanaM α} {S4 : α₁ → SolanaM α} {E : SolanaM α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : 16 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA1 : StackDropLe 8 A1)
    (hA2a : StackDropLe 8 A2a) (hA2b : ∀ x, StackDropLe 0 (A2b x))
    (hA3a : StackDropLe 8 A3a) (hA3b : ∀ x, StackDropLe 0 (A3b x))
    (hS1 : StackDropLe 8 S1) (hS2 : ∀ d st, StackDropLe 0 (S2 d st))
    (hS3 : ∀ d st, StackDropLe 0 (S3 d st)) (hS4 : ∀ d, StackDropLe 8 (S4 d))
    (hE : StackDropLe 16 E)
    (h : (if c then
            have jp1 := fun decFlow =>
              if c3 then
                S1 >>= fun step => if c4 then (S2 decFlow step >>= K) else (S3 decFlow step >>= K)
              else (S4 decFlow >>= K)
            if c1 then (A1 >>= jp1)
            else if c2 then (A2a >>= fun x => A2b x >>= jp1)
            else (A3a >>= fun x => A3b x >>= jp1)
          else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - 16 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧ K x s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    have ⟨decFlow, s1, h1a, h1b, h1m, h1⟩ : ∃ decFlow s1, s0.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧
        s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧
        (if c3 then
          S1 >>= fun step => if c4 then (S2 decFlow step >>= K) else (S3 decFlow step >>= K)
         else (S4 decFlow >>= K)) s1 = .ok r s' := by
      by_cases h1 : c1
      · simp only [h1, ↓reduceIte, bind_ok_iff] at h; rcases h with ⟨d, s1, ha, hd⟩
        have ⟨a1, a2, a3⟩ := hA1 s0 d s1 (by omega) hHi ha
        exact ⟨d, s1, a1, a2, a3, hd⟩
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : c2 <;> simp only [h2, ↓reduceIte, bind_ok_iff] at h
        · rcases h with ⟨a, sA, ha, d, s1, hb, hd⟩
          have ⟨a1, a2, a3⟩ := hA2a s0 a sA (by omega) hHi ha
          have ⟨b1, b2, b3⟩ := hA2b a sA d s1 (by omega) (by omega) hb
          exact ⟨d, s1, by omega, by omega, fun u hu => (b3 u hu).trans (a3 u hu), hd⟩
        · rcases h with ⟨a, sA, ha, d, s1, hb, hd⟩
          have ⟨a1, a2, a3⟩ := hA3a s0 a sA (by omega) hHi ha
          have ⟨b1, b2, b3⟩ := hA3b a sA d s1 (by omega) (by omega) hb
          exact ⟨d, s1, by omega, by omega, fun u hu => (b3 u hu).trans (a3 u hu), hd⟩
    by_cases h3 : c3
    · simp only [h3, ↓reduceIte, bind_ok_iff] at h1
      rcases h1 with ⟨step, s2, hs1, h2⟩
      have ⟨a1, a2, a3⟩ := hS1 s1 step s2 (by omega) (by omega) hs1
      rcases body_ite_bind_sp K (by omega) (by omega) (hS2 decFlow step) (hS3 decFlow step) h2 with ⟨x, s3, b1, b2, b3, hK⟩
      exact ⟨x, s3, by omega, by omega, fun u hu => ((b3 u hu).trans (a3 u hu)).trans (h1m u hu), hK⟩
    · simp only [h3, ↓reduceIte, bind_ok_iff] at h1
      rcases h1 with ⟨x, s2, hs4, hK⟩
      have ⟨a1, a2, a3⟩ := hS4 decFlow s1 x s2 (by omega) (by omega) hs4
      exact ⟨x, s2, by omega, by omega, fun u hu => (a3 u hu).trans (h1m u hu), hK⟩
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨x, s1, he, hK⟩
    have ⟨h1, h2, h3⟩ := hE s0 x s1 hSp hHi he
    exact ⟨x, s1, h1, h2, h3, hK⟩

private theorem body_adjBase_sp {α₁ α₂ α₃ α β : Type} {c : Prop} [Decidable c]
    {A : SolanaM α₁} {B : α₁ → SolanaM α₂}
    {c1 : α₁ → α₂ → Prop} [∀ x y, Decidable (c1 x y)]
    {D : α₁ → α₂ → SolanaM α₃}
    {c2 : α₁ → α₂ → α₃ → Prop} [∀ x y z, Decidable (c2 x y z)]
    {T1 T2 : α₁ → α₂ → α₃ → SolanaM α} {F1 : α₁ → α₂ → SolanaM α} {E : SolanaM α}
    (P : α → Prop) (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : 8 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA : StackDropLe 0 A) (hB : ∀ x, StackDropLe 0 (B x))
    (hD : ∀ x y, StackDropLe 8 (D x y))
    (hT1 : ∀ x y z, StackDropLe 0 (T1 x y z) ∧ ∀ s v s1, T1 x y z s = .ok v s1 → P v)
    (hT2 : ∀ x y z, StackDropLe 0 (T2 x y z) ∧ ∀ s v s1, T2 x y z s = .ok v s1 → P v)
    (hF1 : ∀ x y, StackDropLe 8 (F1 x y) ∧ ∀ s v s1, F1 x y s = .ok v s1 → P v)
    (hE  : StackDropLe 8 E ∧ ∀ s v s1, E s = .ok v s1 → P v)
    (h : (if c then
            A >>= fun x => B x >>= fun y =>
              if c1 x y then
                D x y >>= fun z => if c2 x y z then (T1 x y z >>= K) else (T2 x y z >>= K)
              else (F1 x y >>= K)
          else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, P x ∧ s0.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s0.mem a) ∧ K x s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨x, s1, ha, y, s2, hb, h1⟩
    have ⟨a1, a2, a3⟩ := hA s0 x s1 (by omega) hHi ha
    have ⟨b1, b2, b3⟩ := hB x s1 y s2 (by omega) (by omega) hb
    by_cases hc1 : c1 x y
    · simp only [hc1, ↓reduceIte, bind_ok_iff] at h1
      rcases h1 with ⟨z, s3, hd, h2⟩
      have ⟨d1, d2, d3⟩ := hD x y s2 z s3 (by omega) (by omega) hd
      by_cases hc2 : c2 x y z <;> simp only [hc2, ↓reduceIte, bind_ok_iff] at h2
      · rcases h2 with ⟨v, s4, ht, hK⟩
        have ⟨t1, t2, t3⟩ := (hT1 x y z).1 s3 v s4 (by omega) (by omega) ht
        exact ⟨v, s4, (hT1 x y z).2 s3 v s4 ht, by omega, by omega,
          fun u hu => (((t3 u hu).trans (d3 u hu)).trans (b3 u hu)).trans (a3 u hu), hK⟩
      · rcases h2 with ⟨v, s4, ht, hK⟩
        have ⟨t1, t2, t3⟩ := (hT2 x y z).1 s3 v s4 (by omega) (by omega) ht
        exact ⟨v, s4, (hT2 x y z).2 s3 v s4 ht, by omega, by omega,
          fun u hu => (((t3 u hu).trans (d3 u hu)).trans (b3 u hu)).trans (a3 u hu), hK⟩
    · simp only [hc1, ↓reduceIte, bind_ok_iff] at h1
      rcases h1 with ⟨v, s3, hf, hK⟩
      have ⟨f1, f2, f3⟩ := (hF1 x y).1 s2 v s3 (by omega) (by omega) hf
      exact ⟨v, s3, (hF1 x y).2 s2 v s3 hf, by omega, by omega,
        fun u hu => ((f3 u hu).trans (b3 u hu)).trans (a3 u hu), hK⟩
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨v, s1, he, hK⟩
    have ⟨e1, e2, e3⟩ := hE.1 s0 v s1 hSp hHi he
    exact ⟨v, s1, hE.2 s0 v s1 he, e1, e2, e3, hK⟩

private theorem stackDrop_weaken {α : Type} {k1 k2 : Nat} {m : SolanaM α}
    (hle : k1 ≤ k2) (h : StackDropLe k1 m) : StackDropLe k2 m := by
  intro s r s' hSp hHi hm
  have ⟨h1, h2, h3⟩ := h s r s' (by omega) hHi hm
  exact ⟨by omega, h2, h3⟩

/-- Exact preservation of `(execPrice, fillQty)` written at `d + AmmOff.quotesBase` /
    `d + (AmmOff.quotesBase + 8)` across the 5 trailing header stores of `oracleAmmQuoteBody`. -/
private theorem amm_trailing_stores_readback (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hTail :
      (do
        storeU64 d AmmOff.quotesBase execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq reqSeq) s0 = .ok () s') :
    s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧
    s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty := by
  simp only [bind_ok_iff, storeU64_ok_iff, storeU32_ok_iff] at hTail
  rcases hTail with ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩
  have h16 : (d + AmmOff.quotesBase).toNat = d.toNat + 16 := by
    change (d + 16).toNat = d.toNat + 16
    rw [UInt64.toNat_add]; change (d.toNat + 16) % 2 ^ 64 = d.toNat + 16; omega
  have h24 : (d + (AmmOff.quotesBase + 8)).toNat = d.toNat + 24 := by
    change (d + 24).toNat = d.toNat + 24
    rw [UInt64.toNat_add]; change (d.toNat + 24) % 2 ^ 64 = d.toNat + 24; omega
  have h0 : (d + AmmOff.magic).toNat = d.toNat := by
    change (d + 0).toNat = d.toNat; rw [u64_add_0]
  have h4 : (d + AmmOff.status).toNat = d.toNat + 4 := by
    change (d + 4).toNat = d.toNat + 4
    rw [UInt64.toNat_add]; change (d.toNat + 4) % 2 ^ 64 = d.toNat + 4; omega
  have h8 : (d + AmmOff.seq).toNat = d.toNat + 8 := by
    change (d + 8).toNat = d.toNat + 8
    rw [UInt64.toNat_add]; change (d.toNat + 8) % 2 ^ 64 = d.toNat + 8; omega
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hS16 : spansDisjoint (d + AmmOff.seq) 8 (d + AmmOff.quotesBase) 8 := Or.inl (by omega)
  have hS24 : spansDisjoint (d + AmmOff.seq) 8 (d + (AmmOff.quotesBase + 8)) 8 := Or.inl (by omega)
  have hQ1624 : spansDisjoint (d + (AmmOff.quotesBase + 8)) 8 (d + AmmOff.quotesBase) 8 := Or.inr (by omega)
  constructor
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hS16,
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hQ1624,
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hS24,
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        SvmState.readU64_writeU64_same]

/-- Second half of the non-reducing `oracleAmmQuoteBody` proof (lines 999–1068 of `OracleAmmMatcher.lean`):
    peels `volPad`, `toxicPad`, `basisPad`, `mktFeeBps`, `edgeBps`, the `isBuying` quote branch,
    and trailing stores in an isolated context so both halves stay well under default heartbeats. -/
private theorem peel_amm_edge_and_quote
    (d sPtr : Ptr)
    (reqSeq markP feedP confPad maxMoveDelta markHi fillQty ammInv prevP prevSlot curVol curFlow prevInv
     adjBase skewBps imp quadImp curSlot : UInt64)
    (decaySlotsRaw : UInt16) (prevSide ammSide : UInt8) (isBuying : Bool)
    (sE15 s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsHi : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hSpLo : 64 ≤ sE15.stackSp.toNat) (hSpHi : sE15.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk :
      (let __do_jp : UInt64 → SolanaM Unit := fun execPrice => do
          SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams
          if decaySlotsRaw.toUInt64 > 0 &&
             (OracleAmmMatcher.ammAuthFlowMag prevSide ammSide prevInv ammInv > 0 ||
              feedP != prevP || prevSlot == 0) then
            storeU64 sPtr AmmSlotOff.lastFeedPrice  feedP
            storeU64 sPtr AmmSlotOff.lastQuoteSlot  curSlot
            storeU32 sPtr AmmSlotOff.volEwmaBps     curVol.toUInt32
            storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
            storeU64 sPtr AmmSlotOff.lastAmmInv     ammInv
            storeU8  sPtr AmmSlotOff.lastAmmSide    ammSide
          storeU64 d AmmOff.quotesBase       execPrice
          storeU64 d (AmmOff.quotesBase + 8) fillQty
          storeU32 d AmmOff.magic  MAGIC_MRET
          storeU32 d AmmOff.status 0
          storeU64 d AmmOff.seq    reqSeq
       do
          let toxMax  := (← loadU16 d AmmOff.toxicFlowMaxBps).toUInt64
          let volMult := (← loadU16 d AmmOff.volMultBps).toUInt64
          let volPad ←
            if decaySlotsRaw.toUInt64 > 0 && volMult > 0 && curVol > 0 then do
              let vp ← Math.mulDiv64 curVol volMult BPS_DEN
              pure (if toxMax > 0 && vp > toxMax then toxMax else vp)
            else pure 0
          let toxicPad ←
            if decaySlotsRaw.toUInt64 > 0 && toxMax > 0 then do
              let hitMag :=
                if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
                else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
              let tp ← Math.mulDiv64 hitMag toxMax FLOW_ZERO
              pure (if tp < toxMax then tp else toxMax)
            else pure 0
          let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
          let basisPad ←
            if basMult > 0 && feedP > 0 then do
              let gap := if markP > feedP then markP - feedP else feedP - markP
              let bBps ← Math.mulDiv64 gap BPS_DEN feedP
              let bp ← Math.mulDiv64 bBps basMult BPS_DEN
              pure (if bp < BPS_DEN then bp else BPS_DEN)
            else pure 0
          let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
          let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
          let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
          let edgeBps ← checkedAdd64 edge0 edge1
          if isBuying then do
            let refP ← checkedAdd64 (if markP > feedP then markP else feedP) confPad
            let dlt  ← Math.mulDiv64 refP edgeBps BPS_DEN
            let ask  ← checkedAdd64 refP dlt
            SolanaM.require (ask <= markHi) AErr.oracleDiverged
            let execPrice ← pure ask
            __do_jp execPrice
          else do
            let lo := if markP < feedP then markP else feedP
            SolanaM.require (lo > confPad) AErr.oracleDiverged
            let refP := lo - confPad
            let dlt  ← Math.mulDiv64 refP edgeBps BPS_DEN
            SolanaM.require (refP > dlt) AErr.oracleDiverged
            let bid  := refP - dlt
            SolanaM.require (bid >= (if markP > maxMoveDelta then markP - maxMoveDelta else 1)) AErr.oracleDiverged
            let execPrice ← pure bid
            __do_jp execPrice) sE15 = .ok () s') :
    ∃ edgeBps : UInt64,
      let markLo := if markP > maxMoveDelta then markP - maxMoveDelta else 1
      let execPrice := (s'.readU64 (d + AmmOff.quotesBase)).toNat
      s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
      0 < execPrice ∧ execPrice ≤ MAX_PRICE.toNat ∧
      adjBase.toNat + (sE15.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64.toNat ≤ edgeBps.toNat ∧
      (isBuying = true →
        ammNonReducingBuyQuote markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markHi.toNat =
          some execPrice) ∧
      (isBuying = false →
        ammNonReducingSellQuote markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markLo.toNat =
          some execPrice) := by
  have sd0_pure : ∀ {α : Type} (v : α), StackDropLe 0 (Pure.pure v) := fun v =>
    stackDrop_of_pureM (fun _ _ _ h => ((pure_ok_iff _ _ _ _).mp h).2)
  have hAddNW : ∀ (base off : UInt64), base.toNat + off.toNat < 2 ^ 64 →
      (base + off).toNat = base.toNat + off.toNat := fun base off hlt => by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hlt
  have hsSize : AmmOff.slotStride.toNat = 176 := rfl
  have hMemTrans : ∀ {s1 s2 s3 : SvmState},
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s2.mem a = s1.mem a) →
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s3.mem a = s2.mem a) →
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s3.mem a = s1.mem a) :=
    fun h12 h23 a ha => (h23 a ha).trans (h12 a ha)
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨toxMaxRaw, st, hE16, hOk⟩; rw [loadU16_ok_iff] at hE16; rcases hE16 with ⟨_, hst⟩; subst st
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨volMultRaw, st, hE17, hOk⟩; rw [loadU16_ok_iff] at hE17; rcases hE17 with ⟨_, hst⟩; subst st
  rcases body_ite_bind2_sp _ (by omega) hSpHi
    (stackDrop_mulDiv64 _ _ _) (fun _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk
    with ⟨volPad, sE18, hspE18Lo, hspE18Hi, hMemE18, hOk⟩
  have hspE18Hi' : sE18.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hspE18Hi hSpHi
  rcases body_ite_bind2_sp _ (by omega) hspE18Hi'
    (stackDrop_mulDiv64 _ _ _) (fun _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk
    with ⟨toxicPad, sE19, hspE19Lo, hspE19Hi, hMemE19, hOk⟩
  have hMemE19s := hMemTrans hMemE18 hMemE19
  have hspE19Hi' : sE19.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hspE19Hi hspE18Hi'
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨basMultRaw, st, hE20, hOk⟩; rw [loadU16_ok_iff] at hE20; rcases hE20 with ⟨_, hst⟩; subst st
  rcases body_ite_bind3_sp _ (by omega) hspE19Hi'
    (stackDrop_mulDiv64 _ _ _) (fun _ => stackDrop_mulDiv64 _ _ _)
    (fun _ _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk
    with ⟨basisPad, sE21, hspE21Lo, hspE21Hi, hMemE21, hOk⟩
  have hMemE21s := hMemTrans hMemE19s hMemE21
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨mktFeeRaw, st, hE22, hOk⟩; rw [loadU16_ok_iff] at hE22; rcases hE22 with ⟨hMktFee21, hst⟩; subst st
  have hMktFeeEq : mktFeeRaw.toUInt64 = (sE15.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64 := by
    rw [hMktFee21]
    exact congrArg UInt16.toUInt64 (readU16_eq_of_memAbove hMemE21s
      (by rw [hAddNW sPtr _ (by change sPtr.toNat + 4 < 2 ^ 64; omega)]; omega)
      (by rw [hAddNW sPtr _ (by change sPtr.toNat + 4 < 2 ^ 64; omega)]; change sPtr.toNat + 4 + 2 ≤ 2 ^ 64; omega))
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨a0, st, hE23, hOk⟩; rw [checkedAdd64_ok_iff] at hE23; rcases hE23 with ⟨_, _, hA0Nat, hst⟩; subst st
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨a1, st, hE24, hOk⟩; rw [checkedAdd64_ok_iff] at hE24; rcases hE24 with ⟨_, _, _, hst⟩; subst st
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨edge0, st, hE25, hOk⟩; rw [checkedAdd64_ok_iff] at hE25; rcases hE25 with ⟨_, _, hE0Nat, hst⟩; subst st
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨b0, st, hE26, hOk⟩; rw [checkedAdd64_ok_iff] at hE26; rcases hE26 with ⟨_, _, _, hst⟩; subst st
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨b1, st, hB1, hOk⟩; rw [checkedAdd64_ok_iff] at hB1; rcases hB1 with ⟨_, _, hB1Nat, hst⟩; subst st
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨edge1, st, hE1, hOk⟩; rw [checkedAdd64_ok_iff] at hE1; rcases hE1 with ⟨_, _, hE1Nat, hst⟩; subst st
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨edgeBps, st, hEB, hQuoteBranch⟩
  rw [checkedAdd64_ok_iff] at hEB; rcases hEB with ⟨_, _, hEBNat, hst⟩; subst st
  have hSpQuote : 8 ≤ sE21.stackSp.toNat := by omega
  have hEdgeLower : adjBase.toNat + (sE15.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64.toNat ≤ edgeBps.toNat := by
    rw [← hMktFeeEq]; omega
  have hTailExtract : ∀ (execPrice : UInt64) (sPre : SvmState),
      (do
        SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams
        if decaySlotsRaw.toUInt64 > 0 &&
           (OracleAmmMatcher.ammAuthFlowMag prevSide ammSide prevInv ammInv > 0 ||
            feedP != prevP || prevSlot == 0) then
          storeU64 sPtr AmmSlotOff.lastFeedPrice  feedP
          storeU64 sPtr AmmSlotOff.lastQuoteSlot  curSlot
          storeU32 sPtr AmmSlotOff.volEwmaBps     curVol.toUInt32
          storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
          storeU64 sPtr AmmSlotOff.lastAmmInv     ammInv
          storeU8  sPtr AmmSlotOff.lastAmmSide    ammSide
        storeU64 d AmmOff.quotesBase       execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic  MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq    reqSeq) sPre = .ok () s' →
      s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧
      s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
      0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat := by
    intro execPrice sPre hT
    rw [bind_ok_iff] at hT; rcases hT with ⟨_, st, hPR, hT⟩
    rw [require_ok_iff] at hPR; rcases hPR with ⟨hPB, hst⟩; subst st
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPB
    rcases body_ite_unit6 _ hT with ⟨_, s32, hT⟩
    have ⟨hRP, hRQ⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq s32 s' hdNW hT
    exact ⟨hRP, hRQ, hPB.1, hPB.2⟩
  cases isBuying
  · -- Sell branch (`isBuying = false`):
    simp only [Bool.false_eq_true, ↓reduceIte] at hQuoteBranch
    rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨_, st, hLoGt, hQuoteBranch⟩
    rw [require_ok_iff] at hLoGt; rcases hLoGt with ⟨hLoGtConf, hst⟩; subst st
    rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨dlt, sDlt, hDlt, hQuoteBranch⟩
    have ⟨_, hDltNat0, _, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpQuote hDlt
    rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨_, st, hRefGt, hQuoteBranch⟩
    rw [require_ok_iff] at hRefGt; rcases hRefGt with ⟨hRefGtDlt, hst⟩; subst st
    rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨_, st, hBidGe, hPure⟩
    rw [require_ok_iff] at hBidGe; rcases hBidGe with ⟨hBidGeLo, hst⟩; subst st
    rw [bind_ok_iff] at hPure; rcases hPure with ⟨execPrice, sExec, hPureEq, hAfter⟩
    rw [pure_ok_iff] at hPureEq; rcases hPureEq with ⟨hExecEqBid, _⟩
    have ⟨hRP, hRQ, hPos, hMaxP⟩ := hTailExtract execPrice sExec hAfter
    let lo := if markP < feedP then markP else feedP
    let markLo := if markP > maxMoveDelta then markP - maxMoveDelta else 1
    have hMin : lo.toNat = min markP.toNat feedP.toNat := by
      dsimp only [lo]
      split <;> rename_i hCmp
      · have : markP.toNat < feedP.toNat := hCmp; omega
      · have : ¬ (markP.toNat < feedP.toNat) := hCmp; omega
    have hLoGtNat : confPad.toNat < min markP.toNat feedP.toNat := by
      rw [← hMin]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLoGtConf)
    have hRefNat : (lo - confPad).toNat = min markP.toNat feedP.toNat - confPad.toNat := by
      rw [u64_sub_toNat_noWrap (by omega), hMin]
    have hDltNat : dlt.toNat = ((min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat := by
      rw [hDltNat0, ← hRefNat]
    have hRefGtNat : dlt.toNat < min markP.toNat feedP.toNat - confPad.toNat := by
      rw [← hRefNat]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hRefGtDlt)
    have hBidNat : execPrice.toNat =
        (min markP.toNat feedP.toNat - confPad.toNat) -
        ((min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat := by
      rw [hExecEqBid, u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hRefGtDlt))), hRefNat, hDltNat]
    have hBidGeNat : markLo.toNat ≤ execPrice.toNat := by
      rw [hExecEqBid]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBidGeLo)
    refine ⟨edgeBps, hRQ, by rw [hRP]; exact hPos, by rw [hRP]; exact hMaxP, hEdgeLower,
      fun h => by simp at h, fun _ => ?_⟩
    rw [hRP]; unfold ammNonReducingSellQuote; dsimp only
    have hCond1 : min markP.toNat feedP.toNat > confPad.toNat := hLoGtNat
    have hCond2 : min markP.toNat feedP.toNat - confPad.toNat >
        (min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat / BPS_DEN.toNat := by
      rw [← hDltNat]; exact hRefGtNat
    have hCond3 : (min markP.toNat feedP.toNat - confPad.toNat) -
        (min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat / BPS_DEN.toNat ≥ markLo.toNat := by
      rw [← hBidNat]; exact hBidGeNat
    rw [ite_eq_left_of_eq_true _ _ (eq_true hCond1),
        ite_eq_left_of_eq_true _ _ (eq_true hCond2),
        ite_eq_left_of_eq_true _ _ (eq_true hCond3)]
    exact congrArg some hBidNat.symm
  · -- Buy branch (`isBuying = true`):
    simp only [↓reduceIte] at hQuoteBranch
    rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨refP, st, hRefP, hQuoteBranch⟩
    rw [checkedAdd64_ok_iff] at hRefP; rcases hRefP with ⟨_, _, hRefNat, hst⟩; subst st
    rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨dlt, sDlt, hDlt, hQuoteBranch⟩
    have ⟨_, hDltNat0, _, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpQuote hDlt
    rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨ask, st, hAsk, hQuoteBranch⟩
    rw [checkedAdd64_ok_iff] at hAsk; rcases hAsk with ⟨_, _, hAskNat, hst⟩; subst st
    rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨_, st, hAskReq, hPure⟩
    rw [require_ok_iff] at hAskReq; rcases hAskReq with ⟨hAskLeHi, hst⟩; subst st
    rw [bind_ok_iff] at hPure; rcases hPure with ⟨execPrice, sExec, hPureEq, hAfter⟩
    rw [pure_ok_iff] at hPureEq; rcases hPureEq with ⟨hExecEqAsk, _⟩
    have ⟨hRP, hRQ, hPos, hMaxP⟩ := hTailExtract execPrice sExec hAfter
    have hMax : (if markP > feedP then markP else feedP).toNat = max markP.toNat feedP.toNat := by
      split <;> rename_i hCmp
      · have : feedP.toNat < markP.toNat := hCmp; omega
      · have : ¬ (feedP.toNat < markP.toNat) := hCmp; omega
    have hRefEq : refP.toNat = max markP.toNat feedP.toNat + confPad.toNat := by
      rw [hRefNat, hMax]
    have hDltNat : dlt.toNat = (refP.toNat * edgeBps.toNat) / BPS_DEN.toNat := hDltNat0
    have hAskEq : execPrice.toNat =
        (max markP.toNat feedP.toNat + confPad.toNat) +
        ((max markP.toNat feedP.toNat + confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat := by
      rw [hExecEqAsk, hAskNat, hDltNat, hRefEq]
    have hAskLe : execPrice.toNat ≤ markHi.toNat := by
      rw [hExecEqAsk]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hAskLeHi)
    refine ⟨edgeBps, hRQ, by rw [hRP]; exact hPos, by rw [hRP]; exact hMaxP, hEdgeLower,
      fun _ => ?_, fun h => by simp at h⟩
    rw [hRP]; unfold ammNonReducingBuyQuote; dsimp only
    rw [← hAskEq, ite_eq_left_of_eq_true _ _ (eq_true hAskLe)]

/-- **T8G (`compiled_oracleAmmQuoteBody_nonReducing_refines_quote` — Un-Vacuated Direct Compiled Refinement)**:
    Directly on the compiled `OracleAmmMatcher.oracleAmmQuoteBody` (`Percolator/OracleAmmMatcher.lean`),
    with ZERO free existentials:
    - `ammSlot` is uniquely fixed by deterministic `findPflLegSlotLoop fData mid 0 s = .ok ammSlot s`,
    - `ammSide` and `ammInv` are the EXACT pre-state reads from `s` at `fData + headerSize + ammSlot * legStride`,
    - `maxFill`, `maxInv`, `confMult`, `baseSp`, `crossMax`, and `mktFeeBps` are the EXACT pre-state reads
      from `s` at `d` and `sPtr`,
    - `markHi` and `markLo` are exact deterministic functions of `(markP, maxMove)`,
    - `execPrice := s'.readU64 (d + AmmOff.quotesBase)` and `fillQty := s'.readU64 (d + (AmmOff.quotesBase + 8))`
      are the EXACT post-state quote outputs written into `MRET`,
    - `(feedP, feedC)` is uniquely fixed by deterministic `OracleAdapter.parseOracleFeed ... s = .ok (feedP, feedC) s`,
    - `confPad` is the exact ceiling formula `if feedC > 0 ∧ confMult > 0 then ⌈feedC * confMult / 10_000⌉ else 0`,
    - `edgeBps` is lower-bounded by `(baseSp - crossMax) + mktFeeBps` read directly from `s` (so on mainnet
      `5 - 1 + 2 = 6 bps` minimum edge on top of worst-of-two + `confPad`, NEVER stripped!). -/
theorem compiled_oracleAmmQuoteBody_nonReducing_refines_quote
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8)
    (s s' : SvmState)
    (hdLo : ACC_MEM_LO.toNat ≤ d.toNat) (hdHi : d.toNat + AmmOff.size.toNat ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsHi : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hfLo : ACC_MEM_LO.toNat ≤ feedAcc.toNat)
    (hfHi : feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    ∃ ammSlot : UInt64,
      OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
      let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
      let ammSide : UInt8 :=
        if ammSlot < MAX_LEGS then
          s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
        else SIDE_FLAT
      let ammInv : UInt64 :=
        if ammSlot < MAX_LEGS then
          s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis)
        else 0
      let isReducing : Bool :=
        (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
        (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
      let maxFill   := s.readU64 (sPtr + AmmSlotOff.maxFillQty)
      let maxInv    := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let confMult  := s.readU64 (d + AmmOff.confMultBps)
      let baseSp    := s.readU64 (d + AmmOff.baseSpreadBps)
      let crossMax  := (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64
      let mktFeeBps := (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64
      let maxMoveDelta := (markP.toNat * maxMove.toNat) / BPS_DEN.toNat
      let markHi := markP.toNat + maxMoveDelta
      let markLo := if markP.toNat > maxMoveDelta then markP.toNat - maxMoveDelta else 1
      let execPrice := (s'.readU64 (d + AmmOff.quotesBase)).toNat
      let fillQty   := (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      isReducing = true ∨
      (∃ feedP feedC edgeBps : UInt64,
        OracleAdapter.parseOracleFeed feedAcc
          (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
          (s.readU8 (sPtr + AmmSlotOff.feedType))
          ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0)
          false
          (s.readU64 (sPtr + AmmSlotOff.maxFeedAge))
          s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
        let confPad :=
          if feedC.toNat > 0 ∧ confMult.toNat > 0 then
            (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
          else 0
        fillQty = min maxQty.toNat maxFill.toNat ∧
        ammInv.toNat + fillQty ≤ maxInv.toNat ∧
        0 < execPrice ∧ execPrice ≤ MAX_PRICE.toNat ∧
        (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
        (isBuying = true →
          ammNonReducingBuyQuote markP.toNat feedP.toNat confPad edgeBps.toNat markHi =
            some execPrice) ∧
        (isBuying = false →
          ammNonReducingSellQuote markP.toNat feedP.toNat confPad edgeBps.toNat markLo =
            some execPrice)) := by
  have sd0_pure : ∀ {α : Type} (v : α), StackDropLe 0 (Pure.pure v) := fun v =>
    stackDrop_of_pureM (fun _ _ _ h => ((pure_ok_iff _ _ _ _).mp h).2)
  have sd0_loadU8 : ∀ p o, StackDropLe 0 (loadU8 p o) := fun p o =>
    stackDrop_of_pureM (fun _ _ _ h => ((loadU8_ok_iff p o _ _ _).mp h).2)
  have sd0_loadU64 : ∀ p o, StackDropLe 0 (loadU64 p o) := fun p o =>
    stackDrop_of_pureM (fun _ _ _ h => ((loadU64_ok_iff p o _ _ _).mp h).2)
  have sd0_req : ∀ c e, StackDropLe 0 (SolanaM.require c e) := fun c e =>
    stackDrop_of_pureM (fun _ _ _ h => ((require_ok_iff c e _ _ _).mp h).2)
  have sd0_add : ∀ a b, StackDropLe 0 (checkedAdd64 a b) := fun a b =>
    stackDrop_of_pureM (fun _ _ _ h => ((checkedAdd64_ok_iff a b _ _ _).mp h).2.2.2)
  have hAddNW : ∀ (base off : UInt64), base.toNat + off.toNat < 2 ^ 64 →
      (base + off).toNat = base.toNat + off.toNat := fun base off hlt => by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hlt
  have hdSize : AmmOff.size.toNat = 1744 := rfl
  have hsSize : AmmOff.slotStride.toNat = 176 := rfl
  have hdNW : d.toNat + 32 ≤ 2 ^ 64 := by omega
  have hMemTrans : ∀ {s1 s2 s3 : SvmState},
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s2.mem a = s1.mem a) →
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s3.mem a = s2.mem a) →
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s3.mem a = s1.mem a) :=
    fun h12 h23 a ha => (h23 a ha).trans (h12 a ha)
  unfold OracleAmmMatcher.oracleAmmQuoteBody at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ammSlot, s1, hS1, hOk⟩
  have hs1Eq : s1 = s := pureM_findPflLegSlotLoop fData mid 0 s ammSlot s1 hS1; subst s1
  refine ⟨ammSlot, hS1, ?_⟩
  dsimp only
  -- Peel `ammSide` and `ammInv` directly in `s` without duplicating the body!
  have hOk := body_ite_pure_val _
    (fun _ _ h => (loadU8_ok_iff _ _ _ _ _).mp h)
    (fun _ _ h => (pure_ok_iff _ _ _ _).mp h) hOk
  have hOk := body_ite_pure_val _
    (fun _ _ h => (loadU64_ok_iff _ _ _ _ _).mp h)
    (fun _ _ h => (pure_ok_iff _ _ _ _).mp h) hOk
  let ammSide := if ammSlot < MAX_LEGS then
    s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT
  let ammInv := if ammSlot < MAX_LEGS then
    s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0
  let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  by_cases hRed :
      ((isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
       (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true
  · exact Or.inl hRed
  · right
    have hRedFalse :
        ((isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
         (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = false :=
      Bool.eq_false_iff.mpr hRed
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, st, hA, hOk⟩; rw [loadU64_ok_iff] at hA; rcases hA with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, st, hB, hOk⟩; rw [loadU64_ok_iff] at hB; rcases hB with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨lpEquity, st, hC, hOk⟩; rw [checkedAdd64_ok_iff] at hC; rcases hC with ⟨_, _, _, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨curSlot, curTs⟩, s5, hClk, hOk⟩
    have ⟨hClkEq, hsp5Lo, hsp5Hi, hMem5⟩ := getClockSlotAndTs_spec s (curSlot, curTs) s5 (by omega) hSpHi hClk
    rcases Prod.mk.inj hClkEq with ⟨hCurSlot, hCurTs⟩; subst curSlot; subst curTs
    have hsp5Hi' : s5.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hsp5Hi hSpHi
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨feedType, st, h6, hOk⟩; rw [loadU8_ok_iff] at h6; rcases h6 with ⟨hFeedType5, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨flags, st, h7, hOk⟩; rw [loadU8_ok_iff] at h7; rcases h7 with ⟨hFlags5, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxFeedAge, st, h8, hOk⟩; rw [loadU64_ok_iff] at h8; rcases h8 with ⟨hMaxAge5, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxConfBps, st, h9, hOk⟩; rw [loadU64_ok_iff] at h9; rcases h9 with ⟨_, hst⟩; subst st
    have hFeedTypeEq : feedType = s.readU8 (sPtr + AmmSlotOff.feedType) := by
      rw [hFeedType5]; exact readU8_eq_of_memAbove hMem5 (by rw [hAddNW sPtr _ (by change sPtr.toNat + 0 < 2 ^ 64; omega)]; omega)
    have hFlagsEq : flags = s.readU8 (sPtr + AmmSlotOff.flags) := by
      rw [hFlags5]; exact readU8_eq_of_memAbove hMem5 (by rw [hAddNW sPtr _ (by change sPtr.toNat + 1 < 2 ^ 64; omega)]; omega)
    have hMaxAgeEq : maxFeedAge = s.readU64 (sPtr + AmmSlotOff.maxFeedAge) := by
      rw [hMaxAge5]; exact readU64_eq_of_memAbove hMem5
        (by rw [hAddNW sPtr _ (by change sPtr.toNat + 24 < 2 ^ 64; omega)]; omega)
        (by rw [hAddNW sPtr _ (by change sPtr.toNat + 24 < 2 ^ 64; omega)]; change sPtr.toNat + 24 + 8 ≤ 2 ^ 64; omega)
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨feedP, feedC⟩, s10, hPF, hOk⟩
    have hs10Eq : s10 = s5 := pureM_parseOracleFeed _ _ _ _ _ _ _ _ _ _ s5 (feedP, feedC) s10 hPF; subst s10
    have hPF_s : OracleAdapter.parseOracleFeed feedAcc
        (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
        (s.readU8 (sPtr + AmmSlotOff.feedType)) ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0)
        false (s.readU64 (sPtr + AmmSlotOff.maxFeedAge)) s.slot s.unixTimestamp s = .ok (feedP, feedC) s := by
      rw [← hFeedTypeEq, ← hFlagsEq, ← hMaxAgeEq]
      have hFA := hAddNW sPtr AmmSlotOff.feedAccount (by change sPtr.toNat + 40 < 2 ^ 64; omega)
      have hFO := hAddNW sPtr AmmSlotOff.feedOwner (by change sPtr.toNat + 72 < 2 ^ 64; omega)
      have hFI := hAddNW sPtr AmmSlotOff.feedId (by change sPtr.toNat + 104 < 2 ^ 64; omega)
      have hFAn : AmmSlotOff.feedAccount.toNat = 40 := rfl
      have hFOn : AmmSlotOff.feedOwner.toNat = 72 := rfl
      have hFIn : AmmSlotOff.feedId.toNat = 104 := rfl
      exact parseOracleFeed_of_memAbove hMem5 feedAcc _ _ _ _ _ _ _ _ _
        hfLo hfHi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hPF
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxC, s11, h11, hOk⟩
    have ⟨hsp11Lo, hsp11Hi, hMem11⟩ := stackDrop_mulDiv64 feedP maxConfBps BPS_DEN s5 maxC s11 (by omega) hsp5Hi' h11
    have hMem11s := hMemTrans hMem5 hMem11
    have hsp11Hi' : s11.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hsp11Hi hsp5Hi'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, st, h12, hOk⟩; rw [require_ok_iff] at h12; rcases h12 with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxFill, st, h13, hOk⟩; rw [loadU64_ok_iff] at h13; rcases h13 with ⟨hMF11, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxInv, st, h14, hOk⟩; rw [loadU64_ok_iff] at h14; rcases h14 with ⟨hMI11, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxSkew, st, h15, hOk⟩; rw [loadU64_ok_iff] at h15; rcases h15 with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨confMult, st, h16, hOk⟩; rw [loadU64_ok_iff] at h16; rcases h16 with ⟨hCM11, hst⟩; subst st
    have hMaxFillEq : maxFill = s.readU64 (sPtr + AmmSlotOff.maxFillQty) := by
      rw [hMF11]; exact readU64_eq_of_memAbove hMem11s
        (by rw [hAddNW sPtr _ (by change sPtr.toNat + 16 < 2 ^ 64; omega)]; omega)
        (by rw [hAddNW sPtr _ (by change sPtr.toNat + 16 < 2 ^ 64; omega)]; change sPtr.toNat + 16 + 8 ≤ 2 ^ 64; omega)
    have hMaxInvEq : maxInv = s.readU64 (sPtr + AmmSlotOff.maxInvQty) := by
      rw [hMI11]; exact readU64_eq_of_memAbove hMem11s
        (by rw [hAddNW sPtr _ (by change sPtr.toNat + 8 < 2 ^ 64; omega)]; omega)
        (by rw [hAddNW sPtr _ (by change sPtr.toNat + 8 < 2 ^ 64; omega)]; change sPtr.toNat + 8 + 8 ≤ 2 ^ 64; omega)
    have hConfMultEq : confMult = s.readU64 (d + AmmOff.confMultBps) := by
      rw [hCM11]; exact readU64_eq_of_memAbove hMem11s
        (by rw [hAddNW d _ (by change d.toNat + 280 < 2 ^ 64; omega)]; omega)
        (by rw [hAddNW d _ (by change d.toNat + 280 < 2 ^ 64; omega)]; change d.toNat + 280 + 8 ≤ 2 ^ 64; omega)
    -- Peel `confPad` with exact closed-form value using `body_ite_bind_val`!
    rcases body_ite_bind_val
      (P := fun cp : UInt64 => cp.toNat =
        if feedC.toNat > 0 ∧ confMult.toNat > 0 then
          (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat else 0)
      _ (by omega) hsp11Hi'
      (fun hCnd => ⟨stackDrop_mulDiv64Ceil feedC confMult BPS_DEN, fun cp s17 hCP => by
        have ⟨_, hCPNat, _, _⟩ := Math.mulDiv64Ceil_ok_spec feedC confMult BPS_DEN cp s11 s17 (by omega) hCP
        have hPos : feedC.toNat > 0 ∧ confMult.toNat > 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCnd
          exact ⟨UInt64.lt_iff_toNat_lt.mp hCnd.1, UInt64.lt_iff_toNat_lt.mp hCnd.2⟩
        simp only [hPos, and_self, ↓reduceIte]; exact hCPNat⟩)
      (fun hCnd => ⟨stackDrop_weaken (Nat.zero_le _) (sd0_pure _), fun cp s17 hCP => by
        rw [pure_ok_iff] at hCP; rcases hCP with ⟨rfl, _⟩
        have hNotPos : ¬ (feedC.toNat > 0 ∧ confMult.toNat > 0) := by
          intro ⟨h1, h2⟩; apply hCnd
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨UInt64.lt_iff_toNat_lt.mpr h1, UInt64.lt_iff_toNat_lt.mpr h2⟩
        simp only [hNotPos, ↓reduceIte]; rfl⟩)
      hOk with ⟨confPad, s17, hConfPadNat, hsp17Lo, hsp17Hi, hMem17, hOk⟩
    have hMem17s := hMemTrans hMem11s hMem17
    have hsp17Hi' : s17.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hsp17Hi hsp11Hi'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxMoveDelta, s18, h18, hOk⟩
    have ⟨_, hMMDNat, _, _⟩ := Math.mulDiv64_ok_spec markP maxMove BPS_DEN maxMoveDelta s17 s18 (by omega) h18
    have ⟨hsp18Lo, hsp18Hi, hMem18⟩ := stackDrop_mulDiv64 markP maxMove BPS_DEN s17 maxMoveDelta s18 (by omega) hsp17Hi' h18
    have hMem18s := hMemTrans hMem17s hMem18
    have hsp18Hi' : s18.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hsp18Hi hsp17Hi'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨markHi, st, h19, hOk⟩
    rw [checkedAdd64_ok_iff] at h19; rcases h19 with ⟨_, _, hMarkHiNat, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨decaySlotsRaw, st, h20, hOk⟩; rw [loadU16_ok_iff] at h20; rcases h20 with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevP, st, h21, hOk⟩; rw [loadU64_ok_iff] at h21; rcases h21 with ⟨_, hst⟩; subst st
    rcases body_ite_unit3_sp _ (by omega) hsp18Hi' (sd0_loadU64 _ _) (fun _ => sd0_loadU8 _ _) (fun _ _ => sd0_req _ _) hOk
      with ⟨_, s22, hsp22Lo, hsp22Hi, hMem22, hOk⟩
    have hMem22s := hMemTrans hMem18s hMem22
    have hsp22Hi' : s22.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hsp22Hi hsp18Hi'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevSlot, st, h23, hOk⟩; rw [loadU64_ok_iff] at h23; rcases h23 with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevVolRaw, st, h24, hOk⟩; rw [loadU32_ok_iff] at h24; rcases h24 with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevFlowRaw, st, h25, hOk⟩; rw [loadU32_ok_iff] at h25; rcases h25 with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevInv, st, h26, hOk⟩; rw [loadU64_ok_iff] at h26; rcases h26 with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevSide, st, h27, hOk⟩; rw [loadU8_ok_iff] at h27; rcases h27 with ⟨_, hst⟩; subst st
    rcases body_curVol_sp _ (by omega) hsp22Hi'
      (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) (stackDrop_mulDiv64Ceil _ _ _)
      (stackDrop_mulDiv64 _ _ _) (fun _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _))
      (fun _ _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk
      with ⟨curVol, s28, hsp28Lo, hsp28Hi, hMem28, hOk⟩
    have hMem28s := hMemTrans hMem22s hMem28
    have hsp28Hi' : s28.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hsp28Hi hsp22Hi'
    rcases body_curFlow_sp _ (by omega) hsp28Hi'
      (stackDrop_weaken (Nat.zero_le _) (sd0_pure _))
      (stackDrop_mulDiv64Ceil _ _ _) (fun _ => sd0_pure _)
      (stackDrop_mulDiv64Ceil _ _ _) (fun _ => sd0_pure _)
      (stackDrop_mulDiv64 _ _ _) (fun _ _ => sd0_pure _) (fun _ _ => sd0_pure _)
      (fun _ => stackDrop_weaken (Nat.zero_le _) (sd0_pure _))
      (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk
      with ⟨curFlow, s29, hsp29Lo, hsp29Hi, hMem29, hOk⟩
    have hMem29s := hMemTrans hMem28s hMem29
    have hsp29Hi' : s29.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hsp29Hi hsp28Hi'
    -- Now `execPrice` join point (`let __do_jp := ...; if isReducing then ... else ...`):
    dsimp only [ammSide, ammInv, isBuying] at hRedFalse
    simp -zeta only [hRedFalse, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hOk
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, st, hE1a, hOk⟩; rw [loadU8_ok_iff] at hE1a; rcases hE1a with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, st, hE2a, hOk⟩; rw [require_ok_iff] at hE2a; rcases hE2a with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨postInv, st, hPostInv, hOk⟩
    rw [checkedAdd64_ok_iff] at hPostInv; rcases hPostInv with ⟨_, _, hPostNat, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, st, hPostCap, hOk⟩
    rw [require_ok_iff] at hPostCap; rcases hPostCap with ⟨hPostLeMax, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxUtil, st, hE5a, hOk⟩; rw [loadU64_ok_iff] at hE5a; rcases hE5a with ⟨_, hst⟩; subst st
    rcases body_ite_unit3_sp _ (by omega) hsp29Hi'
      (stackDrop_mulDiv64Ceil _ _ _) (fun _ => stackDrop_mulDiv64 _ _ _) (fun _ _ => sd0_req _ _) hOk
      with ⟨_, sE6, hspE6Lo, hspE6Hi, hMemE6, hOk⟩
    have hMemE6s := hMemTrans hMem29s hMemE6
    have hspE6Hi' : sE6.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hspE6Hi hsp29Hi'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨rawSkew, sE7, hE7, hOk⟩
    have ⟨hspE7Lo, hspE7Hi, hMemE7⟩ := stackDrop_mulDiv64 _ _ _ sE6 rawSkew sE7 (by omega) hspE6Hi' hE7
    have hMemE7s := hMemTrans hMemE6s hMemE7
    have hspE7Hi' : sE7.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hspE7Hi hspE6Hi'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨baseSp, st, hE8, hOk⟩; rw [loadU64_ok_iff] at hE8; rcases hE8 with ⟨hBaseSp7, hst⟩; subst st
    have hBaseSpEq : baseSp = s.readU64 (d + AmmOff.baseSpreadBps) := by
      rw [hBaseSp7]; exact readU64_eq_of_memAbove hMemE7s
        (by rw [hAddNW d _ (by change d.toNat + 176 < 2 ^ 64; omega)]; omega)
        (by rw [hAddNW d _ (by change d.toNat + 176 < 2 ^ 64; omega)]; change d.toNat + 176 + 8 ≤ 2 ^ 64; omega)
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨impBps, st, hE9, hOk⟩; rw [loadU64_ok_iff] at hE9; rcases hE9 with ⟨_, hst⟩; subst st
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨imp, sE10, hE10, hOk⟩
    have ⟨hspE10Lo, hspE10Hi, hMemE10⟩ := stackDrop_mulDiv64 _ _ _ sE7 imp sE10 (by omega) hspE7Hi' hE10
    have hMemE10s := hMemTrans hMemE7s hMemE10
    have hspE10Hi' : sE10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hspE10Hi hspE7Hi'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨quadBpsRaw, st, hE11, hOk⟩; rw [loadU16_ok_iff] at hE11; rcases hE11 with ⟨_, hst⟩; subst st
    rcases body_ite_bind3_sp _ (by omega) hspE10Hi'
      (stackDrop_mulDiv64 _ _ _) (fun _ => stackDrop_mulDiv64 _ _ _)
      (fun _ _ => stackDrop_mulDiv64 _ _ _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk
      with ⟨quadImp, sE12, hspE12Lo, hspE12Hi, hMemE12, hOk⟩
    have hMemE12s := hMemTrans hMemE10s hMemE12
    have hspE12Hi' : sE12.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hspE12Hi hspE10Hi'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨crossMaxRaw, st, hE13, hOk⟩; rw [loadU16_ok_iff] at hE13; rcases hE13 with ⟨hCross12, hst⟩; subst st
    have hCrossEq : crossMaxRaw.toUInt64 = (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64 := by
      rw [hCross12]
      exact congrArg UInt16.toUInt64 (readU16_eq_of_memAbove hMemE12s
        (by rw [hAddNW d _ (by change d.toNat + 202 < 2 ^ 64; omega)]; omega)
        (by rw [hAddNW d _ (by change d.toNat + 202 < 2 ^ 64; omega)]; change d.toNat + 202 + 2 ≤ 2 ^ 64; omega))
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨grp, st, hE14, hOk⟩; rw [loadU8_ok_iff] at hE14; rcases hE14 with ⟨_, hst⟩; subst st
    -- Unpack `adjBase` AND prove `baseSp.toNat - crossMaxRaw.toUInt64.toNat ≤ adjBase.toNat`!
    rcases body_adjBase_sp (fun v : UInt64 => baseSp.toNat - crossMaxRaw.toUInt64.toNat ≤ v.toNat)
      _ (by omega) hspE12Hi'
      (stackDrop_of_pureM (pureM_sumCorrGroupMmSideLoop _ _ _ _ _ _ _ _))
      (fun _ => stackDrop_of_pureM (pureM_sumCorrGroupMmSideLoop _ _ _ _ _ _ _ _))
      (fun _ _ => stackDrop_mulDiv64 _ _ _)
      (fun _ _ rawC => ⟨sd0_pure _, fun _ v _ hv => by
        rw [pure_ok_iff] at hv; rcases hv with ⟨rfl, _⟩
        have hcLe : (if rawC < crossMaxRaw.toUInt64 then rawC else crossMaxRaw.toUInt64).toNat ≤
            crossMaxRaw.toUInt64.toNat := by
          split <;> rename_i hlt
          · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
          · exact Nat.le_refl _
        by_cases hgt : baseSp > (if rawC < crossMaxRaw.toUInt64 then rawC else crossMaxRaw.toUInt64)
        · simp only [hgt, ↓reduceIte]
          rw [u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hgt))]; omega
        · simp only [hgt, ↓reduceIte]
          have : baseSp.toNat ≤ (if rawC < crossMaxRaw.toUInt64 then rawC else crossMaxRaw.toUInt64).toNat :=
            Nat.le_of_not_lt fun hlt => hgt (UInt64.lt_iff_toNat_lt.mpr hlt)
          omega⟩)
      (fun _ _ _ => ⟨sd0_add _ _, fun _ v _ hv => by
        rw [checkedAdd64_ok_iff] at hv; rcases hv with ⟨_, _, hAdd, _⟩; omega⟩)
      (fun _ _ => ⟨stackDrop_weaken (Nat.zero_le _) (sd0_pure _), fun _ v _ hv => by
        rw [pure_ok_iff] at hv; rcases hv with ⟨rfl, _⟩; omega⟩)
      ⟨stackDrop_weaken (Nat.zero_le _) (sd0_pure _), fun _ v _ hv => by
        rw [pure_ok_iff] at hv; rcases hv with ⟨rfl, _⟩; omega⟩
      hOk with ⟨adjBase, sE15, hAdjGe, hspE15Lo, hspE15Hi, hMemE15, hOk⟩
    have hMemE15s := hMemTrans hMemE12s hMemE15
    have hspE15Hi' : sE15.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hspE15Hi hspE12Hi'
    let fillQty := if maxQty < maxFill then maxQty else maxFill
    have hMktFee15 : (sE15.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64 =
        (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64 :=
      congrArg UInt16.toUInt64 (readU16_eq_of_memAbove hMemE15s
        (by rw [hAddNW sPtr _ (by change sPtr.toNat + 4 < 2 ^ 64; omega)]; omega)
        (by rw [hAddNW sPtr _ (by change sPtr.toNat + 4 < 2 ^ 64; omega)]; change sPtr.toNat + 4 + 2 ≤ 2 ^ 64; omega))
    obtain ⟨edgeBps, hRQ, hPos, hMaxP, hEdgePart, hBuyPart, hSellPart⟩ :=
      peel_amm_edge_and_quote d sPtr reqSeq markP feedP confPad maxMoveDelta markHi
        fillQty ammInv prevP prevSlot curVol curFlow prevInv adjBase
        (if rawSkew < maxSkew then rawSkew else maxSkew) imp quadImp s.slot
        decaySlotsRaw prevSide ammSide isBuying sE15 s'
        hdNW hsLo hsHi (by omega) hspE15Hi' hOk
    have hEdgeLower : ((s.readU64 (d + AmmOff.baseSpreadBps)).toNat -
        (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64.toNat) +
        (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64.toNat ≤ edgeBps.toNat := by
      rw [← hBaseSpEq, ← hCrossEq, ← hMktFee15]; omega
    have hFillEqMin : fillQty.toNat = min maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat := by
      rw [← hMaxFillEq]; dsimp only [fillQty]; split <;> rename_i hlt
      · have : maxQty.toNat < maxFill.toNat := hlt; omega
      · have : ¬ (maxQty.toNat < maxFill.toNat) := hlt; omega
    have hPostInvLeMax : ammInv.toNat + fillQty.toNat ≤ (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat := by
      rw [← hMaxInvEq]
      have hPostLeMaxNat : postInv.toNat ≤ maxInv.toNat :=
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hPostLeMax)
      have hPostNat' : postInv.toNat = ammInv.toNat + fillQty.toNat := hPostNat
      omega
    have hMarkHiEq : markHi.toNat = markP.toNat + (markP.toNat * maxMove.toNat) / BPS_DEN.toNat := by
      rw [hMarkHiNat, hMMDNat]
    have hMarkLoEq : (if markP > maxMoveDelta then markP - maxMoveDelta else 1).toNat =
        if markP.toNat > (markP.toNat * maxMove.toNat) / BPS_DEN.toNat then
          markP.toNat - (markP.toNat * maxMove.toNat) / BPS_DEN.toNat
        else 1 := by
      rw [← hMMDNat]; split <;> rename_i hgt
      · have hgtN : maxMoveDelta.toNat < markP.toNat := UInt64.lt_iff_toNat_lt.mp hgt
        simp only [hgtN, ↓reduceIte]; exact u64_sub_toNat_noWrap (Nat.le_of_lt hgtN)
      · have hleN : ¬ (maxMoveDelta.toNat < markP.toNat) := fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [hleN, ↓reduceIte]; rfl
    have hConfPadEq : confPad.toNat =
        if feedC.toNat > 0 ∧ (s.readU64 (d + AmmOff.confMultBps)).toNat > 0 then
          (feedC.toNat * (s.readU64 (d + AmmOff.confMultBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
        else 0 := by
      rw [← hConfMultEq]; exact hConfPadNat
    refine ⟨feedP, feedC, edgeBps, hPF_s, ?_, ?_, hPos, hMaxP, hEdgeLower, ?_, ?_⟩
    · rw [hRQ]; exact hFillEqMin
    · rw [hRQ]; exact hPostInvLeMax
    · intro hB; rw [← hConfPadEq, ← hMarkHiEq]; exact hBuyPart hB
    · intro hS; rw [← hConfPadEq, ← hMarkLoEq]; exact hSellPart hS

/-- **T8H (`compiled_oracleAmmQuoteBody_s3_any_taker_bound` — Un-Vacuated End-to-End S3 Bound)**:
    Composes the un-vacuated `compiled_oracleAmmQuoteBody_nonReducing_refines_quote` with
    `amm_any_taker_pyth_staleness_{buy,sell}_edge_bounded`: EVERY variable (`ammSlot`, `ammSide`,
    `ammInv`, `feedP`, `feedC`, `confPad`, `maxFill`, `maxInv`, `baseSp`, `crossMax`, `mktFeeBps`,
    `execPrice`, `fillQty`) is bound directly to `s` and `s'`, with `edgeBps ≥ (baseSp - crossMax) + mktFeeBps`! -/
theorem compiled_oracleAmmQuoteBody_s3_any_taker_bound
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8)
    (s s' : SvmState)
    (hdLo : ACC_MEM_LO.toNat ≤ d.toNat) (hdHi : d.toNat + AmmOff.size.toNat ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsHi : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hfLo : ACC_MEM_LO.toNat ≤ feedAcc.toNat)
    (hfHi : feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    ∃ ammSlot : UInt64,
      OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
      let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
      let ammSide : UInt8 :=
        if ammSlot < MAX_LEGS then
          s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
        else SIDE_FLAT
      let ammInv : UInt64 :=
        if ammSlot < MAX_LEGS then
          s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis)
        else 0
      let isReducing : Bool :=
        (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
        (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
      let maxFill   := s.readU64 (sPtr + AmmSlotOff.maxFillQty)
      let maxInv    := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let confMult  := s.readU64 (d + AmmOff.confMultBps)
      let baseSp    := s.readU64 (d + AmmOff.baseSpreadBps)
      let crossMax  := (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64
      let mktFeeBps := (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64
      let execPrice := (s'.readU64 (d + AmmOff.quotesBase)).toNat
      let fillQty   := (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      isReducing = true ∨
      (∃ feedP feedC edgeBps : UInt64,
        OracleAdapter.parseOracleFeed feedAcc
          (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
          (s.readU8 (sPtr + AmmSlotOff.feedType))
          ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0)
          false
          (s.readU64 (sPtr + AmmSlotOff.maxFeedAge))
          s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
        let confPad :=
          if feedC.toNat > 0 ∧ confMult.toNat > 0 then
            (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
          else 0
        fillQty = min maxQty.toNat maxFill.toNat ∧
        ammInv.toNat + fillQty ≤ maxInv.toNat ∧
        (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
        (∀ P_true Δ_age takerFee : Nat,
          isBuying = true → P_true ≤ feedP.toNat + Δ_age →
          let dlt := ((max markP.toNat feedP.toNat + confPad) * edgeBps.toNat) / BPS_DEN.toNat
          P_true - (execPrice + takerFee) ≤ Δ_age - (confPad + dlt + takerFee) ∧
          ((P_true - (execPrice + takerFee)) * fillQty) / POS_SCALE.toNat ≤
            ((Δ_age - (confPad + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
          (Δ_age ≤ confPad + dlt + takerFee → P_true ≤ execPrice + takerFee)) ∧
        (∀ P_true Δ_age takerFee : Nat,
          isBuying = false → feedP.toNat ≤ P_true + Δ_age →
          let dlt := ((min markP.toNat feedP.toNat - confPad) * edgeBps.toNat) / BPS_DEN.toNat
          (execPrice - takerFee) - P_true ≤ Δ_age - (confPad + dlt + takerFee) ∧
          (((execPrice - takerFee) - P_true) * fillQty) / POS_SCALE.toNat ≤
            ((Δ_age - (confPad + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
          (Δ_age ≤ confPad + dlt + takerFee → execPrice ≤ P_true + takerFee))) := by
  obtain ⟨ammSlot, hSlot, hBody⟩ := compiled_oracleAmmQuoteBody_nonReducing_refines_quote
    d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping
    s s' hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hOk
  refine ⟨ammSlot, hSlot, ?_⟩
  rcases hBody with hRed | ⟨feedP, feedC, edgeBps, hPF, hFillEq, hPostLe, _, _, hEdgeLo, hBuy, hSell⟩
  · exact Or.inl hRed
  · right
    have hQtyLe : (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat ≤ (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat := by omega
    refine ⟨feedP, feedC, edgeBps, hPF, hFillEq, hPostLe, hEdgeLo, ?_, ?_⟩
    · intro P_true Δ_age takerFee hB hDrift
      have ⟨h1, h2, h3⟩ := amm_any_taker_pyth_staleness_buy_edge_bounded
        markP.toNat feedP.toNat _ edgeBps.toNat _ _
        P_true Δ_age takerFee _ _ (hBuy hB) hDrift hQtyLe
      exact ⟨h1, h2, fun hC => (h3 hC).1⟩
    · intro P_true Δ_age takerFee hS hDrift
      have ⟨h1, h2, h3⟩ := amm_any_taker_pyth_staleness_sell_edge_bounded
        markP.toNat feedP.toNat _ edgeBps.toNat _ _
        P_true Δ_age takerFee _ _ (hSell hS) hDrift hQtyLe
      exact ⟨h1, h2, fun hC => (h3 hC).1⟩

/-- **T8I (`compiled_oracleAmmQuoteBody_flat_forces_nonReducing` — Non-Vacuity Sanity Check)**:
    When the AMM portfolio `fData` has NO active inventory on `mid` (`ammSlot = MAX_LEGS` OR
    `s.readU64 (fData + headerSize + ammSlot * legStride + LegOff.rawBasis) = 0`), the reducing
    disjunct `isReducing = true` is PROVABLY `False`, so the non-reducing quote-model refinement
    AND S3 any-taker staleness bound are **unconditionally forced** (zero disjunction!). -/
theorem compiled_oracleAmmQuoteBody_flat_forces_nonReducing
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8)
    (s s' : SvmState)
    (hdLo : ACC_MEM_LO.toNat ≤ d.toNat) (hdHi : d.toNat + AmmOff.size.toNat ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsHi : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hfLo : ACC_MEM_LO.toNat ≤ feedAcc.toNat)
    (hfHi : feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFlat : ∀ slot : UInt64, OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok slot s →
      slot < MAX_LEGS → s.readU64 (fData + PflOff.headerSize + slot * PflOff.legStride + LegOff.rawBasis) = 0)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
    let maxFill   := s.readU64 (sPtr + AmmSlotOff.maxFillQty)
    let maxInv    := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
    let confMult  := s.readU64 (d + AmmOff.confMultBps)
    let baseSp    := s.readU64 (d + AmmOff.baseSpreadBps)
    let crossMax  := (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64
    let mktFeeBps := (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64
    let maxMoveDelta := (markP.toNat * maxMove.toNat) / BPS_DEN.toNat
    let markHi := markP.toNat + maxMoveDelta
    let markLo := if markP.toNat > maxMoveDelta then markP.toNat - maxMoveDelta else 1
    let execPrice := (s'.readU64 (d + AmmOff.quotesBase)).toNat
    let fillQty   := (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat
    ∃ feedP feedC edgeBps : UInt64,
      OracleAdapter.parseOracleFeed feedAcc
        (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
        (s.readU8 (sPtr + AmmSlotOff.feedType))
        ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0)
        false
        (s.readU64 (sPtr + AmmSlotOff.maxFeedAge))
        s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
      let confPad :=
        if feedC.toNat > 0 ∧ confMult.toNat > 0 then
          (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
        else 0
      fillQty = min maxQty.toNat maxFill.toNat ∧
      fillQty ≤ maxInv.toNat ∧
      0 < execPrice ∧ execPrice ≤ MAX_PRICE.toNat ∧
      (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
      (isBuying = true →
        ammNonReducingBuyQuote markP.toNat feedP.toNat confPad edgeBps.toNat markHi = some execPrice) ∧
      (isBuying = false →
        ammNonReducingSellQuote markP.toNat feedP.toNat confPad edgeBps.toNat markLo = some execPrice) := by
  obtain ⟨ammSlot, hSlot, hBody⟩ := compiled_oracleAmmQuoteBody_nonReducing_refines_quote
    d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping
    s s' hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hOk
  have hInvZero : (if ammSlot < MAX_LEGS then
      s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0) = 0 := by
    split <;> rename_i hlt
    · exact hFlat ammSlot hSlot hlt
    · rfl
  rcases hBody with hRed | ⟨feedP, feedC, edgeBps, hPF, hFillEq, hPostLe, hPos, hMaxP, hEdgeLo, hBuy, hSell⟩
  · simp only [hInvZero] at hRed; simp at hRed
  · rw [hInvZero] at hPostLe
    exact ⟨feedP, feedC, edgeBps, hPF, hFillEq, by simpa using hPostLe, hPos, hMaxP, hEdgeLo, hBuy, hSell⟩

end Percolator.Verify.T7T8
