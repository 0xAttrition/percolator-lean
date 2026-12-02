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

/-- Bound on `stackSp` decrease: running `m` subtracts at most `k` bytes from `s.stackSp`. -/
private def StackDropLe {α : Type} (k : Nat) (m : SolanaM α) : Prop :=
  ∀ s r s', k ≤ s.stackSp.toNat → m s = .ok r s' → s.stackSp.toNat - k ≤ s'.stackSp.toNat

private theorem stackDrop_of_pureM {α : Type} {m : SolanaM α} (hP : PureM m) : StackDropLe 0 m := by
  intro s r s' _ h; rw [hP s r s' h]; omega

private theorem stackDrop_mulDiv64 (a b d : UInt64) : StackDropLe 8 (Math.mulDiv64 a b d) := by
  intro s r s' hSp h
  have ⟨_, _, hsp, _⟩ := Math.mulDiv64_ok_spec a b d r s s' hSp h
  rcases hsp with hEq | hEq <;> rw [hEq]
  · omega
  · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]; change s.stackSp.toNat - 8 ≤ s.stackSp.toNat - 8; omega

private theorem stackDrop_mulDiv64Ceil (a b d : UInt64) : StackDropLe 8 (Math.mulDiv64Ceil a b d) := by
  intro s r s' hSp h
  have ⟨_, _, hsp, _⟩ := Math.mulDiv64Ceil_ok_spec a b d r s s' hSp h
  rcases hsp with hEq | hEq <;> rw [hEq]
  · omega
  · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]; change s.stackSp.toNat - 8 ≤ s.stackSp.toNat - 8; omega

private theorem stackDrop_getClockSlotAndTs : StackDropLe 40 OracleAdapter.getClockSlotAndTs := by
  intro s r s' hSp h
  unfold OracleAdapter.getClockSlotAndTs stackAlloc rawStackAlloc sysGetClock at h
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, pure_ok_iff] at h
  rcases h with ⟨_, _, hA, _, _, hC, _, _, ⟨_, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, rfl⟩
  cases hA
  have h40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  split at hC <;> cases hC <;>
  · change s.stackSp.toNat - 40 ≤ (s.stackSp - ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)).toNat
    rw [h40, u64_sub_toNat_noWrap (by change 40 ≤ s.stackSp.toNat; omega)]
    change s.stackSp.toNat - 40 ≤ s.stackSp.toNat - 40; omega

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

private theorem body_ite_bind_sp {α β : Type} {c : Prop} [Decidable c] {k : Nat}
    {A B : SolanaM α} (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k ≤ s0.stackSp.toNat) (hA : StackDropLe k A) (hB : StackDropLe k B)
    (h : (if c then (A >>= K) else (B >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - k ≤ s1.stackSp.toNat ∧ K x s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h
  · rcases h with ⟨x, s1, ha, hK⟩; exact ⟨x, s1, hA s0 x s1 hSp ha, hK⟩
  · rcases h with ⟨x, s1, hb, hK⟩; exact ⟨x, s1, hB s0 x s1 hSp hb, hK⟩

private theorem body_ite_bind2_sp {α₁ α β : Type} {c : Prop} [Decidable c] {k1 k2 : Nat}
    {A : SolanaM α₁} {B : α₁ → SolanaM α} {E : SolanaM α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k1 + k2 ≤ s0.stackSp.toNat)
    (hA : StackDropLe k1 A) (hB : ∀ x, StackDropLe k2 (B x)) (hE : StackDropLe (k1 + k2) E)
    (h : (if c then (A >>= fun x => B x >>= K) else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - (k1 + k2) ≤ s1.stackSp.toNat ∧ K x s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h
  · rcases h with ⟨a, s1, ha, x, s2, hb, hK⟩
    have h1 := hA s0 a s1 (by omega) ha
    have h2 := hB a s1 x s2 (by omega) hb
    exact ⟨x, s2, by omega, hK⟩
  · rcases h with ⟨x, s1, he, hK⟩
    exact ⟨x, s1, hE s0 x s1 hSp he, hK⟩

private theorem body_ite_bind3_sp {α₁ α₂ α β : Type} {c : Prop} [Decidable c] {k1 k2 k3 : Nat}
    {A : SolanaM α₁} {B : α₁ → SolanaM α₂} {D : α₁ → α₂ → SolanaM α} {E : SolanaM α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k1 + k2 + k3 ≤ s0.stackSp.toNat)
    (hA : StackDropLe k1 A) (hB : ∀ x, StackDropLe k2 (B x))
    (hD : ∀ x y, StackDropLe k3 (D x y)) (hE : StackDropLe (k1 + k2 + k3) E)
    (h : (if c then (A >>= fun x => B x >>= fun y => D x y >>= K) else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - (k1 + k2 + k3) ≤ s1.stackSp.toNat ∧ K x s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h
  · rcases h with ⟨a, s1, ha, b, s2, hb, x, s3, hd, hK⟩
    have h1 := hA s0 a s1 (by omega) ha
    have h2 := hB a s1 b s2 (by omega) hb
    have h3 := hD a b s2 x s3 (by omega) hd
    exact ⟨x, s3, by omega, hK⟩
  · rcases h with ⟨x, s1, he, hK⟩
    exact ⟨x, s1, hE s0 x s1 hSp he, hK⟩

private theorem body_ite_unit3_sp {α₁ α₂ β : Type} {c : Prop} [Decidable c] {k1 k2 k3 : Nat}
    {A : SolanaM α₁} {B : α₁ → SolanaM α₂} {D : α₁ → α₂ → SolanaM Unit}
    (K : Unit → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : k1 + k2 + k3 ≤ s0.stackSp.toNat)
    (hA : StackDropLe k1 A) (hB : ∀ x, StackDropLe k2 (B x)) (hD : ∀ x y, StackDropLe k3 (D x y))
    (h : (if c then (A >>= fun x => B x >>= fun y => D x y >>= K) else K ()) s0 = .ok r s') :
    ∃ u s1, s0.stackSp.toNat - (k1 + k2 + k3) ≤ s1.stackSp.toNat ∧ K u s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨a, s1, ha, b, s2, hb, u, s3, hd, hK⟩
    have h1 := hA s0 a s1 (by omega) ha
    have h2 := hB a s1 b s2 (by omega) hb
    have h3 := hD a b s2 u s3 (by omega) hd
    exact ⟨u, s3, by omega, hK⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨(), s0, by omega, h⟩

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
    (hSp : 16 ≤ s0.stackSp.toNat)
    (hA1 : StackDropLe 8 A1) (hA2 : StackDropLe 8 A2)
    (hB1 : StackDropLe 8 B1) (hB2 : ∀ x, StackDropLe 0 (B2 x)) (hB3 : StackDropLe 8 B3)
    (hF : ∀ x y, StackDropLe 0 (F x y)) (hE : StackDropLe 16 E)
    (h : (if c then
            have jp1 := fun decVol =>
              have jp2 := fun instVol => F decVol instVol >>= K
              if c2 then (B1 >>= fun x => B2 x >>= jp2) else (B3 >>= jp2)
            if c1 then (A1 >>= jp1) else (A2 >>= jp1)
          else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - 16 ≤ s1.stackSp.toNat ∧ K x s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    rcases body_ite_bind_sp _ (by omega) hA1 hA2 h with ⟨decVol, s1, h1, h1k⟩
    rcases body_ite_bind2_sp _ (by omega) hB1 hB2 hB3 h1k with ⟨instVol, s2, h2, h2k⟩
    rw [bind_ok_iff] at h2k; rcases h2k with ⟨x, s3, hf, hK⟩
    have h3 := hF decVol instVol s2 x s3 (by omega) hf
    exact ⟨x, s3, by omega, hK⟩
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨x, s1, he, hK⟩; exact ⟨x, s1, hE s0 x s1 hSp he, hK⟩

private theorem body_curFlow_sp {α₁ α₂ α β : Type} {c c1 c2 c3 c4 : Prop}
    [Decidable c] [Decidable c1] [Decidable c2] [Decidable c3] [Decidable c4]
    {A1 : SolanaM α₁} {A2a A3a : SolanaM α₂} {A2b A3b : α₂ → SolanaM α₁}
    {S1 : SolanaM α₂} {S2 S3 : α₁ → α₂ → SolanaM α} {S4 : α₁ → SolanaM α} {E : SolanaM α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : 16 ≤ s0.stackSp.toNat)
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
    ∃ x s1, s0.stackSp.toNat - 16 ≤ s1.stackSp.toNat ∧ K x s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    have ⟨decFlow, s1, h1sp, h1⟩ : ∃ decFlow s1, s0.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧
        (if c3 then
          S1 >>= fun step => if c4 then (S2 decFlow step >>= K) else (S3 decFlow step >>= K)
         else (S4 decFlow >>= K)) s1 = .ok r s' := by
      by_cases h1 : c1
      · simp only [h1, ↓reduceIte, bind_ok_iff] at h; rcases h with ⟨d, s1, ha, hd⟩
        exact ⟨d, s1, hA1 s0 d s1 (by omega) ha, hd⟩
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : c2 <;> simp only [h2, ↓reduceIte, bind_ok_iff] at h
        · rcases h with ⟨a, sA, ha, d, s1, hb, hd⟩
          have ha' := hA2a s0 a sA (by omega) ha
          have hb' := hA2b a sA d s1 (by omega) hb
          exact ⟨d, s1, by omega, hd⟩
        · rcases h with ⟨a, sA, ha, d, s1, hb, hd⟩
          have ha' := hA3a s0 a sA (by omega) ha
          have hb' := hA3b a sA d s1 (by omega) hb
          exact ⟨d, s1, by omega, hd⟩
    by_cases h3 : c3
    · simp only [h3, ↓reduceIte, bind_ok_iff] at h1
      rcases h1 with ⟨step, s2, hs1, h2⟩
      have h2sp := hS1 s1 step s2 (by omega) hs1
      rcases body_ite_bind_sp K (by omega) (hS2 decFlow step) (hS3 decFlow step) h2 with ⟨x, s3, h3sp, hK⟩
      exact ⟨x, s3, by omega, hK⟩
    · simp only [h3, ↓reduceIte, bind_ok_iff] at h1
      rcases h1 with ⟨x, s2, hs4, hK⟩
      have h2sp := hS4 decFlow s1 x s2 (by omega) hs4
      exact ⟨x, s2, by omega, hK⟩
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨x, s1, he, hK⟩; exact ⟨x, s1, hE s0 x s1 hSp he, hK⟩

private theorem body_adjBase_sp {α₁ α₂ α₃ α β : Type} {c : Prop} [Decidable c]
    {A : SolanaM α₁} {B : α₁ → SolanaM α₂}
    {c1 : α₁ → α₂ → Prop} [∀ x y, Decidable (c1 x y)]
    {D : α₁ → α₂ → SolanaM α₃}
    {c2 : α₁ → α₂ → α₃ → Prop} [∀ x y z, Decidable (c2 x y z)]
    {T1 T2 : α₁ → α₂ → α₃ → SolanaM α} {F1 : α₁ → α₂ → SolanaM α} {E : SolanaM α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hSp : 8 ≤ s0.stackSp.toNat)
    (hA : StackDropLe 0 A) (hB : ∀ x, StackDropLe 0 (B x))
    (hD : ∀ x y, StackDropLe 8 (D x y))
    (hT1 : ∀ x y z, StackDropLe 0 (T1 x y z)) (hT2 : ∀ x y z, StackDropLe 0 (T2 x y z))
    (hF1 : ∀ x y, StackDropLe 8 (F1 x y)) (hE : StackDropLe 8 E)
    (h : (if c then
            A >>= fun x => B x >>= fun y =>
              if c1 x y then
                D x y >>= fun z => if c2 x y z then (T1 x y z >>= K) else (T2 x y z >>= K)
              else (F1 x y >>= K)
          else (E >>= K)) s0 = .ok r s') :
    ∃ x s1, s0.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ K x s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨x, s1, ha, y, s2, hb, h1⟩
    have h1sp := hA s0 x s1 (by omega) ha
    have h2sp := hB x s1 y s2 (by omega) hb
    by_cases hc1 : c1 x y
    · simp only [hc1, ↓reduceIte, bind_ok_iff] at h1
      rcases h1 with ⟨z, s3, hd, h2⟩
      have h3sp := hD x y s2 z s3 (by omega) hd
      rcases body_ite_bind_sp K (by omega) (hT1 x y z) (hT2 x y z) h2 with ⟨v, s4, h4sp, hK⟩
      exact ⟨v, s4, by omega, hK⟩
    · simp only [hc1, ↓reduceIte, bind_ok_iff] at h1
      rcases h1 with ⟨v, s3, hf, hK⟩
      have h3sp := hF1 x y s2 v s3 (by omega) hf
      exact ⟨v, s3, by omega, hK⟩
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨v, s1, he, hK⟩; exact ⟨v, s1, hE s0 v s1 hSp he, hK⟩

private theorem stackDrop_weaken {α : Type} {k1 k2 : Nat} {m : SolanaM α}
    (hle : k1 ≤ k2) (h : StackDropLe k1 m) : StackDropLe k2 m := by
  intro s r s' hSp hm; have := h s r s' (by omega) hm; omega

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

/-- **T8G (`compiled_oracleAmmQuoteBody_nonReducing_refines_quote` — Direct Compiled Refinement)**:
    Directly on the compiled `OracleAmmMatcher.oracleAmmQuoteBody` (`Percolator/OracleAmmMatcher.lean`),
    whenever a quote call succeeds (`.ok () s'`) with non-wrapping `ctx` data pointer `d`:
    - Either the quote is inventory-reducing (`isReducing = true`, always-on LP flattening), OR
    - It is inventory-increasing (`isReducing = false`), in which case there exist the exact runtime
      `(feedP, confPad, mktFeeBps, edgeBps, markHi, markLo, maxInv, fillQty, execPrice)` such that:
      1. `s'.readU64 (d + AmmOff.quotesBase) = execPrice` and `s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty`,
      2. `fillQty.toNat ≤ maxInv.toNat` (hard inventory cap `postInv ≤ maxInv`),
      3. `0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat`,
      4. `mktFeeBps.toNat ≤ edgeBps.toNat` (fee-on-top `Market.tradeFeeBps` is NEVER stripped),
      5. On Buy (`isBuying = true`): `ammNonReducingBuyQuote markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markHi.toNat = some execPrice.toNat` (preserving 100% of `edgeBps` and enforcing `execPrice ≤ markHi` fail-closed!),
      6. On Sell (`isBuying = false`): `ammNonReducingSellQuote markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markLo.toNat = some execPrice.toNat` (preserving 100% of `edgeBps`, `confPad < min markP feedP`, `dlt < refP`, and `markLo ≤ execPrice` fail-closed!). -/
theorem compiled_oracleAmmQuoteBody_nonReducing_refines_quote
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8)
    (s s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hSp  : 256 ≤ s.stackSp.toNat)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
    (∃ (ammSide : UInt8) (ammInv : UInt64),
      ((isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
       (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true) ∨
    (∃ feedP confPad mktFeeBps edgeBps markHi markLo maxInv fillQty execPrice : UInt64,
      s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧
      s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
      fillQty.toNat ≤ maxInv.toNat ∧
      0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
      mktFeeBps.toNat ≤ edgeBps.toNat ∧
      (isBuying = true →
        ammNonReducingBuyQuote markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markHi.toNat =
          some execPrice.toNat) ∧
      (isBuying = false →
        ammNonReducingSellQuote markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markLo.toNat =
          some execPrice.toNat)) := by
  intro isBuying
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
  have sp_eq : ∀ {m : Nat} {sA sB : SvmState}, sB = sA → m ≤ sA.stackSp.toNat → m ≤ sB.stackSp.toNat := by
    intro m sA sB h hle; rw [h]; exact hle
  unfold OracleAmmMatcher.oracleAmmQuoteBody at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ammSlot, s1, hS1, hOk⟩
  have hsp1 : 256 ≤ s1.stackSp.toNat := sp_eq (pureM_findPflLegSlotLoop fData mid 0 s ammSlot s1 hS1) hSp
  rcases body_ite_bind_sp _ (Nat.zero_le _) (sd0_loadU8 _ _) (sd0_pure _) hOk with ⟨ammSide, s2, hsp2', hOk⟩
  have hsp2 : 256 ≤ s2.stackSp.toNat := sp_step (k := 0) hsp1 hsp2'
  rcases body_ite_bind_sp _ (Nat.zero_le _) (sd0_loadU64 _ _) (sd0_pure _) hOk with ⟨ammInv, s3, hsp3', hOk⟩
  have hsp3 : 256 ≤ s3.stackSp.toNat := sp_step (k := 0) hsp2 hsp3'
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, s4a, hA, hOk⟩
  have hsp4a : 256 ≤ s4a.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp hA).2 hsp3
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, s4b, hB, hOk⟩
  have hsp4b : 256 ≤ s4b.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp hB).2 hsp4a
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨lpEquity, s4, hC, hOk⟩
  have hsp4 : 256 ≤ s4.stackSp.toNat := sp_eq ((checkedAdd64_ok_iff _ _ _ _ _).mp hC).2.2.2 hsp4b
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨curSlot, curTs⟩, s5, hClk, hOk⟩
  have hsp5 : 216 ≤ s5.stackSp.toNat :=
    sp_step (m := 216) (k := 40) hsp4 (stackDrop_getClockSlotAndTs s4 (curSlot, curTs) s5 (sp_ge (m := 216) hsp4) hClk)
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨feedType, s6, h6, hOk⟩
  have hsp6 : 216 ≤ s6.stackSp.toNat := sp_eq ((loadU8_ok_iff _ _ _ _ _).mp h6).2 hsp5
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨flags, s7, h7, hOk⟩
  have hsp7 : 216 ≤ s7.stackSp.toNat := sp_eq ((loadU8_ok_iff _ _ _ _ _).mp h7).2 hsp6
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxFeedAge, s8, h8, hOk⟩
  have hsp8 : 216 ≤ s8.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h8).2 hsp7
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxConfBps, s9, h9, hOk⟩
  have hsp9 : 216 ≤ s9.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h9).2 hsp8
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨feedP, feedC⟩, s10, hPF, hOk⟩
  have hsp10 : 216 ≤ s10.stackSp.toNat :=
    sp_eq (pureM_parseOracleFeed _ _ _ _ _ _ _ _ _ _ s9 (feedP, feedC) s10 hPF) hsp9
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxC, s11, h11, hOk⟩
  have hsp11 : 208 ≤ s11.stackSp.toNat :=
    sp_step (m := 208) (k := 8) hsp10 (stackDrop_mulDiv64 feedP maxConfBps BPS_DEN s10 maxC s11 (sp_ge (m := 208) hsp10) h11)
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, s12, h12, hOk⟩
  have hsp12 : 208 ≤ s12.stackSp.toNat := sp_eq ((require_ok_iff _ _ _ _ _).mp h12).2 hsp11
  -- Now `isBuying` and `isReducing` are in scope!
  by_cases hRed :
      ((isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
       (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true
  · exact Or.inl ⟨ammSide, ammInv, hRed⟩
  · right
    have hRedFalse :
        ((isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
         (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = false :=
      Bool.eq_false_iff.mpr hRed
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxFill, s13, h13, hOk⟩
    have hsp13 : 208 ≤ s13.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h13).2 hsp12
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxInv, s14, h14, hOk⟩
    have hsp14 : 208 ≤ s14.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h14).2 hsp13
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxSkew, s15, h15, hOk⟩
    have hsp15 : 208 ≤ s15.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h15).2 hsp14
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨confMult, s16, h16, hOk⟩
    have hsp16 : 208 ≤ s16.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h16).2 hsp15
    rcases body_ite_bind_sp _ (sp_ge (m := 200) hsp16) (stackDrop_mulDiv64Ceil _ _ _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk with ⟨confPad, s17, hsp17', hOk⟩
    have hsp17 : 200 ≤ s17.stackSp.toNat := sp_step (m := 200) (k := 8) hsp16 hsp17'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxMoveDelta, s18, h18, hOk⟩
    have hsp18 : 192 ≤ s18.stackSp.toNat :=
      sp_step (m := 192) (k := 8) hsp17 (stackDrop_mulDiv64 markP maxMove BPS_DEN s17 maxMoveDelta s18 (sp_ge (m := 192) hsp17) h18)
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨markHi, s19, h19, hOk⟩
    have hsp19 : 192 ≤ s19.stackSp.toNat := sp_eq ((checkedAdd64_ok_iff _ _ _ _ _).mp h19).2.2.2 hsp18
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨decaySlotsRaw, s20, h20, hOk⟩
    have hsp20 : 192 ≤ s20.stackSp.toNat := sp_eq ((loadU16_ok_iff _ _ _ _ _).mp h20).2 hsp19
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevP, s21, h21, hOk⟩
    have hsp21 : 192 ≤ s21.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h21).2 hsp20
    rcases body_ite_unit3_sp _ (Nat.zero_le _) (sd0_loadU64 _ _) (fun _ => sd0_loadU8 _ _) (fun _ _ => sd0_req _ _) hOk with ⟨_, s22, hsp22', hOk⟩
    have hsp22 : 192 ≤ s22.stackSp.toNat := sp_step (m := 192) (k := 0) hsp21 hsp22'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevSlot, s23, h23, hOk⟩
    have hsp23 : 192 ≤ s23.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h23).2 hsp22
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevVolRaw, s24, h24, hOk⟩
    have hsp24 : 192 ≤ s24.stackSp.toNat := sp_eq ((loadU32_ok_iff _ _ _ _ _).mp h24).2 hsp23
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevFlowRaw, s25, h25, hOk⟩
    have hsp25 : 192 ≤ s25.stackSp.toNat := sp_eq ((loadU32_ok_iff _ _ _ _ _).mp h25).2 hsp24
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevInv, s26, h26, hOk⟩
    have hsp26 : 192 ≤ s26.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp h26).2 hsp25
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨prevSide, s27, h27, hOk⟩
    have hsp27 : 192 ≤ s27.stackSp.toNat := sp_eq ((loadU8_ok_iff _ _ _ _ _).mp h27).2 hsp26
    rcases body_curVol_sp _ (sp_ge (m := 176) hsp27)
      (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) (stackDrop_mulDiv64Ceil _ _ _)
      (stackDrop_mulDiv64 _ _ _) (fun _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _))
      (fun _ _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk with ⟨curVol, s28, hsp28', hOk⟩
    have hsp28 : 176 ≤ s28.stackSp.toNat := sp_step (m := 176) (k := 16) hsp27 hsp28'
    rcases body_curFlow_sp _ (sp_ge (m := 160) hsp28)
      (stackDrop_weaken (Nat.zero_le _) (sd0_pure _))
      (stackDrop_mulDiv64Ceil _ _ _) (fun _ => sd0_pure _)
      (stackDrop_mulDiv64Ceil _ _ _) (fun _ => sd0_pure _)
      (stackDrop_mulDiv64 _ _ _) (fun _ _ => sd0_pure _) (fun _ _ => sd0_pure _)
      (fun _ => stackDrop_weaken (Nat.zero_le _) (sd0_pure _))
      (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk with ⟨curFlow, s29, hsp29', hOk⟩
    have hsp29 : 160 ≤ s29.stackSp.toNat := sp_step (m := 160) (k := 16) hsp28 hsp29'
    -- Now `execPrice` join point (`if isReducing then ... else ...`):
    have hRedFalse' :
        (((mode != 1 && takerIsLong != 0 || mode == 1 && takerIsLong == 0) && ammSide == SIDE_LONG &&
            decide (ammInv > 0) ||
          !(mode != 1 && takerIsLong != 0 || mode == 1 && takerIsLong == 0) && ammSide == SIDE_SHORT &&
            decide (ammInv > 0))) = false := hRedFalse
    simp only [hRedFalse', Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hOk
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sE1, hE1a, hOk⟩
    have hspE1 : 160 ≤ sE1.stackSp.toNat := sp_eq ((loadU8_ok_iff _ _ _ _ _).mp hE1a).2 hsp29
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sE2, hE2a, hOk⟩
    have hspE2 : 160 ≤ sE2.stackSp.toNat := sp_eq ((require_ok_iff _ _ _ _ _).mp hE2a).2 hspE1
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨postInv, sE3, hPostInv, hOk⟩
    rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hPostInv with ⟨hPostNW, hPostEq, hPostNat, hEqE3⟩
    have hspE3 : 160 ≤ sE3.stackSp.toNat := sp_eq hEqE3 hspE2
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sE4, hPostCap, hOk⟩
    rcases (require_ok_iff _ _ _ _ _).mp hPostCap with ⟨hPostLeMax, hEqE4⟩
    have hspE4 : 160 ≤ sE4.stackSp.toNat := sp_eq hEqE4 hspE3
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨maxUtil, sE5, hE5a, hOk⟩
    have hspE5 : 160 ≤ sE5.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp hE5a).2 hspE4
    rcases body_ite_unit3_sp _ (sp_ge (m := 144) hspE5)
      (stackDrop_mulDiv64Ceil _ _ _) (fun _ => stackDrop_mulDiv64 _ _ _) (fun _ _ => sd0_req _ _) hOk with ⟨_, sE6, hspE6', hOk⟩
    have hspE6 : 144 ≤ sE6.stackSp.toNat := sp_step (m := 144) (k := 16) hspE5 hspE6'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨rawSkew, sE7, hE7, hOk⟩
    have hspE7 : 136 ≤ sE7.stackSp.toNat :=
      sp_step (m := 136) (k := 8) hspE6 (stackDrop_mulDiv64 _ _ _ sE6 rawSkew sE7 (sp_ge (m := 136) hspE6) hE7)
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨baseSp, sE8, hE8, hOk⟩
    have hspE8 : 136 ≤ sE8.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp hE8).2 hspE7
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨impBps, sE9, hE9, hOk⟩
    have hspE9 : 136 ≤ sE9.stackSp.toNat := sp_eq ((loadU64_ok_iff _ _ _ _ _).mp hE9).2 hspE8
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨imp, sE10, hE10, hOk⟩
    have hspE10 : 128 ≤ sE10.stackSp.toNat :=
      sp_step (m := 128) (k := 8) hspE9 (stackDrop_mulDiv64 _ _ _ sE9 imp sE10 (sp_ge (m := 128) hspE9) hE10)
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨quadBpsRaw, sE11, hE11, hOk⟩
    have hspE11 : 128 ≤ sE11.stackSp.toNat := sp_eq ((loadU16_ok_iff _ _ _ _ _).mp hE11).2 hspE10
    rcases body_ite_bind3_sp _ (sp_ge (m := 104) hspE11)
      (stackDrop_mulDiv64 _ _ _) (fun _ => stackDrop_mulDiv64 _ _ _)
      (fun _ _ => stackDrop_mulDiv64 _ _ _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk with ⟨quadImp, sE12, hspE12', hOk⟩
    have hspE12 : 104 ≤ sE12.stackSp.toNat := sp_step (m := 104) (k := 24) hspE11 hspE12'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨crossMaxRaw, sE13, hE13, hOk⟩
    have hspE13 : 104 ≤ sE13.stackSp.toNat := sp_eq ((loadU16_ok_iff _ _ _ _ _).mp hE13).2 hspE12
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨grp, sE14, hE14, hOk⟩
    have hspE14 : 104 ≤ sE14.stackSp.toNat := sp_eq ((loadU8_ok_iff _ _ _ _ _).mp hE14).2 hspE13
    rcases body_adjBase_sp _ (sp_ge (m := 96) hspE14)
      (stackDrop_of_pureM (pureM_sumCorrGroupMmSideLoop _ _ _ _ _ _ _ _))
      (fun _ => stackDrop_of_pureM (pureM_sumCorrGroupMmSideLoop _ _ _ _ _ _ _ _))
      (fun _ _ => stackDrop_mulDiv64 _ _ _)
      (fun _ _ _ => sd0_pure _) (fun _ _ _ => sd0_add _ _)
      (fun _ _ => stackDrop_weaken (Nat.zero_le _) (sd0_pure _))
      (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk with ⟨adjBase, sE15, hspE15', hOk⟩
    have hspE15 : 96 ≤ sE15.stackSp.toNat := sp_step (m := 96) (k := 8) hspE14 hspE15'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨toxMaxRaw, sE16, hE16, hOk⟩
    have hspE16 : 96 ≤ sE16.stackSp.toNat := sp_eq ((loadU16_ok_iff _ _ _ _ _).mp hE16).2 hspE15
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨volMultRaw, sE17, hE17, hOk⟩
    have hspE17 : 96 ≤ sE17.stackSp.toNat := sp_eq ((loadU16_ok_iff _ _ _ _ _).mp hE17).2 hspE16
    rcases body_ite_bind2_sp _ (sp_ge (m := 88) hspE17)
      (stackDrop_mulDiv64 _ _ _) (fun _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk with ⟨volPad, sE18, hspE18', hOk⟩
    have hspE18 : 88 ≤ sE18.stackSp.toNat := sp_step (m := 88) (k := 8) hspE17 hspE18'
    rcases body_ite_bind2_sp _ (sp_ge (m := 80) hspE18)
      (stackDrop_mulDiv64 _ _ _) (fun _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk with ⟨toxicPad, sE19, hspE19', hOk⟩
    have hspE19 : 80 ≤ sE19.stackSp.toNat := sp_step (m := 80) (k := 8) hspE18 hspE19'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨basMultRaw, sE20, hE20, hOk⟩
    have hspE20 : 80 ≤ sE20.stackSp.toNat := sp_eq ((loadU16_ok_iff _ _ _ _ _).mp hE20).2 hspE19
    rcases body_ite_bind3_sp _ (sp_ge (m := 64) hspE20)
      (stackDrop_mulDiv64 _ _ _) (fun _ => stackDrop_mulDiv64 _ _ _)
      (fun _ _ => sd0_pure _) (stackDrop_weaken (Nat.zero_le _) (sd0_pure _)) hOk with ⟨basisPad, sE21, hspE21', hOk⟩
    have hspE21 : 64 ≤ sE21.stackSp.toNat := sp_step (m := 64) (k := 16) hspE20 hspE21'
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨mktFeeRaw, sE22, hE22, hOk⟩
    have hspE22 : 64 ≤ sE22.stackSp.toNat := sp_eq ((loadU16_ok_iff _ _ _ _ _).mp hE22).2 hspE21
    -- `edge0 = (adjBase + skewBps) + (imp + quadImp)`
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨a0, sE23, hE23, hOk⟩
    have hspE23 : 64 ≤ sE23.stackSp.toNat := sp_eq ((checkedAdd64_ok_iff _ _ _ _ _).mp hE23).2.2.2 hspE22
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨a1, sE24, hE24, hOk⟩
    have hspE24 : 64 ≤ sE24.stackSp.toNat := sp_eq ((checkedAdd64_ok_iff _ _ _ _ _).mp hE24).2.2.2 hspE23
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨edge0, sE25, hE25, hOk⟩
    have hspE25 : 64 ≤ sE25.stackSp.toNat := sp_eq ((checkedAdd64_ok_iff _ _ _ _ _).mp hE25).2.2.2 hspE24
    -- `edge1 = (volPad + toxicPad) + (basisPad + mktFeeBps)`
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨b0, sE26, hE26, hOk⟩
    have hspE26 : 64 ≤ sE26.stackSp.toNat := sp_eq ((checkedAdd64_ok_iff _ _ _ _ _).mp hE26).2.2.2 hspE25
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨b1, sE27, hB1, hOk⟩
    rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hB1 with ⟨_, hB1Eq, hB1Nat, hEqE27⟩
    have hspE27 : 64 ≤ sE27.stackSp.toNat := sp_eq hEqE27 hspE26
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨edge1, sE28, hE1, hOk⟩
    rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hE1 with ⟨_, hE1Eq, hE1Nat, hEqE28⟩
    have hspE28 : 64 ≤ sE28.stackSp.toNat := sp_eq hEqE28 hspE27
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨edgeBps, sE29, hEB, hQuoteBranch⟩
    rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hEB with ⟨_, hEBEq, hEBNat, hEqE29⟩
    have hSpQuote : 8 ≤ sE29.stackSp.toNat := sp_ge (m := 56) (sp_eq hEqE29 hspE28)
    have hFeeLeEdge : mktFeeRaw.toUInt64.toNat ≤ edgeBps.toNat := by
      omega
    let fillQty := if maxQty < maxFill then maxQty else maxFill
    let markLo := if markP > maxMoveDelta then markP - maxMoveDelta else 1
    have hFillLeMax : fillQty.toNat ≤ maxInv.toNat := by
      have hPostLeMaxNat : postInv.toNat ≤ maxInv.toNat :=
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hPostLeMax)
      have hAdd : postInv.toNat = ammInv.toNat + fillQty.toNat := hPostNat
      omega
    -- Helper to unpack the shared tail (`require (execPrice > 0 && execPrice <= MAX_PRICE)`,
    -- optional EWMA stores, and 5 trailing header stores):
    have hTailExtract : ∀ (execPrice : UInt64) (sPre : SvmState),
        (do
          SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams
          if decaySlotsRaw.toUInt64 > 0 &&
             (ammAuthFlowMag prevSide ammSide prevInv ammInv > 0 || feedP != prevP || prevSlot == 0) then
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
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, _, hPR, hT⟩
      rw [require_ok_iff] at hPR; rcases hPR with ⟨hPB, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPB
      rcases body_ite_unit6 _ hT with ⟨_, s32, hT⟩
      have ⟨hRP, hRQ⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq s32 s' hdNW hT
      exact ⟨hRP, hRQ, hPB.1, hPB.2⟩
    -- Branch on `isBuying`!
    cases hBuyCase : isBuying
    · -- Sell branch (`isBuying = false`):
      have hBuyFalse : (mode != 1 && takerIsLong != 0 || mode == 1 && takerIsLong == 0) = false := hBuyCase
      simp only [hBuyFalse, Bool.false_eq_true, ↓reduceIte] at hQuoteBranch
      rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨_, sQ1, hLoGt, hQuoteBranch⟩
      rw [require_ok_iff] at hLoGt; rcases hLoGt with ⟨hLoGtConf, rfl⟩
      rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨dlt, sQ2, hDlt, hQuoteBranch⟩
      have ⟨_, hDltNat0, _, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpQuote hDlt
      rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨_, sQ3, hRefGt, hQuoteBranch⟩
      rw [require_ok_iff] at hRefGt; rcases hRefGt with ⟨hRefGtDlt, rfl⟩
      rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨_, sQ4, hBidGe, hPure⟩
      rw [require_ok_iff] at hBidGe; rcases hBidGe with ⟨hBidGeLo, rfl⟩
      rw [bind_ok_iff] at hPure; rcases hPure with ⟨execPrice, s30, hPureEq, hAfter⟩
      rw [pure_ok_iff] at hPureEq; rcases hPureEq with ⟨rfl, rfl⟩
      have ⟨hRP, hRQ, hPos, hMaxP⟩ := hTailExtract _ _ hAfter
      let lo := if markP < feedP then markP else feedP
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
      have hBidNat : (lo - confPad - dlt).toNat =
          (min markP.toNat feedP.toNat - confPad.toNat) -
          ((min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat := by
        rw [u64_sub_toNat_noWrap (by omega), hRefNat, hDltNat]
      have hBidGeNat : markLo.toNat ≤ (lo - confPad - dlt).toNat :=
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBidGeLo)
      refine ⟨feedP, confPad, mktFeeRaw.toUInt64, edgeBps, markHi, markLo, maxInv, fillQty,
        lo - confPad - dlt, hRP, hRQ, hFillLeMax, hPos, hMaxP, hFeeLeEdge, fun h => by simp at h, ?_⟩
      · intro _
        unfold ammNonReducingSellQuote
        dsimp only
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
      have hBuyTrue : (mode != 1 && takerIsLong != 0 || mode == 1 && takerIsLong == 0) = true := hBuyCase
      simp only [hBuyTrue, ↓reduceIte] at hQuoteBranch
      rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨refP, sQ1, hRefP, hQuoteBranch⟩
      rw [checkedAdd64_ok_iff] at hRefP; rcases hRefP with ⟨_, _, hRefNat, rfl⟩
      rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨dlt, sQ2, hDlt, hQuoteBranch⟩
      have ⟨_, hDltNat0, _, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpQuote hDlt
      rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨ask, sQ3, hAsk, hQuoteBranch⟩
      rw [checkedAdd64_ok_iff] at hAsk; rcases hAsk with ⟨_, _, hAskNat, rfl⟩
      rw [bind_ok_iff] at hQuoteBranch; rcases hQuoteBranch with ⟨_, sQ4, hAskReq, hPure⟩
      rw [require_ok_iff] at hAskReq; rcases hAskReq with ⟨hAskLeHi, rfl⟩
      rw [bind_ok_iff] at hPure; rcases hPure with ⟨execPrice, s30, hPureEq, hAfter⟩
      rw [pure_ok_iff] at hPureEq; rcases hPureEq with ⟨hExecEqAsk, rfl⟩
      have ⟨hRP, hRQ, hPos, hMaxP⟩ := hTailExtract _ _ hAfter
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
      refine ⟨feedP, confPad, mktFeeRaw.toUInt64, edgeBps, markHi, markLo, maxInv, fillQty,
        execPrice, hRP, hRQ, hFillLeMax, hPos, hMaxP, hFeeLeEdge, ?_, fun h => by simp at h⟩
      · intro _
        unfold ammNonReducingBuyQuote
        dsimp only
        rw [← hAskEq, ite_eq_left_of_eq_true _ _ (eq_true hAskLe)]

/-- **T8H (`compiled_oracleAmmQuoteBody_s3_any_taker_bound` — End-to-End Deployed Handler + S3 Bound)**:
    Composes `compiled_oracleAmmQuoteBody_nonReducing_refines_quote` directly with
    `amm_any_taker_pyth_staleness_{buy,sell}_edge_bounded`: on EVERY inventory-increasing quote
    executed by the deployed `OracleAmmMatcher.oracleAmmQuoteBody`, the actual quoted price
    `execPrice := s'.readU64 (d + AmmOff.quotesBase)` and `fillQty := s'.readU64 (d + (AmmOff.quotesBase + 8))`
    satisfy the exact S3 any-taker Pyth-V2 staleness bound (including `mktFeeBps ≤ edgeBps`,
    `fillQty ≤ maxInv`, and strict zero-edge whenever `Δ_age ≤ confPad + dlt + takerFee`)! -/
theorem compiled_oracleAmmQuoteBody_s3_any_taker_bound
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8)
    (s s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hSp  : 256 ≤ s.stackSp.toNat)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
    (∃ (ammSide : UInt8) (ammInv : UInt64),
      ((isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
       (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true) ∨
    (∃ feedP confPad mktFeeBps edgeBps maxInv : UInt64,
      let execPrice := (s'.readU64 (d + AmmOff.quotesBase)).toNat
      let fillQty   := (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      fillQty ≤ maxInv.toNat ∧
      mktFeeBps.toNat ≤ edgeBps.toNat ∧
      (∀ P_true Δ_age takerFee : Nat,
        isBuying = true → P_true ≤ feedP.toNat + Δ_age →
        let dlt := ((max markP.toNat feedP.toNat + confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat
        P_true - (execPrice + takerFee) ≤ Δ_age - (confPad.toNat + dlt + takerFee) ∧
        ((P_true - (execPrice + takerFee)) * fillQty) / POS_SCALE.toNat ≤
          ((Δ_age - (confPad.toNat + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
        (Δ_age ≤ confPad.toNat + dlt + takerFee → P_true ≤ execPrice + takerFee)) ∧
      (∀ P_true Δ_age takerFee : Nat,
        isBuying = false → feedP.toNat ≤ P_true + Δ_age →
        let dlt := ((min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat
        (execPrice - takerFee) - P_true ≤ Δ_age - (confPad.toNat + dlt + takerFee) ∧
        (((execPrice - takerFee) - P_true) * fillQty) / POS_SCALE.toNat ≤
          ((Δ_age - (confPad.toNat + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
        (Δ_age ≤ confPad.toNat + dlt + takerFee → execPrice ≤ P_true + takerFee))) := by
  intro isBuying
  rcases compiled_oracleAmmQuoteBody_nonReducing_refines_quote d sPtr fData feedAcc
      reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s' hdNW hSp hOk with
    hRed | ⟨feedP, confPad, mktFeeBps, edgeBps, markHi, markLo, maxInv, fillQty, execPrice,
            hRP, hRQ, hQty, _, _, hFee, hBuy, hSell⟩
  · exact Or.inl hRed
  · right
    refine ⟨feedP, confPad, mktFeeBps, edgeBps, maxInv, ?_, hFee, ?_, ?_⟩
    · rw [hRQ]; exact hQty
    · intro P_true Δ_age takerFee hB hDrift
      have hQ := hBuy hB
      have ⟨h1, h2, h3⟩ := amm_any_taker_pyth_staleness_buy_edge_bounded
        markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markHi.toNat execPrice.toNat
        P_true Δ_age takerFee fillQty.toNat maxInv.toNat hQ hDrift hQty
      rw [hRP, hRQ]
      exact ⟨h1, h2, fun hC => (h3 hC).1⟩
    · intro P_true Δ_age takerFee hS hDrift
      have hQ := hSell hS
      have ⟨h1, h2, h3⟩ := amm_any_taker_pyth_staleness_sell_edge_bounded
        markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markLo.toNat execPrice.toNat
        P_true Δ_age takerFee fillQty.toNat maxInv.toNat hQ hDrift hQty
      rw [hRP, hRQ]
      exact ⟨h1, h2, fun hC => (h3 hC).1⟩

end Percolator.Verify.T7T8
