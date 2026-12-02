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
import Percolator.Layout

namespace Percolator.Verify.T7T8

open Percolator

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

end Percolator.Verify.T7T8
