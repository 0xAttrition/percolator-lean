/-
  Percolator.Verify.TypedAdlSafety
  PDD proofs for the post-ADL margin / round-trip-bleed fix on the Typed-DSL Core
  (`Percolator/Core/Kernels.lean`: `effQtyCeil`; `Percolator/Core/SimpleOps.lean`: `winnerGainK`;
   `Percolator/Core/TradeAndLiqOps.lean`: `ADL_MIN` dust snap).

  The Core kernels live in `SolanaM`; the statements below are proved on their exact pure `Nat`
  (and `UInt64`/`Option`, via `PureKernels.mulDiv64Ceil`) mirrors, field-for-field the same formulas:
    * `effQtyCeil rawB oi raw`   = `if raw == 0 then 0 else if oi >= raw then rawB else ⌈rawB·oi/raw⌉`
    * `winnerGainK oiW rW dK`    = `if rW == 0 || oiW >= rW then dK else ⌊oiW·dK/rW⌋`
    * loser debit                = `if rL == 0 then dK else ⌈oiL·dK/rL⌉`

  Standalone (imports only `Percolator.Layout` + `Percolator.Verify.PureKernels`): the 5-step oracle-clamp compounding
  (`k5MoveBps`) is re-proved here (`five_step_cumulative_move_bound`) instead of imported from the legacy
  `KeeperCadenceBridge` chain.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY — 0 `sorry`, 0 custom `axiom`,
  0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings.
-/
import Percolator.Layout
import Percolator.Core.SimpleOps
import Percolator.Verify.PureKernels
import LeanSVM.Verify.Specs

namespace Percolator.Verify.TypedAdlSafety

open LeanSVM Percolator

/-! ## Section 0: ceiling-division primitives -/

/-- `⌈x / d⌉` as `(x + d - 1) / d`. -/
def ceilDivN (x d : Nat) : Nat := (x + d - 1) / d

theorem le_ceilDivN_mul {x d : Nat} (hd : 0 < d) : x ≤ ceilDivN x d * d := by
  unfold ceilDivN
  have h := Nat.div_add_mod (x + d - 1) d
  have hm := Nat.mod_lt (x + d - 1) hd
  rw [Nat.mul_comm ((x + d - 1) / d) d]
  omega

theorem ceilDivN_mul_lt {x d : Nat} (hd : 0 < d) : ceilDivN x d * d < x + d := by
  unfold ceilDivN
  have h := Nat.div_mul_le_self (x + d - 1) d
  omega

theorem ceilDivN_le_of_le_mul {x d M : Nat} (hd : 0 < d) (h : x ≤ M * d) : ceilDivN x d ≤ M := by
  unfold ceilDivN
  apply Nat.le_of_lt_succ
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm d (M + 1), Nat.add_mul, Nat.one_mul]
  omega

/-! ## Section 1: D1 — exact effective quantity `effQtyCeil` -/

/-- Pure `Nat` mirror of `Percolator.Core.Kernels.effQtyCeil`. -/
def effQtyCeilNat (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else ceilDivN (rawB * oi) raw

/-- `UInt64`/`Option` mirror of `Percolator.Core.Kernels.effQtyCeil` (`mulDiv64Ceil` ↦ `PureKernels.mulDiv64Ceil`). -/
def effQtyCeil (rawB oi raw : UInt64) : Option UInt64 :=
  if raw == 0 then some 0
  else if oi >= raw then some rawB
  else PureKernels.mulDiv64Ceil rawB oi raw

private theorem u64_ne_zero {a : UInt64} (h : 0 < a.toNat) : (a == 0) = false := by
  cases hb : (a == 0)
  · rfl
  · exfalso
    have : a = 0 := beq_iff_eq.mp hb
    subst this
    exact Nat.lt_irrefl _ h

/-- **`effQtyCeil_covers_true_notional`** (closes Gap 3, economic margin accuracy): whenever `raw > 0` and
    `oi ≤ raw`, `effQtyCeil` never overflows and returns the tightest ceiling of the true notional:
    `rawB · oi ≤ eff · raw` (never under-states) AND `eff ≤ ⌈rawB · oi / raw⌉` (no over-statement). -/
theorem effQtyCeil_covers_true_notional (rawB oi raw : UInt64)
    (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat) :
    ∃ eff : UInt64, effQtyCeil rawB oi raw = some eff ∧
      rawB.toNat * oi.toNat ≤ eff.toNat * raw.toNat ∧
      eff.toNat ≤ (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat := by
  have hrawF : (raw == 0) = false := u64_ne_zero hraw
  unfold effQtyCeil
  simp only [hrawF, Bool.false_eq_true, ↓reduceIte]
  by_cases hge : oi >= raw
  · have hge' : raw.toNat ≤ oi.toNat := UInt64.le_iff_toNat_le.mp hge
    have heq : oi.toNat = raw.toNat := Nat.le_antisymm hoi hge'
    simp only [hge, ↓reduceIte]
    refine ⟨rawB, rfl, ?_, ?_⟩
    · rw [heq]; exact Nat.le_refl _
    · rw [heq]
      apply (Nat.le_div_iff_mul_le hraw).mpr
      have : 0 ≤ raw.toNat - 1 := Nat.zero_le _
      omega
  · simp only [hge, ↓reduceIte]
    have hlt : oi.toNat < raw.toNat := by
      have : ¬ raw.toNat ≤ oi.toNat := fun h => hge (UInt64.le_iff_toNat_le.mpr h)
      omega
    unfold PureKernels.mulDiv64Ceil
    simp only [hrawF, Bool.false_eq_true, ↓reduceIte]
    have hRawBle : rawB.toNat < 2 ^ 64 := rawB.toBitVec.isLt
    -- the quotient is `≤ rawB < 2^64`, so no overflow
    have hqle : (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat ≤ rawB.toNat := by
      apply Nat.le_of_lt_succ
      apply Nat.div_lt_of_lt_mul
      have h1 : rawB.toNat * oi.toNat ≤ rawB.toNat * raw.toNat := Nat.mul_le_mul_left _ hoi
      rw [Nat.mul_comm raw.toNat (rawB.toNat + 1), Nat.add_mul, Nat.one_mul]
      omega
    have hq64 : (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat < 2 ^ 64 := by omega
    by_cases hz : (rawB == 0 || oi == 0) = true
    · simp only [hz, ↓reduceIte]
      refine ⟨0, rfl, ?_, ?_⟩
      · have : rawB.toNat * oi.toNat = 0 := by
          rcases Bool.or_eq_true_iff.mp hz with h | h
          · have : rawB = 0 := beq_iff_eq.mp h
            subst this; simp [show (0 : UInt64).toNat = 0 from rfl]
          · have : oi = 0 := beq_iff_eq.mp h
            subst this; simp [show (0 : UInt64).toNat = 0 from rfl]
        rw [this]; exact Nat.zero_le _
      · exact Nat.zero_le _
    · have hz' : (rawB == 0 || oi == 0) = false := by simpa using hz
      simp only [hz', Bool.false_eq_true, ↓reduceIte, hq64]
      have hNat : (UInt64.ofNat ((rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat)).toNat
          = (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hq64]
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [hNat]; exact le_ceilDivN_mul hraw
      · rw [hNat]; exact Nat.le_refl _

/-- `Nat` mirror agrees with the `Option` mirror (so downstream `Nat` theorems apply to the Core formula). -/
theorem effQtyCeil_toNat (rawB oi raw : UInt64) (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat) :
    ∃ eff : UInt64, effQtyCeil rawB oi raw = some eff ∧
      eff.toNat = effQtyCeilNat rawB.toNat oi.toNat raw.toNat := by
  obtain ⟨eff, hs, h1, h2⟩ := effQtyCeil_covers_true_notional rawB oi raw hraw hoi
  refine ⟨eff, hs, ?_⟩
  unfold effQtyCeilNat ceilDivN
  have hne : ¬ raw.toNat = 0 := by omega
  simp only [hne, ↓reduceIte]
  split
  · rename_i hle
    have heq : oi.toNat = raw.toNat := Nat.le_antisymm hoi hle
    rw [heq] at h1 h2
    have h3 : rawB.toNat * raw.toNat ≤ eff.toNat * raw.toNat := h1
    have h4 : rawB.toNat ≤ eff.toNat := Nat.le_of_mul_le_mul_right h3 hraw
    have h5 : (rawB.toNat * raw.toNat + raw.toNat - 1) / raw.toNat ≤ rawB.toNat := by
      apply Nat.le_of_lt_succ; apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm raw.toNat (rawB.toNat + 1), Nat.add_mul, Nat.one_mul]; omega
    omega
  · -- ceil branch: `eff` is exactly the ceiling (both bounds)
    have hge := le_ceilDivN_mul (x := rawB.toNat * oi.toNat) hraw
    unfold ceilDivN at hge
    have h6 : (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat ≤ eff.toNat :=
      ceilDivN_le_of_le_mul hraw h1
    omega

/-- Ratio fact from the `ADL_MIN` snap: a live side with `ADL_MIN ≤ ⌊ADL_ONE · oi / raw⌋` has `raw ≤ 1000 · oi`. -/
theorem raw_le_thousand_oi_of_adl_min (oi raw : Nat) (hraw : 0 < raw)
    (hadl : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi / raw) : raw ≤ 1000 * oi := by
  have h := (Nat.le_div_iff_mul_le hraw).mp hadl
  have hmin : ADL_MIN.toNat = 1000000 := rfl
  have hone : ADL_ONE.toNat = 1000000000 := rfl
  rw [hmin, hone] at h
  omega

/-- With the `ADL_MIN` ratio, a leg's raw basis is at most `1000 ×` its effective quantity. -/
theorem rawB_le_thousand_eff (rawB oi raw : Nat) (hraw : 0 < raw) (hr : raw ≤ 1000 * oi) :
    rawB ≤ 1000 * effQtyCeilNat rawB oi raw := by
  unfold effQtyCeilNat
  have hne : ¬ raw = 0 := by omega
  simp only [hne, ↓reduceIte]
  split
  · -- `oi = raw` ⇒ `eff = rawB`
    rename_i hle
    omega
  · have h1 := le_ceilDivN_mul (x := rawB * oi) hraw
    have h2 : rawB * raw ≤ 1000 * (ceilDivN (rawB * oi) raw) * raw := by
      calc rawB * raw ≤ rawB * (1000 * oi) := Nat.mul_le_mul_left _ hr
        _ = 1000 * (rawB * oi) := by rw [Nat.mul_left_comm]
        _ ≤ 1000 * (ceilDivN (rawB * oi) raw * raw) := Nat.mul_le_mul_left _ h1
        _ = 1000 * ceilDivN (rawB * oi) raw * raw := by rw [Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right h2 hraw

/-! ## Section 2: D2 — exact winner credit & round-trip bleed -/

/-- Winner credit (`Percolator.Core.SimpleOps.winnerGainK`). -/
def winnerGainKNat (oiW rW dK : Nat) : Nat :=
  if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW

/-- Loser debit (`applySidePay`'s `if rL == 0 then deltaK else mulDiv64Ceil oiL deltaK rL`). -/
def loserLossKNat (oiL rL dK : Nat) : Nat :=
  if rL = 0 then dK else ceilDivN (oiL * dK) rL

/-- `Option`/`UInt64` mirror of `winnerGainK` (`mulDiv64` ↦ `PureKernels.mulDiv64`). -/
def winnerGainK (oiW rW dK : UInt64) : Option UInt64 :=
  if rW == 0 || oiW >= rW then some dK else PureKernels.mulDiv64 oiW dK rW

theorem winnerGainK_toNat (oiW rW dK r : UInt64) (h : winnerGainK oiW rW dK = some r) :
    r.toNat = winnerGainKNat oiW.toNat rW.toNat dK.toNat := by
  unfold winnerGainK at h
  unfold winnerGainKNat
  by_cases hc : (rW == 0 || oiW >= rW) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    subst h
    have : rW.toNat = 0 ∨ rW.toNat ≤ oiW.toNat := by
      rcases Bool.or_eq_true_iff.mp hc with h | h
      · left
        have : rW = 0 := beq_iff_eq.mp h
        subst this; rfl
      · right; exact UInt64.le_iff_toNat_le.mp (by simpa using h)
    simp [this]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have hc' : ¬ (rW.toNat = 0 ∨ rW.toNat ≤ oiW.toNat) := by
      intro hh
      apply hc
      rcases hh with h0 | h0
      · have : rW = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
        simp [this]
      · have : oiW >= rW := UInt64.le_iff_toNat_le.mpr h0
        simp [this]
    simp only [hc', ↓reduceIte]
    exact (PureKernels.mulDiv64_some h).2.1

/-- **Per-move solvency & tightness (k-units)**: with `0 < r`, `oi ≤ r`, the exact floor winner credit
    never exceeds the ceiling loser debit, and the gap is at most ONE k-unit per raw. -/
theorem gain_le_loss_le_gain_add_one (oi r dK : Nat) (hr : 0 < r) (hoi : oi ≤ r) :
    winnerGainKNat oi r dK ≤ loserLossKNat oi r dK ∧
    loserLossKNat oi r dK ≤ winnerGainKNat oi r dK + 1 := by
  unfold winnerGainKNat loserLossKNat ceilDivN
  have hne : ¬ r = 0 := by omega
  simp only [hne, false_or, ↓reduceIte]
  by_cases hle : r ≤ oi
  · have heq : oi = r := Nat.le_antisymm hoi hle
    subst heq
    simp only [hle, ↓reduceIte]
    have : (oi * dK + oi - 1) / oi = dK := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ; apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm oi (dK + 1), Nat.add_mul, Nat.one_mul, Nat.mul_comm dK oi]; omega
      · exact (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm dK oi]; omega)
    rw [this]; omega
  · simp only [hle, ↓reduceIte]
    have hg := Nat.div_mul_le_self (oi * dK) r
    have hmod := Nat.mod_lt (oi * dK) hr
    have hdm := Nat.div_add_mod (oi * dK) r
    -- ceil = floor or floor + 1
    have hceil_ge : oi * dK / r ≤ (oi * dK + r - 1) / r :=
      Nat.div_le_div_right (by omega)
    have hceil_le : (oi * dK + r - 1) / r ≤ oi * dK / r + 1 := by
      have hlt : oi * dK + r - 1 < r * (oi * dK / r + 2) := by
        rw [Nat.mul_add]; omega
      have := Nat.div_lt_of_lt_mul hlt
      omega
    exact ⟨hceil_ge, hceil_le⟩

/-- **`applySidePay_usd_roundtrip_bleed_bound`** (closes Gap 2): on a flat-price round trip
    (`+δ` then `−δ` on a market with `oiL = oiW = oi`, `rW = rL = r`, `r ≤ 1000 · oi`, i.e. `rW/oiW ≤ ADL_ONE/ADL_MIN`),
    a leg of raw basis `rawB` bleeds
    * at most ONE k-unit per raw (`0 ≤ lossK − gainK ≤ 1`, never creating money: `gainK ≤ lossK`),
    * in USD-scaled form `rawB · bleedK ≤ rawB`, i.e. `bleedUSD ≤ rawB / (POS_SCALE · K_SCALE)` (exact rational, and also
      under both floor and ceiling USD settlement: `⌊·⌋ ≤ ⌊rawB / D⌋`, `⌈·⌉ ≤ ⌈rawB / D⌉`),
    * and relative to the effective notional `rawB · bleedK ≤ 1000 · eff` (`O(10⁻⁷)` of effective size per round trip) —
      NEVER the ~50 % of the old floored-`adl` winner credit. -/
theorem applySidePay_usd_roundtrip_bleed_bound
    (rawB oi r dK : Nat) (hr : 0 < r) (hoi : oi ≤ r) (hratio : r ≤ 1000 * oi) :
    let gain := winnerGainKNat oi r dK
    let loss := loserLossKNat oi r dK
    let D := POS_SCALE.toNat * K_SCALE.toNat
    gain ≤ loss ∧ loss - gain ≤ 1 ∧
    rawB * (loss - gain) ≤ rawB ∧
    rawB * (loss - gain) / D ≤ rawB / D ∧
    ceilDivN (rawB * (loss - gain)) D ≤ ceilDivN rawB D ∧
    rawB * (loss - gain) ≤ 1000 * effQtyCeilNat rawB oi r := by
  intro gain loss D
  obtain ⟨h1, h2⟩ := gain_le_loss_le_gain_add_one oi r dK hr hoi
  have hb : loss - gain ≤ 1 := by omega
  have hD : 0 < D := by decide
  have hB : rawB * (loss - gain) ≤ rawB := by
    calc rawB * (loss - gain) ≤ rawB * 1 := Nat.mul_le_mul_left _ hb
      _ = rawB := Nat.mul_one _
  refine ⟨h1, hb, hB, Nat.div_le_div_right hB, ?_, ?_⟩
  · unfold ceilDivN
    exact Nat.div_le_div_right (by omega)
  · exact Nat.le_trans hB (rawB_le_thousand_eff rawB oi r hr hratio)

/-! ## Section 3: D1 + D2 + D3 — five-move keeper firewall with NO ADL/eff cushion hypothesis -/

/-- Pure `Nat` margin requirement: `⌈⌈eff · p / POS_SCALE⌉ · bps / BPS_DEN⌉` (`eff = 0 ↦ 0`). -/
def marginReqN (eff p bps : Nat) : Nat :=
  if eff = 0 then 0 else ceilDivN (ceilDivN (eff * p) POS_SCALE.toNat * bps) BPS_DEN.toNat

/-- Pure `Nat` `computeMarginWithFloor`. -/
def marginWithFloorN (eff p bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max (marginReqN eff p bps) floor

theorem marginReqN_mul_ge (eff p bps : Nat) :
    eff * p * bps ≤ marginReqN eff p bps * (POS_SCALE.toNat * BPS_DEN.toNat) := by
  unfold marginReqN
  by_cases h0 : eff = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hP : 0 < POS_SCALE.toNat := by decide
    have hB : 0 < BPS_DEN.toNat := by decide
    have hX := le_ceilDivN_mul (x := eff * p) hP
    have hY := le_ceilDivN_mul (x := ceilDivN (eff * p) POS_SCALE.toNat * bps) hB
    calc eff * p * bps ≤ (ceilDivN (eff * p) POS_SCALE.toNat * POS_SCALE.toNat) * bps :=
          Nat.mul_le_mul_right _ hX
      _ = POS_SCALE.toNat * (ceilDivN (eff * p) POS_SCALE.toNat * bps) := by ac_rfl
      _ ≤ POS_SCALE.toNat * (ceilDivN (ceilDivN (eff * p) POS_SCALE.toNat * bps) BPS_DEN.toNat * BPS_DEN.toNat) :=
          Nat.mul_le_mul_left _ hY
      _ = ceilDivN (ceilDivN (eff * p) POS_SCALE.toNat * bps) BPS_DEN.toNat * (POS_SCALE.toNat * BPS_DEN.toNat) := by ac_rfl

theorem marginWithFloorN_ge_req (eff p bps floor : Nat) :
    marginReqN eff p bps ≤ marginWithFloorN eff p bps floor ∨ eff = 0 := by
  unfold marginWithFloorN
  by_cases h0 : eff = 0
  · exact Or.inr h0
  · left; simp only [h0, ↓reduceIte]; exact Nat.le_max_left _ _

/-- `Σ_{i<n} δ i`. -/
def sumTo (δ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo δ k + δ k

/-- Cumulative loser k-drop over `n` steps. Each oracle update calls `applySidePay` TWICE on the loser side
    (price `diff`, then funding `fundE6`), so the per-step debit is two ceilings
    `⌈oi · a · K_SCALE / r⌉ + ⌈oi · f · K_SCALE / r⌉`; the total is the exact proportional term plus at most
    TWO k-units per step. -/
private theorem cumulative_drop_bound
    (K : Nat → Nat) (a f : Nat → Nat) (oi r : Nat) (hr : 0 < r) :
    ∀ n, (∀ i < n, K i - K (i + 1) ≤
        ceilDivN (oi * (a i * K_SCALE.toNat)) r + ceilDivN (oi * (f i * K_SCALE.toNat)) r) →
      (K 0 - K n) * r ≤ oi * K_SCALE.toNat * sumTo (fun i => a i + f i) n + 2 * n * r := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro hDrop
    have ih' := ih (fun i hi => hDrop i (Nat.lt_succ_of_lt hi))
    have hstep : (K k - K (k + 1)) * r ≤ oi * ((a k + f k) * K_SCALE.toNat) + 2 * r := by
      have h1 := Nat.mul_le_mul_right r (hDrop k (Nat.lt_succ_self k))
      have h2 := ceilDivN_mul_lt (x := oi * (a k * K_SCALE.toNat)) hr
      have h3 := ceilDivN_mul_lt (x := oi * (f k * K_SCALE.toNat)) hr
      rw [Nat.add_mul] at h1
      have h4 : oi * ((a k + f k) * K_SCALE.toNat) = oi * (a k * K_SCALE.toNat) + oi * (f k * K_SCALE.toNat) := by
        rw [Nat.add_mul, Nat.mul_add]
      omega
    have hsub : K 0 - K (k + 1) ≤ (K 0 - K k) + (K k - K (k + 1)) := by omega
    have h3 := Nat.mul_le_mul_right r hsub
    show _ ≤ oi * K_SCALE.toNat * (sumTo (fun i => a i + f i) k + (a k + f k)) + 2 * (k + 1) * r
    calc (K 0 - K (k + 1)) * r ≤ ((K 0 - K k) + (K k - K (k + 1))) * r := h3
      _ = (K 0 - K k) * r + (K k - K (k + 1)) * r := Nat.add_mul _ _ _
      _ ≤ (oi * K_SCALE.toNat * sumTo (fun i => a i + f i) k + 2 * k * r) + (oi * ((a k + f k) * K_SCALE.toNat) + 2 * r) :=
          Nat.add_le_add ih' hstep
      _ = oi * K_SCALE.toNat * (sumTo (fun i => a i + f i) k + (a k + f k)) + 2 * (k + 1) * r := by
          have e : 2 * (k + 1) * r = 2 * k * r + 2 * r := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have h5 : oi * ((a k + f k) * K_SCALE.toNat) = oi * K_SCALE.toNat * (a k + f k) := by ac_rfl
          rw [e, h5]
          simp only [Nat.mul_add]
          omega

/-! ### Oracle-clamp compounding over 5 steps (`k5MoveBps`), self-contained -/

/-- `|a - b|`. -/
def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a

/-- `k5MoveBps = 5·m + ⌈12·m² / 10⁴⌉` exactly as `handleCreateMarket` computes it. -/
def k5MoveBpsNat (maxMoveBps : Nat) : Nat :=
  5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000

/-- `liqAtP5 = liqFeeBps + ⌈liqFeeBps · k5MoveBps / 10⁴⌉` exactly as `handleCreateMarket` computes it. -/
def liqAtP5Nat (liqFeeBps maxMoveBps : Nat) : Nat :=
  liqFeeBps + (liqFeeBps * k5MoveBpsNat maxMoveBps + 9999) / 10000

/-- `(1 + m/B)^5 - 1 ≤ k5MoveBps / B` for every `m ≤ 1500` (kernel-checked exhaustively; no axioms). -/
theorem k5_poly_all : ∀ m : Nat, m < 1501 →
    (10000 + m) ^ 5 ≤ 10000 ^ 5 + (5 * m + (m * m * 12 + 9999) / 10000) * 10000 ^ 4 := by
  decide +kernel

private theorem path_growth (P F : Nat → Nat) (m : Nat) :
    ∀ n, (∀ i < n, (absDiff (P (i + 1)) (P i) + F i) * 10000 ≤ P i * m) →
      P n ≤ P 0 + sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) n ∧
      (P 0 + sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) n) * 10000 ^ n ≤ P 0 * (10000 + m) ^ n := by
  intro n
  induction n with
  | zero => intro _; simp [sumTo]
  | succ k ih =>
    intro hStep
    obtain ⟨hP, hT⟩ := ih (fun i hi => hStep i (Nat.lt_succ_of_lt hi))
    have hk := hStep k (Nat.lt_succ_self k)
    have hAbs : P (k + 1) ≤ P k + absDiff (P (k + 1)) (P k) := by unfold absDiff; split <;> omega
    have hSum : sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) (k + 1) =
        sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) k + (absDiff (P (k + 1)) (P k) + F k) := rfl
    refine ⟨by rw [hSum]; omega, ?_⟩
    rw [hSum]
    generalize sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) k = C at *
    generalize absDiff (P (k + 1)) (P k) + F k = d at *
    have h1 : d * 10000 ≤ (P 0 + C) * m := Nat.le_trans hk (Nat.mul_le_mul_right m hP)
    have h2 : (P 0 + C + d) * 10000 ≤ (P 0 + C) * (10000 + m) := by
      rw [Nat.add_mul, Nat.mul_add (P 0 + C) 10000 m]; exact Nat.add_le_add_left h1 _
    calc (P 0 + (C + d)) * 10000 ^ (k + 1) = ((P 0 + C + d) * 10000) * 10000 ^ k := by
          rw [Nat.pow_succ, ← Nat.add_assoc]; ac_rfl
      _ ≤ ((P 0 + C) * (10000 + m)) * 10000 ^ k := Nat.mul_le_mul_right _ h2
      _ = ((P 0 + C) * 10000 ^ k) * (10000 + m) := by ac_rfl
      _ ≤ (P 0 * (10000 + m) ^ k) * (10000 + m) := Nat.mul_le_mul_right _ hT
      _ = P 0 * (10000 + m) ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- 5 clamped oracle steps (`≤ m ≤ 1500` bps each, funding included) move the price path at most `k5MoveBps`:
    `Σ_{i<5} (|ΔPᵢ| + Fᵢ) · BPS_DEN ≤ P₀ · k5MoveBps`. -/
theorem five_step_cumulative_move_bound (P F : Nat → Nat) (m : Nat) (hm : m ≤ 1500)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * 10000 ≤ P i * m) :
    sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) 5 * 10000 ≤ P 0 * k5MoveBpsNat m := by
  obtain ⟨_, hT⟩ := path_growth P F m 5 hStep
  generalize sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) 5 = C at *
  have hpoly := k5_poly_all m (by omega)
  have h1 : P 0 * (10000 + m) ^ 5 ≤ P 0 * (10000 ^ 5 + k5MoveBpsNat m * 10000 ^ 4) :=
    Nat.mul_le_mul_left _ hpoly
  have h2 : P 0 * 10000 ^ 5 + C * 10000 ^ 5 ≤ P 0 * 10000 ^ 5 + P 0 * k5MoveBpsNat m * 10000 ^ 4 := by
    have := Nat.le_trans hT h1
    rw [Nat.add_mul] at this
    rw [Nat.mul_add] at this
    rw [Nat.mul_assoc (P 0) (k5MoveBpsNat m) (10000 ^ 4)]
    exact this
  have h3 : C * 10000 ^ 5 ≤ P 0 * k5MoveBpsNat m * 10000 ^ 4 := Nat.le_of_add_le_add_left h2
  have h4 : (C * 10000) * 10000 ^ 4 ≤ (P 0 * k5MoveBpsNat m) * 10000 ^ 4 := by
    have : C * 10000 ^ 5 = (C * 10000) * 10000 ^ 4 := by rw [Nat.pow_succ 10000 4]; ac_rfl
    rw [← this]; exact h3
  exact Nat.le_of_mul_le_mul_right h4 (by decide)

/-- **`reduced_adl_five_move_keeper_firewall_unconditional`** (closes Gap 1): with D1 (`effQtyCeil`), D2 (exact winner
    credit; loser debit `⌈oi·δK/raw⌉`) and D3 (`ADL_MIN` ⇒ `raw ≤ 1000·oi`), a leg's locked maintenance margin
    `computeMarginWithFloor eff p0 mmBps minMm` covers the loser's k-loss over ANY `n ≤ 5` consecutive clamped oracle
    moves (`≤ maxMoveBps` per step, funding included) — `loss ≤ lockedMm`, hence `loss ≤ posPnl + lockedMm`, zero shortfall.

    NO `hCushion`-style hypothesis that mentions `eff`, `rawB`, the ADL index or `ADL_ONE`: every hypothesis is either
    a rule `handleCreateMarket` enforces (`hm`, `hRules`), the oracle clamp (`hStep`), the per-step debit of
    `applySidePay` (`hDrop`), the `ADL_MIN` snap (`hratio`), or the single position-size-independent config floor
    `hHead : 10000 ≤ p0 · liqAtP5` (e.g. `liqFeeBps ≥ 1` and price `≥ 10000` = $0.01). `hHead` is not derivable
    from the enforced rules alone: with `liqFeeBps = 0` (so `liqAtP5 = 0`) the ≤ 1 k-unit-per-step ceil slack
    (`10 · rawB / (POS_SCALE · K_SCALE)` USD: two ceilings per oracle update — price then funding) has no reserved margin to land in.
    The liquidation fee itself is capped by `freeCap + lockedMm` in `handleLiquidate`, so it can never create bad debt. -/
theorem reduced_adl_five_move_keeper_firewall_unconditional
    (rawB oi raw p0 mmBps liqFeeBps maxMoveBps minMm : Nat) (P F K : Nat → Nat)
    (hRawB : 0 < rawB) (hoi0 : 0 < oi) (hoi : oi ≤ raw) (hratio : raw ≤ 1000 * oi)
    (hm : maxMoveBps ≤ 1500)
    (hRules : k5MoveBpsNat maxMoveBps + liqAtP5Nat liqFeeBps maxMoveBps ≤ mmBps)
    (hP0 : P 0 = p0)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * maxMoveBps)
    (hDrop : ∀ i < 5, K i - K (i + 1) ≤
      loserLossKNat oi raw (absDiff (P (i + 1)) (P i) * K_SCALE.toNat) + loserLossKNat oi raw (F i * K_SCALE.toNat))
    (hHead : 10000 ≤ p0 * liqAtP5Nat liqFeeBps maxMoveBps) :
    let eff := effQtyCeilNat rawB oi raw
    let lockedMm := marginWithFloorN eff p0 mmBps minMm
    let loss := ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat)
    loss ≤ lockedMm := by
  intro eff lockedMm loss
  have hraw : 0 < raw := Nat.lt_of_lt_of_le hoi0 hoi
  have hBv : BPS_DEN.toNat = 10000 := rfl
  have hKv : K_SCALE.toNat = 10000 := rfl
  have hPv : 0 < POS_SCALE.toNat := by decide
  -- D1: exact effective quantity covers the true notional and is positive
  have hEffCov : rawB * oi ≤ eff * raw := by
    show rawB * oi ≤ effQtyCeilNat rawB oi raw * raw
    unfold effQtyCeilNat
    have hne : ¬ raw = 0 := by omega
    simp only [hne, ↓reduceIte]
    split
    · rename_i hle
      have : oi = raw := Nat.le_antisymm hoi hle
      subst this; exact Nat.le_refl _
    · exact le_ceilDivN_mul hraw
  have hEffPos : 0 < eff := by
    apply Nat.pos_of_ne_zero
    intro h0
    have : rawB * oi ≤ 0 := by rw [h0, Nat.zero_mul] at hEffCov; exact hEffCov
    have : 0 < rawB * oi := Nat.mul_pos hRawB hoi0
    omega
  have hRawLe : rawB ≤ 1000 * eff := rawB_le_thousand_eff rawB oi raw hraw hratio
  -- oracle clamp ⇒ cumulative move bound `S · BPS ≤ p0 · k5`
  have hS := five_step_cumulative_move_bound P F maxMoveBps hm (by rw [hBv] at hStep; exact hStep)
  rw [hP0] at hS
  have hDrop' : ∀ i < 5, K i - K (i + 1) ≤
      ceilDivN (oi * (absDiff (P (i + 1)) (P i) * K_SCALE.toNat)) raw +
      ceilDivN (oi * (F i * K_SCALE.toNat)) raw := by
    intro i hi
    have h := hDrop i hi
    unfold loserLossKNat at h
    have hne : ¬ raw = 0 := by omega
    simpa [hne] using h
  have hcum := cumulative_drop_bound K (fun i => absDiff (P (i + 1)) (P i)) F oi raw hraw 5 hDrop'
  generalize sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) 5 = S at hcum hS
  generalize hdk : K 0 - K 5 = dk at hcum
  -- `rawB · dk ≤ eff · K · S + 5 · rawB`
  have hX1 : rawB * dk ≤ eff * K_SCALE.toNat * S + 10 * rawB := by
    apply Nat.le_of_mul_le_mul_right _ hraw
    calc rawB * dk * raw = rawB * (dk * raw) := Nat.mul_assoc _ _ _
      _ ≤ rawB * (oi * K_SCALE.toNat * S + 2 * 5 * raw) := Nat.mul_le_mul_left _ hcum
      _ = (rawB * oi) * K_SCALE.toNat * S + 10 * (rawB * raw) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ (eff * raw) * K_SCALE.toNat * S + 10 * (rawB * raw) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hEffCov)) (Nat.le_refl _)
      _ = (eff * K_SCALE.toNat * S + 10 * rawB) * raw := by rw [Nat.add_mul]; ac_rfl
  -- scale by BPS: `rawB · dk · BPS ≤ eff · K · (p0 · k5) + 5 · rawB · BPS`
  have hX2 : rawB * dk * BPS_DEN.toNat ≤
      eff * K_SCALE.toNat * (p0 * k5MoveBpsNat maxMoveBps) + 10 * rawB * BPS_DEN.toNat := by
    calc rawB * dk * BPS_DEN.toNat ≤ (eff * K_SCALE.toNat * S + 10 * rawB) * BPS_DEN.toNat :=
          Nat.mul_le_mul_right _ hX1
      _ = eff * K_SCALE.toNat * (S * BPS_DEN.toNat) + 10 * rawB * BPS_DEN.toNat := by rw [Nat.add_mul]; ac_rfl
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hS) _
  -- rounding slack `5 · rawB · BPS` is absorbed by `eff · K · p0 · liqAtP5` (needs `rawB ≤ 1000 · eff`, `hHead`)
  have hSlack : 10 * rawB * BPS_DEN.toNat ≤
      eff * K_SCALE.toNat * (p0 * liqAtP5Nat liqFeeBps maxMoveBps) := by
    rw [hBv, hKv]
    calc 10 * rawB * 10000 ≤ 10 * (1000 * eff) * 10000 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRawLe)
      _ = eff * 10000 * 10000 := by omega
      _ ≤ eff * 10000 * (p0 * liqAtP5Nat liqFeeBps maxMoveBps) := Nat.mul_le_mul_left _ hHead
  -- locked margin: `eff · p0 · mmBps ≤ lockedMm · (POS · BPS)`
  have hReqLe : marginReqN eff p0 mmBps ≤ lockedMm := by
    have := marginWithFloorN_ge_req eff p0 mmBps minMm
    rcases this with h | h
    · exact h
    · omega
  have hMarg : eff * p0 * mmBps ≤ lockedMm * (POS_SCALE.toNat * BPS_DEN.toNat) :=
    Nat.le_trans (marginReqN_mul_ge eff p0 mmBps) (Nat.mul_le_mul_right _ hReqLe)
  have hMarg2 : eff * K_SCALE.toNat * (p0 * (k5MoveBpsNat maxMoveBps +
        liqAtP5Nat liqFeeBps maxMoveBps)) ≤
      lockedMm * (POS_SCALE.toNat * K_SCALE.toNat) * BPS_DEN.toNat := by
    calc eff * K_SCALE.toNat * (p0 * (k5MoveBpsNat maxMoveBps +
            liqAtP5Nat liqFeeBps maxMoveBps))
        ≤ eff * K_SCALE.toNat * (p0 * mmBps) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRules)
      _ = (eff * p0 * mmBps) * K_SCALE.toNat := by ac_rfl
      _ ≤ (lockedMm * (POS_SCALE.toNat * BPS_DEN.toNat)) * K_SCALE.toNat := Nat.mul_le_mul_right _ hMarg
      _ = lockedMm * (POS_SCALE.toNat * K_SCALE.toNat) * BPS_DEN.toNat := by ac_rfl
  have hFinal : rawB * dk * BPS_DEN.toNat ≤ lockedMm * (POS_SCALE.toNat * K_SCALE.toNat) * BPS_DEN.toNat := by
    calc rawB * dk * BPS_DEN.toNat
        ≤ eff * K_SCALE.toNat * (p0 * k5MoveBpsNat maxMoveBps) + 10 * rawB * BPS_DEN.toNat := hX2
      _ ≤ eff * K_SCALE.toNat * (p0 * k5MoveBpsNat maxMoveBps) +
            eff * K_SCALE.toNat * (p0 * liqAtP5Nat liqFeeBps maxMoveBps) :=
          Nat.add_le_add_left hSlack _
      _ = eff * K_SCALE.toNat * (p0 * (k5MoveBpsNat maxMoveBps +
            liqAtP5Nat liqFeeBps maxMoveBps)) := by rw [Nat.mul_add, Nat.mul_add]
      _ ≤ _ := hMarg2
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hMain : rawB * dk ≤ lockedMm * (POS_SCALE.toNat * K_SCALE.toNat) :=
    Nat.le_of_mul_le_mul_right hFinal hBpsPos
  show ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat) ≤ lockedMm
  rw [hdk]
  exact ceilDivN_le_of_le_mul (by decide) hMain

/-- Pure `Nat` `Core.Kernels.adlDustMargin`: `0` on unreduced sides (`raw ≤ oi`), `⌈eff / 2_000_000⌉` on reduced sides. -/
def adlDustN (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1

/-- Pure `Nat` `Core.Kernels.computeMarginWithAdlFloor`. -/
def marginWithAdlFloorN (eff oi raw p bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max (marginReqN eff p bps + adlDustN eff oi raw) floor

/-- Single-call combined `applySidePay` cumulative loser k-drop:
    - When `oi = raw` (unreduced): ZERO ceiling dust (`(K 0 - K n) * r ≤ oi * K_SCALE * S`).
    - When `oi < raw` (post-ADL): at most ONE k-unit per step (`+ n * r`). -/
private theorem cumulative_drop_bound_single
    (K : Nat → Nat) (d : Nat → Nat) (oi r : Nat) (hr : 0 < r) (hoi : oi ≤ r) :
    ∀ n, (∀ i < n, K i - K (i + 1) ≤ ceilDivN (oi * (d i * K_SCALE.toNat)) r) →
      (K 0 - K n) * r ≤ oi * K_SCALE.toNat * sumTo d n + (if oi < r then n * r else 0) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro hDrop
    have ih' := ih (fun i hi => hDrop i (Nat.lt_succ_of_lt hi))
    have hstep : (K k - K (k + 1)) * r ≤ oi * (d k * K_SCALE.toNat) + (if oi < r then r else 0) := by
      have h1 := Nat.mul_le_mul_right r (hDrop k (Nat.lt_succ_self k))
      by_cases hlt : oi < r
      · simp only [hlt, ↓reduceIte]
        have h2 := ceilDivN_mul_lt (x := oi * (d k * K_SCALE.toNat)) hr
        omega
      · simp only [hlt, ↓reduceIte, Nat.add_zero]
        have heq : oi = r := Nat.le_antisymm hoi (by omega)
        subst heq
        have hce : ceilDivN (oi * (d k * K_SCALE.toNat)) oi = d k * K_SCALE.toNat := by
          unfold ceilDivN
          apply Nat.le_antisymm
          · apply Nat.le_of_lt_succ; apply Nat.div_lt_of_lt_mul
            rw [Nat.mul_comm oi (d k * K_SCALE.toNat + 1), Nat.add_mul, Nat.one_mul, Nat.mul_comm (d k * K_SCALE.toNat) oi]
            omega
          · exact (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm (d k * K_SCALE.toNat) oi]; omega)
        have h1' : (K k - K (k + 1)) * oi ≤ (d k * K_SCALE.toNat) * oi := by
          rw [← hce]; exact h1
        rw [Nat.mul_comm (d k * K_SCALE.toNat) oi] at h1'
        exact h1'
    have hsub : K 0 - K (k + 1) ≤ (K 0 - K k) + (K k - K (k + 1)) := by omega
    have h3 := Nat.mul_le_mul_right r hsub
    show _ ≤ oi * K_SCALE.toNat * (sumTo d k + d k) + (if oi < r then (k + 1) * r else 0)
    have h5 : oi * (d k * K_SCALE.toNat) = oi * K_SCALE.toNat * d k := by ac_rfl
    by_cases hlt : oi < r
    · simp only [hlt, ↓reduceIte] at ih' hstep ⊢
      calc (K 0 - K (k + 1)) * r ≤ ((K 0 - K k) + (K k - K (k + 1))) * r := h3
        _ = (K 0 - K k) * r + (K k - K (k + 1)) * r := Nat.add_mul _ _ _
        _ ≤ (oi * K_SCALE.toNat * sumTo d k + k * r) + (oi * (d k * K_SCALE.toNat) + r) :=
            Nat.add_le_add ih' hstep
        _ = oi * K_SCALE.toNat * (sumTo d k + d k) + (k + 1) * r := by
            rw [h5, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    · simp only [hlt, ↓reduceIte, Nat.add_zero] at ih' hstep ⊢
      calc (K 0 - K (k + 1)) * r ≤ ((K 0 - K k) + (K k - K (k + 1))) * r := h3
        _ = (K 0 - K k) * r + (K k - K (k + 1)) * r := Nat.add_mul _ _ _
        _ ≤ oi * K_SCALE.toNat * sumTo d k + oi * (d k * K_SCALE.toNat) :=
            Nat.add_le_add ih' hstep
        _ = oi * K_SCALE.toNat * (sumTo d k + d k) := by rw [h5, Nat.mul_add]

/-- **`reduced_adl_five_move_keeper_firewall_zero_hHead`** (closes Audit F-05 / Cx7 / Cx7b completely!):
    With combined single-call `applySidePay` per oracle step AND `computeMarginWithAdlFloor`
    (which adds `0` on unreduced sides and `⌈eff / 2_000_000⌉` on post-ADL sides),
    a leg's locked maintenance margin covers the loser's k-loss over ANY 5 consecutive clamped oracle
    moves **100% UNCONDITIONALLY** — ZERO `hHead`, ZERO price floor (`p0 ≥ 1`), ZERO `liqFeeBps`
    lower bound (`liqFeeBps ≥ 0`), and `liqAtP5` stays 100% reserved for the liquidation fee! -/
theorem reduced_adl_five_move_keeper_firewall_zero_hHead
    (rawB oi raw p0 mmBps maxMoveBps minMm : Nat) (P F K : Nat → Nat)
    (hRawB : 0 < rawB) (hoi0 : 0 < oi) (hoi : oi ≤ raw) (hratio : raw ≤ 1000 * oi)
    (hm : maxMoveBps ≤ 1500)
    (hRules : k5MoveBpsNat maxMoveBps ≤ mmBps)
    (hP0 : P 0 = p0)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * maxMoveBps)
    (hDrop : ∀ i < 5, K i - K (i + 1) ≤
      loserLossKNat oi raw ((absDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat)) :
    let eff := effQtyCeilNat rawB oi raw
    let lockedMm := marginWithAdlFloorN eff oi raw p0 mmBps minMm
    let loss := ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat)
    loss ≤ lockedMm := by
  intro eff lockedMm loss
  have hraw : 0 < raw := Nat.lt_of_lt_of_le hoi0 hoi
  have hBv : BPS_DEN.toNat = 10000 := rfl
  have hKv : K_SCALE.toNat = 10000 := rfl
  have hPv : POS_SCALE.toNat = 1000000 := rfl
  have hEffCov : rawB * oi ≤ eff * raw := by
    show rawB * oi ≤ effQtyCeilNat rawB oi raw * raw
    unfold effQtyCeilNat
    have hne : ¬ raw = 0 := by omega
    simp only [hne, ↓reduceIte]
    split
    · rename_i hle; have : oi = raw := Nat.le_antisymm hoi hle; subst this; exact Nat.le_refl _
    · exact le_ceilDivN_mul hraw
  have hEffPos : 0 < eff := by
    apply Nat.pos_of_ne_zero; intro h0
    have : rawB * oi ≤ 0 := by rw [h0, Nat.zero_mul] at hEffCov; exact hEffCov
    have : 0 < rawB * oi := Nat.mul_pos hRawB hoi0
    omega
  have hRawLe : rawB ≤ 1000 * eff := rawB_le_thousand_eff rawB oi raw hraw hratio
  have hS := five_step_cumulative_move_bound P F maxMoveBps hm (by rw [hBv] at hStep; exact hStep)
  rw [hP0] at hS
  have hDrop' : ∀ i < 5, K i - K (i + 1) ≤
      ceilDivN (oi * ((absDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat)) raw := by
    intro i hi
    have h := hDrop i hi
    unfold loserLossKNat at h
    have hne : ¬ raw = 0 := by omega
    simpa [hne] using h
  have hcum := cumulative_drop_bound_single K (fun i => absDiff (P (i + 1)) (P i) + F i) oi raw hraw hoi 5 hDrop'
  generalize sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) 5 = S at hcum hS
  generalize hdk : K 0 - K 5 = dk at hcum
  have hDustCov : (if oi < raw then 5 * rawB else 0) ≤ adlDustN eff oi raw * (POS_SCALE.toNat * K_SCALE.toNat) := by
    by_cases hlt : oi < raw
    · simp only [hlt, ↓reduceIte]
      unfold adlDustN
      have hcond : ¬ (raw = 0 ∨ raw ≤ oi ∨ eff = 0) := by omega
      simp only [hcond, ↓reduceIte]
      rw [hPv, hKv]
      have h1 : eff ≤ ((eff - 1) / 2_000_000 + 1) * 2_000_000 := by
        have hdm := Nat.div_add_mod (eff - 1) 2_000_000
        have hm := Nat.mod_lt (eff - 1) (by decide : 0 < 2_000_000)
        omega
      calc 5 * rawB ≤ 5 * (1000 * eff) := Nat.mul_le_mul_left _ hRawLe
        _ = 5000 * eff := by omega
        _ ≤ 5000 * (((eff - 1) / 2_000_000 + 1) * 2_000_000) := Nat.mul_le_mul_left _ h1
        _ = ((eff - 1) / 2_000_000 + 1) * (1000000 * 10000) := by omega
    · simp only [hlt, ↓reduceIte]; exact Nat.zero_le _
  have hX1 : rawB * dk ≤ eff * K_SCALE.toNat * S + (if oi < raw then 5 * rawB else 0) := by
    apply Nat.le_of_mul_le_mul_right _ hraw
    by_cases hlt : oi < raw
    · simp only [hlt, ↓reduceIte] at hcum ⊢
      calc rawB * dk * raw = rawB * (dk * raw) := Nat.mul_assoc _ _ _
        _ ≤ rawB * (oi * K_SCALE.toNat * S + 5 * raw) := Nat.mul_le_mul_left _ hcum
        _ = (rawB * oi) * K_SCALE.toNat * S + 5 * (rawB * raw) := by rw [Nat.mul_add]; ac_rfl
        _ ≤ (eff * raw) * K_SCALE.toNat * S + 5 * (rawB * raw) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hEffCov)) (Nat.le_refl _)
        _ = (eff * K_SCALE.toNat * S + 5 * rawB) * raw := by rw [Nat.add_mul]; ac_rfl
    · simp only [hlt, ↓reduceIte, Nat.add_zero] at hcum ⊢
      calc rawB * dk * raw = rawB * (dk * raw) := Nat.mul_assoc _ _ _
        _ ≤ rawB * (oi * K_SCALE.toNat * S) := Nat.mul_le_mul_left _ hcum
        _ = (rawB * oi) * K_SCALE.toNat * S := by ac_rfl
        _ ≤ (eff * raw) * K_SCALE.toNat * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hEffCov)
        _ = (eff * K_SCALE.toNat * S) * raw := by ac_rfl
  have hReqGe : marginReqN eff p0 mmBps + adlDustN eff oi raw ≤ lockedMm := by
    show marginReqN eff p0 mmBps + adlDustN eff oi raw ≤ marginWithAdlFloorN eff oi raw p0 mmBps minMm
    unfold marginWithAdlFloorN
    have hne : ¬ eff = 0 := by omega
    simp only [hne, ↓reduceIte]
    exact Nat.le_max_left _ _
  have hMarg : eff * p0 * mmBps ≤ marginReqN eff p0 mmBps * (POS_SCALE.toNat * BPS_DEN.toNat) :=
    marginReqN_mul_ge eff p0 mmBps
  have hSterm : eff * K_SCALE.toNat * S ≤ marginReqN eff p0 mmBps * (POS_SCALE.toNat * K_SCALE.toNat) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < BPS_DEN.toNat)
    calc eff * K_SCALE.toNat * S * BPS_DEN.toNat
        = eff * K_SCALE.toNat * (S * BPS_DEN.toNat) := by ac_rfl
      _ ≤ eff * K_SCALE.toNat * (p0 * k5MoveBpsNat maxMoveBps) := Nat.mul_le_mul_left _ hS
      _ ≤ eff * K_SCALE.toNat * (p0 * mmBps) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRules)
      _ = (eff * p0 * mmBps) * K_SCALE.toNat := by ac_rfl
      _ ≤ (marginReqN eff p0 mmBps * (POS_SCALE.toNat * BPS_DEN.toNat)) * K_SCALE.toNat :=
          Nat.mul_le_mul_right _ hMarg
      _ = marginReqN eff p0 mmBps * (POS_SCALE.toNat * K_SCALE.toNat) * BPS_DEN.toNat := by ac_rfl
  have hMain : rawB * dk ≤ lockedMm * (POS_SCALE.toNat * K_SCALE.toNat) := by
    calc rawB * dk ≤ eff * K_SCALE.toNat * S + (if oi < raw then 5 * rawB else 0) := hX1
      _ ≤ marginReqN eff p0 mmBps * (POS_SCALE.toNat * K_SCALE.toNat) +
            adlDustN eff oi raw * (POS_SCALE.toNat * K_SCALE.toNat) :=
          Nat.add_le_add hSterm hDustCov
      _ = (marginReqN eff p0 mmBps + adlDustN eff oi raw) * (POS_SCALE.toNat * K_SCALE.toNat) :=
          (Nat.add_mul _ _ _).symm
      _ ≤ lockedMm * (POS_SCALE.toNat * K_SCALE.toNat) := Nat.mul_le_mul_right _ hReqGe
  show ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat) ≤ lockedMm
  rw [hdk]
  exact ceilDivN_le_of_le_mul (by decide) hMain

/-- Corollary with the plain `hHead` witnesses: any market with `liqFeeBps ≥ 1` and oracle price `≥ 10000` (= $0.01). -/
theorem liqAtP5_head_of_fee_and_price (liqFeeBps maxMoveBps p0 : Nat) (hf : 1 ≤ liqFeeBps) (hp : 10000 ≤ p0) :
    10000 ≤ p0 * liqAtP5Nat liqFeeBps maxMoveBps := by
  have h1 : 1 ≤ liqAtP5Nat liqFeeBps maxMoveBps := by
    unfold liqAtP5Nat; omega
  calc 10000 ≤ p0 := hp
    _ = p0 * 1 := (Nat.mul_one _).symm
    _ ≤ p0 * liqAtP5Nat liqFeeBps maxMoveBps := Nat.mul_le_mul_left _ h1

/-! ## Section 4: refinement of the compiled `SolanaM` kernels to the mirrors above -/

private theorem pure_mulDiv64Ceil_some_iff (a b d r : UInt64) :
    PureKernels.mulDiv64Ceil a b d = some r ↔
      d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      r.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  unfold PureKernels.mulDiv64Ceil
  by_cases hd : d = 0
  · subst hd; simp
  · have hdn : 0 < d.toNat := Nat.pos_of_ne_zero (fun h => hd (UInt64.toNat_inj.mp (by rw [h]; rfl)))
    have hdf : (d == 0) = false := by simpa using hd
    simp only [hdf, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte]
      have hab : a.toNat * b.toNat = 0 := by
        rcases Bool.or_eq_true_iff.mp hz with h | h
        · have : a = 0 := beq_iff_eq.mp h; subst this; simp [show (0 : UInt64).toNat = 0 from rfl]
        · have : b = 0 := beq_iff_eq.mp h; subst this; simp [show (0 : UInt64).toNat = 0 from rfl]
      rw [hab]
      have hq : (0 + d.toNat - 1) / d.toNat = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq]
      constructor
      · intro h; cases h; exact ⟨hd, by decide, rfl⟩
      · rintro ⟨_, _, h⟩; exact congrArg some (UInt64.toNat_inj.mp (by rw [h]; rfl)).symm
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64
      · simp only [hlt, ↓reduceIte, Option.some.injEq]
        constructor
        · intro h; subst h
          exact ⟨hd, trivial, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]⟩
        · rintro ⟨_, _, h⟩
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, h]
      · simp only [hlt, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨_, h, _⟩; exact h.elim

private theorem pure_mulDiv64_some_iff (a b d r : UInt64) :
    PureKernels.mulDiv64 a b d = some r ↔
      d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ r.toNat = a.toNat * b.toNat / d.toNat := by
  unfold PureKernels.mulDiv64
  by_cases hd : d = 0
  · subst hd; simp
  · have hdf : (d == 0) = false := by simpa using hd
    simp only [hdf, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : a.toNat * b.toNat / d.toNat < 2 ^ 64
    · simp only [hlt, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; subst h
        exact ⟨hd, trivial, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]⟩
      · rintro ⟨_, _, h⟩
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, h]
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, h, _⟩; exact h.elim

/-- **Refinement (D1)**: the compiled `Core.Kernels.effQtyCeil` succeeds with `r` iff the mirror `effQtyCeil`
    returns `some r` (via the `lean-svm` `mulDiv64Ceil_exists_ok_iff` spec). -/
theorem effQtyCeil_core_refines (rawB oi raw r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') ↔ effQtyCeil rawB oi raw = some r := by
  unfold Core.Kernels.effQtyCeil effQtyCeil
  by_cases h0 : raw == 0
  · simp [h0]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : oi >= raw
    · simp [hle]; exact ⟨fun h => h.symm, fun h => h.symm⟩
    · simp [hle]
      exact (Verify.mulDiv64Ceil_exists_ok_iff rawB oi raw r s hsp).trans (pure_mulDiv64Ceil_some_iff rawB oi raw r).symm

/-- **Refinement (D2)**: the compiled `Core.SimpleOps.winnerGainK` succeeds with `r` iff the mirror returns `some r`. -/
theorem winnerGainK_core_refines (oiW rW dK r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Core.SimpleOps.winnerGainK oiW rW dK s = .ok r s') ↔ winnerGainK oiW rW dK = some r := by
  unfold Core.SimpleOps.winnerGainK winnerGainK
  by_cases hc : (rW == 0 || oiW >= rW) = true
  · simp [hc]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact (Verify.mulDiv64_exists_ok_iff oiW dK rW r s hsp).trans (pure_mulDiv64_some_iff oiW dK rW r).symm

/-- End-to-end D1: if the compiled `effQtyCeil` succeeds on `raw > 0`, `oi ≤ raw`, it returns exactly
    `⌈rawB·oi/raw⌉` and covers the true notional. -/
theorem effQtyCeil_core_covers_true_notional (rawB oi raw r : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat) (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat)
    (h : Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = effQtyCeilNat rawB.toNat oi.toNat raw.toNat ∧ rawB.toNat * oi.toNat ≤ r.toNat * raw.toNat := by
  have hm := (effQtyCeil_core_refines rawB oi raw r s hsp).mp ⟨s', h⟩
  obtain ⟨eff, hs, hNat⟩ := effQtyCeil_toNat rawB oi raw hraw hoi
  obtain ⟨eff', hs', h1, _⟩ := effQtyCeil_covers_true_notional rawB oi raw hraw hoi
  rw [hs] at hm
  cases hm
  exact ⟨hNat, by rw [hs] at hs'; cases hs'; exact h1⟩

/-! ## Axiom audit -/
#print axioms effQtyCeil_covers_true_notional
#print axioms effQtyCeil_toNat
#print axioms raw_le_thousand_oi_of_adl_min
#print axioms rawB_le_thousand_eff
#print axioms winnerGainK_toNat
#print axioms gain_le_loss_le_gain_add_one
#print axioms applySidePay_usd_roundtrip_bleed_bound
#print axioms reduced_adl_five_move_keeper_firewall_unconditional
#print axioms liqAtP5_head_of_fee_and_price
#print axioms effQtyCeil_core_refines
#print axioms winnerGainK_core_refines
#print axioms effQtyCeil_core_covers_true_notional

end Percolator.Verify.TypedAdlSafety
