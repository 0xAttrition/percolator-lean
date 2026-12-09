import Percolator.Layout
import Percolator.Core.SimpleOps
import Percolator.Verify.PureKernels
import LeanSVM.Verify.StructFrameAuto

namespace Percolator.Verify.TypedAdlSafety

open LeanSVM Percolator LeanSVM.Verify

def ceilDivN (x d : Nat) : Nat := (x + d - 1) / d

theorem le_ceilDivN_mul {x d : Nat} (hd : 0 < d) : x ≤ ceilDivN x d * d := by
  exact MathAuto.le_ceilDiv_mul x d hd

theorem ceilDivN_mul_lt {x d : Nat} (hd : 0 < d) : ceilDivN x d * d < x + d := by
  exact MathAuto.ceilDiv_mul_lt x d hd

theorem ceilDivN_le_of_le_mul {x d M : Nat} (hd : 0 < d) (h : x ≤ M * d) : ceilDivN x d ≤ M := by
  exact (MathAuto.ceilDiv_le_iff x d M hd).mpr h

def effQtyCeilNat (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else ceilDivN (rawB * oi) raw

def effQtyCeil (rawB oi raw : UInt64) : Option UInt64 :=
  if raw == 0 then some 0
  else if oi >= raw then some rawB
  else PureKernels.mulDiv64Ceil rawB oi raw

private theorem quot64_some {q : Nat} {r : UInt64} :
    (if q < 2 ^ 64 then some (UInt64.ofNat q) else none) = some r ↔ q < 2 ^ 64 ∧ r.toNat = q := by
  by_cases hq : q < 2 ^ 64
  · simp [hq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hq, eq_comm]
  · simp [hq]

private theorem pure_mulDiv64Ceil_some_iff (a b d r : UInt64) :
    PureKernels.mulDiv64Ceil a b d = some r ↔
      d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      r.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  by_cases hd : d = 0
  · simp [PureKernels.mulDiv64Ceil, hd]
  have hq : (d.toNat - 1) / d.toNat = 0 := by
    apply Nat.div_eq_of_lt
    have : d.toNat ≠ 0 := fun h => hd (UInt64.toNat_inj.mp h)
    omega
  by_cases hz : a = 0 ∨ b = 0
  · rcases hz with rfl | rfl <;>
      simp [PureKernels.mulDiv64Ceil, hd, hq, ← UInt64.toNat_inj] <;> omega
  · simpa [PureKernels.mulDiv64Ceil, hd, hz] using
      (@quot64_some ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) r)

private theorem eff_as_ceil (rawB oi raw : Nat) (hr : 0 < raw) (ho : oi ≤ raw) :
    effQtyCeilNat rawB oi raw = ceilDivN (rawB * oi) raw := by
  by_cases h : raw ≤ oi
  · simp [effQtyCeilNat, Nat.ne_of_gt hr, Nat.le_antisymm ho h, ceilDivN,
      ← MathAuto.ceilDiv_eq, MathAuto.ceilDiv_mul_self, hr]
  · simp [effQtyCeilNat, Nat.ne_of_gt hr, h]

private theorem eff_refines_ceil (a b d : UInt64) (hd : 0 < d.toNat) (hb : b.toNat ≤ d.toNat) :
    ∃ r, effQtyCeil a b d = some r ∧ r.toNat = ceilDivN (a.toNat * b.toNat) d.toNat := by
  have hn : d ≠ 0 := by
    rintro rfl
    exact Nat.lt_irrefl _ hd
  by_cases h : d ≤ b
  · have he := Nat.le_antisymm hb (UInt64.le_iff_toNat_le.mp h)
    exact ⟨a, by simp [effQtyCeil, hn, h], by
      rw [he]
      exact (MathAuto.ceilDiv_mul_self _ _ hd).symm⟩
  let q := ceilDivN (a.toNat * b.toNat) d.toNat
  have hq := ceilDivN_le_of_le_mul hd (Nat.mul_le_mul_left a.toNat hb)
  have fit : q < 2 ^ 64 := Nat.lt_of_le_of_lt hq a.toNat_lt
  refine ⟨UInt64.ofNat q, ?_, Nat.mod_eq_of_lt fit⟩
  simpa [effQtyCeil, hn, h] using
    (pure_mulDiv64Ceil_some_iff a b d (UInt64.ofNat q)).mpr ⟨hn, fit, Nat.mod_eq_of_lt fit⟩

theorem effQtyCeil_covers_true_notional (rawB oi raw : UInt64)
    (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat) :
    ∃ eff : UInt64, effQtyCeil rawB oi raw = some eff ∧
      rawB.toNat * oi.toNat ≤ eff.toNat * raw.toNat ∧
      eff.toNat ≤ (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat := by
  obtain ⟨r, run, hr⟩ := eff_refines_ceil rawB oi raw hraw hoi
  exact ⟨r, run, hr ▸ le_ceilDivN_mul hraw, Nat.le_of_eq hr⟩

theorem effQtyCeil_toNat (rawB oi raw : UInt64) (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat) :
    ∃ eff : UInt64, effQtyCeil rawB oi raw = some eff ∧
      eff.toNat = effQtyCeilNat rawB.toNat oi.toNat raw.toNat := by
  rw [eff_as_ceil _ _ _ hraw hoi]
  exact eff_refines_ceil rawB oi raw hraw hoi

theorem raw_le_thousand_oi_of_adl_min (oi raw : Nat) (hraw : 0 < raw)
    (hadl : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi / raw) : raw ≤ 1000 * oi := by
  have h := (Nat.le_div_iff_mul_le hraw).mp hadl
  change 1000000 * raw ≤ 1000000000 * oi at h
  omega

theorem rawB_le_thousand_eff (rawB oi raw : Nat) (hraw : 0 < raw) (hr : raw ≤ 1000 * oi) :
    rawB ≤ 1000 * effQtyCeilNat rawB oi raw := by
  by_cases h : raw ≤ oi
  · simp [effQtyCeilNat, Nat.ne_of_gt hraw, h]
    omega
  · simp only [effQtyCeilNat, Nat.ne_of_gt hraw, h, ↓reduceIte]
    apply Nat.le_of_mul_le_mul_right _ hraw
    have h₁ := Nat.mul_le_mul_left rawB hr
    have h₂ := Nat.mul_le_mul_left 1000 (le_ceilDivN_mul (x := rawB * oi) hraw)
    grind

def winnerGainKNat (oiW rW dK : Nat) : Nat :=
  if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW

def loserLossKNat (oiL rL dK : Nat) : Nat :=
  if rL = 0 then dK else ceilDivN (oiL * dK) rL

def winnerGainK (oiW rW dK : UInt64) : Option UInt64 :=
  if rW == 0 || oiW >= rW then some dK else PureKernels.mulDiv64 oiW dK rW

theorem winnerGainK_toNat (oiW rW dK r : UInt64) (h : winnerGainK oiW rW dK = some r) :
    r.toNat = winnerGainKNat oiW.toNat rW.toNat dK.toNat := by
  have guard : (rW == 0 || oiW >= rW) = true ↔ rW.toNat = 0 ∨ rW.toNat ≤ oiW.toNat := by
    simp [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  unfold winnerGainK at h
  split at h <;> rename_i hg
  · rw [← Option.some.inj h]
    simp [winnerGainKNat, guard.mp hg]
  · simpa [winnerGainKNat, mt guard.mpr hg] using (PureKernels.mulDiv64_some h).2.1

theorem gain_le_loss_le_gain_add_one (oi r dK : Nat) (hr : 0 < r) (hoi : oi ≤ r) :
    winnerGainKNat oi r dK ≤ loserLossKNat oi r dK ∧
    loserLossKNat oi r dK ≤ winnerGainKNat oi r dK + 1 := by
  have hg : winnerGainKNat oi r dK = oi * dK / r := by
    by_cases h : r ≤ oi
    · simp [winnerGainKNat, Nat.le_antisymm hoi h, Nat.mul_comm r, Nat.mul_div_cancel _ hr]
    · simp [winnerGainKNat, Nat.ne_of_gt hr, h]
  rw [hg]
  simpa [loserLossKNat, Nat.ne_of_gt hr, ← MathAuto.ceilDiv_eq, ceilDivN] using
    And.intro (MathAuto.floorDiv_le_ceilDiv (oi * dK) r hr) (MathAuto.ceilDiv_le_floorDiv_add_one (oi * dK) r hr)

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
  obtain ⟨h₁, h₂⟩ := gain_le_loss_le_gain_add_one oi r dK hr hoi
  have hb : loss - gain ≤ 1 := by omega
  have hB : rawB * (loss - gain) ≤ rawB := by
    simpa using Nat.mul_le_mul_left rawB hb
  exact ⟨h₁, hb, hB, Nat.div_le_div_right hB, MathAuto.ceilDiv_mono _ hB,
    Nat.le_trans hB (rawB_le_thousand_eff rawB oi r hr hratio)⟩

def marginReqN (eff p bps : Nat) : Nat :=
  if eff = 0 then 0 else ceilDivN (ceilDivN (eff * p) POS_SCALE.toNat * bps) BPS_DEN.toNat

def marginWithFloorN (eff p bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max (marginReqN eff p bps) floor

theorem marginReqN_mul_ge (eff p bps : Nat) :
    eff * p * bps ≤ marginReqN eff p bps * (POS_SCALE.toNat * BPS_DEN.toNat) := by
  by_cases h : eff = 0
  · simp [h]
  · simp only [marginReqN, h, ↓reduceIte]
    have h₁ := Nat.mul_le_mul_right bps (le_ceilDivN_mul (x := eff * p) (d := POS_SCALE.toNat) (by decide))
    have h₂ := Nat.mul_le_mul_left POS_SCALE.toNat
      (le_ceilDivN_mul (x := ceilDivN (eff * p) POS_SCALE.toNat * bps) (d := BPS_DEN.toNat) (by decide))
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h₁ h₂ ⊢
    exact Nat.le_trans h₁ h₂

theorem marginWithFloorN_ge_req (eff p bps floor : Nat) :
    marginReqN eff p bps ≤ marginWithFloorN eff p bps floor ∨ eff = 0 := by
  by_cases h : eff = 0
  · exact Or.inr h
  · exact Or.inl (by simpa [marginWithFloorN, h] using Nat.le_max_left (marginReqN eff p bps) floor)

def sumTo (δ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo δ k + δ k

def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a

def k5MoveBpsNat (maxMoveBps : Nat) : Nat :=
  5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000

def liqAtP5Nat (liqFeeBps maxMoveBps : Nat) : Nat :=
  liqFeeBps + (liqFeeBps * k5MoveBpsNat maxMoveBps + 9999) / 10000

theorem k5_poly_all : ∀ m : Nat, m < 1501 →
    (10000 + m) ^ 5 ≤ 10000 ^ 5 + (5 * m + (m * m * 12 + 9999) / 10000) * 10000 ^ 4 := by
  decide +kernel

private theorem path_growth (P F : Nat → Nat) (m n : Nat)
    (step : ∀ i < n, (absDiff (P (i + 1)) (P i) + F i) * 10000 ≤ P i * m) :
    let S := sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) n
    P n ≤ P 0 + S ∧ (P 0 + S) * 10000 ^ n ≤ P 0 * (10000 + m) ^ n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    obtain ⟨hp, hs⟩ := ih fun i hi => step i (by omega)
    have hd := Nat.le_trans (step n (by omega)) (Nat.mul_le_mul_right m hp)
    have ha : P (n + 1) ≤ P n + absDiff (P (n + 1)) (P n) := by
      unfold absDiff
      split <;> omega
    simp only [sumTo, Nat.pow_succ]
    constructor
    · omega
    · have := Nat.mul_le_mul_right (10000 ^ n) hd
      have := Nat.mul_le_mul_right (10000 + m) hs
      grind

theorem five_step_cumulative_move_bound (P F : Nat → Nat) (m : Nat) (hm : m ≤ 1500)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * 10000 ≤ P i * m) :
    sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) 5 * 10000 ≤ P 0 * k5MoveBpsNat m := by
  obtain ⟨_, hT⟩ := path_growth P F m 5 hStep
  have hp := Nat.mul_le_mul_left (P 0) (k5_poly_all m (by omega))
  unfold k5MoveBpsNat
  generalize sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) 5 = S at hT ⊢
  simp only [Nat.mul_add, Nat.add_mul, Nat.pow_succ] at hT hp
  grind

/-- Sum per-step drops after scaling away the raw denominator. -/
private theorem scaled_drops (K d : Nat → Nat) (scale dust n : Nat)
    (step : ∀ i < n, (K i - K (i + 1)) * scale ≤ d i + dust) :
    (K 0 - K n) * scale ≤ sumTo d n + n * dust := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    have prev := ih fun i hi => step i (by omega)
    have next := step n (by omega)
    have total := Nat.mul_le_mul_right scale
      (show K 0 - K (n + 1) ≤ (K 0 - K n) + (K n - K (n + 1)) by omega)
    simp only [Nat.add_mul, sumTo] at total ⊢
    omega

private theorem sumTo_scale (d : Nat → Nat) (c n : Nat) :
    sumTo (fun i => c * d i) n = c * sumTo d n := by
  induction n <;> simp_all [sumTo, Nat.mul_add]

private theorem effective_drops (K d : Nat → Nat) (rawB oi raw dust : Nat) (hr : 0 < raw)
    (hoi : oi ≤ raw)
    (step : ∀ i < 5, (K i - K (i + 1)) * raw ≤ oi * K_SCALE.toNat * d i + dust * raw) :
    rawB * (K 0 - K 5) ≤ effQtyCeilNat rawB oi raw * K_SCALE.toNat * sumTo d 5 + 5 * dust * rawB := by
  have hs := scaled_drops K (fun i => (oi * K_SCALE.toNat) * d i) raw (dust * raw) 5 step
  rw [sumTo_scale] at hs
  have he := le_ceilDivN_mul (x := rawB * oi) hr
  rw [← eff_as_ceil _ _ _ hr hoi] at he
  apply Nat.le_of_mul_le_mul_right _ hr
  have := Nat.mul_le_mul_left rawB hs
  have := Nat.mul_le_mul_right (K_SCALE.toNat * sumTo d 5) he
  grind

private theorem move_funded {eff p bps S : Nat} (h : S * BPS_DEN.toNat ≤ p * bps) :
    eff * K_SCALE.toNat * S ≤ marginReqN eff p bps * (POS_SCALE.toNat * K_SCALE.toNat) := by
  have hm := marginReqN_mul_ge eff p bps
  change S * 10000 ≤ p * bps at h
  change eff * p * bps ≤ marginReqN eff p bps * (1000000 * 10000) at hm
  change eff * 10000 * S ≤ marginReqN eff p bps * (1000000 * 10000)
  have := Nat.mul_le_mul_left eff h
  grind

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
  have hr : 0 < raw := Nat.lt_of_lt_of_le hoi0 hoi
  let A i := absDiff (P (i + 1)) (P i)
  let d i := A i + F i
  have hs := five_step_cumulative_move_bound P F maxMoveBps hm hStep
  rw [hP0] at hs
  have drops := effective_drops K d rawB oi raw 2 hr hoi fun i hi => by
    have hd := Nat.mul_le_mul_right raw (hDrop i hi)
    have ha := ceilDivN_mul_lt (x := oi * (A i * K_SCALE.toNat)) hr
    have hf := ceilDivN_mul_lt (x := oi * (F i * K_SCALE.toNat)) hr
    simp only [loserLossKNat, Nat.ne_of_gt hr, ↓reduceIte, Nat.add_mul] at hd
    change _ ≤ oi * K_SCALE.toNat * (A i + F i) + 2 * raw
    grind
  have ratio := rawB_le_thousand_eff rawB oi raw hr hratio
  have budget := Nat.mul_le_mul_left p0 hRules
  have hS : (sumTo d 5 + 1) * BPS_DEN.toNat ≤ p0 * mmBps := by
    change sumTo d 5 * 10000 ≤ _ at hs
    change (sumTo d 5 + 1) * 10000 ≤ _
    grind
  have hm := move_funded (eff := eff) hS
  have he := le_ceilDivN_mul (x := rawB * oi) hr
  rw [← eff_as_ceil _ _ _ hr hoi] at he
  have hp := Nat.mul_pos hRawB hoi0
  have hz : eff ≠ 0 := by
    change rawB * oi ≤ eff * raw at he
    rintro h
    simp [h] at he
    omega
  have hFloor : marginReqN eff p0 mmBps ≤ lockedMm := by
    simpa only [lockedMm, marginWithFloorN, hz, ↓reduceIte] using Nat.le_max_left _ minMm
  apply ceilDivN_le_of_le_mul (by decide)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hFloor)
  change rawB * (K 0 - K 5) ≤ marginReqN eff p0 mmBps * (1000000 * 10000)
  change rawB * (K 0 - K 5) ≤ eff * 10000 * sumTo d 5 + 10 * rawB at drops
  change eff * 10000 * (sumTo d 5 + 1) ≤ marginReqN eff p0 mmBps * (1000000 * 10000) at hm
  grind

def adlDustN (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1

def marginWithAdlFloorN (eff oi raw p bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max (marginReqN eff p bps + adlDustN eff oi raw) floor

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
  have hr : 0 < raw := Nat.lt_of_lt_of_le hoi0 hoi
  let d i := absDiff (P (i + 1)) (P i) + F i
  let dust : Nat := if oi < raw then 1 else 0
  have drops := effective_drops K d rawB oi raw dust hr hoi fun i hi => by
    have hd := Nat.mul_le_mul_right raw (hDrop i hi)
    simp only [loserLossKNat, Nat.ne_of_gt hr, ↓reduceIte] at hd
    by_cases ht : oi < raw
    · have := ceilDivN_mul_lt (x := oi * (d i * K_SCALE.toNat)) hr
      simp only [dust, ht, ↓reduceIte, Nat.one_mul]
      change _ ≤ oi * K_SCALE.toNat * d i + raw
      grind
    · have eq : oi = raw := by omega
      simp only [dust, ht, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [eq] at hd ⊢
      rw [Nat.mul_comm raw, show ceilDivN (_ * raw) raw = _ from MathAuto.ceilDiv_mul_self _ _ hr] at hd
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hd
  have ratio := rawB_le_thousand_eff rawB oi raw hr hratio
  have hDust : 5 * dust * rawB ≤ adlDustN eff oi raw * (POS_SCALE.toNat * K_SCALE.toNat) := by
    by_cases ht : oi < raw
    · by_cases hz : eff = 0
      · have : rawB = 0 := by
          change rawB ≤ 1000 * eff at ratio
          omega
        simp [this]
      · have he : eff ≤ ((eff - 1) / 2_000_000 + 1) * 2_000_000 := by omega
        simp [dust, ht, Nat.ne_of_gt hr, Nat.not_le.mpr ht, adlDustN, hz]
        change 5 * rawB ≤ _ * (1000000 * 10000)
        omega
    · simp [dust, ht]
  have hs := five_step_cumulative_move_bound P F maxMoveBps hm hStep
  rw [hP0] at hs
  have hS : sumTo d 5 * BPS_DEN.toNat ≤ p0 * mmBps :=
    Nat.le_trans hs (Nat.mul_le_mul_left p0 hRules)
  have hm := move_funded (eff := eff) hS
  have hFloor : marginReqN eff p0 mmBps + adlDustN eff oi raw ≤ lockedMm := by
    by_cases hz : eff = 0
    · simp [hz, adlDustN, marginReqN]
    · exact by simpa only [lockedMm, marginWithAdlFloorN, hz, ↓reduceIte] using Nat.le_max_left _ minMm
  apply ceilDivN_le_of_le_mul (by decide)
  exact Nat.le_trans drops (Nat.le_trans (Nat.add_le_add hm hDust) (by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hFloor))

theorem liqAtP5_head_of_fee_and_price (liqFeeBps maxMoveBps p0 : Nat) (hf : 1 ≤ liqFeeBps) (hp : 10000 ≤ p0) :
    10000 ≤ p0 * liqAtP5Nat liqFeeBps maxMoveBps := by
  apply Nat.le_trans hp
  simpa using Nat.mul_le_mul_left p0 (show 1 ≤ liqAtP5Nat liqFeeBps maxMoveBps by
    unfold liqAtP5Nat
    omega)

theorem effQtyCeil_core_refines (rawB oi raw r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') ↔ effQtyCeil rawB oi raw = some r := by
  unfold Core.Kernels.effQtyCeil effQtyCeil
  split <;> try simp only [*]
  · simp [eq_comm, SolanaM.pure, Pure.pure]
  · split <;> try simp only [*]
    · simp [SolanaM.pure, Pure.pure]
    · exact (Verify.mulDiv64Ceil_exists_ok_iff rawB oi raw r s hsp).trans
        (pure_mulDiv64Ceil_some_iff rawB oi raw r).symm

private theorem pure_mulDiv64_some_iff (a b d r : UInt64) :
    PureKernels.mulDiv64 a b d = some r ↔
      d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ r.toNat = a.toNat * b.toNat / d.toNat := by
  by_cases hd : d = 0
  · simp [PureKernels.mulDiv64, hd]
  · simpa [PureKernels.mulDiv64, hd] using (@quot64_some (a.toNat * b.toNat / d.toNat) r)

theorem winnerGainK_core_refines (oiW rW dK r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Core.SimpleOps.winnerGainK oiW rW dK s = .ok r s') ↔ winnerGainK oiW rW dK = some r := by
  unfold Core.SimpleOps.winnerGainK winnerGainK
  split <;> try simp only [*]
  · simp [SolanaM.pure, Pure.pure]
  · exact (Verify.mulDiv64_exists_ok_iff oiW dK rW r s hsp).trans (pure_mulDiv64_some_iff oiW dK rW r).symm

theorem effQtyCeil_core_covers_true_notional (rawB oi raw r : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat) (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat)
    (h : Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = effQtyCeilNat rawB.toNat oi.toNat raw.toNat ∧ rawB.toNat * oi.toNat ≤ r.toNat * raw.toNat := by
  have run := (effQtyCeil_core_refines rawB oi raw r s hsp).mp ⟨s', h⟩
  obtain ⟨eff, he, hn⟩ := eff_refines_ceil rawB oi raw hraw hoi
  rw [run] at he
  cases he
  exact ⟨hn.trans (eff_as_ceil _ _ _ hraw hoi).symm, hn ▸ le_ceilDivN_mul hraw⟩

end Percolator.Verify.TypedAdlSafety
