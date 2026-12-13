import Percolator.Verify.TypedWindDownClearClaim
import Percolator.Verify.TypedOiLeRawBase
import LeanSVM.Verify.Hygiene

/-!
# Zero-OI & `OiLeRawMkt` Arithmetic for Wind-Down Drain (Issue #135)

Pure arithmetic lemmas for zero-OI dead post-ADL legs (`effNat = 0`, `newMarginNat = minMm`),
state-independent `rawMarginCap` bounds under `OiLeRawMkt`, and preservation of `OiLeRawMkt` across
every wind-down drain transition (`closeWdM`, `solventM`, `waterfallM`, `losingClearedM`).
-/

namespace Percolator.Verify.TypedWindDownZeroOiMath

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator.Core.Kernels.Specs
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase

/-- Pure arithmetic: `effNat` vanishes whenever the leg's side OI is zero. -/
theorem effNat_of_oi_zero {L : Leg} {M : Market}
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) :
    effNat L M = 0 := by
  unfold effNat
  by_cases hfl : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  · simp [hfl]
  · simp only [hfl, ↓reduceIte, h0]
    by_cases hraw : (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = 0
    · simp [hraw]
    · have hpos : 0 < (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat :=
        Nat.pos_of_ne_zero fun hz => hraw (UInt64.toNat_inj.mp (hz.trans UInt64.toNat_zero.symm))
      have hnge : ¬ ((0 : UInt64) ≥ if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
        intro hge
        have hle := UInt64.le_iff_toNat_le.mp hge
        rw [UInt64.toNat_zero] at hle
        omega
      simp only [hraw, hnge, ↓reduceIte, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)

theorem marginReqNat_zero (mark bps : Nat) : marginReqNat 0 mark bps = 0 := by
  simp [marginReqNat]

theorem adlDustNat_zero (oi raw : Nat) : adlDustNat 0 oi raw = 0 := by
  simp [adlDustNat]

theorem marginAdlFloorNat_zero (oi raw mark bps floor : Nat) :
    marginAdlFloorNat 0 oi raw mark bps floor = 0 := by
  simp [marginAdlFloorNat]

/-- On a zero-OI open leg, `newMarginNat` collapses to `M.minMm.toNat`. -/
theorem newMarginNat_of_oi_zero {L : Leg} {M : Market} (bps : UInt64)
    (hOpen : L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) :
    newMarginNat L M bps = M.minMm.toNat := by
  unfold newMarginNat
  dsimp only
  rw [effNat_of_oi_zero h0, marginAdlFloorNat_zero]
  by_cases hm : 0 < M.minMm.toNat
  · simp [hOpen, hm]
  · have hz : M.minMm.toNat = 0 := by omega
    simp [hz]

/-- On a zero-OI leg, the 7 margin-overflow side conditions collapse to just two `M.minMm` bounds. -/
theorem marginFits_of_oi_zero {L : Leg} {M : Market} {H : PortfolioHeader}
    (hOpen : L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hmm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (him : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64) :
    (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + newMarginNat L M M.mmBps < 2 ^ 64 ∧
    (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + newMarginNat L M M.imBps < 2 ^ 64 := by
  rw [newMarginNat_of_oi_zero M.mmBps hOpen h0, newMarginNat_of_oi_zero M.imBps hOpen h0,
    effNat_of_oi_zero h0, marginReqNat_zero, marginReqNat_zero, adlDustNat_zero, Nat.zero_mul]
  refine ⟨by omega, by omega, by omega, by omega, by omega, hmm, him⟩

/-- Whenever `oi ≤ rawBasis`, a leg's effective quantity never exceeds its `rawBasis`. -/
theorem effNat_le_rawBasis_of_oiLeRaw {L : Leg} {M : Market} (hOi : OiLeRawMkt M) :
    effNat L M ≤ L.rawBasis.toNat := by
  unfold effNat
  by_cases hfl : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  · simp only [hfl, ↓reduceIte]
    exact Nat.zero_le _
  · simp only [hfl, ↓reduceIte]
    have hside : (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat ≤
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat := by
      split
      · exact hOi.1
      · exact hOi.2
    by_cases hraw : (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = 0
    · simp only [hraw, ↓reduceIte]
      exact Nat.zero_le _
    · have hpos : 0 < (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat :=
        Nat.pos_of_ne_zero fun hz => hraw (UInt64.toNat_inj.mp (hz.trans UInt64.toNat_zero.symm))
      by_cases hge : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) ≥
          (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort)
      · simp only [hraw, hge, ↓reduceIte]
        exact Nat.le_refl _
      · simp only [hraw, hge, ↓reduceIte]
        have hm := Nat.mul_le_mul_left L.rawBasis.toNat hside
        have hlt : L.rawBasis.toNat * (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat +
            (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat - 1 <
            L.rawBasis.toNat.succ * (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat := by
          rw [Nat.succ_mul]
          omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr hlt)

/-- State-independent upper bound on `newMarginNat L M' bps` for any `M'` satisfying `OiLeRawMkt`. -/
def rawMarginCap (L : Leg) (M : Market) (bps : UInt64) : Nat :=
  max M.minMm.toNat (marginReqNat L.rawBasis.toNat M.markPrice.toNat bps.toNat +
    (L.rawBasis.toNat / 2_000_000 + 1))

private theorem ceilDiv_mono {a b d : Nat} (h : a ≤ b) : (a + d - 1) / d ≤ (b + d - 1) / d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h d) 1)

theorem marginReqNat_mono {e1 e2 mark bps : Nat} (hle : e1 ≤ e2) :
    marginReqNat e1 mark bps ≤ marginReqNat e2 mark bps := by
  unfold marginReqNat
  by_cases h1 : e1 = 0
  · simp only [h1, ↓reduceIte]
    exact Nat.zero_le _
  · have h2 : e2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h1) hle)
    simp only [h1, h2, ↓reduceIte]
    exact ceilDiv_mono (Nat.mul_le_mul_right bps (ceilDiv_mono (Nat.mul_le_mul_right mark hle)))

theorem adlDustNat_le_cap {e r oi raw : Nat} (hle : e ≤ r) :
    adlDustNat e oi raw ≤ r / 2_000_000 + 1 := by
  unfold adlDustNat
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le e 1) hle)) 1

theorem newMarginNat_le_rawMarginCap {L : Leg} {M : Market} (bps : UInt64) (hOi : OiLeRawMkt M) :
    newMarginNat L M bps ≤ rawMarginCap L M bps := by
  have he := effNat_le_rawBasis_of_oiLeRaw (L := L) hOi
  have hr := marginReqNat_mono (mark := M.markPrice.toNat) (bps := bps.toNat) he
  have hd := adlDustNat_le_cap (oi := (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat)
    (raw := (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) he
  have hf : marginAdlFloorNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
      M.markPrice.toNat bps.toNat M.minMm.toNat ≤ rawMarginCap L M bps := by
    unfold marginAdlFloorNat rawMarginCap
    split
    · exact Nat.zero_le _
    · exact Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans (Nat.add_le_add hr hd) (Nat.le_max_right ..)⟩
  unfold newMarginNat
  dsimp only
  generalize (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = oi at hf ⊢
  generalize (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = raw at hf ⊢
  split
  · exact Nat.le_max_left ..
  · exact hf

/-- State-independent margin overflow bound sufficient for any `OiLeRawMkt` market with the same
    `markPrice`, `minMm`, `mmBps`, `imBps`. -/
def RawMarginFits (L : Leg) (M : Market) (H : PortfolioHeader) : Prop :=
  (L.rawBasis.toNat * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + rawMarginCap L M M.mmBps < 2 ^ 64 ∧
  (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + rawMarginCap L M M.imBps < 2 ^ 64

theorem RawMarginFits.toMarginFits {L : Leg} {M : Market} {H : PortfolioHeader}
    (hOi : OiLeRawMkt M) (hf : RawMarginFits L M H) :
    (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + newMarginNat L M M.mmBps < 2 ^ 64 ∧
    (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + newMarginNat L M M.imBps < 2 ^ 64 := by
  have he := effNat_le_rawBasis_of_oiLeRaw (L := L) hOi
  have hnot : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 ≤
      (L.rawBasis.toNat * M.markPrice.toNat + 1000000 - 1) / 1000000 :=
    ceilDiv_mono (Nat.mul_le_mul_right M.markPrice.toNat he)
  have hrm := marginReqNat_mono (mark := M.markPrice.toNat) (bps := M.mmBps.toNat) he
  have hri := marginReqNat_mono (mark := M.markPrice.toNat) (bps := M.imBps.toNat) he
  have hd := adlDustNat_le_cap (oi := (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat)
    (raw := (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) he
  have hcm := newMarginNat_le_rawMarginCap (L := L) M.mmBps hOi
  have hci := newMarginNat_le_rawMarginCap (L := L) M.imBps hOi
  have hcapM : marginReqNat L.rawBasis.toNat M.markPrice.toNat M.mmBps.toNat +
      (L.rawBasis.toNat / 2_000_000 + 1) ≤ rawMarginCap L M M.mmBps := Nat.le_max_right ..
  have hcapI : marginReqNat L.rawBasis.toNat M.markPrice.toNat M.imBps.toNat +
      (L.rawBasis.toNat / 2_000_000 + 1) ≤ rawMarginCap L M M.imBps := Nat.le_max_right ..
  obtain ⟨h1, h2, h3⟩ := hf
  have hrm1 := Nat.le_trans hrm (Nat.le_trans (Nat.le_add_right ..) hcapM)
  have hri1 := Nat.le_trans hri (Nat.le_trans (Nat.le_add_right ..) hcapI)
  exact ⟨Nat.lt_of_le_of_lt hnot h1,
    Nat.lt_of_le_of_lt (Nat.le_trans hrm1 (Nat.le_add_left ..)) h2,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add hrm hd) (Nat.le_trans hcapM (Nat.le_add_left ..))) h2,
    Nat.lt_of_le_of_lt (Nat.le_trans hri1 (Nat.le_add_left ..)) h3,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add hri hd) (Nat.le_trans hcapI (Nat.le_add_left ..))) h3,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hcm _) h2,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hci _) h3⟩

private theorem wdOiRed_sub_le {oi r raw : UInt64} (hOi : oi.toNat ≤ r.toNat) (hRaw : raw.toNat ≤ r.toNat) :
    (oi - wdOiRed oi r raw).toNat ≤ (r - raw).toNat := by
  have hred := wdOiRed_le oi r raw hRaw
  rw [u64_sub_toNat hred, u64_sub_toNat hRaw]
  unfold wdOiRed
  by_cases hz : oi = 0 ∨ r = 0
  · simp only [hz, ↓reduceIte, UInt64.toNat_zero, Nat.sub_zero]
    rcases hz with h1 | h2
    · rw [h1, UInt64.toNat_zero]
      exact Nat.zero_le _
    · rw [h2, UInt64.toNat_zero] at hOi
      have : oi.toNat = 0 := Nat.eq_zero_of_le_zero hOi
      rw [this]
      exact Nat.zero_le _
  · simp only [hz, ↓reduceIte]
    by_cases heq : raw = r
    · simp only [heq, ↓reduceIte, Nat.sub_self]
      exact Nat.le_refl 0
    · simp only [heq, ↓reduceIte]
      have hdiv : (raw.toNat * oi.toNat) / r.toNat < 2 ^ 64 := by
        have hle : (raw.toNat * oi.toNat) / r.toNat ≤ oi.toNat :=
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hRaw)
        exact Nat.lt_of_le_of_lt hle oi.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdiv]
      have hzNat : ¬ (oi.toNat = 0 ∨ r.toNat = 0) := by
        rintro (h1 | h2)
        · exact hz (Or.inl (UInt64.toNat_inj.mp (h1.trans UInt64.toNat_zero.symm)))
        · exact hz (Or.inr (UInt64.toNat_inj.mp (h2.trans UInt64.toNat_zero.symm)))
      have heqNat : raw.toNat ≠ r.toNat := fun h => heq (UInt64.toNat_inj.mp h)
      have h := wd_oi_sub_le_raw_sub hOi hRaw
      simp only [hzNat, heqNat, ↓reduceIte] at h
      exact h

/-- Pure preservation of `OiLeRawMkt` under `closeWdM`, `solventM`, `waterfallM`, and `losingClearedM`. -/
theorem oiLeRaw_closeWdM {M : Market} {side : UInt8} {raw : UInt64}
    (hRaw : raw.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hOi : OiLeRawMkt M) : OiLeRawMkt (closeWdM M side raw) := by
  unfold closeWdM OiLeRawMkt at *
  by_cases hs : side = SIDE_LONG
  · simp only [hs, ↓reduceIte] at hRaw ⊢
    exact ⟨wdOiRed_sub_le hOi.1 hRaw, hOi.2⟩
  · simp only [hs, ↓reduceIte] at hRaw ⊢
    exact ⟨hOi.1, wdOiRed_sub_le hOi.2 hRaw⟩

theorem oiLeRaw_with_activeLegs (M : Market) (n : UInt64) (hOi : OiLeRawMkt M) :
    OiLeRawMkt { M with activeLegs := n } := hOi

theorem oiLeRaw_solventM {M : Market} {L : Leg}
    (hRaw : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hOi : OiLeRawMkt M) : OiLeRawMkt (solventM M L) :=
  oiLeRaw_with_activeLegs _ _ (oiLeRaw_closeWdM (M := solventPre M L) hRaw hOi)

theorem oiLeRaw_waterfallM {M : Market} (pb buf deb : UInt64) (hOi : OiLeRawMkt M) :
    OiLeRawMkt (waterfallM M pb buf deb) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a, b, c, d, -⟩ := waterfallM_unchanged_fields M pb buf deb
  unfold OiLeRawMkt
  rw [a, b, c, d]
  exact hOi

theorem oiLeRaw_losingClearedM {M : Market} {L : Leg} {H : PortfolioHeader}
    (hRaw : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hOi : OiLeRawMkt M) : OiLeRawMkt (losingClearedM M L H) := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a, b, -⟩ := wf
  have hw := oiLeRaw_waterfallM (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H) hOi
  have hf : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then
      (waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)).rawBasisLong
      else (waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)).rawBasisShort).toNat := by
    rw [a, b]
    exact hRaw
  exact oiLeRaw_with_activeLegs _ _ (oiLeRaw_closeWdM hf hw)

#print axioms effNat_of_oi_zero
#print axioms marginFits_of_oi_zero
#print axioms RawMarginFits.toMarginFits
#print axioms oiLeRaw_closeWdM

end Percolator.Verify.TypedWindDownZeroOiMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownZeroOiMath."
