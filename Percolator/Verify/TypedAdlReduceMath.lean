import Percolator.Verify.TypedReduceOnlyOffMark

/-!
Pure post-ADL (`oi ≤ rawBasis`) reduction definitions and arithmetic identities.
Covers both healthy markets (`oi = rawBasis`) and ADL-haircutted markets (`0 < oi < rawBasis`),
proving `sideCapVal` / `sideRedVal` / `deriveAdlVal` preserve `oi' ≤ rawBasis'` unconditionally.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedAdlReduceMath

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark

/-- Exact close-cap value matching `legCloseCapU64` and `sideCapAndRedU64` on `0 < oi ≤ raw`. -/
def sideCapVal (oi raw rLeg : UInt64) : UInt64 :=
  if oi == raw then (if rLeg < oi then rLeg else oi)
  else
    let q := UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat)
    if q < oi then q else oi

/-- Exact raw-basis reduction matching `sideCapAndRedU64` (including full-close snap). -/
def sideRedVal (oi raw rLeg qty : UInt64) : UInt64 :=
  if qty == sideCapVal oi raw rLeg then rLeg
  else if oi == raw then (if qty < rLeg then qty else rLeg)
  else
    let c := UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat)
    let r1 := if c == 0 then 1 else c
    if r1 < rLeg then r1 else rLeg

/-- Exact derived ADL factor matching `deriveAdlU64` on `oi ≤ raw`. -/
def deriveAdlVal (oi raw : UInt64) : UInt64 :=
  if raw == 0 || oi ≥ raw then ADL_ONE
  else UInt64.ofNat (floorMulDiv ADL_ONE.toNat oi.toNat raw.toNat)

/-- Exact remaining close-cap value matching `legCloseCap` on `oi ≤ raw`. -/
def legCloseCapVal (rLeg oi raw : UInt64) : UInt64 :=
  if raw == 0 then 0
  else if oi ≥ raw then rLeg
  else UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat)

/-- Pre-debit post-ADL market state after bilateral OI/rawBasis decrement and `deriveAdlVal`. -/
def baseRedMktAdl (M : Market) (qty redL redS : UInt64) : Market :=
  { M with oiLong := M.oiLong - qty, oiShort := M.oiShort - qty,
           rawBasisLong := M.rawBasisLong - redL, rawBasisShort := M.rawBasisShort - redS,
           adlLong := deriveAdlVal (M.oiLong - qty) (M.rawBasisLong - redL),
           adlShort := deriveAdlVal (M.oiShort - qty) (M.rawBasisShort - redS) }

/-- Expected post-ADL market after bilateral reduce and both leg debits. -/
def reducedMktAdl (M : Market) (LL LS : Leg) (qty redL redS : UInt64) : Market :=
  debitedMkt (debitedMkt (baseRedMktAdl M qty redL redS) LL redL) LS redS

/-- Expected post-ADL portfolio header after `debitLegRaw` by `red` on settled `(H, L)`. -/
def reducedHdrAdl (H : PortfolioHeader) (L : Leg) (M_after : Market) (red : UInt64) :
    PortfolioHeader :=
  let nM := UInt64.ofNat (newMarginNat (debitedLeg L red) M_after M_after.mmBps)
  let nI := UInt64.ofNat (newMarginNat (debitedLeg L red) M_after M_after.imBps)
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Expected post-ADL leg after `debitLegRaw` by `red` on settled `(H, L)`. -/
def reducedLegAdl (H : PortfolioHeader) (L : Leg) (M_after : Market) (red curSlot : UInt64) : Leg :=
  let nM := UInt64.ofNat (newMarginNat (debitedLeg L red) M_after M_after.mmBps)
  let nI := UInt64.ofNat (newMarginNat (debitedLeg L red) M_after M_after.imBps)
  { debitedLeg L red with
    cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
    postOracle := (if (M_after.lastOracleSlot == curSlot) = true then 1 else 0),
    lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

theorem floorMulDiv_le_right {a b d : Nat} (hle : a ≤ d) (hd : 0 < d) :
    floorMulDiv a b d ≤ b := by
  unfold floorMulDiv
  have hm : a * b ≤ d * b := Nat.mul_le_mul_right b hle
  exact (Nat.div_le_iff_le_mul_add_pred hd).mpr (by omega)

theorem floorMulDiv_le_left {a b d : Nat} (hle : b ≤ d) (hd : 0 < d) :
    floorMulDiv a b d ≤ a := by
  unfold floorMulDiv
  rw [Nat.mul_comm]
  exact floorMulDiv_le_right hle hd

theorem ceilMulDiv_le_of_mul_le {a b c d : Nat} (hm : a * b ≤ c * d) (hd : 0 < d) :
    ceilMulDiv a b d ≤ c := by
  unfold ceilMulDiv
  have hdc : c * d = d * c := Nat.mul_comm c d
  exact (Nat.div_le_iff_le_mul_add_pred hd).mpr (by omega)

theorem ceilMulDiv_pos {a b d : Nat} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    0 < ceilMulDiv a b d := by
  unfold ceilMulDiv
  have h1 : 1 ≤ a * b := Nat.mul_pos ha hb
  exact Nat.div_pos (by omega) hd

theorem sideCapVal_toNat {oi raw rLeg : UInt64} (hoi : 0 < oi.toNat) (hadl : oi ≤ raw)
    (hmkt : rLeg ≤ raw) :
    (sideCapVal oi raw rLeg).toNat = floorMulDiv rLeg.toNat oi.toNat raw.toNat ∧
    sideCapVal oi raw rLeg ≤ oi := by
  have hrawPos : 0 < raw.toNat := Nat.lt_of_lt_of_le hoi (UInt64.le_iff_toNat_le.mp hadl)
  have hleMkt : rLeg.toNat ≤ raw.toNat := UInt64.le_iff_toNat_le.mp hmkt
  unfold sideCapVal
  by_cases heq : oi = raw
  · subst heq
    have h1 : (if rLeg < oi then rLeg else oi) = rLeg := by
      split
      · rfl
      · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hmkt
    simp only [beq_self_eq_true, ↓reduceIte, h1]
    refine ⟨?_, hmkt⟩
    unfold floorMulDiv
    exact (Nat.mul_div_cancel rLeg.toNat hoi).symm
  · have hbe : (oi == raw) = false := beq_eq_false_iff_ne.mpr heq
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hqLe : floorMulDiv rLeg.toNat oi.toNat raw.toNat ≤ oi.toNat :=
      floorMulDiv_le_right hleMkt hrawPos
    have hqNat : (UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat)).toNat =
        floorMulDiv rLeg.toNat oi.toNat raw.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hqLe oi.toNat_lt)
    have hqU : UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat) ≤ oi :=
      UInt64.le_iff_toNat_le.mpr (by omega)
    have hmin : (if UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat) < oi
        then UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat) else oi) =
        UInt64.ofNat (floorMulDiv rLeg.toNat oi.toNat raw.toNat) := by
      split
      · rfl
      · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hqU
    rw [hmin]
    exact ⟨hqNat, hqU⟩

theorem sideCapVal_noAdl {oi rLeg : UInt64} (hmkt : rLeg ≤ oi) :
    sideCapVal oi oi rLeg = rLeg := by
  unfold sideCapVal
  simp only [beq_self_eq_true, ↓reduceIte]
  split
  · rfl
  · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hmkt

theorem sideRedVal_noAdl {oi rLeg qty : UInt64} (hle : qty ≤ rLeg) (hmkt : rLeg ≤ oi) :
    sideRedVal oi oi rLeg qty = qty := by
  unfold sideRedVal
  rw [sideCapVal_noAdl hmkt]
  by_cases he : qty = rLeg
  · subst he
    simp
  · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hle

theorem sideRedVal_full {oi raw rLeg : UInt64} :
    sideRedVal oi raw rLeg (sideCapVal oi raw rLeg) = rLeg := by
  unfold sideRedVal
  simp

theorem ceilMulDiv_qty_le_leg {oi raw rLeg qty : UInt64} (hoi : 0 < oi.toNat) (hadl : oi ≤ raw)
    (hmkt : rLeg ≤ raw) (hqCap : qty ≤ sideCapVal oi raw rLeg) :
    ceilMulDiv qty.toNat raw.toNat oi.toNat ≤ rLeg.toNat := by
  have hcap := (sideCapVal_toNat hoi hadl hmkt).1
  have hqLe : qty.toNat ≤ floorMulDiv rLeg.toNat oi.toNat raw.toNat :=
    hcap ▸ UInt64.le_iff_toNat_le.mp hqCap
  have hmul : qty.toNat * raw.toNat ≤ rLeg.toNat * oi.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right raw.toNat hqLe)
      (Nat.div_mul_le_self (rLeg.toNat * oi.toNat) raw.toNat)
  exact ceilMulDiv_le_of_mul_le hmul hoi

private theorem full_close_sub_le {oi raw rLeg : Nat} (h1 : oi ≤ raw) (h2 : rLeg ≤ raw)
    (h3 : raw ≤ rLeg + oi) :
    (rLeg + oi - raw) * raw ≤ rLeg * oi := by
  have hA : rLeg * raw + oi * raw = (rLeg + oi - raw) * raw + raw * raw := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel h3]
  have hB : raw * raw + rLeg * oi = rLeg * raw + oi * raw + (raw - rLeg) * (raw - oi) := by
    have hr1 : raw = rLeg + (raw - rLeg) := (Nat.add_sub_of_le h2).symm
    have hr2 : raw = oi + (raw - oi) := (Nat.add_sub_of_le h1).symm
    calc raw * raw + rLeg * oi
        = (rLeg + (raw - rLeg)) * (oi + (raw - oi)) + rLeg * oi := by rw [← hr1, ← hr2]
      _ = rLeg * oi + rLeg * (raw - oi) + (raw - rLeg) * oi +
            (raw - rLeg) * (raw - oi) + rLeg * oi := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
      _ = rLeg * (oi + (raw - oi)) + (rLeg + (raw - rLeg)) * oi + (raw - rLeg) * (raw - oi) := by
          rw [Nat.mul_add, Nat.add_mul]
          omega
      _ = rLeg * raw + oi * raw + (raw - rLeg) * (raw - oi) := by
          rw [← hr1, ← hr2, Nat.mul_comm raw oi]
  omega

private theorem partial_close_mul_le {oi raw qty : Nat} (h1 : oi ≤ raw) (h2 : qty ≤ oi) :
    qty * raw ≤ (qty + (raw - oi)) * oi := by
  have hA : raw = oi + (raw - oi) := (Nat.add_sub_of_le h1).symm
  have hB : oi = qty + (oi - qty) := (Nat.add_sub_of_le h2).symm
  calc qty * raw = qty * (oi + (raw - oi)) := by rw [← hA]
    _ = qty * oi + qty * (raw - oi) := Nat.mul_add qty oi (raw - oi)
    _ ≤ qty * oi + oi * (raw - oi) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _
    _ = (qty + (raw - oi)) * oi := by
        rw [Nat.add_mul, Nat.mul_comm oi (raw - oi)]

/-- Core post-ADL reduction properties: `0 < red ≤ rLeg ≤ raw` and `oi - qty ≤ raw - red` always! -/
theorem sideRedVal_props {oi raw rLeg qty : UInt64} (hoi : 0 < oi.toNat) (hadl : oi ≤ raw)
    (hmkt : rLeg ≤ raw) (hqPos : 0 < qty.toNat) (hqCap : qty ≤ sideCapVal oi raw rLeg) :
    let red := sideRedVal oi raw rLeg qty
    0 < red.toNat ∧ red ≤ rLeg ∧ red ≤ raw ∧ oi - qty ≤ raw - red := by
  have hrawPos : 0 < raw.toNat := Nat.lt_of_lt_of_le hoi (UInt64.le_iff_toNat_le.mp hadl)
  have hcap := sideCapVal_toNat hoi hadl hmkt
  have hqOi : qty ≤ oi := UInt64.le_trans hqCap hcap.2
  have hLegPos : 0 < rLeg.toNat := by
    by_cases hz : rLeg.toNat = 0
    · have hq0 : qty.toNat ≤ 0 := by
        have := UInt64.le_iff_toNat_le.mp hqCap
        rw [hcap.1, floorMulDiv, hz, Nat.zero_mul, Nat.zero_div] at this
        exact this
      omega
    · omega
  have hOiLeRaw : oi.toNat ≤ raw.toNat := UInt64.le_iff_toNat_le.mp hadl
  have hLegLeRaw : rLeg.toNat ≤ raw.toNat := UInt64.le_iff_toNat_le.mp hmkt
  have hqLeOi : qty.toNat ≤ oi.toNat := UInt64.le_iff_toNat_le.mp hqOi
  by_cases hFull : qty = sideCapVal oi raw rLeg
  · have hred : sideRedVal oi raw rLeg qty = rLeg := hFull ▸ sideRedVal_full
    dsimp only
    rw [hred]
    refine ⟨hLegPos, UInt64.le_refl _, hmkt, ?_⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hqOi, UInt64.toNat_sub_of_le _ _ hmkt]
    have hqVal : qty.toNat = floorMulDiv rLeg.toNat oi.toNat raw.toNat := hFull ▸ hcap.1
    by_cases hSum : rLeg.toNat + oi.toNat ≤ raw.toNat
    · omega
    · have hDiv := (Nat.le_div_iff_mul_le hrawPos).mpr (full_close_sub_le hOiLeRaw hLegLeRaw (by omega))
      unfold floorMulDiv at hqVal
      omega
  · by_cases hNoAdl : oi = raw
    · subst hNoAdl
      have hqLeL : qty ≤ rLeg := by
        rwa [sideCapVal_noAdl hmkt] at hqCap
      dsimp only
      rw [sideRedVal_noAdl hqLeL hmkt]
      exact ⟨hqPos, hqLeL, hqOi, UInt64.le_refl _⟩
    · have hCeilLe := ceilMulDiv_qty_le_leg hoi hadl hmkt hqCap
      have hCeilPos := ceilMulDiv_pos hqPos hrawPos hoi
      have hcNat : (UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat)).toNat =
          ceilMulDiv qty.toNat raw.toNat oi.toNat :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hCeilLe rLeg.toNat_lt)
      have hcNe0 : (UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat) == 0) = false :=
        beq_eq_false_iff_ne.mpr (fun e => by
          have := congrArg UInt64.toNat e
          rw [hcNat] at this
          simp at this
          omega)
      have hcLeL : UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat) ≤ rLeg :=
        UInt64.le_iff_toNat_le.mpr (by omega)
      have hred : sideRedVal oi raw rLeg qty =
          UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat) := by
        unfold sideRedVal
        rw [beq_eq_false_iff_ne.mpr hFull, beq_eq_false_iff_ne.mpr hNoAdl]
        simp only [Bool.false_eq_true, ↓reduceIte, hcNe0]
        split
        · rfl
        · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hcLeL
      dsimp only
      rw [hred]
      have hredLeRaw : UInt64.ofNat (ceilMulDiv qty.toNat raw.toNat oi.toNat) ≤ raw :=
        UInt64.le_trans hcLeL hmkt
      refine ⟨?_, hcLeL, hredLeRaw, ?_⟩
      · rw [hcNat]
        exact hCeilPos
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hqOi,
        UInt64.toNat_sub_of_le _ _ hredLeRaw, hcNat]
      have hBound := ceilMulDiv_le_of_mul_le (partial_close_mul_le hOiLeRaw hqLeOi) hoi
      omega

theorem reducedMktAdl_fields (M : Market) (LL LS : Leg) (qty redL redS : UInt64) :
    let M' := reducedMktAdl M LL LS qty redL redS
    M'.oiLong = M.oiLong - qty ∧ M'.oiShort = M.oiShort - qty ∧
    M'.rawBasisLong = M.rawBasisLong - redL ∧ M'.rawBasisShort = M.rawBasisShort - redS ∧
    M'.adlLong = deriveAdlVal (M.oiLong - qty) (M.rawBasisLong - redL) ∧
    M'.adlShort = deriveAdlVal (M.oiShort - qty) (M.rawBasisShort - redS) ∧
    M'.markPrice = M.markPrice ∧ M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧
    M'.lastOracleSlot = M.lastOracleSlot ∧ M'.minMm = M.minMm := by
  dsimp only [reducedMktAdl, debitedMkt, baseRedMktAdl]
  split
  all_goals split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem newMarginNat_debitedMkt_eq (M : Market) (L1 L2 L : Leg) (red1 red2 bps : UInt64) :
    newMarginNat L (debitedMkt M L1 red1) bps =
      newMarginNat L (debitedMkt (debitedMkt M L1 red1) L2 red2) bps := by
  unfold debitedMkt
  split
  all_goals split
  all_goals first | rfl | (unfold newMarginNat effNat marginAdlFloorNat adlDustNat
                           rfl)

end Percolator.Verify.TypedAdlReduceMath

#print axioms Percolator.Verify.TypedAdlReduceMath.sideCapVal_toNat
#print axioms Percolator.Verify.TypedAdlReduceMath.sideRedVal_props
#print axioms Percolator.Verify.TypedAdlReduceMath.reducedMktAdl_fields
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAdlReduceMath."
