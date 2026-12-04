/-
  Percolator.Verify.U4U6Compiled
  Direct Compiled-Code Verification Closing Three Re-check 7 Gaps:

    1. **Compiled U4 (`compiled_handleLiquidate_liqFee_exact_and_bounded`)**:
       Directly on `Program.handleLiquidate input s = .ok () s'` (`Program.lean:1866–1911`):
       - Extracts the exact post-refresh state `sRef`, `slotIdx`, `shortfall`, `freeCap`, `legLock`,
         `legMm`, `posPnl`, `availCap`, `eq`, `markP`, `adlSide`, `closeEff`, `notional`, `maxFee`,
         `liqFee`, `sPreFee`, and `sPostFee` (zero unconstrained existentials).
       - Proves `(a)` exact match `liqFee.toNat = liqFeeFormula maxFee.toNat legMm.toNat eq.toNat availCap.toNat shortfall.toNat`,
         `(b)` `liqFee.toNat ≤ maxFee.toNat ∧ liqFee.toNat ≤ availCap.toNat`,
         `(c)` exact split `feeFree + feeLock = liqFee` with `feeFree ≤ freeCap` and `feeLock ≤ legLock`,
         AND in `sPostFee` (right after lines 1897–1910) `fData + PflOff.capital` is debited by `feeFree`,
         `lp + LegOff.lockedMm` by `feeLock`, `dData + DexOff.totalCapital` by `liqFee`,
         `dData + DexOff.vaultBalance` by `liqFee`, while EVERY other leg's `lockedMm`
         (`otherSlot ≠ slotIdx`) is bit-identical!

    2. **Compiled U6 (`compiled_handleLiquidate_mode0_adl_proRata_bounded`)**:
       Directly on `Program.handleLiquidate input s = .ok () s'` with `mode = 0` (`Program.lean:1950–1987`):
       - Extracts the exact `eff`, `oiL'`, `oiS'`, `rL'`, `rS'`, `adlL'`, `adlS'` written to `mData`
         and proves all 6 persist bit-for-bit in the FINAL state `s'`.
       - Proves `oiL' ≤ rL'` and `oiS' ≤ rS'`,
       - Applies `T10.compiled_deriveAdlU64_rounds_down` to prove:
           `rL' > 0 → adlL'.toNat * rL'.toNat ≤ ADL_ONE.toNat * oiL'.toNat` and
           `rS' > 0 → adlS'.toNat * rS'.toNat ≤ ADL_ONE.toNat * oiS'.toNat`,
       - Proves for ANY list of surviving opposite-side legs `legRaws` (`listSum legRaws ≤ rOpp'`),
         total surviving effective OI is `≤ oiOpp'`, AND directly instantiates
         `LeanSVM.Verify.proRata_adl_sum_le_shortfall` with the compiled `adlOpp'`!

    3. **Compiled M4 Multi-Step Trace (`EwmaFillTrace`, `compiled_updatePremiumEwma_trace_drift_bounded`)**:
       Defines an inductive multi-fill trace `EwmaFillTrace` whose steps execute the ACTUAL compiled
       `Program.updatePremiumEwma`, and proves by induction on that compiled trace:
       - Total absolute drift `|prem_N - prem_0| ≤ N * ewmaMaxStep maxMoveBps`,
       - If every fill paid `fee ≥ minFee`, `|prem_N - prem_0| * minFee ≤ totalFees * ewmaMaxStep maxMoveBps`!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.UserLpInvariants

namespace Percolator.Verify.U4U6Compiled

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open Percolator
open Percolator.Program
open Percolator.UserSecurity hiding Pubkey inSpan memEqRange SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF spansDisjoint u64_add_toNat_noWrap STACK_MEM_HI ACC_MEM_LO readPubkey
open Percolator.Verify
open Percolator.Verify.UserLpInvariants

/-! ===========================================================================
    SECTION 1: SHARED ARITHMETIC, ADL, AND MEMORY-FRAME HELPERS
    =========================================================================== -/

private theorem u64_shr2_toNat (x : UInt64) : (x >>> 2).toNat = x.toNat / 4 := by
  rw [UInt64.toNat_shiftRight]
  have h2 : (2 : UInt64).toNat % 64 = 2 := by decide
  rw [h2, Nat.shiftRight_eq_div_pow]

private theorem ite_true_exec {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : p) (h : (if p then a else b) s = r) : a s = r := by
  rw [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h; exact h

private theorem ite_false_exec {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : ¬ p) (h : (if p then a else b) s = r) : b s = r := by
  rw [ite_eq_right_iff.mpr (fun ht => absurd ht hp)] at h; exact h

private theorem spansDisjoint_not_in {b1 l1 b2 l2 a : UInt64}
    (hd : UserSecurity.spansDisjoint b1 l1 b2 l2) (h1 : UserSecurity.inSpan b1 l1 a) :
    ¬ UserSecurity.inSpan b2 l2 a := by
  intro h2; unfold UserSecurity.inSpan at h1 h2; rcases hd with h | h <;> omega

private theorem legPtrAt_toNat {fData sl : UInt64}
    (hPHi : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSl : sl.toNat < MAX_LEGS.toNat) :
    (legPtrAt fData sl).toNat = fData.toNat + 144 + sl.toNat * 104 := by
  unfold legPtrAt
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hm : (sl * PflOff.legStride).toNat = sl.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have ha1 := UserSecurity.u64_add_toNat_noWrap fData PflOff.headerSize (by omega)
  have ha2 := UserSecurity.u64_add_toNat_noWrap (fData + PflOff.headerSize) (sl * PflOff.legStride) (by omega)
  omega

/-- Exact equivalence between the compiled liquidation-fee computation (`Program.lean:1877–1884`)
    and `UserLpInvariants.liqFeeFormula`, plus bounds and `feeFree + feeLock = liqFee` split. -/
private theorem liqFee_formula_and_split
    (maxFee legMm eq freeCap legLock availCap shortfall : UInt64)
    (hAvN : availCap.toNat = freeCap.toNat + legLock.toNat) :
    let deficit := if legMm > eq then legMm - eq else 0
    let feeFloor := maxFee >>> 2
    let targetFee :=
      if shortfall > 0 then maxFee
      else
        let g := if deficit > feeFloor then deficit else feeFloor
        if g < maxFee then g else maxFee
    let liqFee := if targetFee < availCap then targetFee else availCap
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    liqFee.toNat = liqFeeFormula maxFee.toNat legMm.toNat eq.toNat availCap.toNat shortfall.toNat ∧
    liqFee.toNat ≤ maxFee.toNat ∧
    liqFee.toNat ≤ availCap.toNat ∧
    feeFree + feeLock = liqFee ∧
    feeFree.toNat + feeLock.toNat = liqFee.toNat ∧
    feeFree.toNat ≤ freeCap.toNat ∧
    feeLock.toNat ≤ legLock.toNat := by
  intro deficit feeFloor targetFee liqFee feeFree feeLock
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hDef : deficit.toNat = legMm.toNat - eq.toNat := by
    dsimp only [deficit]; by_cases hgt : legMm > eq
    · simp only [hgt, ↓reduceIte]
      exact UserSecurity.u64_sub_toNat_noWrap' legMm eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hgt))
    · simp only [hgt, ↓reduceIte]
      have hle : legMm.toNat ≤ eq.toNat := Nat.le_of_not_lt (fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h))
      omega
  have hFloor : feeFloor.toNat = maxFee.toNat / 4 := u64_shr2_toNat maxFee
  have hg : (if deficit > feeFloor then deficit else feeFloor).toNat =
      max (legMm.toNat - eq.toNat) (maxFee.toNat / 4) := by
    by_cases hgt : deficit > feeFloor
    · simp only [hgt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hgt
      rw [hDef, hFloor] at this; rw [hDef]; omega
    · simp only [hgt, ↓reduceIte]
      have : deficit.toNat ≤ feeFloor.toNat := Nat.le_of_not_lt (fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h))
      rw [hDef, hFloor] at this; rw [hFloor]; omega
  have hTgt : targetFee.toNat =
      (if 0 < shortfall.toNat then maxFee.toNat
       else min maxFee.toNat (max (legMm.toNat - eq.toNat) (maxFee.toNat / 4))) := by
    dsimp only [targetFee]; by_cases hsf : shortfall > 0
    · have hsfN : 0 < shortfall.toNat := UInt64.lt_iff_toNat_lt.mp hsf; simp only [hsf, hsfN, ↓reduceIte]
    · have hsfN : ¬ (0 < shortfall.toNat) := fun h => hsf (UInt64.lt_iff_toNat_lt.mpr h)
      simp only [hsf, hsfN, ↓reduceIte]
      by_cases hlt : (if deficit > feeFloor then deficit else feeFloor) < maxFee
      · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; rw [hg] at this ⊢; omega
      · simp only [hlt, ↓reduceIte]
        have : maxFee.toNat ≤ (if deficit > feeFloor then deficit else feeFloor).toNat :=
          Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
        rw [hg] at this; omega
  have hLiq : liqFee.toNat = liqFeeFormula maxFee.toNat legMm.toNat eq.toNat availCap.toNat shortfall.toNat := by
    unfold liqFeeFormula; dsimp only [liqFee]; by_cases hlt : targetFee < availCap
    · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; rw [hTgt] at this ⊢; omega
    · simp only [hlt, ↓reduceIte]
      have : availCap.toNat ≤ targetFee.toNat := Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
      rw [hTgt] at this; omega
  have hLeMax : liqFee.toNat ≤ maxFee.toNat := by rw [hLiq]; unfold liqFeeFormula; dsimp only; split <;> omega
  have hLeAv : liqFee.toNat ≤ availCap.toNat := by rw [hLiq]; unfold liqFeeFormula; exact Nat.min_le_right _ _
  have hFfLeLiq : feeFree.toNat ≤ liqFee.toNat := by
    dsimp only [feeFree]; by_cases hlt : liqFee < freeCap
    · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hlt, ↓reduceIte]; exact Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
  have hFfLeFc : feeFree.toNat ≤ freeCap.toNat := by
    dsimp only [feeFree]; by_cases hlt : liqFee < freeCap
    · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
    · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
  have hFlN : feeLock.toNat = liqFee.toNat - feeFree.toNat :=
    UserSecurity.u64_sub_toNat_noWrap' liqFee feeFree hFfLeLiq
  have hSumN : feeFree.toNat + feeLock.toNat = liqFee.toNat := by omega
  have hSumU : feeFree + feeLock = liqFee := by
    apply UserSecurity.u64_eq_of_toNat
    rw [UserSecurity.u64_add_toNat_noWrap feeFree feeLock (by have := liqFee.toNat_lt; omega), hSumN]
  have hFlLeLk : feeLock.toNat ≤ legLock.toNat := by
    rw [hFlN]; dsimp only [feeFree]
    by_cases hlt : liqFee < freeCap
    · have := UInt64.lt_iff_toNat_lt.mp hlt; simp only [hlt, ↓reduceIte]; omega
    · have : freeCap.toNat ≤ liqFee.toNat := Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
      simp only [hlt, ↓reduceIte]; omega
  exact ⟨hLiq, hLeMax, hLeAv, hSumU, hSumN, hFfLeFc, hFlLeLk⟩

/-- Compiled `Program.deriveAdlU64` rounds strictly down whenever `oi ≤ rawBasis` and `rawBasis > 0`,
    directly invoking `T10.compiled_deriveAdlU64_rounds_down` for the `oi < rawBasis` case. -/
private theorem deriveAdlU64_rounds_down_of_le {oi rawBasis adl : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (hLe : oi.toNat ≤ rawBasis.toNat) (hPos : 0 < rawBasis.toNat)
    (hOk : deriveAdlU64 oi rawBasis s = .ok adl s') :
    adl.toNat * rawBasis.toNat ≤ ADL_ONE.toNat * oi.toNat := by
  by_cases hlt : oi.toNat < rawBasis.toNat
  · exact (T10.compiled_deriveAdlU64_rounds_down oi rawBasis adl s s' hSp hlt hOk).2
  · have hEq : oi = rawBasis := UserSecurity.u64_eq_of_toNat (by omega)
    subst hEq; unfold deriveAdlU64 at hOk
    have hCond : (oi == 0 || decide (oi ≥ oi)) = true := by simp
    simp only [hCond, ↓reduceIte] at hOk
    obtain ⟨rfl, _⟩ := (pure_ok_iff ADL_ONE adl s s').mp hOk
    exact Nat.le_refl _

/-- For ANY list of surviving leg raw-basis quantities `legRaws` (`listSum legRaws ≤ rawTot`),
    the sum of floored effective quantities `⌊r * adl / ADL_ONE⌋` is `≤ oiTot` whenever
    `adl * rawTot ≤ ADL_ONE * oiTot`. -/
private theorem proRata_surviving_effective_le_oi
    (legRaws : List Nat) (adl oiTot rawTot : Nat)
    (hAdl : adl * rawTot ≤ ADL_ONE.toNat * oiTot) (hSum : listSum legRaws ≤ rawTot) :
    listSum (legRaws.map (fun r => mulDivNat r adl ADL_ONE.toNat)) ≤ oiTot := by
  have hPos : 0 < ADL_ONE.toNat := by decide
  suffices hMul : listSum (legRaws.map (fun r => mulDivNat r adl ADL_ONE.toNat)) * ADL_ONE.toNat ≤
      listSum legRaws * adl by
    have hBound : listSum legRaws * adl ≤ oiTot * ADL_ONE.toNat := by
      calc listSum legRaws * adl ≤ rawTot * adl := Nat.mul_le_mul_right adl hSum
        _ = adl * rawTot := Nat.mul_comm rawTot adl
        _ ≤ ADL_ONE.toNat * oiTot := hAdl
        _ = oiTot * ADL_ONE.toNat := Nat.mul_comm ADL_ONE.toNat oiTot
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hMul hBound) hPos
  clear hAdl hSum
  induction legRaws with
  | nil => simp [listSum]
  | cons r rest ih =>
    simp only [List.map_cons, listSum, Nat.add_mul]
    exact Nat.add_le_add (mulDivNat_mul_le r adl ADL_ONE.toNat) ih

private theorem computeMarginWithFloor_ok_drop16 {eff markP bps fl q : UInt64} {s s' : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (h : computeMarginWithFloor eff markP bps fl s = .ok q s') :
    UserSecurity.AccMemUnchanged s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
  unfold computeMarginWithFloor at h; split at h
  · cases h; exact ⟨UserSecurity.AccMemUnchanged.refl _, by omega⟩
  · obtain ⟨_, sa, ha, ka⟩ := UserSecurity.bind_ok_elim h; cases ka
    unfold computeMarginReq at ha; split at ha
    · cases ha; exact ⟨UserSecurity.AccMemUnchanged.refl _, by omega⟩
    · obtain ⟨_, sb, hb, kb⟩ := UserSecurity.bind_ok_elim ha
      have ⟨hUb, _, _⟩ := UserSecurity.mulDiv64Ceil_ok_accUnchanged (by omega) hSpHi hb
      have hspb := UserSecurity.mulDiv64Ceil_stack_drop (by omega) hb
      have ⟨hUc, _, _⟩ := UserSecurity.mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hUb.stackLe hSpHi) kb
      have hspc := UserSecurity.mulDiv64Ceil_stack_drop (by omega) kb
      exact ⟨hUb.trans hUc, by omega⟩

/-- `Program.syncLegMargins` never writes outside `[pData, pData + PflOff.size)` above `ACC_MEM_LO`. -/
private theorem syncLegMargins_preserves_outside_pfl
    {mData pData slotIdx curSlot : UInt64} {s s' : SvmState}
    (hPHi : pData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (h : syncLegMargins mData pData slotIdx curSlot s = .ok () s') :
    ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ UserSecurity.inSpan pData PflOff.size a → s'.mem a = s.mem a := by
  have hLegBase := legPtrAt_toNat hPHi hIdx
  have hM : MAX_LEGS.toNat = 8 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hZ : PflOff.size.toNat = 976 := rfl
  have hPflU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      ∀ (st : SvmState) (v a : UInt64), ¬ UserSecurity.inSpan pData PflOff.size a →
        (st.writeU64 (pData + off) v).mem a = st.mem a := fun off hoff st v a hna =>
    UserSecurity.mem_writeU64_of_not_inSpan_base hPHi hoff hna
  have hLegU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.legStride.toNat →
      ∀ (st : SvmState) (v a : UInt64), ¬ UserSecurity.inSpan pData PflOff.size a →
        (st.writeU64 (legPtrAt pData slotIdx + off) v).mem a = st.mem a := fun off hoff st v a hna => by
    have hadd := UserSecurity.u64_add_toNat_noWrap (legPtrAt pData slotIdx) off (by omega)
    exact UserSecurity.mem_writeU64_outside_pure st _ a v (by omega) (fun ⟨h1, h2⟩ => hna ⟨by omega, by omega⟩)
  have hLegU8 : ∀ off : UInt64, off.toNat < PflOff.legStride.toNat →
      ∀ (st : SvmState) (v : UInt8) (a : UInt64), ¬ UserSecurity.inSpan pData PflOff.size a →
        (st.writeU8 (legPtrAt pData slotIdx + off) v).mem a = st.mem a := fun off hoff st v a hna => by
    have hadd := UserSecurity.u64_add_toNat_noWrap (legPtrAt pData slotIdx) off (by omega)
    exact UserSecurity.mem_writeU8_other st _ a v (fun heq => hna ⟨by rw [heq]; omega, by rw [heq]; omega⟩)
  unfold syncLegMargins at h
  obtain ⟨_, _, h1, k1⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k1
  obtain ⟨_, _, h2, k2⟩ := UserSecurity.bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure h2).2] at k2
  obtain ⟨_, s3, h3, k3⟩ := UserSecurity.bind_ok_elim k2
  have ⟨hU3, hsp3⟩ := UserSecurity.legEffectiveQty_ok_accUnchanged (by omega) hSpHi h3
  obtain ⟨_, _, h4, k4⟩ := UserSecurity.bind_ok_elim k3; rw [(UserSecurity.loadU64_ok_pure h4).2] at k4
  obtain ⟨_, _, h5, k5⟩ := UserSecurity.bind_ok_elim k4; rw [(UserSecurity.loadU64_ok_pure h5).2] at k5
  obtain ⟨_, _, h6, k6⟩ := UserSecurity.bind_ok_elim k5; rw [(UserSecurity.loadU64_ok_pure h6).2] at k6
  obtain ⟨nMm, s7, h7, k7⟩ := UserSecurity.bind_ok_elim k6
  have ⟨hU7, hsp7⟩ := computeMarginWithFloor_ok_drop16 (by omega) (Nat.le_trans hU3.stackLe hSpHi) h7
  obtain ⟨_, _, h8, k8⟩ := UserSecurity.bind_ok_elim k7; rw [(UserSecurity.loadU64_ok_pure h8).2] at k8
  obtain ⟨_, s9, h9, k9⟩ := UserSecurity.bind_ok_elim k8
  have ⟨hU9, _⟩ := computeMarginWithFloor_ok_drop16 (by omega) (Nat.le_trans (hU3.trans hU7).stackLe hSpHi) h9
  have hU09 := (hU3.trans hU7).trans hU9
  obtain ⟨_, _, h10, k10⟩ := UserSecurity.bind_ok_elim k9; rw [(UserSecurity.loadU64_ok_pure h10).2] at k10
  obtain ⟨_, _, h11, k11⟩ := UserSecurity.bind_ok_elim k10; rw [(UserSecurity.loadU64_ok_pure h11).2] at k11
  obtain ⟨_, _, h12, k12⟩ := UserSecurity.bind_ok_elim k11; rw [(UserSecurity.checkedAdd64_ok_pure h12).2.2.2] at k12
  obtain ⟨_, _, h13, k13⟩ := UserSecurity.bind_ok_elim k12; rw [(UserSecurity.checkedAdd64_ok_pure h13).2.2.2] at k13
  obtain ⟨_, s14, h14, k14⟩ := UserSecurity.bind_ok_elim k13; have hs14 := UserSecurity.storeU64_ok_pure h14
  obtain ⟨_, s15, h15, k15⟩ := UserSecurity.bind_ok_elim k14; have hs15 := UserSecurity.storeU64_ok_pure h15
  obtain ⟨_, s16, h16, k16⟩ := UserSecurity.bind_ok_elim k15; have hs16 := UserSecurity.storeU64_ok_pure h16
  obtain ⟨_, s17, h17, k17⟩ := UserSecurity.bind_ok_elim k16; have hs17 := UserSecurity.storeU64_ok_pure h17
  obtain ⟨_, s18, h18, k18⟩ := UserSecurity.bind_ok_elim k17; have hs18 := UserSecurity.storeU64_ok_pure h18
  obtain ⟨_, s19, h19, k19⟩ := UserSecurity.bind_ok_elim k18; have hs19 := UserSecurity.storeU8_ok_pure h19
  obtain ⟨_, _, h20, k20⟩ := UserSecurity.bind_ok_elim k19; rw [(UserSecurity.loadU64_ok_pure h20).2] at k20
  obtain ⟨_, s21, h21, k21⟩ := UserSecurity.bind_ok_elim k20; have hs21 := UserSecurity.storeU8_ok_pure h21
  obtain ⟨oldLock, _, h22, k22⟩ := UserSecurity.bind_ok_elim k21; rw [(UserSecurity.loadU64_ok_pure h22).2] at k22
  have hS21Out : ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ UserSecurity.inSpan pData PflOff.size a → s21.mem a = s.mem a := fun a ha hna => by
    rw [hs21, hLegU8 LegOff.postOracle (by decide) _ _ a hna,
        hs19, hLegU8 LegOff.bankruptMark (by decide) _ _ a hna,
        hs18, hLegU64 LegOff.lastRefreshSlot (by decide) _ _ a hna,
        hs17, hLegU64 LegOff.cachedIm (by decide) _ _ a hna,
        hs16, hLegU64 LegOff.cachedMm (by decide) _ _ a hna,
        hs15, hPflU64 PflOff.totalIm (by decide) _ _ a hna,
        hs14, hPflU64 PflOff.totalMm (by decide) _ _ a hna, hU09.memAbove a ha]
  intro a ha hna
  by_cases hGt1 : oldLock > nMm
  · replace k22 := ite_true_exec hGt1 k22
    obtain ⟨_, t1, ht1, kt1⟩ := UserSecurity.bind_ok_elim k22; have hst1 := UserSecurity.storeU64_ok_pure ht1
    obtain ⟨_, t2, ht2, kt2⟩ := UserSecurity.bind_ok_elim kt1; have hst2 := (UserSecurity.subU64At_ok_pure ht2).2
    have hst3 := (UserSecurity.addU64At_ok_pure kt2).2
    rw [hst3, hPflU64 PflOff.capital (by decide) _ _ a hna,
        hst2, hPflU64 PflOff.totalLockedMm (by decide) _ _ a hna,
        hst1, hLegU64 LegOff.lockedMm (by decide) _ _ a hna, hS21Out a ha hna]
  · replace k22 := ite_false_exec hGt1 k22
    by_cases hGt2 : nMm > oldLock
    · replace k22 := ite_true_exec hGt2 k22
      obtain ⟨freeCap, _, ht1, kt1⟩ := UserSecurity.bind_ok_elim k22; rw [(UserSecurity.loadU64_ok_pure ht1).2] at kt1
      by_cases htu : (if nMm - oldLock < freeCap then nMm - oldLock else freeCap) > 0
      · replace kt1 := ite_true_exec htu kt1
        obtain ⟨_, t2, ht2, kt2⟩ := UserSecurity.bind_ok_elim kt1; have hst2 := UserSecurity.storeU64_ok_pure ht2
        obtain ⟨_, t3, ht3, kt3⟩ := UserSecurity.bind_ok_elim kt2; have hst3 := (UserSecurity.addU64At_ok_pure ht3).2
        have hst4 := UserSecurity.storeU64_ok_pure kt3
        rw [hst4, hLegU64 LegOff.lockedMm (by decide) _ _ a hna,
            hst3, hPflU64 PflOff.totalLockedMm (by decide) _ _ a hna,
            hst2, hPflU64 PflOff.capital (by decide) _ _ a hna, hS21Out a ha hna]
      · replace kt1 := ite_false_exec htu kt1; cases kt1; exact hS21Out a ha hna
    · replace k22 := ite_false_exec hGt2 k22; cases k22; exact hS21Out a ha hna

/-- `Program.freeLegIfEmpty` never writes outside `[pData, pData + PflOff.size)`. -/
private theorem freeLegIfEmpty_preserves_outside_pfl
    {pData slotIdx : UInt64} {s s' : SvmState}
    (hPHi : pData.toNat + PflOff.size.toNat < 2 ^ 64) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (h : freeLegIfEmpty pData slotIdx s = .ok () s') :
    ∀ a : UInt64, ¬ UserSecurity.inSpan pData PflOff.size a → s'.mem a = s.mem a := by
  unfold freeLegIfEmpty at h
  obtain ⟨act, _, h1, k1⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.loadU8_ok_pure h1).2] at k1
  by_cases hAct : (act != 0) = true
  · simp only [hAct, ↓reduceIte] at k1
    obtain ⟨side, _, h2, k2⟩ := UserSecurity.bind_ok_elim k1; rw [(UserSecurity.loadU8_ok_pure h2).2] at k2
    obtain ⟨rawB, _, h3, k3⟩ := UserSecurity.bind_ok_elim k2; rw [(UserSecurity.loadU64_ok_pure h3).2] at k3
    obtain ⟨pnl, _, h4, k4⟩ := UserSecurity.bind_ok_elim k3; rw [(UserSecurity.loadU64_ok_pure h4).2] at k4
    obtain ⟨lock, _, h5, k5⟩ := UserSecurity.bind_ok_elim k4; rw [(UserSecurity.loadU64_ok_pure h5).2] at k5
    by_cases hFl : (side == SIDE_FLAT && rawB == 0 && pnl == 0 && lock == 0) = true
    · simp only [hFl, ↓reduceIte] at k5
      obtain ⟨_, s6, h6, k6⟩ := UserSecurity.bind_ok_elim k5
      obtain ⟨_, _, h7, k7⟩ := UserSecurity.bind_ok_elim k6; rw [(UserSecurity.loadU8_ok_pure h7).2] at k7
      have hs8 := UserSecurity.storeU8_ok_pure k7
      have hLegBase := legPtrAt_toNat hPHi hIdx
      have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
      have hW : (PflOff.legStride >>> 3).toNat = 13 := by decide
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hZOk := UserSecurity.zeroWordsLoop_ok_pure (by omega) h6
      have hLC := UserSecurity.u64_add_toNat_noWrap pData PflOff.legCount (by have : PflOff.legCount.toNat = 4 := rfl; omega)
      have h4 : PflOff.legCount.toNat = 4 := rfl
      intro a hna
      rw [hs8, UserSecurity.mem_writeU8_other s6 _ a _ (fun heq => hna ⟨by rw [heq]; omega, by rw [heq]; omega⟩),
          hZOk.2.2.2.1 a (fun ⟨h1', h2'⟩ => hna ⟨by omega, by omega⟩)]
    · simp only [hFl, Bool.false_eq_true, ↓reduceIte] at k5; cases k5; intro _ _; rfl
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at k1; cases k1; intro _ _; rfl

/-! ===========================================================================
    SECTION 2: SHARED COMPILED `Program.handleLiquidate` PREFIX PEELER
    =========================================================================== -/

/-- Exact compiled liquidation-fee debit + SPL payout block (`Program.handleLiquidate`, lines 1897–1910). -/
def liqFeeDebitBlock (dex pfl liqTok mint vaultPda tokProg : AccountView)
    (slotIdx freeCap legLock liqFee : UInt64) : SolanaM Unit := do
  let dData := AccountView.dataPtr dex
  let fData := AccountView.dataPtr pfl
  let lp := legPtrAt fData slotIdx
  if liqFee > 0 then
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    if feeFree > 0 then
      storeU64 fData PflOff.capital (freeCap - feeFree)
    if feeLock > 0 then
      storeU64 lp LegOff.lockedMm (legLock - feeLock)
      subU64At fData PflOff.totalLockedMm feeLock
    subU64At dData DexOff.totalCapital liqFee
    subU64At dData DexOff.vaultBalance liqFee
    let dec  ← loadU8 dData DexOff.decimals
    let bump ← loadU8 dData DexOff.vaultBump
    tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump

/-- Exact compiled `mode = 0` ADL + victim-leg tail (`Program.handleLiquidate`, lines 1950–1987).
    Structured with the exact same top-level victim-tail join point as `Program.handleLiquidate`'s
    `if mode == 1 then ... else ...` so definitional matching is instant. -/
def liqMode0Tail (mkt pfl : AccountView)
    (slotIdx mid rawClose remRaw liqFee shortfall curSlot : UInt64) (side : UInt8) : SolanaM Unit :=
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  let lp := legPtrAt fData slotIdx
  have __do_jp : Unit → SolanaM Unit := fun _ => do
    storeU64 lp LegOff.rawBasis remRaw
    if remRaw == 0 then
      storeU8 lp LegOff.side SIDE_FLAT
      subU64At mData MktOff.activeLegs 1
    syncLegMargins mData fData slotIdx curSlot
    freeLegIfEmpty fData slotIdx
    log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall
  do
    let oiL ← loadU64 mData MktOff.oiLong
    let oiS ← loadU64 mData MktOff.oiShort
    let rL  ← loadU64 mData MktOff.rawBasisLong
    let rS  ← loadU64 mData MktOff.rawBasisShort
    let minOi := if oiL < oiS then oiL else oiS
    let oiSide  := if side == SIDE_LONG then oiL else oiS
    let rawSide := if side == SIDE_LONG then rL  else rS
    let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
    let mut eff := if effProp < minOi then effProp else minOi
    let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
    let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
    if eff < minOi then
      let remOi := minOi - eff
      if (rL' > 0 && (← deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← deriveAdlU64 remOi rS') == 0) then
        eff := minOi
    let oiL' := oiL - eff
    let oiS' := oiS - eff
    SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
    storeU64 mData MktOff.oiLong oiL'
    storeU64 mData MktOff.oiShort oiS'
    storeU64 mData MktOff.rawBasisLong rL'
    storeU64 mData MktOff.rawBasisShort rS'
    storeU64 mData MktOff.adlLong  (← deriveAdlU64 oiL' rL')
    storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
    if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then
      let __r ← storeU8 mData MktOff.deficitMode 0
      __do_jp __r
    else
      __do_jp ()

/-- Shared post-refresh existential payload extracted from `Program.handleLiquidate`. -/
private abbrev LiqFeePayload (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
    (mode side : UInt8) (mid slotIdx rawClose remRaw shortfall freeCap legLock legMm posPnl : UInt64)
    (s sRef s' : SvmState) : Prop :=
  ∃ (availCap eq markP adlSide closeEff notional maxFee liqFee : UInt64) (sPreFee sPostFee : SvmState),
    availCap = freeCap + legLock ∧ availCap.toNat = freeCap.toNat + legLock.toNat ∧
    eq = availCap + posPnl ∧ eq.toNat = availCap.toNat + posPnl.toNat ∧
    liqFee = (let deficit := if legMm > eq then legMm - eq else 0
              let feeFloor := maxFee >>> 2
              let targetFee := if shortfall > 0 then maxFee
                else let g := if deficit > feeFloor then deficit else feeFloor
                     if g < maxFee then g else maxFee
              if targetFee < availCap then targetFee else availCap) ∧
    liqFeeDebitBlock dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sPostFee ∧
    (mode = 0 → liqMode0Tail mkt pfl slotIdx mid rawClose remRaw liqFee shortfall s.slot side sPostFee = .ok () s') ∧
    (UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
      UserSecurity.KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s sRef ∧
      UserSecurity.AccMemUnchanged sRef sPreFee ∧
      2000 ≤ sPreFee.stackSp.toNat ∧
      sPreFee.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat ∧
      markP = sRef.readU64 (AccountView.dataPtr mkt + MktOff.markPrice) ∧
      adlSide = sRef.readU64 (AccountView.dataPtr mkt + (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)) ∧
      closeEff.toNat = (rawClose.toNat * adlSide.toNat) / ADL_ONE.toNat ∧
      notional.toNat = (closeEff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ∧
      maxFee.toNat = (notional.toNat * (sRef.readU64 (AccountView.dataPtr mkt + MktOff.liqFeeBps)).toNat) / BPS_DEN.toNat)

private theorem bind_step_eq {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {b : β} {s s1 s2 : SvmState}
    (h1 : m s = .ok a s1) (h2 : f a s1 = .ok b s2) : (m >>= f) s = .ok b s2 := by
  change (match m s with | .ok x s' => f x s' | .err e s' => .err e s') = .ok b s2
  rw [h1]; exact h2

/-- Helper factoring the inline `if liqFee > 0 then ...` + `cont` join point into
    `liqFeeDebitBlock ... sPreFee = .ok () sPostFee` and `cont sPostFee = .ok () s'`. -/
private theorem peel_liqFee_inline {dex pfl liqTok mint vaultPda tokProg : AccountView}
    {slotIdx freeCap legLock liqFee : UInt64} {cont : SolanaM Unit} {sPreFee s' : SvmState}
    (h : (do
      if liqFee > 0 then
        let feeFree := if liqFee < freeCap then liqFee else freeCap
        let feeLock := liqFee - feeFree
        if feeFree > 0 then storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree)
        if feeLock > 0 then
          storeU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
          subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
        subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
        subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
        let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump
      cont) sPreFee = .ok () s') :
    ∃ sPostFee,
      liqFeeDebitBlock dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sPostFee ∧
      cont sPostFee = .ok () s' := by
  have hDexTail : ∀ {p2 : SvmState},
      (do
        subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
        subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
        let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump
        cont) p2 = .ok () s' →
      ∃ sPostFee,
        (do
          subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
          subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
          let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) p2 = .ok () sPostFee ∧
        cont sPostFee = .ok () s' := by
    intro p2 hR
    obtain ⟨_, q1, hq1, kq1⟩ := UserSecurity.bind_ok_elim hR
    obtain ⟨_, q2, hq2, kq2⟩ := UserSecurity.bind_ok_elim kq1
    obtain ⟨dec, q3, hq3, kq3⟩ := UserSecurity.bind_ok_elim kq2
    obtain ⟨bump, q4, hq4, kq4⟩ := UserSecurity.bind_ok_elim kq3
    obtain ⟨_, sPostFee, hTok, hC⟩ := UserSecurity.bind_ok_elim kq4
    exact ⟨sPostFee, bind_step_eq hq1 (bind_step_eq hq2 (bind_step_eq hq3 (bind_step_eq hq4 hTok))), hC⟩
  by_cases hPos : liqFee > 0
  · replace h := ite_true_exec hPos h
    by_cases hff : (if liqFee < freeCap then liqFee else freeCap) > 0
    · replace h := ite_true_exec hff h
      obtain ⟨_, p1, hp1, kp1⟩ := UserSecurity.bind_ok_elim h
      by_cases hfl : (liqFee - if liqFee < freeCap then liqFee else freeCap) > 0
      · replace kp1 := ite_true_exec hfl kp1
        obtain ⟨_, pa, hpa, kpa⟩ := UserSecurity.bind_ok_elim kp1
        obtain ⟨_, p2, hp2, kp2⟩ := UserSecurity.bind_ok_elim kpa
        obtain ⟨sPostFee, hDT, hC⟩ := hDexTail kp2
        refine ⟨sPostFee, ?_, hC⟩
        unfold liqFeeDebitBlock; simp only [hPos, hff, hfl, ↓reduceIte]
        exact bind_step_eq hp1 (bind_step_eq hpa (bind_step_eq hp2 hDT))
      · replace kp1 := ite_false_exec hfl kp1
        obtain ⟨sPostFee, hDT, hC⟩ := hDexTail kp1
        refine ⟨sPostFee, ?_, hC⟩
        unfold liqFeeDebitBlock; simp only [hPos, hff, hfl, ↓reduceIte]
        exact bind_step_eq hp1 hDT
    · replace h := ite_false_exec hff h
      by_cases hfl : (liqFee - if liqFee < freeCap then liqFee else freeCap) > 0
      · replace h := ite_true_exec hfl h
        obtain ⟨_, pa, hpa, kpa⟩ := UserSecurity.bind_ok_elim h
        obtain ⟨_, p2, hp2, kp2⟩ := UserSecurity.bind_ok_elim kpa
        obtain ⟨sPostFee, hDT, hC⟩ := hDexTail kp2
        refine ⟨sPostFee, ?_, hC⟩
        unfold liqFeeDebitBlock; simp only [hPos, hff, hfl, ↓reduceIte]
        exact bind_step_eq hpa (bind_step_eq hp2 hDT)
      · replace h := ite_false_exec hfl h
        obtain ⟨sPostFee, hDT, hC⟩ := hDexTail h
        refine ⟨sPostFee, ?_, hC⟩
        unfold liqFeeDebitBlock; simp only [hPos, hff, hfl, ↓reduceIte]
        exact hDT
  · replace h := ite_false_exec hPos h
    exact ⟨sPreFee, by unfold liqFeeDebitBlock; simp only [hPos, ↓reduceIte, Pure.pure, SolanaM.pure], h⟩

/-- Helper factoring the inline `let (trailStart, trailCnt) ← if mode == 1 then ... else ...`
    join point (`Program.handleLiquidate`, lines 1847–1857) without touching the continuation `jp`. -/
private theorem peel_trail_if {tokProg : AccountView} {mode : UInt8} {n : UInt64}
    {jp : (Ptr × UInt64) → SolanaM Unit} {b16 s' : SvmState}
    (h : (if (mode == 1) = true then do
            SolanaM.require (n >= 9) Err.notEnoughAccountKeys
            let lpTmp ← AccountView.nextCursor tokProg
            let loTmp ← AccountView.nextCursor lpTmp
            let tc : UInt64 := if n > 9 then n - 9 else 0
            let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
            let x ← pure (ts, tc)
            jp x
          else do
            let tc : UInt64 := if n > 7 then n - 7 else 0
            let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
            let x ← pure (ts, tc)
            jp x) b16 = .ok () s') :
    ∃ ts tc, jp (ts, tc) b16 = .ok () s' := by
  by_cases hm1 : (mode == 1) = true
  · simp only [hm1, ↓reduceIte] at h
    obtain ⟨_, _, h1, k1⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.require_ok_elim h1).2] at k1
    obtain ⟨_, _, h2, k2⟩ := UserSecurity.bind_ok_elim k1; rw [UserSecurity.nextCursor_ok_pure h2] at k2
    obtain ⟨loTmp, _, h3, k3⟩ := UserSecurity.bind_ok_elim k2; rw [UserSecurity.nextCursor_ok_pure h3] at k3
    by_cases htc : (if n > 9 then n - 9 else 0) > 0
    · replace k3 := ite_true_exec htc k3
      obtain ⟨ts, _, h4, k4⟩ := UserSecurity.bind_ok_elim k3; rw [UserSecurity.nextCursor_ok_pure h4] at k4
      obtain ⟨⟨_, _⟩, _, hp, k5⟩ := UserSecurity.bind_ok_elim k4; cases hp; exact ⟨ts, _, k5⟩
    · replace k3 := ite_false_exec htc k3
      obtain ⟨ts, _, h4, k4⟩ := UserSecurity.bind_ok_elim k3; cases h4
      obtain ⟨⟨_, _⟩, _, hp, k5⟩ := UserSecurity.bind_ok_elim k4; cases hp; exact ⟨0, _, k5⟩
  · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases htc : (if n > 7 then n - 7 else 0) > 0
    · replace h := ite_true_exec htc h
      obtain ⟨ts, _, h1, k1⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.nextCursor_ok_pure h1] at k1
      obtain ⟨⟨_, _⟩, _, hp, k2⟩ := UserSecurity.bind_ok_elim k1; cases hp; exact ⟨ts, _, k2⟩
    · replace h := ite_false_exec htc h
      obtain ⟨ts, _, h1, k1⟩ := UserSecurity.bind_ok_elim h; cases h1
      obtain ⟨⟨_, _⟩, _, hp, k2⟩ := UserSecurity.bind_ok_elim k1; cases hp; exact ⟨0, _, k2⟩

/-- Shared prefix peel of compiled `Program.handleLiquidate` up through `liqFeeDebitBlock`
    (lines 1793–1910), exposing EVERY intermediate compiled value and the exact `mode = 0` tail! -/
private theorem handleLiquidate_peel_prefix
    {input : Ptr} {s s' : SvmState}
    (hSpLo : 3072 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (h : handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mode side : UInt8)
      (mid slotIdx rawClose remRaw shortfall freeCap legLock legMm posPnl : UInt64)
      (sClk sRef : SvmState),
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
      let fData := AccountView.dataPtr pfl; let lp := legPtrAt fData slotIdx
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok liqTok s ∧ AccountView.nextCursor liqTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      mode = (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) ∧ mode.toNat ≤ 1 ∧
      UserSecurity.readPubkey s (AccountView.keyPtr tokProg) = UserSecurity.splTokenProgId ∧
      UserSecurity.readPubkey s (AccountView.keyPtr liqTok) ≠ UserSecurity.readPubkey s (AccountView.keyPtr vaultPda) ∧
      getClockSlot s = .ok s.slot sClk ∧
      mid = sClk.readU64 (mData + MktOff.marketId) ∧
      findLegLoop fData mid 0 sClk = .ok slotIdx sClk ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      side = sClk.readU8 (lp + LegOff.side) ∧
      settleAndRefreshLeg dData mData fData slotIdx s.slot false true sClk = .ok shortfall sRef ∧
      freeCap = sRef.readU64 (fData + PflOff.capital) ∧ legLock = sRef.readU64 (lp + LegOff.lockedMm) ∧
      legMm = sRef.readU64 (lp + LegOff.cachedMm) ∧ posPnl = sRef.readU64 (lp + LegOff.posPnl) ∧
      rawClose = (let rawB := sClk.readU64 (lp + LegOff.rawBasis)
                  let reqQty := if ix.len ≥ 10 then s.readU64 (ix.ptr + 2) else 0
                  if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty) ∧
      LiqFeePayload dex mkt pfl liqTok mint vaultPda tokProg mode side mid slotIdx rawClose remRaw
        shortfall freeCap legLock legMm posPnl s sRef s' := by
  unfold handleLiquidate at h
  obtain ⟨⟨n, dex, ix, progId⟩, s0, hP0, h⟩ := UserSecurity.bind_ok_elim h; have := UserSecurity.parseIxOnly_ok_pure hP0; subst s0
  obtain ⟨_, s1, h1, h⟩ := UserSecurity.bind_ok_elim h; have := (UserSecurity.require_ok_elim h1).2; subst s1
  obtain ⟨mkt, s2, hN1, h⟩ := UserSecurity.bind_ok_elim h; have := UserSecurity.nextCursor_ok_pure hN1; subst s2
  obtain ⟨pfl, s3, hN2, h⟩ := UserSecurity.bind_ok_elim h; have := UserSecurity.nextCursor_ok_pure hN2; subst s3
  obtain ⟨liqTok, s4, hN3, h⟩ := UserSecurity.bind_ok_elim h; have := UserSecurity.nextCursor_ok_pure hN3; subst s4
  obtain ⟨mint, s5, hN4, h⟩ := UserSecurity.bind_ok_elim h; have := UserSecurity.nextCursor_ok_pure hN4; subst s5
  obtain ⟨vaultPda, s6, hN5, h⟩ := UserSecurity.bind_ok_elim h; have := UserSecurity.nextCursor_ok_pure hN5; subst s6
  obtain ⟨tokProg, s7, hN6, h⟩ := UserSecurity.bind_ok_elim h; have := UserSecurity.nextCursor_ok_pure hN6; subst s7
  obtain ⟨_, _, h8, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireNonDup_ok_pure h8] at h
  obtain ⟨_, _, h9, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireNonDup_ok_pure h9] at h
  obtain ⟨_, _, h10, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireNonDup_ok_pure h10] at h
  obtain ⟨_, _, h11, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireNonDup_ok_pure h11] at h
  obtain ⟨_, _, h12, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireNonDup_ok_pure h12] at h
  obtain ⟨_, _, h13, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireNonDup_ok_pure h13] at h
  obtain ⟨_, _, h14, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireNonDup_ok_pure h14] at h
  obtain ⟨mode, _, h15, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.loadOptU8_ok_pure h15] at h
  have hModeEq : mode = (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) := by
    unfold loadOptU8 at h15
    by_cases hgt : ix.len > 1
    · simp only [hgt, ↓reduceIte] at h15 ⊢; exact (UserSecurity.loadU8_ok_pure h15).1
    · simp only [hgt, ↓reduceIte, Pure.pure, SolanaM.pure] at h15 ⊢; cases h15; rfl
  obtain ⟨_, _, h16, h⟩ := UserSecurity.bind_ok_elim h
  have ⟨hModeB, hs16⟩ := UserSecurity.require_ok_elim h16; rw [hs16] at h
  have hModeLe : mode.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hModeB)
  obtain ⟨reqQty, _, h17, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.loadOptU64_ok_pure h17] at h
  have hReqEq : reqQty = (if ix.len ≥ 10 then s.readU64 (ix.ptr + 2) else 0) := by
    unfold loadOptU64 at h17
    have h10 : (2 : UInt64) + 8 = 10 := by decide
    rw [h10] at h17
    by_cases hge : ix.len ≥ 10
    · simp only [hge, ↓reduceIte] at h17 ⊢; exact (UserSecurity.loadU64_ok_pure h17).1
    · simp only [hge, ↓reduceIte, Pure.pure, SolanaM.pure] at h17 ⊢; cases h17; rfl
  obtain ⟨_, _, h18, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireWritable_ok_pure h18] at h
  obtain ⟨_, _, h19, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireWritable_ok_pure h19] at h
  obtain ⟨_, _, h20, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.requireWritable_ok_pure h20] at h
  obtain ⟨_, _, h21, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.checkOwnedMagic_ok_pure h21).1] at h
  obtain ⟨_, _, h22, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.checkOwnedMagic_ok_pure h22).1] at h
  obtain ⟨_, _, h23, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.checkOwnedMagic_ok_pure h23).1] at h
  obtain ⟨_, _, h24, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.requireKeyEq_ok_pure h24).1] at h
  obtain ⟨_, _, h25, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.requireKeyEq_ok_pure h25).1] at h
  obtain ⟨_, _, h26, h⟩ := UserSecurity.bind_ok_elim h
  have ⟨hs26, hTokId, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h26; rw [hs26] at h
  obtain ⟨_, _, h27, h⟩ := UserSecurity.bind_ok_elim h
  have ⟨hs27, hLtNeVp⟩ := UserSecurity.requireKeyNe_ok_pure h27; rw [hs27] at h
  obtain ⟨_, _, h28, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.loadU8_ok_pure h28).2] at h
  obtain ⟨_, _, h29, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.require_ok_elim h29).2] at h
  obtain ⟨curSlot, sClk, hClk, h⟩ := UserSecurity.bind_ok_elim h
  have ⟨hUClk, hCurEq⟩ := UserSecurity.getClockSlot_ok_accUnchanged (by omega) hSpHi hClk; subst hCurEq
  have hSpClk := UserSecurity.stack_drop_getClockSlot (by omega) hClk
  obtain ⟨_, _, h31, h⟩ := UserSecurity.bind_ok_elim h; rw [UserSecurity.checkOracleFresh_ok_pure h31] at h
  obtain ⟨mid, _, h32, h⟩ := UserSecurity.bind_ok_elim h; have ⟨hMidEq, hs32⟩ := UserSecurity.loadU64_ok_pure h32; rw [hs32] at h
  obtain ⟨slotIdx, s33, h33, h⟩ := UserSecurity.bind_ok_elim h
  have hs33 := UserSecurity.findLegLoop_ok_pure _ _ _ h33; subst s33
  obtain ⟨_, _, h34, h⟩ := UserSecurity.bind_ok_elim h
  have ⟨hSlotB, hs34⟩ := UserSecurity.require_ok_elim h34; rw [hs34] at h
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotB)
  obtain ⟨_, _, h35, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.requireKeyEq_ok_pure h35).1] at h
  obtain ⟨side, _, h36, h⟩ := UserSecurity.bind_ok_elim h; have ⟨hSideEq, hs36⟩ := UserSecurity.loadU8_ok_pure h36; rw [hs36] at h
  obtain ⟨rawB, _, h37, h⟩ := UserSecurity.bind_ok_elim h; have ⟨hRawBEq, hs37⟩ := UserSecurity.loadU64_ok_pure h37; rw [hs37] at h
  obtain ⟨_, _, h38, h⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.require_ok_elim h38).2] at h
  obtain ⟨shortfall, sRef, hSettle, h⟩ := UserSecurity.bind_ok_elim h
  obtain ⟨freeCap, _, h39, h⟩ := UserSecurity.bind_ok_elim h; have ⟨hFC, hs39⟩ := UserSecurity.loadU64_ok_pure h39; rw [hs39] at h
  obtain ⟨legLock, _, h40, h⟩ := UserSecurity.bind_ok_elim h; have ⟨hLL, hs40⟩ := UserSecurity.loadU64_ok_pure h40; rw [hs40] at h
  obtain ⟨legMm, _, h41, h⟩ := UserSecurity.bind_ok_elim h; have ⟨hLM, hs41⟩ := UserSecurity.loadU64_ok_pure h41; rw [hs41] at h
  obtain ⟨posPnl, _, h42, h⟩ := UserSecurity.bind_ok_elim h; have ⟨hPP, hs42⟩ := UserSecurity.loadU64_ok_pure h42; rw [hs42] at h
  let rawClose := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
  let remRaw := rawB - rawClose
  obtain ⟨mktArr, b15, hb15, h⟩ := UserSecurity.bind_ok_elim h
  obtain ⟨_, b16, hb16, h⟩ := UserSecurity.bind_ok_elim h; have hsb16 := UserSecurity.storeU64_ok_pure hb16
  obtain ⟨ts, tc, kb16⟩ := peel_trail_if h
  obtain ⟨freshCtx, c1, hc1, kc1⟩ := UserSecurity.bind_ok_elim kb16
  obtain ⟨_, c2, hc2, kc2⟩ := UserSecurity.bind_ok_elim kc1; have hsc2 := UserSecurity.storeU64_ok_pure hc2
  obtain ⟨_, c3, hc3, kc3⟩ := UserSecurity.bind_ok_elim kc2; have hsc3 := UserSecurity.storeU64_ok_pure hc3
  obtain ⟨_, c4, hc4, kc4⟩ := UserSecurity.bind_ok_elim kc3; have hsc4 := UserSecurity.storeU64_ok_pure hc4
  obtain ⟨_, c5, hc5, kc5⟩ := UserSecurity.bind_ok_elim kc4; have hsc5 := UserSecurity.storeU64_ok_pure hc5
  obtain ⟨_, c6, hc6, kc6⟩ := UserSecurity.bind_ok_elim kc5; have hsc6 := UserSecurity.storeU64_ok_pure hc6
  obtain ⟨_, c7, hc7, kc7⟩ := UserSecurity.bind_ok_elim kc6
  obtain ⟨availCap, _, hc8, kc8⟩ := UserSecurity.bind_ok_elim kc7
  have ⟨hAvEq, _, hAvN, hsc8⟩ := UserSecurity.checkedAdd64_ok_pure hc8; rw [hsc8] at kc8
  obtain ⟨eq, _, hc9, kc9⟩ := UserSecurity.bind_ok_elim kc8
  have ⟨hEqEq, _, hEqN, hsc9⟩ := UserSecurity.checkedAdd64_ok_pure hc9; rw [hsc9] at kc9
  obtain ⟨_, _, hc10, kc10⟩ := UserSecurity.bind_ok_elim kc9; rw [(UserSecurity.require_ok_elim hc10).2] at kc10
  obtain ⟨markP, _, hc11, kc11⟩ := UserSecurity.bind_ok_elim kc10; have ⟨hMP7, hsc11⟩ := UserSecurity.loadU64_ok_pure hc11; rw [hsc11] at kc11
  obtain ⟨adlSide, _, hc12, kc12⟩ := UserSecurity.bind_ok_elim kc11; have ⟨hAdl7, hsc12⟩ := UserSecurity.loadU64_ok_pure hc12; rw [hsc12] at kc12
  obtain ⟨closeEff, c13, hc13, kc13⟩ := UserSecurity.bind_ok_elim kc12
  obtain ⟨notional, c14, hc14, kc14⟩ := UserSecurity.bind_ok_elim kc13
  obtain ⟨liqBps, _, hc15, kc15⟩ := UserSecurity.bind_ok_elim kc14; have ⟨hLB14, hsc15⟩ := UserSecurity.loadU64_ok_pure hc15; rw [hsc15] at kc15
  obtain ⟨maxFee, c16, hc16, kc16⟩ := UserSecurity.bind_ok_elim kc15
  let deficit := if legMm > eq then legMm - eq else 0
  let feeFloor := maxFee >>> 2
  let targetFee := if shortfall > 0 then maxFee else let g := if deficit > feeFloor then deficit else feeFloor; if g < maxFee then g else maxFee
  let liqFee := if targetFee < availCap then targetFee else availCap
  have hC16OfL : UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
      UserSecurity.KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s sRef ∧
      UserSecurity.AccMemUnchanged sRef c16 ∧ 2100 ≤ c16.stackSp.toNat ∧ c16.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat ∧
      markP = sRef.readU64 (AccountView.dataPtr mkt + MktOff.markPrice) ∧
      adlSide = sRef.readU64 (AccountView.dataPtr mkt + (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)) ∧
      closeEff.toNat = (rawClose.toNat * adlSide.toNat) / ADL_ONE.toNat ∧
      notional.toNat = (closeEff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ∧
      maxFee.toNat = (notional.toNat * (sRef.readU64 (AccountView.dataPtr mkt + MktOff.liqFeeBps)).toNat) / BPS_DEN.toNat := by
    intro hL
    have ⟨hRRef, hSpRef⟩ := UserSecurity.compiled_settleAndRefreshLeg_rel hL hSlotLt (by omega) (Nat.le_trans hUClk.stackLe hSpHi) hSettle
    have hRFull := (UserSecurity.KernelRel1.of_accUnchanged hL hUClk).trans hRRef
    have hSpRefHi : sRef.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat := Nat.le_trans hRFull.stackLe hSpHi
    have hSpRefLo : 2400 ≤ sRef.stackSp.toNat := by omega
    have hAl8 : (((8 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 8 := by decide
    have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
    have hHi : UserSecurity.STACK_MEM_HI.toNat = 0x300000000 := rfl
    have hLo : UserSecurity.ACC_MEM_LO.toNat = 0x400000000 := rfl
    have ⟨hUb15, hMaEq⟩ := UserSecurity.stackAlloc_ok_accUnchanged (by omega) hb15
    have hSpB15Lo : 2392 ≤ b15.stackSp.toNat := by
      unfold stackAlloc rawStackAlloc at hb15; dsimp only at hb15; cases hb15
      change 2392 ≤ (sRef.stackSp - _).toNat
      rw [UserSecurity.u64_sub_toNat_noWrap' sRef.stackSp _ (by omega), hAl8]; omega
    have hUb16 : UserSecurity.AccMemUnchanged sRef b16 := by
      rw [hsb16, hMaEq]; apply hUb15.trans
      have : (0 : UInt64).toNat = 0 := rfl
      have := UserSecurity.u64_add_toNat_noWrap b15.stackSp 0 (by have := hUb15.stackLe; omega)
      exact UserSecurity.writeU64_below_accMemLo_accUnchanged b15 _ _ (by have := hUb15.stackLe; omega)
    have hSpB16 : b16.stackSp = b15.stackSp := by rw [hsb16]; rfl
    have ⟨hUc1, hFcEq⟩ := UserSecurity.stackAlloc_ok_accUnchanged (by rw [hSpB16]; omega) hc1
    have hSpC1Lo : 2352 ≤ c1.stackSp.toNat := by
      unfold stackAlloc rawStackAlloc at hc1; dsimp only at hc1; cases hc1
      change 2352 ≤ (b16.stackSp - _).toNat
      rw [UserSecurity.u64_sub_toNat_noWrap' b16.stackSp _ (by rw [hSpB16]; omega), hAl40, hSpB16]; omega
    have hSpC1Hi : c1.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat :=
      Nat.le_trans hUc1.stackLe (Nat.le_trans hUb16.stackLe hSpRefHi)
    have hWrFc : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 →
        UserSecurity.AccMemUnchanged st (st.writeU64 (freshCtx + off) v) := fun st off v ho => by
      rw [hFcEq]; have := UserSecurity.u64_add_toNat_noWrap c1.stackSp off (by omega)
      exact UserSecurity.writeU64_below_accMemLo_accUnchanged st (c1.stackSp + off) v (by omega)
    have hUc6 : UserSecurity.AccMemUnchanged sRef c6 := by
      rw [hsc6, hsc5, hsc4, hsc3, hsc2]
      exact ((((((hUb16.trans hUc1).trans (hWrFc c1 0 progId (by decide))).trans
        (hWrFc _ 8 mktArr (by decide))).trans (hWrFc _ 16 1 (by decide))).trans
        (hWrFc _ 24 ts (by decide))).trans (hWrFc _ 32 tc (by decide)))
    have hSpC6 : c6.stackSp = c1.stackSp := by rw [hsc6, hsc5, hsc4, hsc3, hsc2]; rfl
    have hM8 : (MAX_LEGS - 0).toNat = 8 := by decide
    have ⟨hUc7, hSpC7⟩ := UserSecurity.checkAllLegsFreshLoop_ok_accUnchanged _ _ _ 0 false
      (by rw [hSpC6, hM8]; omega) (by rw [hSpC6]; exact hSpC1Hi) hc7
    have hURef7 := hUc6.trans hUc7
    have hSpC7Lo : 2150 ≤ c7.stackSp.toNat := by rw [hSpC6, hM8] at hSpC7; omega
    have hSpC7Hi : c7.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat := Nat.le_trans hUc7.stackLe (by rw [hSpC6]; exact hSpC1Hi)
    have ⟨hUc13, _, hCloseN⟩ := UserSecurity.mulDiv64_ok_accUnchanged (by omega) hSpC7Hi hc13
    have hSpC13 := UserSecurity.mulDiv64_stack_drop (by omega) hc13
    have ⟨hUc14, _, hNotN⟩ := UserSecurity.mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hUc13.stackLe hSpC7Hi) hc14
    have hSpC14 := UserSecurity.mulDiv64Ceil_stack_drop (by omega) hc14
    have ⟨hUc16, _, hMaxFN⟩ := UserSecurity.mulDiv64_ok_accUnchanged (by omega) (Nat.le_trans (hUc13.trans hUc14).stackLe hSpC7Hi) hc16
    have hSpC16 := UserSecurity.mulDiv64_stack_drop (by omega) hc16
    have hReadM : ∀ {st : SvmState} (off : UInt64), UserSecurity.AccMemUnchanged sRef st → off.toNat + 8 ≤ MktOff.size.toNat →
        st.readU64 (AccountView.dataPtr mkt + off) = sRef.readU64 (AccountView.dataPtr mkt + off) := fun off hU hoff => by
      have := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by have := hL.mHi; omega)
      exact hU.readU64_eq _ (by have := hL.mLo; omega) (by have := hL.mHi; omega)
    have hAdlOff : (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ MktOff.size.toNat := by
      split <;> decide
    have hLBEq : liqBps = sRef.readU64 (AccountView.dataPtr mkt + MktOff.liqFeeBps) :=
      hLB14.trans (hReadM MktOff.liqFeeBps ((hURef7.trans hUc13).trans hUc14) (by decide))
    exact ⟨hRFull, ((hURef7.trans hUc13).trans hUc14).trans hUc16, by omega,
      Nat.le_trans ((hUc13.trans hUc14).trans hUc16).stackLe hSpC7Hi,
      hMP7.trans (hReadM MktOff.markPrice hURef7 (by decide)),
      hAdl7.trans (hReadM _ hURef7 hAdlOff), hCloseN, hNotN, by rw [hMaxFN, hLBEq]⟩
  refine ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, mode, side,
    mid, slotIdx, rawClose, remRaw, shortfall, freeCap, legLock, legMm, posPnl, sClk, sRef,
    hP0, hN1, hN2, hN3, hN4, hN5, hN6, hModeEq, hModeLe, hTokId, hLtNeVp, hClk,
    hMidEq, h33, hSlotLt, hSideEq, hSettle, hFC, hLL, hLM, hPP,
    by dsimp only [rawClose]; rw [← hRawBEq, ← hReqEq], ?_⟩
  have hFinish : ∀ (sPreFee sPostFee : SvmState),
      (UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
        UserSecurity.AccMemUnchanged c16 sPreFee ∧ c16.stackSp.toNat - 24 ≤ sPreFee.stackSp.toNat) →
      liqFeeDebitBlock dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sPostFee →
      (mode = 0 → liqMode0Tail mkt pfl slotIdx mid rawClose remRaw liqFee shortfall s.slot side sPostFee = .ok () s') →
      LiqFeePayload dex mkt pfl liqTok mint vaultPda tokProg mode side mid slotIdx rawClose remRaw
        shortfall freeCap legLock legMm posPnl s sRef s' := fun sPreFee sPostFee hPreL hFeeBlk hM0 =>
    ⟨availCap, eq, markP, adlSide, closeEff, notional, maxFee, liqFee, sPreFee, sPostFee,
      hAvEq, hAvN, hEqEq, hEqN, rfl, hFeeBlk, hM0, fun hL => by
        have ⟨hRFull, hU16, hSp16Lo, hSp16Hi, hMP, hAdl, hCl, hNt, hMF⟩ := hC16OfL hL
        have ⟨hUPre, hSpPre⟩ := hPreL hL
        exact ⟨hRFull, hU16.trans hUPre, by omega, Nat.le_trans hUPre.stackLe hSp16Hi, hMP, hAdl, hCl, hNt, hMF⟩⟩
  by_cases hRem : remRaw > 0
  · replace kc16 := ite_true_exec hRem kc16
    obtain ⟨_, _, hr1, kr1⟩ := UserSecurity.bind_ok_elim kc16; rw [(UserSecurity.loadU64_ok_pure hr1).2] at kr1
    obtain ⟨_, _, hr2, kr2⟩ := UserSecurity.bind_ok_elim kr1; rw [(UserSecurity.loadU64_ok_pure hr2).2] at kr2
    obtain ⟨_, r3, hr3, kr3⟩ := UserSecurity.bind_ok_elim kr2
    obtain ⟨_, r4, hr4, kr4⟩ := UserSecurity.bind_ok_elim kr3
    obtain ⟨_, _, hr5, kr5⟩ := UserSecurity.bind_ok_elim kr4; rw [(UserSecurity.checkedAdd64_ok_pure hr5).2.2.2] at kr5
    obtain ⟨_, _, hr6, kr6⟩ := UserSecurity.bind_ok_elim kr5; rw [(UserSecurity.require_ok_elim hr6).2] at kr6
    obtain ⟨sPostFee, hFeeBlk, hPostBody⟩ := peel_liqFee_inline kr6
    exact hFinish r4 sPostFee (fun hL => by
      have ⟨_, _, hSp16Lo, hSp16Hi, _⟩ := hC16OfL hL
      have ⟨hUr3, _, _⟩ := UserSecurity.mulDiv64_ok_accUnchanged (by omega) hSp16Hi hr3
      have hSpR3 := UserSecurity.mulDiv64_stack_drop (by omega) hr3
      have ⟨hUr4, hSpR4⟩ := computeMarginWithFloor_ok_drop16 (by omega) (Nat.le_trans hUr3.stackLe hSp16Hi) hr4
      exact ⟨hUr3.trans hUr4, by omega⟩) hFeeBlk
      (fun hm0 => by
        rw [hm0] at hPostBody
        simp only [show ((0 : UInt8) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hPostBody
        exact hPostBody)
  · replace kc16 := ite_false_exec hRem kc16
    obtain ⟨sPostFee, hFeeBlk, hPostBody⟩ := peel_liqFee_inline kc16
    exact hFinish c16 sPostFee (fun _ => ⟨UserSecurity.AccMemUnchanged.refl _, by omega⟩) hFeeBlk
      (fun hm0 => by
        rw [hm0] at hPostBody
        simp only [show ((0 : UInt8) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hPostBody
        exact hPostBody)

/-- Helper analyzing `liqFeeDebitBlock` under `ValidLayout1` + `SplTokenV1RuntimeLaw`:
    proves exact debits of `fData.capital`, `lp.lockedMm`, `dData.totalCapital`, `dData.vaultBalance`,
    bit-identity of EVERY other leg's `lockedMm`, AND preserves `1400 ≤ sPostFee.stackSp.toNat`! -/
private theorem liqFeeDebitBlock_post_state
    {dex mkt pfl liqTok mint vaultPda tokProg : AccountView}
    {slotIdx freeCap legLock liqFee : UInt64} {s sRef sPreFee sPostFee : SvmState}
    (hL : UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl))
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hTokId : UserSecurity.readPubkey s (AccountView.keyPtr tokProg) = UserSecurity.splTokenProgId)
    (hLtNeVp : UserSecurity.readPubkey s (AccountView.keyPtr liqTok) ≠ UserSecurity.readPubkey s (AccountView.keyPtr vaultPda))
    (hRRef : UserSecurity.KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s sRef)
    (hUPre : UserSecurity.AccMemUnchanged sRef sPreFee)
    (hSpPreLo : 2000 ≤ sPreFee.stackSp.toNat) (hSpPreHi : sPreFee.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (hFC : freeCap = sRef.readU64 (AccountView.dataPtr pfl + PflOff.capital))
    (hLL : legLock = sRef.readU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm))
    (hFeeLeAv : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (hTpBuf : UserSecurity.ValidAccBuf tokProg 0)
    (hTpD : UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size)
    (hTpM : UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size)
    (hTpP : UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size)
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hTokDisj : liqFee > 0 → UserSecurity.Op12TokDisj dex mkt pfl vaultPda liqTok)
    (hFeeBlk : liqFeeDebitBlock dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sPostFee) :
    1400 ≤ sPostFee.stackSp.toNat ∧ sPostFee.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat ∧
    UserSecurity.memEqRange sPostFee.mem sRef.mem (AccountView.dataPtr mkt) MktOff.size ∧
    (liqFee > 0 →
      let feeFree := if liqFee < freeCap then liqFee else freeCap
      let feeLock := liqFee - feeFree
      (sPostFee.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat = freeCap.toNat - feeFree.toNat ∧
      (sPostFee.readU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat = legLock.toNat - feeLock.toNat ∧
      (sPostFee.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
        (sRef.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - liqFee.toNat ∧
      (sPostFee.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
        (sRef.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
      (∀ otherSlot : UInt64, otherSlot.toNat < MAX_LEGS.toNat → otherSlot ≠ slotIdx →
        sPostFee.readU64 (legPtrAt (AccountView.dataPtr pfl) otherSlot + LegOff.lockedMm) =
          sRef.readU64 (legPtrAt (AccountView.dataPtr pfl) otherSlot + LegOff.lockedMm))) := by
  unfold liqFeeDebitBlock at hFeeBlk
  by_cases hPos : liqFee > 0
  · replace hFeeBlk := ite_true_exec hPos hFeeBlk
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hFfLeFc : feeFree.toNat ≤ freeCap.toNat := by
      dsimp only [feeFree]; by_cases hlt : liqFee < freeCap
      · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
    have hFfLeLiq : feeFree.toNat ≤ liqFee.toNat := by
      dsimp only [feeFree]; by_cases hlt : liqFee < freeCap
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hlt, ↓reduceIte]; exact Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
    have hFlLeLk : feeLock.toNat ≤ legLock.toNat := by
      have hFlN := UserSecurity.u64_sub_toNat_noWrap' liqFee feeFree hFfLeLiq
      change (liqFee - feeFree).toNat ≤ legLock.toNat; rw [hFlN]; dsimp only [feeFree]
      by_cases hlt : liqFee < freeCap
      · have := UInt64.lt_iff_toNat_lt.mp hlt; simp only [hlt, ↓reduceIte]; omega
      · have : freeCap.toNat ≤ liqFee.toNat := Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
        simp only [hlt, ↓reduceIte]; omega
    have hZ : PflOff.size.toNat = 976 := rfl; have hM : MAX_LEGS.toNat = 8 := rfl
    have hLOff : LegOff.lockedMm.toNat = 96 := rfl; have hCap88 : PflOff.capital.toNat = 88 := rfl
    have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl
    have hLegPtr : ∀ sl : UInt64, sl.toNat < 8 →
        (legPtrAt (AccountView.dataPtr pfl) sl + LegOff.lockedMm).toNat =
          (AccountView.dataPtr pfl).toNat + 144 + sl.toNat * 104 + 96 := fun sl hsl => by
      have hb := legPtrAt_toNat hL.pHi (by omega : sl.toNat < MAX_LEGS.toNat)
      have ha := UserSecurity.u64_add_toNat_noWrap (legPtrAt (AccountView.dataPtr pfl) sl) LegOff.lockedMm (by have := hL.pHi; omega)
      omega
    have hCapAddr := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.capital (by have := hL.pHi; omega)
    have hTLkAddr := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.totalLockedMm (by have := hL.pHi; omega)
    have hLpAddr := hLegPtr slotIdx (by omega)
    -- Join point after `if feeFree > 0` and `if feeLock > 0` (at `p2`):
    have hAfterP2 : ∀ (p2 : SvmState),
        p2.stackSp = sPreFee.stackSp → p2.cpiHandler = sPreFee.cpiHandler →
        p2.readU64 (AccountView.dataPtr pfl + PflOff.capital) = freeCap - feeFree →
        p2.readU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) = legLock - feeLock →
        (∀ o : UInt64, o.toNat < MAX_LEGS.toNat → o ≠ slotIdx →
          p2.readU64 (legPtrAt (AccountView.dataPtr pfl) o + LegOff.lockedMm) =
            sRef.readU64 (legPtrAt (AccountView.dataPtr pfl) o + LegOff.lockedMm)) →
        (∀ a : UInt64, ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a → p2.mem a = sPreFee.mem a) →
        (do
          subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
          subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) p2 = .ok () sPostFee →
        1400 ≤ sPostFee.stackSp.toNat ∧ sPostFee.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat ∧
        UserSecurity.memEqRange sPostFee.mem sRef.mem (AccountView.dataPtr mkt) MktOff.size ∧
        (liqFee > 0 →
          (sPostFee.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat = freeCap.toNat - feeFree.toNat ∧
          (sPostFee.readU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat = legLock.toNat - feeLock.toNat ∧
          (sPostFee.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
            (sRef.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - liqFee.toNat ∧
          (sPostFee.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
            (sRef.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
          (∀ o : UInt64, o.toNat < MAX_LEGS.toNat → o ≠ slotIdx →
            sPostFee.readU64 (legPtrAt (AccountView.dataPtr pfl) o + LegOff.lockedMm) =
              sRef.readU64 (legPtrAt (AccountView.dataPtr pfl) o + LegOff.lockedMm))) := by
      intro p2 hSpP2 hCpiP2 hCapP2 hLkP2 hOthP2 hOutP2 kp2
      obtain ⟨_, q1, hq1, kq1⟩ := UserSecurity.bind_ok_elim kp2; have ⟨hleC, hsq1⟩ := UserSecurity.subU64At_ok_pure hq1
      obtain ⟨_, q2, hq2, kq2⟩ := UserSecurity.bind_ok_elim kq1; have ⟨hleV, hsq2⟩ := UserSecurity.subU64At_ok_pure hq2
      obtain ⟨dec, _, hq3, kq3⟩ := UserSecurity.bind_ok_elim kq2; rw [(UserSecurity.loadU8_ok_pure hq3).2] at kq3
      obtain ⟨bump, _, hq4, kq4⟩ := UserSecurity.bind_ok_elim kq3; rw [(UserSecurity.loadU8_ok_pure hq4).2] at kq4
      have hP2D : UserSecurity.memEqRange p2.mem sRef.mem (AccountView.dataPtr dex) DexOff.size := fun a ha => by
        rw [hOutP2 a (spansDisjoint_not_in hL.dp ha), hUPre.memAbove a (by unfold UserSecurity.inSpan at ha; have := hL.dLo; omega)]
      have hQ2Out : ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a → q2.mem a = s.mem a := fun a haLo hND hNM hNP => by
        rw [hsq2, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.vaultBalance) (by decide) hND,
            hsq1, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) hND,
            hOutP2 a hNP, hUPre.memAbove a haLo, hRRef.memOutside a haLo hND hNM hNP]
      have hTokQ2 : UserSecurity.readPubkey q2 (AccountView.keyPtr tokProg) = UserSecurity.splTokenProgId := by
        rw [← hTokId]; have hTpK := UserSecurity.validAccBuf_keyPtr hTpBuf
        have h32 : (32 : UInt64).toNat = 32 := rfl
        apply UserSecurity.readPubkey_eq_of_mem_span_pure q2 s _ (by have := hTpBuf.2; omega)
        intro a h1 h2; have hInT : UserSecurity.inSpan (AccountView.keyPtr tokProg) 32 a := ⟨by omega, by omega⟩
        exact hQ2Out a (by have := hTpBuf.1; omega) (spansDisjoint_not_in hTpD hInT)
          (spansDisjoint_not_in hTpM hInT) (spansDisjoint_not_in hTpP hInT)
      have hCpiQ2 : q2.cpiHandler = s.cpiHandler := by rw [hsq2, hsq1]; exact hCpiP2.trans (hUPre.cpiEq.trans hRRef.cpiEq)
      have hVpNeLt : vaultPda ≠ liqTok := fun heq => hLtNeVp (by rw [heq])
      have ⟨_, _, _, _, hSpPostHi, hSpPostLo, hNeSpl, _⟩ :=
        hSplLaw.2 tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump q2 sPostFee hCpiQ2 hTokQ2 kq4
      have ⟨_, _, hSplMem⟩ := hNeSpl hVpNeLt
      have ⟨hVBuf, hLtBuf, hDV, hDLt, hMV, hMLt, hPV, hPLt⟩ := hTokDisj hPos
      have hVD := UserSecurity.validAccBuf_dataPtr hVBuf; have hLtD := UserSecurity.validAccBuf_dataPtr hLtBuf
      have hSpQ2 : q2.stackSp = sPreFee.stackSp := by rw [hsq2, hsq1]; exact hSpP2
      have hPostM : UserSecurity.memEqRange sPostFee.mem sRef.mem (AccountView.dataPtr mkt) MktOff.size := fun a ha => by
        rw [hSplMem a (by unfold UserSecurity.inSpan at ha; have := hL.mLo; omega)
              (fun hin => spansDisjoint_not_in hMV ha (UserSecurity.inSpan_sub_offset hVD.2.2 (by decide) hin))
              (fun hin => spansDisjoint_not_in hMLt ha (UserSecurity.inSpan_sub_offset hLtD.2.2 (by decide) hin)),
            hsq2, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_in hL.dm.symm ha),
            hsq1, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) (spansDisjoint_not_in hL.dm.symm ha),
            hOutP2 a (spansDisjoint_not_in hL.mp ha),
            hUPre.memAbove a (by unfold UserSecurity.inSpan at ha; have := hL.mLo; omega)]
      have hPostD : UserSecurity.memEqRange sPostFee.mem q2.mem (AccountView.dataPtr dex) DexOff.size := fun a ha =>
        hSplMem a (by unfold UserSecurity.inSpan at ha; have := hL.dLo; omega)
          (fun hin => spansDisjoint_not_in hDV ha (UserSecurity.inSpan_sub_offset hVD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_in hDLt ha (UserSecurity.inSpan_sub_offset hLtD.2.2 (by decide) hin))
      have hPostP : UserSecurity.memEqRange sPostFee.mem p2.mem (AccountView.dataPtr pfl) PflOff.size := fun a ha => by
        rw [hSplMem a (by unfold UserSecurity.inSpan at ha; have := hL.pLo; omega)
              (fun hin => spansDisjoint_not_in hPV ha (UserSecurity.inSpan_sub_offset hVD.2.2 (by decide) hin))
              (fun hin => spansDisjoint_not_in hPLt ha (UserSecurity.inSpan_sub_offset hLtD.2.2 (by decide) hin)),
            hsq2, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_in hL.dp.symm ha),
            hsq1, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) (spansDisjoint_not_in hL.dp.symm ha)]
      have hReadPostP : ∀ q : UInt64, (AccountView.dataPtr pfl).toNat ≤ q.toNat →
          q.toNat + 8 ≤ (AccountView.dataPtr pfl).toNat + PflOff.size.toNat →
          sPostFee.readU64 q = p2.readU64 q := fun q h1 h2 =>
        UserSecurity.readU64_eq_of_mem_span_pure sPostFee p2 q (by have := hL.pHi; omega)
          (fun a ha1 ha2 => hPostP a ⟨by omega, by omega⟩)
      refine ⟨by rw [hSpQ2] at hSpPostLo; omega, Nat.le_trans hSpPostHi (by rw [hSpQ2]; exact hSpPreHi), hPostM, fun _ => ⟨?_, ?_, ?_, ?_, fun o ho hne => ?_⟩⟩
      · rw [hReadPostP _ (by omega) (by omega), hCapP2, UserSecurity.u64_sub_toNat_noWrap' freeCap feeFree hFfLeFc]
      · rw [hReadPostP _ (by omega) (by omega), hLkP2, UserSecurity.u64_sub_toNat_noWrap' legLock feeLock hFlLeLk]
      · rw [UserSecurity.readU64_eq_of_memEqRange sPostFee q2 rfl rfl hPostD hL.dHi (by decide),
            hsq2, UserSecurity.readU64_writeU64_sameAcc_disj q1 (AccountView.dataPtr dex) DexOff.vaultBalance DexOff.totalCapital _ DexOff.size hL.dHi (by decide) (by decide) (by decide),
            hsq1, UserSecurity.readU64_writeU64_same_pure, UserSecurity.u64_sub_toNat_noWrap' _ _ hleC,
            UserSecurity.readU64_eq_of_memEqRange p2 sRef rfl rfl hP2D hL.dHi (by decide)]
      · have hV1 : q1.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = sRef.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) := by
          rw [hsq1, UserSecurity.readU64_writeU64_sameAcc_disj p2 (AccountView.dataPtr dex) DexOff.totalCapital DexOff.vaultBalance _ DexOff.size hL.dHi (by decide) (by decide) (by decide),
              UserSecurity.readU64_eq_of_memEqRange p2 sRef rfl rfl hP2D hL.dHi (by decide)]
        rw [UserSecurity.readU64_eq_of_memEqRange sPostFee q2 rfl rfl hPostD hL.dHi (by decide),
            hsq2, UserSecurity.readU64_writeU64_same_pure, UserSecurity.u64_sub_toNat_noWrap' _ _ hleV, hV1]
      · have hOAddr := hLegPtr o (by omega); rw [hReadPostP _ (by omega) (by omega), hOthP2 o ho hne]
    have hAfterP1 : ∀ (p1 : SvmState),
        p1.stackSp = sPreFee.stackSp → p1.cpiHandler = sPreFee.cpiHandler →
        p1.readU64 (AccountView.dataPtr pfl + PflOff.capital) = freeCap - feeFree →
        p1.readU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) = legLock →
        (∀ o : UInt64, o.toNat < MAX_LEGS.toNat → o ≠ slotIdx →
          p1.readU64 (legPtrAt (AccountView.dataPtr pfl) o + LegOff.lockedMm) =
            sRef.readU64 (legPtrAt (AccountView.dataPtr pfl) o + LegOff.lockedMm)) →
        (∀ a : UInt64, ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a → p1.mem a = sPreFee.mem a) →
        (do
          if feeLock > 0 then
            storeU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
            subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
          subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
          subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) p1 = .ok () sPostFee →
        1400 ≤ sPostFee.stackSp.toNat ∧ sPostFee.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat ∧
        UserSecurity.memEqRange sPostFee.mem sRef.mem (AccountView.dataPtr mkt) MktOff.size ∧
        (liqFee > 0 →
          (sPostFee.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat = freeCap.toNat - feeFree.toNat ∧
          (sPostFee.readU64 (legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat = legLock.toNat - feeLock.toNat ∧
          (sPostFee.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
            (sRef.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - liqFee.toNat ∧
          (sPostFee.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
            (sRef.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
          (∀ o : UInt64, o.toNat < MAX_LEGS.toNat → o ≠ slotIdx →
            sPostFee.readU64 (legPtrAt (AccountView.dataPtr pfl) o + LegOff.lockedMm) =
              sRef.readU64 (legPtrAt (AccountView.dataPtr pfl) o + LegOff.lockedMm))) := by
      intro p1 hSpP1 hCpiP1 hCapP1 hLkP1 hOthP1 hOutP1 kp1
      by_cases hfl : feeLock > 0
      · replace kp1 := ite_true_exec hfl kp1
        obtain ⟨_, pa, hpa, kpa⟩ := UserSecurity.bind_ok_elim kp1; have hspa := UserSecurity.storeU64_ok_pure hpa
        obtain ⟨_, p2, hp2, kp2⟩ := UserSecurity.bind_ok_elim kpa; have hsp2 := (UserSecurity.subU64At_ok_pure hp2).2
        exact hAfterP2 p2 (by rw [hsp2, hspa]; exact hSpP1) (by rw [hsp2, hspa]; exact hCpiP1)
          (by rw [hsp2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inl (by omega)),
                  hspa, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inr (by omega)), hCapP1])
          (by rw [hsp2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inl (by omega)),
                  hspa, UserSecurity.readU64_writeU64_same_pure])
          (fun o ho hne => by
            have hOAddr := hLegPtr o (by omega)
            have hNeN : o.toNat ≠ slotIdx.toNat := fun h => hne (UserSecurity.u64_eq_of_toNat h)
            rw [hsp2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inl (by omega)),
                hspa, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega)
                  (if hlt : slotIdx.toNat < o.toNat then Or.inl (by omega) else Or.inr (by omega)), hOthP1 o ho hne])
          (fun a hna => by
            rw [hsp2, UserSecurity.mem_writeU64_of_not_inSpan_base hL.pHi (by decide) hna,
                hspa, UserSecurity.mem_writeU64_outside_pure p1 _ a _ (by have := hL.pHi; omega) (fun ⟨h1, h2⟩ => hna ⟨by omega, by omega⟩), hOutP1 a hna])
          kp2
      · replace kp1 := ite_false_exec hfl kp1
        have hfl0 : feeLock = 0 := UserSecurity.u64_eq_of_toNat (by
          have : ¬ (0 < feeLock.toNat) := fun h => hfl (UInt64.lt_iff_toNat_lt.mpr h); omega)
        exact hAfterP2 p1 hSpP1 hCpiP1 hCapP1 (by rw [hfl0, UInt64.sub_zero, hLkP1]) hOthP1 hOutP1 kp1
    have hPreRead : ∀ q : UInt64, (AccountView.dataPtr pfl).toNat ≤ q.toNat →
        q.toNat + 8 ≤ (AccountView.dataPtr pfl).toNat + PflOff.size.toNat →
        sPreFee.readU64 q = sRef.readU64 q := fun q h1 h2 =>
      hUPre.readU64_eq q (by have := hL.pLo; omega) (by have := hL.pHi; omega)
    by_cases hff : feeFree > 0
    · replace hFeeBlk := ite_true_exec hff hFeeBlk
      obtain ⟨_, p1, hp1, kp1⟩ := UserSecurity.bind_ok_elim hFeeBlk; have hsp1 := UserSecurity.storeU64_ok_pure hp1
      exact hAfterP1 p1 (by rw [hsp1]; rfl) (by rw [hsp1]; rfl)
        (by rw [hsp1]; exact UserSecurity.readU64_writeU64_same_pure _ _ _)
        (by rw [hsp1, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inl (by omega)),
                hPreRead _ (by omega) (by omega), ← hLL])
        (fun o ho _ => by
          have hOAddr := hLegPtr o (by omega)
          rw [hsp1, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inl (by omega)),
              hPreRead _ (by omega) (by omega)])
        (fun a hna => by rw [hsp1]; exact UserSecurity.mem_writeU64_of_not_inSpan_base hL.pHi (by decide) hna) kp1
    · replace hFeeBlk := ite_false_exec hff hFeeBlk
      have hff0 : feeFree = 0 := UserSecurity.u64_eq_of_toNat (by
        have : ¬ (0 < feeFree.toNat) := fun h => hff (UInt64.lt_iff_toNat_lt.mpr h); omega)
      exact hAfterP1 sPreFee rfl rfl (by rw [hff0, UInt64.sub_zero, hPreRead _ (by omega) (by omega), ← hFC])
        (by rw [hPreRead _ (by omega) (by omega), ← hLL])
        (fun o ho _ => by have hOAddr := hLegPtr o (by omega); exact hPreRead _ (by omega) (by omega))
        (fun _ _ => rfl) hFeeBlk
  · replace hFeeBlk := ite_false_exec hPos hFeeBlk; cases hFeeBlk
    exact ⟨by omega, hSpPreHi,
      fun a ha => hUPre.memAbove a (by unfold UserSecurity.inSpan at ha; have := hL.mLo; omega),
      fun hgt => absurd hgt hPos⟩

/-! ===========================================================================
    SECTION 3: COMPILED U4 (`compiled_handleLiquidate_liqFee_exact_and_bounded`)
    =========================================================================== -/

/-- **Compiled U4 (`compiled_handleLiquidate_liqFee_exact_and_bounded`)**:
    Directly on compiled `Program.handleLiquidate input s = .ok () s'` (`Program.lean:1866–1911`):
    1. Extracts the exact post-refresh state `sRef`, `slotIdx`, `shortfall`, `freeCap`, `legLock`,
       `legMm`, `posPnl`, `availCap`, `eq`, `markP`, `adlSide`, `closeEff`, `notional`, `maxFee`,
       `liqFee`, `sPreFee`, and `sPostFee` (zero unconstrained existentials).
    2. Proves the ACTUAL `liqFee` computed and debited by `Program.handleLiquidate` satisfies:
       - **(a)** `liqFee.toNat = liqFeeFormula maxFee.toNat legMm.toNat eq.toNat availCap.toNat shortfall.toNat`,
       - **(b)** `liqFee.toNat ≤ maxFee.toNat` AND `liqFee.toNat ≤ availCap.toNat`,
       - **(c)** `feeFree + feeLock = liqFee` with `feeFree ≤ freeCap` and `feeLock ≤ legLock`, AND
         whenever `liqFee > 0` (under valid layout, disjointness, and SPL Token v1 runtime law),
         `sPostFee` right after lines 1897–1910 debits `fData + PflOff.capital` by `feeFree`,
         `lp + LegOff.lockedMm` by `feeLock`, `dData + DexOff.totalCapital` by `liqFee`,
         `dData + DexOff.vaultBalance` by `liqFee`, and leaves EVERY OTHER leg's `lockedMm`
         (`otherSlot ≠ slotIdx`) bit-identical! -/
theorem compiled_handleLiquidate_liqFee_exact_and_bounded
    {input : Ptr} {s s' : SvmState}
    (hSpLo : 3072 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (h : handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (side : UInt8)
      (mid slotIdx rawClose shortfall : UInt64)
      (freeCap legLock legMm posPnl availCap eq markP adlSide closeEff notional maxFee liqFee : UInt64)
      (sClk sRef sPreFee sPostFee : SvmState),
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
      let fData := AccountView.dataPtr pfl; let lp := legPtrAt fData slotIdx
      let feeFree := if liqFee < freeCap then liqFee else freeCap
      let feeLock := liqFee - feeFree
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok liqTok s ∧ AccountView.nextCursor liqTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      getClockSlot s = .ok s.slot sClk ∧
      mid = sClk.readU64 (mData + MktOff.marketId) ∧
      findLegLoop fData mid 0 sClk = .ok slotIdx sClk ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      side = sClk.readU8 (lp + LegOff.side) ∧
      settleAndRefreshLeg dData mData fData slotIdx s.slot false true sClk = .ok shortfall sRef ∧
      freeCap = sRef.readU64 (fData + PflOff.capital) ∧ legLock = sRef.readU64 (lp + LegOff.lockedMm) ∧
      legMm = sRef.readU64 (lp + LegOff.cachedMm) ∧ posPnl = sRef.readU64 (lp + LegOff.posPnl) ∧
      rawClose = (let rawB := sClk.readU64 (lp + LegOff.rawBasis)
                  let reqQty := if ix.len ≥ 10 then s.readU64 (ix.ptr + 2) else 0
                  if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty) ∧
      availCap = freeCap + legLock ∧ availCap.toNat = freeCap.toNat + legLock.toNat ∧
      eq = availCap + posPnl ∧ eq.toNat = availCap.toNat + posPnl.toNat ∧
      liqFeeDebitBlock dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sPostFee ∧
      liqFee.toNat = liqFeeFormula maxFee.toNat legMm.toNat eq.toNat availCap.toNat shortfall.toNat ∧
      liqFee.toNat ≤ maxFee.toNat ∧ liqFee.toNat ≤ availCap.toNat ∧
      feeFree + feeLock = liqFee ∧ feeFree.toNat + feeLock.toNat = liqFee.toNat ∧
      feeFree.toNat ≤ freeCap.toNat ∧ feeLock.toNat ≤ legLock.toNat ∧
      (UserSecurity.ValidLayout1 dData mData fData →
        UserSecurity.AccMemUnchanged sRef sPreFee ∧
        markP = sRef.readU64 (mData + MktOff.markPrice) ∧
        adlSide = sRef.readU64 (mData + (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)) ∧
        closeEff.toNat = (rawClose.toNat * adlSide.toNat) / ADL_ONE.toNat ∧
        notional.toNat = (closeEff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ∧
        maxFee.toNat = (notional.toNat * (sRef.readU64 (mData + MktOff.liqFeeBps)).toNat) / BPS_DEN.toNat ∧
        (liqFee > 0 →
         UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
         UserSecurity.ValidAccBuf tokProg 0 →
         UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 dData DexOff.size →
         UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 mData MktOff.size →
         UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 fData PflOff.size →
         UserSecurity.Op12TokDisj dex mkt pfl vaultPda liqTok →
         (sPostFee.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - feeFree.toNat ∧
         (sPostFee.readU64 (lp + LegOff.lockedMm)).toNat = legLock.toNat - feeLock.toNat ∧
         (sPostFee.readU64 (dData + DexOff.totalCapital)).toNat =
           (sRef.readU64 (dData + DexOff.totalCapital)).toNat - liqFee.toNat ∧
         (sPostFee.readU64 (dData + DexOff.vaultBalance)).toNat =
           (sRef.readU64 (dData + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
         (∀ otherSlot : UInt64, otherSlot.toNat < MAX_LEGS.toNat → otherSlot ≠ slotIdx →
           sPostFee.readU64 (legPtrAt fData otherSlot + LegOff.lockedMm) =
             sRef.readU64 (legPtrAt fData otherSlot + LegOff.lockedMm)))) := by
  obtain ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, _, side,
    mid, slotIdx, rawClose, _, shortfall, freeCap, legLock, legMm, posPnl, sClk, sRef,
    hP0, hN1, hN2, hN3, hN4, hN5, hN6, _, _, hTokId, hLtNeVp, hClk,
    hMidEq, hFind, hSlotLt, hSideEq, hSettle, hFC, hLL, hLM, hPP, hRawCloseEq,
    availCap, eq, markP, adlSide, closeEff, notional, maxFee, liqFee, sPreFee, sPostFee,
    hAvEq, hAvN, hEqEq, hEqN, hLiqEq, hFeeBlk, _, hOfL⟩ :=
    handleLiquidate_peel_prefix hSpLo hSpHi h
  have ⟨hForm, hLeMax, hLeAv, hSumU, hSumN, hFfLeFc, hFlLeLk⟩ :=
    liqFee_formula_and_split maxFee legMm eq freeCap legLock availCap shortfall hAvN
  rw [← hLiqEq] at hForm hLeMax hLeAv hSumU hSumN hFfLeFc hFlLeLk
  refine ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, side,
    mid, slotIdx, rawClose, shortfall,
    freeCap, legLock, legMm, posPnl, availCap, eq, markP, adlSide, closeEff, notional, maxFee, liqFee,
    sClk, sRef, sPreFee, sPostFee,
    hP0, hN1, hN2, hN3, hN4, hN5, hN6, hClk, hMidEq, hFind, hSlotLt, hSideEq,
    hSettle, hFC, hLL, hLM, hPP, hRawCloseEq,
    hAvEq, hAvN, hEqEq, hEqN, hFeeBlk, hForm, hLeMax, hLeAv, hSumU, hSumN, hFfLeFc, hFlLeLk, fun hL => ?_⟩
  have ⟨hRRef, hUPre, hSpPreLo, hSpPreHi, hMP, hAdl, hCl, hNt, hMF⟩ := hOfL hL
  refine ⟨hUPre, hMP, hAdl, hCl, hNt, hMF, fun hPos hSplLaw hTpBuf hTpD hTpM hTpP hTokDisj => ?_⟩
  exact (liqFeeDebitBlock_post_state hL hSlotLt hTokId hLtNeVp hRRef hUPre hSpPreLo hSpPreHi
    hFC hLL (by omega) hTpBuf hTpD hTpM hTpP hSplLaw (fun _ => hTokDisj) hFeeBlk).2.2.2 hPos

/-! ===========================================================================
    SECTION 4: COMPILED U6 (`compiled_handleLiquidate_mode0_adl_proRata_bounded`)
    =========================================================================== -/

private abbrev Mode0AdlPost (mData : Ptr) (side : UInt8) (sRef s' : SvmState) : Prop :=
  ∃ (eff oiL' oiS' rL' rS' adlL' adlS' : UInt64),
    let oiLPre  := sRef.readU64 (mData + MktOff.oiLong)
    let oiSPre  := sRef.readU64 (mData + MktOff.oiShort)
    let rOpp'   := if side == SIDE_LONG then rS'   else rL'
    let oiOpp'  := if side == SIDE_LONG then oiS'  else oiL'
    let adlOpp' := if side == SIDE_LONG then adlS' else adlL'
    eff.toNat ≤ oiLPre.toNat ∧ eff.toNat ≤ oiSPre.toNat ∧
    oiL'.toNat = oiLPre.toNat - eff.toNat ∧ oiS'.toNat = oiSPre.toNat - eff.toNat ∧
    s'.readU64 (mData + MktOff.oiLong) = oiL' ∧
    s'.readU64 (mData + MktOff.oiShort) = oiS' ∧
    s'.readU64 (mData + MktOff.rawBasisLong) = rL' ∧
    s'.readU64 (mData + MktOff.rawBasisShort) = rS' ∧
    s'.readU64 (mData + MktOff.adlLong) = adlL' ∧
    s'.readU64 (mData + MktOff.adlShort) = adlS' ∧
    oiL'.toNat ≤ rL'.toNat ∧ oiS'.toNat ≤ rS'.toNat ∧
    (0 < rL'.toNat → adlL'.toNat * rL'.toNat ≤ ADL_ONE.toNat * oiL'.toNat) ∧
    (0 < rS'.toNat → adlS'.toNat * rS'.toNat ≤ ADL_ONE.toNat * oiS'.toNat) ∧
    (∀ legRaws : List Nat, 0 < rOpp'.toNat → listSum legRaws ≤ rOpp'.toNat →
      listSum (legRaws.map (fun q => mulDivNat q adlOpp'.toNat ADL_ONE.toNat)) ≤ oiOpp'.toNat) ∧
    (∀ (legQtys : List Nat) (adlOld : Nat),
      0 < adlOld → adlOpp'.toNat ≤ adlOld →
      (adlOld - adlOpp'.toNat) * listSum legQtys ≤ eff.toNat * adlOld →
      listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlOpp'.toNat) adlOld)) ≤ eff.toNat)

/-- **Compiled U6 (`compiled_handleLiquidate_mode0_adl_proRata_bounded`)**:
    Directly on compiled `Program.handleLiquidate input s = .ok () s'` (`Program.lean:1950–1987`):
    Whenever `mode = 0` (under valid layout, disjointness, and SPL Token v1 runtime law):
    1. Extracts the exact `eff`, `oiL'`, `oiS'`, `rL'`, `rS'`, `adlL'`, `adlS'` written to `mData`
       (with `oiL' = oiL_pre - eff`, `oiS' = oiS_pre - eff`, zero unconstrained existentials)
       and proves all 6 persist bit-for-bit in the FINAL state `s'`.
    2. Proves `oiL' ≤ rL'` and `oiS' ≤ rS'`.
    3. Via `T10.compiled_deriveAdlU64_rounds_down`, proves the ACTUAL stored `adlL'` and `adlS'` satisfy:
       - `0 < rL'.toNat → adlL'.toNat * rL'.toNat ≤ ADL_ONE.toNat * oiL'.toNat`,
       - `0 < rS'.toNat → adlS'.toNat * rS'.toNat ≤ ADL_ONE.toNat * oiS'.toNat`.
    4. Proves for ANY list of surviving opposite-side legs `legRaws` (`listSum legRaws ≤ rOpp'`),
       total post-ADL effective OI is `≤ oiOpp'`, AND directly instantiates
       `LeanSVM.Verify.proRata_adl_sum_le_shortfall` with the compiled `adlOpp'`! -/
theorem compiled_handleLiquidate_mode0_adl_proRata_bounded
    {input : Ptr} {s s' : SvmState}
    (hSpLo : 3072 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (h : handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (side : UInt8)
      (mid slotIdx shortfall : UInt64) (sClk sRef : SvmState),
      let mode : UInt8 := if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
      let fData := AccountView.dataPtr pfl; let lp := legPtrAt fData slotIdx
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok liqTok s ∧ AccountView.nextCursor liqTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      getClockSlot s = .ok s.slot sClk ∧
      mid = sClk.readU64 (mData + MktOff.marketId) ∧
      findLegLoop fData mid 0 sClk = .ok slotIdx sClk ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      side = sClk.readU8 (lp + LegOff.side) ∧
      settleAndRefreshLeg dData mData fData slotIdx s.slot false true sClk = .ok shortfall sRef ∧
      (mode = 0 →
       UserSecurity.ValidLayout1 dData mData fData →
       UserSecurity.ValidAccBuf tokProg 0 →
       UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 dData DexOff.size →
       UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 mData MktOff.size →
       UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 fData PflOff.size →
       UserSecurity.Op12TokDisj dex mkt pfl vaultPda liqTok →
       Mode0AdlPost mData side sRef s') := by
  obtain ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, mode, side,
    mid, slotIdx, rawClose, remRaw, shortfall, freeCap, legLock, legMm, posPnl, sClk, sRef,
    hP0, hN1, hN2, hN3, hN4, hN5, hN6, hModeEq, _, hTokId, hLtNeVp, hClk,
    hMidEq, hFind, hSlotLt, hSideEq, hSettle, hFC, hLL, _, _, _,
    availCap, eq, _, _, _, _, maxFee, liqFee, sPreFee, sPostFee,
    _, hAvN, _, _, hLiqEq, hFeeBlk, hMode0Tail, hOfL⟩ :=
    handleLiquidate_peel_prefix hSpLo hSpHi h
  have hLiqLeAv : liqFee.toNat ≤ freeCap.toNat + legLock.toNat := by
    have ⟨_, _, hLeAv, _⟩ := liqFee_formula_and_split maxFee legMm eq freeCap legLock availCap shortfall hAvN
    rw [← hLiqEq] at hLeAv; omega
  refine ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, side,
    mid, slotIdx, shortfall, sClk, sRef,
    hP0, hN1, hN2, hN3, hN4, hN5, hN6, hClk, hMidEq, hFind, hSlotLt, hSideEq, hSettle,
    fun hm0 hL hTpBuf hTpD hTpM hTpP hTokDisj => ?_⟩
  have hM0 : mode = 0 := hModeEq.trans hm0
  have ⟨hRRef, hUPre, hSpPreLo, hSpPreHi, _⟩ := hOfL hL
  have ⟨hSpPostLo, hSpPostHi, hPostM, _⟩ := liqFeeDebitBlock_post_state hL hSlotLt hTokId hLtNeVp hRRef hUPre
    hSpPreLo hSpPreHi hFC hLL hLiqLeAv hTpBuf hTpD hTpM hTpP hSplLaw (fun _ => hTokDisj) hFeeBlk
  have hTail := hMode0Tail hM0; unfold liqMode0Tail at hTail
  obtain ⟨oiL, _, hm1, km1⟩ := UserSecurity.bind_ok_elim hTail; have ⟨hOiLPost, hsm1⟩ := UserSecurity.loadU64_ok_pure hm1; rw [hsm1] at km1
  obtain ⟨oiS, _, hm2, km2⟩ := UserSecurity.bind_ok_elim km1; have ⟨hOiSPost, hsm2⟩ := UserSecurity.loadU64_ok_pure hm2; rw [hsm2] at km2
  have hOiLRef : oiL = sRef.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) :=
    hOiLPost.trans (UserSecurity.readU64_eq_of_memEqRange sPostFee sRef rfl rfl hPostM hL.mHi (by decide))
  have hOiSRef : oiS = sRef.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) :=
    hOiSPost.trans (UserSecurity.readU64_eq_of_memEqRange sPostFee sRef rfl rfl hPostM hL.mHi (by decide))
  obtain ⟨rL, _, hm3, km3⟩ := UserSecurity.bind_ok_elim km2; rw [(UserSecurity.loadU64_ok_pure hm3).2] at km3
  obtain ⟨rS, _, hm4, km4⟩ := UserSecurity.bind_ok_elim km3; rw [(UserSecurity.loadU64_ok_pure hm4).2] at km4
  obtain ⟨effProp, a5, ha5, ka5⟩ := UserSecurity.bind_ok_elim km4
  have ⟨hUa5, hSpA5⟩ := UserSecurity.proportionalOiForRawU64_ok_accUnchanged (by omega) hSpPostHi ha5
  obtain ⟨rL', _, ha6, ka6⟩ := UserSecurity.bind_ok_elim ka5; rw [(UserSecurity.checkedSub64_ok_pure ha6).2.2.2] at ka6
  obtain ⟨rS', _, ha7, ka7⟩ := UserSecurity.bind_ok_elim ka6; rw [(UserSecurity.checkedSub64_ok_pure ha7).2.2.2] at ka7
  have hAfterSnap : ∀ (eff : UInt64) (b0 : SvmState),
      eff.toNat ≤ oiL.toNat → eff.toNat ≤ oiS.toNat →
      1200 ≤ b0.stackSp.toNat → b0.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat →
      (do
        let oiL' := oiL - eff; let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
        storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
        storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
        storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
        storeU64 (AccountView.dataPtr mkt) MktOff.adlLong  (← deriveAdlU64 oiL' rL')
        storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← deriveAdlU64 oiS' rS')
        if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
          storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
        let lp := legPtrAt (AccountView.dataPtr pfl) slotIdx
        storeU64 lp LegOff.rawBasis remRaw
        if remRaw == 0 then
          storeU8 lp LegOff.side SIDE_FLAT
          subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
        syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx s.slot
        freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall) b0 = .ok () s' →
      Mode0AdlPost (AccountView.dataPtr mkt) side sRef s' := by
    intro eff b0 hEffLeL hEffLeS hSpB0Lo hSpB0Hi kb0
    let oiL' := oiL - eff; let oiS' := oiS - eff
    obtain ⟨_, _, hb1, kb1⟩ := UserSecurity.bind_ok_elim kb0
    have ⟨hLeB, hsb1⟩ := UserSecurity.require_ok_elim hb1; rw [hsb1] at kb1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hLeB
    have hOiLLe : oiL'.toNat ≤ rL'.toNat := UInt64.le_iff_toNat_le.mp hLeB.1
    have hOiSLe : oiS'.toNat ≤ rS'.toNat := UInt64.le_iff_toNat_le.mp hLeB.2
    obtain ⟨_, b2, hb2, kb2⟩ := UserSecurity.bind_ok_elim kb1; have hsb2 := UserSecurity.storeU64_ok_pure hb2
    obtain ⟨_, b3, hb3, kb3⟩ := UserSecurity.bind_ok_elim kb2; have hsb3 := UserSecurity.storeU64_ok_pure hb3
    obtain ⟨_, b4, hb4, kb4⟩ := UserSecurity.bind_ok_elim kb3; have hsb4 := UserSecurity.storeU64_ok_pure hb4
    obtain ⟨_, b5, hb5, kb5⟩ := UserSecurity.bind_ok_elim kb4; have hsb5 := UserSecurity.storeU64_ok_pure hb5
    have hSpB5 : b5.stackSp = b0.stackSp := by rw [hsb5, hsb4, hsb3, hsb2]; rfl
    obtain ⟨adlL', b6, hb6, kb6⟩ := UserSecurity.bind_ok_elim kb5
    have ⟨hUb6, hSpB6⟩ := UserSecurity.deriveAdlU64_ok_accUnchanged (by rw [hSpB5]; omega) (by rw [hSpB5]; exact hSpB0Hi) hb6
    have hAdlLBound : 0 < rL'.toNat → adlL'.toNat * rL'.toNat ≤ ADL_ONE.toNat * oiL'.toNat :=
      fun hPos => deriveAdlU64_rounds_down_of_le (by rw [hSpB5]; omega) hOiLLe hPos hb6
    obtain ⟨_, b7, hb7, kb7⟩ := UserSecurity.bind_ok_elim kb6; have hsb7 := UserSecurity.storeU64_ok_pure hb7
    have hSpB7 : b7.stackSp = b6.stackSp := by rw [hsb7]; rfl
    obtain ⟨adlS', b8, hb8, kb8⟩ := UserSecurity.bind_ok_elim kb7
    have ⟨hUb8, hSpB8⟩ := UserSecurity.deriveAdlU64_ok_accUnchanged (by rw [hSpB7]; rw [hSpB5] at hSpB6; omega)
      (by rw [hSpB7]; exact Nat.le_trans hUb6.stackLe (by rw [hSpB5]; exact hSpB0Hi)) hb8
    have hAdlSBound : 0 < rS'.toNat → adlS'.toNat * rS'.toNat ≤ ADL_ONE.toNat * oiS'.toNat :=
      fun hPos => deriveAdlU64_rounds_down_of_le (by rw [hSpB7]; rw [hSpB5] at hSpB6; omega) hOiSLe hPos hb8
    obtain ⟨_, b9, hb9, kb9⟩ := UserSecurity.bind_ok_elim kb8; have hsb9 := UserSecurity.storeU64_ok_pure hb9
    have hSpB9 : b9.stackSp = b8.stackSp := by rw [hsb9]; rfl
    have hRdAcc : ∀ {st1 st2 : SvmState} (off : UInt64), UserSecurity.AccMemUnchanged st1 st2 → off.toNat + 8 ≤ MktOff.size.toNat →
        st2.readU64 (AccountView.dataPtr mkt + off) = st1.readU64 (AccountView.dataPtr mkt + off) := fun off hU hoff => by
      have := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by have := hL.mHi; omega)
      exact hU.readU64_eq _ (by have := hL.mLo; omega) (by have := hL.mHi; omega)
    have hB9OiL : b9.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = oiL' := by
      rw [hsb9, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlShort MktOff.oiLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.oiLong hUb8 (by decide),
          hsb7, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlLong MktOff.oiLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.oiLong hUb6 (by decide),
          hsb5, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.rawBasisShort MktOff.oiLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hsb4, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.rawBasisLong MktOff.oiLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hsb3, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.oiShort MktOff.oiLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hsb2, UserSecurity.readU64_writeU64_same_pure]
    have hB9OiS : b9.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = oiS' := by
      rw [hsb9, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlShort MktOff.oiShort _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.oiShort hUb8 (by decide),
          hsb7, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlLong MktOff.oiShort _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.oiShort hUb6 (by decide),
          hsb5, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.rawBasisShort MktOff.oiShort _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hsb4, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.rawBasisLong MktOff.oiShort _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hsb3, UserSecurity.readU64_writeU64_same_pure]
    have hB9RL : b9.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) = rL' := by
      rw [hsb9, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlShort MktOff.rawBasisLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.rawBasisLong hUb8 (by decide),
          hsb7, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlLong MktOff.rawBasisLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.rawBasisLong hUb6 (by decide),
          hsb5, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.rawBasisShort MktOff.rawBasisLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hsb4, UserSecurity.readU64_writeU64_same_pure]
    have hB9RS : b9.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) = rS' := by
      rw [hsb9, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlShort MktOff.rawBasisShort _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.rawBasisShort hUb8 (by decide),
          hsb7, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlLong MktOff.rawBasisShort _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.rawBasisShort hUb6 (by decide), hsb5, UserSecurity.readU64_writeU64_same_pure]
    have hB9AdlL : b9.readU64 (AccountView.dataPtr mkt + MktOff.adlLong) = adlL' := by
      rw [hsb9, UserSecurity.readU64_writeU64_sameAcc_disj _ _ MktOff.adlShort MktOff.adlLong _ MktOff.size hL.mHi (by decide) (by decide) (by decide),
          hRdAcc MktOff.adlLong hUb8 (by decide), hsb7, UserSecurity.readU64_writeU64_same_pure]
    have hB9AdlS : b9.readU64 (AccountView.dataPtr mkt + MktOff.adlShort) = adlS' := by rw [hsb9, UserSecurity.readU64_writeU64_same_pure]
    have h256 : MktOff.oiLong.toNat = 256 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    have hMZ : MktOff.size.toNat = 416 := rfl
    have hOiA := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.oiLong (by have := hL.mHi; omega)
    have hInMkt : ∀ a, UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.oiLong) 48 a →
        UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a := fun a ha =>
      UserSecurity.inSpan_sub_offset hL.mHi (by decide) ha
    have hNotPfl : ∀ a, UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.oiLong) 48 a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a := fun a ha =>
      spansDisjoint_not_in hL.mp (hInMkt a ha)
    have hLegB := legPtrAt_toNat hL.pHi hSlotLt
    have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
    -- Join point after `if remRaw == 0 then ...` (at `t2`):
    have hAfterFlat : ∀ (t2 : SvmState), t2.stackSp = b9.stackSp →
        (∀ a, UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.oiLong) 48 a → t2.mem a = b9.mem a) →
        (do
          syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx s.slot
          freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
          log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall) t2 = .ok () s' →
        Mode0AdlPost (AccountView.dataPtr mkt) side sRef s' := by
      intro t2 hSpT2 hT2Mem kt2
      obtain ⟨_, t3, ht3, kt3⟩ := UserSecurity.bind_ok_elim kt2
      obtain ⟨_, t4, ht4, kt4⟩ := UserSecurity.bind_ok_elim kt3
      have hLogM := (UserSecurity.log64_ok_pure kt4).1
      have hSpT2Lo : 48 ≤ t2.stackSp.toNat := by
        rw [hSpT2, hSpB9]; rw [hSpB7] at hSpB8; rw [hSpB5] at hSpB6; omega
      have hSpT2Hi : t2.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat := by
        rw [hSpT2, hSpB9]
        exact Nat.le_trans hUb8.stackLe (by rw [hSpB7]; exact Nat.le_trans hUb6.stackLe (by rw [hSpB5]; exact hSpB0Hi))
      have hSyncOut := syncLegMargins_preserves_outside_pfl hL.pHi hSlotLt hSpT2Lo hSpT2Hi ht3
      have hFreeOut := freeLegIfEmpty_preserves_outside_pfl hL.pHi hSlotLt ht4
      have hFinSpan : ∀ a, UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.oiLong) 48 a → s'.mem a = b9.mem a := fun a ha => by
        have hLoA : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
          have hmA := hInMkt a ha; unfold UserSecurity.inSpan at hmA; have := hL.mLo; omega
        rw [hLogM, hFreeOut a (hNotPfl a ha), hSyncOut a hLoA (hNotPfl a ha), hT2Mem a ha]
      have hFinRead : ∀ off : UInt64, 256 ≤ off.toNat → off.toNat + 8 ≤ 304 →
          s'.readU64 (AccountView.dataPtr mkt + off) = b9.readU64 (AccountView.dataPtr mkt + off) := fun off h1 h2 => by
        have hOffA := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by have := hL.mHi; omega)
        exact UserSecurity.readU64_eq_of_mem_span_pure s' b9 (AccountView.dataPtr mkt + off) (by have := hL.mHi; omega)
          (fun a ha1 ha2 => hFinSpan a ⟨by omega, by omega⟩)
      refine ⟨eff, oiL', oiS', rL', rS', adlL', adlS',
        by rw [← hOiLRef]; exact hEffLeL, by rw [← hOiSRef]; exact hEffLeS,
        by rw [← hOiLRef]; exact UserSecurity.u64_sub_toNat_noWrap' oiL eff hEffLeL,
        by rw [← hOiSRef]; exact UserSecurity.u64_sub_toNat_noWrap' oiS eff hEffLeS,
        by rw [hFinRead MktOff.oiLong (by decide) (by decide), hB9OiL],
        by rw [hFinRead MktOff.oiShort (by decide) (by decide), hB9OiS],
        by rw [hFinRead MktOff.rawBasisLong (by decide) (by decide), hB9RL],
        by rw [hFinRead MktOff.rawBasisShort (by decide) (by decide), hB9RS],
        by rw [hFinRead MktOff.adlLong (by decide) (by decide), hB9AdlL],
        by rw [hFinRead MktOff.adlShort (by decide) (by decide), hB9AdlS],
        hOiLLe, hOiSLe, hAdlLBound, hAdlSBound, fun legRaws hPos hSum => ?_,
        fun legQtys adlOld hOldPos hAdlLe hGlob =>
          proRata_adl_sum_le_shortfall legQtys adlOld _ eff.toNat hOldPos hAdlLe hGlob⟩
      by_cases hSideL : (side == SIDE_LONG) = true
      · simp only [hSideL, ↓reduceIte] at hPos hSum ⊢
        exact proRata_surviving_effective_le_oi legRaws adlS'.toNat oiS'.toNat rS'.toNat (hAdlSBound hPos) hSum
      · simp only [hSideL, Bool.false_eq_true, ↓reduceIte] at hPos hSum ⊢
        exact proRata_surviving_effective_le_oi legRaws adlL'.toNat oiL'.toNat rL'.toNat (hAdlLBound hPos) hSum
    -- Join point after `if rL' == 0 && rS' == 0 && totalPosPnl == 0 then storeU8 deficitMode 0` (at `b10`):
    have hAfterDef : ∀ (b10 : SvmState), b10.stackSp = b9.stackSp →
        (∀ a, UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.oiLong) 48 a → b10.mem a = b9.mem a) →
        (do
          let lp := legPtrAt (AccountView.dataPtr pfl) slotIdx
          storeU64 lp LegOff.rawBasis remRaw
          if remRaw == 0 then
            storeU8 lp LegOff.side SIDE_FLAT
            subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
          syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx s.slot
          freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
          log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall) b10 = .ok () s' →
        Mode0AdlPost (AccountView.dataPtr mkt) side sRef s' := by
      intro b10 hSpB10 hB10Mem kb10
      obtain ⟨_, t1, ht1, kt1⟩ := UserSecurity.bind_ok_elim kb10; have hst1 := UserSecurity.storeU64_ok_pure ht1
      have hSpT1 : t1.stackSp = b9.stackSp := by rw [hst1]; exact hSpB10
      have hLegOut : ∀ a, UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.oiLong) 48 a → t1.mem a = b9.mem a := fun a ha => by
        have hR : LegOff.rawBasis.toNat = 48 := rfl
        have := UserSecurity.u64_add_toNat_noWrap (legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis (by have := hL.pHi; omega)
        rw [hst1, UserSecurity.mem_writeU64_outside_pure b10 _ a remRaw (by have := hL.pHi; omega) (fun ⟨h1, h2⟩ => hNotPfl a ha ⟨by omega, by omega⟩),
            hB10Mem a ha]
      by_cases hrr : (remRaw == 0) = true
      · simp only [hrr, ↓reduceIte] at kt1
        obtain ⟨_, u1, hu1, ku1⟩ := UserSecurity.bind_ok_elim kt1; have hsu1 := UserSecurity.storeU8_ok_pure hu1
        obtain ⟨_, t2, ht2, kt2⟩ := UserSecurity.bind_ok_elim ku1; have hsu2 := (UserSecurity.subU64At_ok_pure ht2).2
        have hSd : LegOff.side.toNat = 1 := rfl; have hAl : MktOff.activeLegs.toNat = 336 := rfl
        have hSdA := UserSecurity.u64_add_toNat_noWrap (legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.side (by have := hL.pHi; omega)
        have hAlA := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.activeLegs (by have := hL.mHi; omega)
        exact hAfterFlat t2 (by rw [hsu2, hsu1]; exact hSpT1) (fun a ha => by
          rw [hsu2, UserSecurity.mem_writeU64_outside_pure u1 _ a _ (by have := hL.mHi; omega) (fun ⟨h1, _⟩ => by unfold UserSecurity.inSpan at ha; omega),
              hsu1, UserSecurity.mem_writeU8_other t1 _ a _ (fun heq => hNotPfl a ha ⟨by rw [heq]; omega, by rw [heq]; omega⟩),
              hLegOut a ha]) kt2
      · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at kt1
        exact hAfterFlat t1 hSpT1 hLegOut kt1
    by_cases hz : (rL' == 0 && rS' == 0) = true
    · simp only [hz, Bool.true_and] at kb9
      obtain ⟨tp, _, htp, ktp⟩ := UserSecurity.bind_ok_elim kb9; rw [(UserSecurity.loadU64_ok_pure htp).2] at ktp
      by_cases htp0 : (tp == 0) = true
      · simp only [htp0, ↓reduceIte] at ktp
        obtain ⟨_, b10, hb10, kb10⟩ := UserSecurity.bind_ok_elim ktp; have hsb10 := UserSecurity.storeU8_ok_pure hb10
        have h5 : MktOff.deficitMode.toNat = 5 := rfl
        have hDf := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.deficitMode (by have := hL.mHi; omega)
        exact hAfterDef b10 (by rw [hsb10]; rfl) (fun a ⟨h1, _⟩ => by
          rw [hsb10]; exact UserSecurity.mem_writeU8_other b9 _ a 0 (fun heq => by rw [heq] at h1; omega)) kb10
      · simp only [htp0, Bool.false_eq_true, ↓reduceIte] at ktp
        exact hAfterDef b9 rfl (fun _ _ => rfl) ktp
    · simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at kb9
      exact hAfterDef b9 rfl (fun _ _ => rfl) kb9
  let minOi := if oiL < oiS then oiL else oiS
  let eff0 := if effProp < minOi then effProp else minOi
  have hMinLeL : minOi.toNat ≤ oiL.toNat := by
    dsimp only [minOi]; by_cases hlt : oiL < oiS
    · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hlt, ↓reduceIte]; exact Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
  have hMinLeS : minOi.toNat ≤ oiS.toNat := by
    dsimp only [minOi]; by_cases hlt : oiL < oiS
    · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
    · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
  have hEff0LeMin : eff0.toNat ≤ minOi.toNat := by
    dsimp only [eff0]; by_cases hlt : effProp < minOi
    · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
    · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
  by_cases hLt : eff0 < minOi
  · replace ka7 := ite_true_exec hLt ka7
    have hSpA5Hi := Nat.le_trans hUa5.stackLe hSpPostHi
    obtain ⟨adl1, b1, hb1, kb1⟩ := UserSecurity.bind_ok_elim ka7
    have ⟨hUb1, hSpB1⟩ := UserSecurity.deriveAdlU64_ok_accUnchanged (by omega) hSpA5Hi hb1
    obtain ⟨adl2, b2, hb2, kb2⟩ := UserSecurity.bind_ok_elim kb1
    have ⟨hUb2, hSpB2⟩ := UserSecurity.deriveAdlU64_ok_accUnchanged (by omega) (Nat.le_trans hUb1.stackLe hSpA5Hi) hb2
    by_cases hc : ((decide (rL' > 0) && (adl1 == 0)) || (decide (rS' > 0) && (adl2 == 0))) = true
    · simp only [hc, ↓reduceIte] at kb2
      exact hAfterSnap minOi b2 hMinLeL hMinLeS (by omega) (Nat.le_trans hUb2.stackLe (Nat.le_trans hUb1.stackLe hSpA5Hi)) kb2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at kb2
      exact hAfterSnap eff0 b2 (Nat.le_trans hEff0LeMin hMinLeL) (Nat.le_trans hEff0LeMin hMinLeS)
        (by omega) (Nat.le_trans hUb2.stackLe (Nat.le_trans hUb1.stackLe hSpA5Hi)) kb2
  · replace ka7 := ite_false_exec hLt ka7
    exact hAfterSnap eff0 a5 (Nat.le_trans hEff0LeMin hMinLeL) (Nat.le_trans hEff0LeMin hMinLeS)
      (by omega) (Nat.le_trans hUa5.stackLe hSpPostHi) ka7

/-! ===========================================================================
    SECTION 5: COMPILED M4 MULTI-STEP TRACE (`EwmaFillTrace`)
    =========================================================================== -/

/-- Exact natural-number absolute difference `|a - b|`. -/
def natAbsDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- Exact compiled per-fill absolute step bound for `Program.updatePremiumEwma` within
    the clamped invariant band `[PREM_ZERO - maxMoveBps*100, PREM_ZERO + maxMoveBps*100]`. -/
def ewmaMaxStep (maxMoveBps : Nat) : Nat :=
  mulDivNat (2 * (maxMoveBps * 100)) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat

/-- Multi-fill trace whose steps execute the ACTUAL compiled `Program.updatePremiumEwma`,
    recording the fill count `N`, cumulative fees paid `totalFees`, and per-fill fee floor `minFee`. -/
inductive EwmaFillTrace (mData : Ptr) (maxMoveBps : UInt64) (minFee : Nat) (s₀ : SvmState) :
    Nat → Nat → SvmState → Prop where
  | refl (hMmb : s₀.readU64 (mData + MktOff.maxMoveBps) = maxMoveBps) :
      EwmaFillTrace mData maxMoveBps minFee s₀ 0 0 s₀
  | step {N totalFees : Nat} {s s' : SvmState}
      (qty execPrice markP oiRef fee : UInt64)
      (hPrev : EwmaFillTrace mData maxMoveBps minFee s₀ N totalFees s)
      (hSpLo : 24 ≤ s.stackSp.toNat)
      (hSpHi : s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
      (hFeeGe : minFee ≤ fee.toNat)
      (hStep : updatePremiumEwma mData qty execPrice markP oiRef fee s = .ok () s') :
      EwmaFillTrace mData maxMoveBps minFee s₀ (N + 1) (totalFees + fee.toNat) s'

/-- `Program.updatePremiumEwma` never modifies `mData + MktOff.maxMoveBps` (offset `192`,
    strictly disjoint from `MktOff.premiumEwma` at offset `408`). -/
private theorem updatePremiumEwma_preserves_maxMoveBps
    {mData qty execPrice markP oiRef fee : UInt64} {s s' : SvmState}
    (hSpLo : 24 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (hMLo : UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat)
    (hMHi : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (h : updatePremiumEwma mData qty execPrice markP oiRef fee s = .ok () s') :
    s'.readU64 (mData + MktOff.maxMoveBps) = s.readU64 (mData + MktOff.maxMoveBps) := by
  have hRd : ∀ {st1 st2 : SvmState}, UserSecurity.AccMemUnchanged st1 st2 →
      st2.readU64 (mData + MktOff.maxMoveBps) = st1.readU64 (mData + MktOff.maxMoveBps) := fun hU => by
    have : MktOff.maxMoveBps.toNat = 192 := rfl; have : MktOff.size.toNat = 416 := rfl
    have := UserSecurity.u64_add_toNat_noWrap mData MktOff.maxMoveBps (by omega)
    exact hU.readU64_eq _ (by omega) (by omega)
  unfold updatePremiumEwma at h
  by_cases hE : (execPrice == 0 || fee == 0 || oiRef == 0 || markP == 0) = true
  · simp only [hE, ↓reduceIte] at h; cases h; rfl
  · simp only [hE, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨cfg, _, h1, k1⟩ := UserSecurity.bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k1
    by_cases hCfg : (cfg == 0) = true
    · simp only [hCfg, ↓reduceIte] at k1; cases k1; rfl
    · simp only [hCfg, Bool.false_eq_true, ↓reduceIte] at k1
      obtain ⟨rs, s2, h2, k2⟩ := UserSecurity.bind_ok_elim k1
      have ⟨hU2, _, _⟩ := UserSecurity.mulDiv64_ok_accUnchanged (by omega) hSpHi h2
      have hsp2 := UserSecurity.mulDiv64_stack_drop (by omega) h2
      obtain ⟨mmb, _, h3, k3⟩ := UserSecurity.bind_ok_elim k2; rw [(UserSecurity.loadU64_ok_pure h3).2] at k3
      obtain ⟨rw_, s4, h4, k4⟩ := UserSecurity.bind_ok_elim k3
      have ⟨hU4, _, _⟩ := UserSecurity.mulDiv64_ok_accUnchanged (by omega) (Nat.le_trans hU2.stackLe hSpHi) h4
      have hsp4 := UserSecurity.mulDiv64_stack_drop (by omega) h4
      have hSp4Hi := Nat.le_trans (hU2.trans hU4).stackLe hSpHi
      let wEff := if rw_ < MAX_PREM_WEIGHT_E6 then rw_ else MAX_PREM_WEIGHT_E6
      by_cases hW0 : (wEff == 0) = true
      · simp only [wEff] at hW0; simp only [hW0, ↓reduceIte] at k4; cases k4; exact hRd (hU2.trans hU4)
      · simp only [wEff] at hW0; simp only [hW0, Bool.false_eq_true, ↓reduceIte] at k4
        obtain ⟨cb, _, h5, k5⟩ := UserSecurity.bind_ok_elim k4; rw [(UserSecurity.loadU64_ok_pure h5).2] at k5
        let cur := if cb == 0 then PREM_ZERO else cb
        let sample := if execPrice ≥ markP then PREM_ZERO + (if rs < mmb * 100 then rs else mmb * 100)
                      else PREM_ZERO - (if rs < mmb * 100 then rs else mmb * 100)
        have hStore : ∀ (s6 : SvmState) (nb : UInt64), UserSecurity.AccMemUnchanged s4 s6 →
            storeU64 mData MktOff.premiumEwma nb s6 = .ok () s' →
            s'.readU64 (mData + MktOff.maxMoveBps) = s.readU64 (mData + MktOff.maxMoveBps) := fun s6 nb hU6 hst => by
          have hs' := UserSecurity.storeU64_ok_pure hst; subst s'
          rw [UserSecurity.readU64_writeU64_sameAcc_disj s6 mData MktOff.premiumEwma MktOff.maxMoveBps nb MktOff.size
                hMHi (by decide) (by decide) (by decide), hRd ((hU2.trans hU4).trans hU6)]
        by_cases hGe : sample ≥ cur
        · simp only [sample, cur] at hGe; simp only [hGe, ↓reduceIte] at k5
          obtain ⟨_, s6a, h6a, k6a⟩ := UserSecurity.bind_ok_elim k5
          obtain ⟨nb, _, h6b, k6b⟩ := UserSecurity.bind_ok_elim k6a; injection h6b with _ hs6b; subst hs6b
          exact hStore s6a nb (UserSecurity.mulDiv64_ok_accUnchanged (by omega) hSp4Hi h6a).1 k6b
        · simp only [sample, cur] at hGe; simp only [hGe, ↓reduceIte] at k5
          obtain ⟨_, s6a, h6a, k6a⟩ := UserSecurity.bind_ok_elim k5
          obtain ⟨nb, _, h6b, k6b⟩ := UserSecurity.bind_ok_elim k6a; injection h6b with _ hs6b; subst hs6b
          exact hStore s6a nb (UserSecurity.mulDiv64_ok_accUnchanged (by omega) hSp4Hi h6a).1 k6b

/-- **Compiled M4 Multi-Step Trace (`compiled_updatePremiumEwma_trace_drift_bounded`)**:
    By induction on `EwmaFillTrace` (whose steps execute the ACTUAL compiled `Program.updatePremiumEwma`),
    starting inside the clamped band `[PREM_ZERO - maxMoveBps*100, PREM_ZERO + maxMoveBps*100]`
    (trivially satisfied at genesis `premiumEwma = 0` where `normPrem 0 = PREM_ZERO`):
    1. `maxMoveBps` and the clamped premium band are invariant across all `N` fills,
    2. Total absolute drift `|prem_N - prem_0| ≤ N * ewmaMaxStep maxMoveBps`,
    3. Cumulative fees satisfy `N * minFee ≤ totalFees`,
    4. Total drift is fee-bounded: `|prem_N - prem_0| * minFee ≤ totalFees * ewmaMaxStep maxMoveBps`! -/
theorem compiled_updatePremiumEwma_trace_drift_bounded
    {mData maxMoveBps : UInt64} {minFee N totalFees : Nat} {s₀ sₙ : SvmState}
    (hMLo : UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat)
    (hMHi : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hNoOvMax : maxMoveBps.toNat * 100 < PREM_ZERO.toNat)
    (hInitBand : PREM_ZERO.toNat - maxMoveBps.toNat * 100 ≤ normPrem (s₀.readU64 (mData + MktOff.premiumEwma)) ∧
                 normPrem (s₀.readU64 (mData + MktOff.premiumEwma)) ≤ PREM_ZERO.toNat + maxMoveBps.toNat * 100)
    (hTr : EwmaFillTrace mData maxMoveBps minFee s₀ N totalFees sₙ) :
    let prem₀ := normPrem (s₀.readU64 (mData + MktOff.premiumEwma))
    let premₙ := normPrem (sₙ.readU64 (mData + MktOff.premiumEwma))
    let maxStep := ewmaMaxStep maxMoveBps.toNat
    sₙ.readU64 (mData + MktOff.maxMoveBps) = maxMoveBps ∧
    (PREM_ZERO.toNat - maxMoveBps.toNat * 100 ≤ premₙ ∧ premₙ ≤ PREM_ZERO.toNat + maxMoveBps.toNat * 100) ∧
    natAbsDiff premₙ prem₀ ≤ N * maxStep ∧
    N * minFee ≤ totalFees ∧
    natAbsDiff premₙ prem₀ * minFee ≤ totalFees * maxStep := by
  induction hTr with
  | refl hMmb =>
    exact ⟨hMmb, hInitBand, by unfold natAbsDiff; simp, by simp, by unfold natAbsDiff; simp⟩
  | @step k fees s s' qty execPrice markP oiRef fee _ hSpLo hSpHi hFeeGe hStep ih =>
    obtain ⟨hMmbS, ⟨hBandLo, hBandHi⟩, hDriftPrev, hFeesPrev, _⟩ := ih
    have hMmb' : s'.readU64 (mData + MktOff.maxMoveBps) = maxMoveBps :=
      (updatePremiumEwma_preserves_maxMoveBps hSpLo hSpHi hMLo hMHi hStep).trans hMmbS
    have hSingle := m4_updatePremiumEwma_single_fill_bound hSpLo hSpHi hMLo hMHi
      (by rw [hMmbS]; exact hNoOvMax) hStep
    have ⟨hUp, hDn⟩ := hSingle.2
    rw [hMmbS] at hUp hDn
    dsimp only at hBandLo hBandHi hDriftPrev hUp hDn ⊢
    generalize normPrem (s₀.readU64 (mData + MktOff.premiumEwma)) = p₀ at hInitBand hDriftPrev ⊢
    generalize normPrem (s.readU64 (mData + MktOff.premiumEwma)) = pCur at hBandLo hBandHi hDriftPrev hUp hDn
    generalize normPrem (s'.readU64 (mData + MktOff.premiumEwma)) = pNxt at hUp hDn ⊢
    have hMWLePS : MAX_PREM_WEIGHT_E6.toNat ≤ POS_SCALE.toNat := by decide
    have hPSPos : 0 < POS_SCALE.toNat := by decide
    have hBand' : PREM_ZERO.toNat - maxMoveBps.toNat * 100 ≤ pNxt ∧
        pNxt ≤ PREM_ZERO.toNat + maxMoveBps.toNat * 100 := by
      by_cases hle : pCur ≤ pNxt
      · have h1 := hUp hle; rw [Nat.min_eq_left hBandHi] at h1
        have h2 := mulDivNat_le_of_mul_le (a := PREM_ZERO.toNat + maxMoveBps.toNat * 100 - pCur) hPSPos (Nat.mul_le_mul_left _ hMWLePS)
        omega
      · have h1 := hDn (by omega); rw [Nat.min_eq_right hBandLo] at h1
        have h2 := mulDivNat_le_of_mul_le (a := pCur - (PREM_ZERO.toNat - maxMoveBps.toNat * 100)) hPSPos (Nat.mul_le_mul_left _ hMWLePS)
        omega
    have hStepBound : natAbsDiff pNxt pCur ≤ ewmaMaxStep maxMoveBps.toNat := by
      unfold natAbsDiff ewmaMaxStep
      by_cases hle : pNxt ≤ pCur
      · simp only [hle, ↓reduceIte]
        have h1 := hDn hle; rw [Nat.min_eq_right hBandLo] at h1
        exact Nat.le_trans h1 (mulDivNat_mono_left (by omega))
      · simp only [hle, ↓reduceIte]
        have h1 := hUp (by omega); rw [Nat.min_eq_left hBandHi] at h1
        exact Nat.le_trans h1 (mulDivNat_mono_left (by omega))
    have hTri : natAbsDiff pNxt p₀ ≤ natAbsDiff pNxt pCur + natAbsDiff pCur p₀ := by
      unfold natAbsDiff; split <;> split <;> split <;> omega
    have hDrift' : natAbsDiff pNxt p₀ ≤ (k + 1) * ewmaMaxStep maxMoveBps.toNat := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hFees' : (k + 1) * minFee ≤ fees + fee.toNat := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨hMmb', hBand', hDrift', hFees',
      m4_ewma_n_fills_drift_bounded_by_fees (k + 1) (ewmaMaxStep maxMoveBps.toNat) minFee
        (natAbsDiff pNxt p₀) (fees + fee.toNat) hDrift' hFees'⟩

end Percolator.Verify.U4U6Compiled
