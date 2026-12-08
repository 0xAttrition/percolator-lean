/-
  Percolator.Verify.T12TriggerPrice — **T12 Trigger Execution Price Specification**:
  Directly verifies compiled `SolanaM` helper `Percolator.LimitMatcher.computeTriggerExecPrice`
  (used by `tryFillOrderSlot` for Stop-Loss, Take-Profit, Trailing-Stop, and TWAP orders):
    - `computeTriggerExecPrice_spec`: exact compiled specification for all `limitP`, `makerIsBuy`,
      `markP`, `maxMoveDelta`, and `slippageBps`, plus exact stack/memory frame preservation
      (and `s' = s` when `slippageBps = 0`).
    - `computeTriggerExecPrice_zero_slippage_exact_mark`: when `slippageBps = 0`, `0 < markP.toNat`,
      and `(limitP = 0 ∨ markP respects limitP)`, compiled `computeTriggerExecPrice` returns
      `execP = markP` with `s' = s`.
    - `computeTriggerExecPrice_band_clamped`: whenever `execP ≠ 0` and `(makerIsBuy = true ∨ 0 < markP.toNat)`,
      `natAbsDiff execP.toNat markP.toNat ≤ maxMoveDelta.toNat`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.LimitMatcher

namespace Percolator.Verify.T12TriggerPrice

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open Percolator
open Percolator.LimitMatcher
open Percolator.Verify

private theorem u64_one_toNat : (1 : UInt64).toNat = 1 := rfl
private theorem u64_zero_toNat : (0 : UInt64).toNat = 0 := rfl

private theorem u64_not_lt {a b : UInt64} (h : ¬(a < b)) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)

private theorem u64_not_le {a b : UInt64} (h : ¬(a ≤ b)) : b.toNat < a.toNat :=
  Nat.lt_of_not_le fun hle => h (UInt64.le_iff_toNat_le.mpr hle)

private theorem if_pure {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (pure a : SolanaM α) else pure b) = pure (if c then a else b) := by
  split <;> rfl

/-- **T12D (`computeTriggerExecPrice_spec`)**:
    Exact compiled `SolanaM` specification of `LimitMatcher.computeTriggerExecPrice`:
    - Pure on `slippageBps = 0` (`s' = s`), and in general preserves all memory outside the 8-byte
      `mulDiv64` stack scratch `[s.stackSp - 8, s.stackSp)`.
    - Characterizes `execP` exactly in terms of
      `slip = min (if 0 < slippageBps.toNat then mulDivNat markP.toNat slippageBps.toNat BPS_DEN.toNat else 0) maxMoveDelta.toNat`. -/
theorem computeTriggerExecPrice_spec
    {makerIsBuy : Bool} {markP maxMoveDelta limitP slippageBps execP : UInt64} {s s' : SvmState}
    (hSp : slippageBps ≠ 0 → 8 ≤ s.stackSp.toNat)
    (hOk : LimitMatcher.computeTriggerExecPrice makerIsBuy markP maxMoveDelta limitP slippageBps s =
      .ok execP s') :
    let slip := min
      (if 0 < slippageBps.toNat then mulDivNat markP.toNat slippageBps.toNat BPS_DEN.toNat else 0)
      maxMoveDelta.toNat
    (slippageBps = 0 → s' = s) ∧
    (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) ∧
    (limitP = 0 →
      (makerIsBuy = true → execP.toNat = markP.toNat + slip) ∧
      (makerIsBuy = false → execP.toNat = if markP.toNat > slip then markP.toNat - slip else 1)) ∧
    (limitP ≠ 0 →
      (makerIsBuy = true →
        (execP ≠ 0 →
          markP.toNat ≤ execP.toNat ∧ execP.toNat ≤ limitP.toNat ∧ execP.toNat - markP.toNat ≤ slip) ∧
        (limitP.toNat < markP.toNat → execP = 0)) ∧
      (makerIsBuy = false →
        (execP ≠ 0 →
          limitP.toNat ≤ execP.toNat ∧
          (0 < markP.toNat → execP.toNat ≤ markP.toNat) ∧
          ((0 < markP.toNat ∨ slip < markP.toNat) → markP.toNat - execP.toNat ≤ slip)) ∧
        (0 < markP.toNat → markP.toNat < limitP.toNat → execP = 0))) := by
  unfold LimitMatcher.computeTriggerExecPrice at hOk
  have ⟨slipRaw, s1, hSlipRawNat, hZeroS1, hSp1, hMem1, hRest⟩ :
      ∃ slipRaw s1,
      slipRaw.toNat =
        (if 0 < slippageBps.toNat then mulDivNat markP.toNat slippageBps.toNat BPS_DEN.toNat else 0) ∧
      (slippageBps = 0 → s1 = s) ∧
      (s1.stackSp = s.stackSp ∨ s1.stackSp = s.stackSp - 8) ∧
      (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s1.mem x = s.mem x) ∧
      (let slip := if slipRaw < maxMoveDelta then slipRaw else maxMoveDelta
       let jp := fun rawExec =>
         if (limitP == 0) = true then pure rawExec
         else if makerIsBuy = true then
           if rawExec ≤ limitP then pure rawExec else if markP ≤ limitP then pure limitP else pure 0
         else if rawExec ≥ limitP then pure rawExec else if markP ≥ limitP then pure limitP else pure 0
       if makerIsBuy = true then checkedAdd64 markP slip >>= jp
       else pure (if markP > slip then markP - slip else 1) >>= jp) s1 = .ok execP s' := by
    by_cases hPos : slippageBps > 0
    · simp only [hPos, ↓reduceIte] at hOk; rw [do_bind_ok_iff] at hOk
      rcases hOk with ⟨slipRaw, s1, hSlipRaw, hRest⟩
      have hNe : slippageBps ≠ 0 := fun h0 => by subst h0; exact absurd hPos (by decide)
      have hPosNat : 0 < slippageBps.toNat := UInt64.lt_iff_toNat_lt.mp hPos
      have ⟨_, hEq, hSp', hMem'⟩ := Math.mulDiv64_ok_spec markP slippageBps BPS_DEN slipRaw s s1 (hSp hNe) hSlipRaw
      exact ⟨slipRaw, s1, by simp only [hPosNat, ↓reduceIte]; exact hEq, fun h0 => absurd h0 hNe, hSp', hMem', hRest⟩
    · simp only [hPos, ↓reduceIte] at hOk; rw [do_bind_ok_iff] at hOk
      rcases hOk with ⟨slipRaw, s1, hSlipRaw, hRest⟩
      rcases (do_pure_ok_iff ..).mp hSlipRaw with ⟨rfl, rfl⟩
      have hBps0 : slippageBps.toNat = 0 := by have := u64_not_lt hPos; rw [u64_zero_toNat] at this; omega
      exact ⟨0, s1, by simp [hBps0], fun _ => rfl, Or.inl rfl, fun _ _ => rfl, hRest⟩
  let slipU := if slipRaw < maxMoveDelta then slipRaw else maxMoveDelta
  have hSlipUNat : slipU.toNat =
      min (if 0 < slippageBps.toNat then mulDivNat markP.toNat slippageBps.toNat BPS_DEN.toNat else 0)
        maxMoveDelta.toNat := by
    rw [← hSlipRawNat]
    by_cases hlt : slipRaw < maxMoveDelta
    · have := UInt64.lt_iff_toNat_lt.mp hlt; simp only [slipU, hlt, ↓reduceIte]; omega
    · have := u64_not_lt hlt; simp only [slipU, hlt, ↓reduceIte]; omega
  dsimp only at hRest
  have ⟨rawExec, s2, hS2, hRawNat, hTail⟩ :
      ∃ (rawExec : UInt64) (s2 : SvmState), s2 = s1 ∧
      rawExec.toNat = (if makerIsBuy = true then markP.toNat + slipU.toNat
         else if markP.toNat > slipU.toNat then markP.toNat - slipU.toNat else 1) ∧
      ((if (limitP == 0) = true then pure rawExec
        else if makerIsBuy = true then
          if rawExec ≤ limitP then pure rawExec else if markP ≤ limitP then pure limitP else pure 0
        else if rawExec ≥ limitP then pure rawExec else if markP ≥ limitP then pure limitP else pure 0) : SolanaM UInt64) s2 = .ok execP s' := by
    cases makerIsBuy
    · simp only [Bool.false_eq_true, ↓reduceIte] at hRest; rw [do_bind_ok_iff] at hRest
      rcases hRest with ⟨rawExec, s2, hRaw, hTail⟩; rcases (do_pure_ok_iff ..).mp hRaw with ⟨rfl, hEqS⟩
      refine ⟨_, s2, hEqS, ?_, hTail⟩
      change (if markP > slipU then markP - slipU else 1).toNat = _
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hGt : markP > slipU
      · have hGtNat := UInt64.lt_iff_toNat_lt.mp hGt; simp only [hGt, ↓reduceIte, hGtNat]
        exact u64_sub_toNat_noWrap (by omega)
      · have hLeNat := u64_not_lt hGt
        simp only [hGt, ↓reduceIte, show ¬(markP.toNat > slipU.toNat) by omega]; exact u64_one_toNat
    · simp only [↓reduceIte] at hRest; rw [do_bind_ok_iff] at hRest
      rcases hRest with ⟨rawExec, s2, hRaw, hTail⟩
      rcases (checkedAdd64_ok_iff ..).mp hRaw with ⟨_, _, hAddNat, hEqS⟩
      exact ⟨rawExec, s2, hEqS, hAddNat, hTail⟩
  subst s2
  simp only [if_pure] at hTail
  rcases (do_pure_ok_iff ..).mp hTail with ⟨rfl, rfl⟩
  refine ⟨hZeroS1, hSp1, hMem1, ?_, ?_⟩
  · intro hL0; rw [← hSlipUNat]; cases makerIsBuy <;> simp [beq_iff_eq.mpr hL0, hRawNat]
  · intro hLNe
    have hBne : (limitP == 0) = false := beq_false_of_ne hLNe
    rw [← hSlipUNat]
    refine ⟨?_, ?_⟩
    · rintro rfl; simp only [hBne, ↓reduceIte, Bool.false_eq_true] at hRawNat ⊢
      constructor
      · intro hNz
        by_cases hRL : rawExec ≤ limitP
        · have := UInt64.le_iff_toNat_le.mp hRL; simp only [hRL, ↓reduceIte]; omega
        · have := u64_not_le hRL
          by_cases hML : markP ≤ limitP
          · have := UInt64.le_iff_toNat_le.mp hML; simp only [hRL, hML, ↓reduceIte]; omega
          · simp only [hRL, hML, ↓reduceIte] at hNz; exact absurd rfl hNz
      · intro hLt
        have hNR : ¬(rawExec ≤ limitP) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
        have hNM : ¬(markP ≤ limitP) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
        simp [hNR, hNM]
    · rintro rfl; simp only [hBne, ↓reduceIte, Bool.false_eq_true] at hRawNat ⊢
      constructor
      · intro hNz
        by_cases hRL : limitP ≤ rawExec
        · have hRLNat := UInt64.le_iff_toNat_le.mp hRL; simp only [hRL, ↓reduceIte]
          refine ⟨hRLNat, fun hPos => ?_, fun hOr => ?_⟩
          · split at hRawNat <;> omega
          · rcases hOr with hPos | hSlip <;> (split at hRawNat <;> omega)
        · have := u64_not_le hRL
          by_cases hML : limitP ≤ markP
          · have hMLNat := UInt64.le_iff_toNat_le.mp hML; simp only [hRL, hML, ↓reduceIte]
            refine ⟨Nat.le_refl _, fun _ => hMLNat, fun hOr => ?_⟩
            rcases hOr with hPos | hSlip <;> (split at hRawNat <;> omega)
          · simp only [hRL, hML, ↓reduceIte] at hNz; exact absurd rfl hNz
      · intro hPos hLt
        have hRawLe : rawExec.toNat ≤ markP.toNat := by split at hRawNat <;> omega
        have hNR : ¬(limitP ≤ rawExec) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
        have hNM : ¬(limitP ≤ markP) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
        simp [hNR, hNM]

/-- **T12E (`computeTriggerExecPrice_zero_slippage_exact_mark`)**:
    When `slippageBps = 0`, `0 < markP.toNat`, and either `limitP = 0` or `markP` respects `limitP`,
    compiled `LimitMatcher.computeTriggerExecPrice` ALWAYS succeeds with `execP = markP` and `s' = s`. -/
theorem computeTriggerExecPrice_zero_slippage_exact_mark
    (makerIsBuy : Bool) (markP maxMoveDelta limitP : UInt64) (s : SvmState)
    (hMarkPos : 0 < markP.toNat)
    (hLim : limitP = 0 ∨ (if makerIsBuy then markP ≤ limitP else limitP ≤ markP)) :
    LimitMatcher.computeTriggerExecPrice makerIsBuy markP maxMoveDelta limitP 0 s = .ok markP s := by
  unfold LimitMatcher.computeTriggerExecPrice
  have hBps : ¬((0 : UInt64) > 0) := by decide
  have hSlip0 : (if (0 : UInt64) < maxMoveDelta then (0 : UInt64) else maxMoveDelta) = 0 := by
    by_cases h : (0 : UInt64) < maxMoveDelta
    · simp [h]
    · have h0 : maxMoveDelta.toNat = 0 := by have := u64_not_lt h; rw [u64_zero_toNat] at this; omega
      simp [UInt64.toNat_inj.mp (h0.trans u64_zero_toNat.symm)]
  simp only [hBps, ↓reduceIte]
  dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure]; rw [hSlip0]
  cases makerIsBuy
  · simp only [Bool.false_eq_true, ↓reduceIte] at hLim ⊢
    have hGt : markP > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [u64_zero_toNat]; exact hMarkPos)
    dsimp only [SolanaM.bind, SolanaM.pure]; simp only [hGt, ↓reduceIte, UInt64.sub_zero]
    rcases hLim with rfl | hR
    · simp [SolanaM.pure]
    · by_cases hL0 : (limitP == 0) = true <;> simp [hL0, hR, SolanaM.pure]
  · simp only [↓reduceIte] at hLim ⊢
    have hAdd : checkedAdd64 markP 0 s = .ok markP s :=
      (checkedAdd64_ok_iff markP 0 markP s s).mpr
        ⟨by rw [u64_zero_toNat, Nat.add_zero]; exact markP.toNat_lt, by simp, by simp, rfl⟩
    change SolanaM.bind (checkedAdd64 markP 0) _ s = .ok markP s; unfold SolanaM.bind; rw [hAdd]
    rcases hLim with rfl | hR
    · simp [SolanaM.pure]
    · by_cases hL0 : (limitP == 0) = true <;> simp [hL0, hR, SolanaM.pure]

/-- **T12F (`computeTriggerExecPrice_band_clamped`)**:
    Whenever `computeTriggerExecPrice` returns a nonzero `execP` and `(makerIsBuy = true ∨ 0 < markP.toNat)`,
    the execution price never deviates from `markP` by more than `maxMoveDelta`. -/
theorem computeTriggerExecPrice_band_clamped
    {makerIsBuy : Bool} {markP maxMoveDelta limitP slippageBps execP : UInt64} {s s' : SvmState}
    (hSp : slippageBps ≠ 0 → 8 ≤ s.stackSp.toNat)
    (hOk : LimitMatcher.computeTriggerExecPrice makerIsBuy markP maxMoveDelta limitP slippageBps s =
      .ok execP s')
    (hNz : execP ≠ 0)
    (hPos : makerIsBuy = true ∨ 0 < markP.toNat) :
    natAbsDiff execP.toNat markP.toNat ≤ maxMoveDelta.toNat := by
  have ⟨_, _, _, hL0, hLNe⟩ := computeTriggerExecPrice_spec hSp hOk
  unfold natAbsDiff
  by_cases hLim0 : limitP = 0
  · obtain ⟨hBuy, hSell⟩ := hL0 hLim0
    cases makerIsBuy
    · have hPos' : 0 < markP.toNat := by rcases hPos with h | h; cases h; exact h
      have hEq := hSell rfl
      by_cases hGt : markP.toNat > min (if 0 < slippageBps.toNat then mulDivNat markP.toNat slippageBps.toNat BPS_DEN.toNat else 0) maxMoveDelta.toNat
      · simp only [hGt, ↓reduceIte] at hEq; split <;> omega
      · simp only [hGt, ↓reduceIte] at hEq; split <;> omega
    · have hEq := hBuy rfl; split <;> omega
  · obtain ⟨hBuy, hSell⟩ := hLNe hLim0
    cases makerIsBuy
    · have hPos' : 0 < markP.toNat := by rcases hPos with h | h; cases h; exact h
      obtain ⟨_, hUp, hDiff⟩ := (hSell rfl).1 hNz
      have := hUp hPos'; have := hDiff (Or.inl hPos'); split <;> omega
    · obtain ⟨_, _, hDiff⟩ := (hBuy rfl).1 hNz; split <;> omega

end Percolator.Verify.T12TriggerPrice
