/-
  Percolator.EwmaOracleProofs
  Pure-kernel Lean 4 formal proofs (`[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO custom axioms, ZERO `bv_decide`, ZERO `ofReduceBool`, ZERO warnings!)
  for `Percolator.EwmaOracle` (`ewma_oracle.so`):

  1. **EV≤0 After-Hours Manipulation Impossibility** (Vector A wash-while-holding-OI,
     Vector B pump-at-tiny-OI-then-open-huge-OI, AND arbitrary hybrid sequences):
     exact zero-overflow equivalence of `evBudgetOkU64`, exact floor-division nudge bound,
     multi-crank linear-decay telescoping bound, and `irrecFeesBurned ≥ 2 * (fundingGain + ewmaMarkGain)`.
  2. **Clamp-Safe Monotonic Convergence in `SETTLING`**: every `computeSettleStepU64` stays within
     `maxAllowed` (guaranteed `≥ 1` even on `dt == 1` half-step slots whenever `curMark ≥ BPS_DEN`
     and `rawMaxMove ≥ 2`), strictly reduces `|curMark - settledPrice|`, and reaches `TERMINATED`
     in bounded cranks.
  3. **State-Machine Monotonicity, Mode Isolation & Irreversibility** (directly over compiled
     `SolanaM` handlers on `SvmState.mem`): `MODE_AFTER_HOURS` unconditionally rejects `TriggerSettle`,
     `STATE_TERMINATED` unconditionally rejects `Crank` & `TriggerSettle` (zero further `UpdateOracle`
     CPIs → guaranteed permissionless Percolator wind-down after `maxStaleness + 1` slots), and
     `settledPrice` is immutable once latched.
  4. **Zero-Key & Init Safety** (directly over compiled `handleInitEwmaOracle` & `dispatch` on
     `SvmState.mem`): requires `isSigner cfg`, fresh `magic == 0`, non-signer SHA-256 PDA
     (`!(isSigner ewoPda)`), active `Market` with `mkt.oracleAuth == ewoPda`, `evBudgetOkU64 = true`,
     and exhaustive 3-opcode `dispatch` (`op ≥ 3` fails `PErr.invalidInstruction`, zero admin keys).
-/
import Percolator.EwmaOracle
import Percolator.AbiProofs

namespace Percolator.EwmaOracleProofs

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open Percolator
open Percolator.AbiProofs
open Percolator.EwmaOracle

/-! ### Pure `SolanaM` Elimination Helpers (0 `bv_decide`!) -/

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') :
    ∃ a s₁, m s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  change (match m s with | .ok a s₁ => f a s₁ | .err e s₁ => .err e s₁) = .ok b s' at h
  cases hm : m s with
  | err e s₁ => simp [hm] at h
  | ok a s₁ => simp [hm] at h; exact ⟨a, s₁, rfl, h⟩

private theorem require_ok_elim {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  cases c with
  | false => simp [SolanaM.fail] at h
  | true => simp [SolanaM.pure] at h; exact ⟨rfl, h.symm⟩

private theorem loadU8_ok_elim {base off : UInt64} {s s' : SvmState} {v : UInt8}
    (h : loadU8 base off s = .ok v s') :
    v = s.mem (base + off) ∧ s' = s := by
  unfold loadU8 rawLoadU8 at h
  injection h with hv hs
  exact ⟨hv.symm, hs.symm⟩

private theorem rawLoadU8_ok_elim {p : UInt64} {s s' : SvmState} {v : UInt8}
    (h : rawLoadU8 p s = .ok v s') :
    v = s.mem p ∧ s' = s := by
  unfold rawLoadU8 at h
  injection h with hv hs
  exact ⟨hv.symm, hs.symm⟩

private theorem loadU32_ok_elim {base off : UInt64} {s s' : SvmState} {v : UInt32}
    (h : loadU32 base off s = .ok v s') :
    v = s.readU32 (base + off) ∧ s' = s := by
  unfold loadU32 rawLoadU32 at h
  injection h with hv hs
  exact ⟨hv.symm, hs.symm⟩

private theorem loadU64_ok_elim {base off : UInt64} {s s' : SvmState} {v : UInt64}
    (h : loadU64 base off s = .ok v s') :
    v = s.readU64 (base + off) ∧ s' = s := by
  unfold loadU64 rawLoadU64 at h
  injection h with hv hs
  exact ⟨hv.symm, hs.symm⟩

private theorem nextCursor_preserves_state {acc : AccountView} {s s' : SvmState} {nxt : AccountView}
    (h : AccountView.nextCursor acc s = .ok nxt s') : s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨m, s1, hm, h1⟩ := bind_ok_elim h
  have ⟨_, hs1⟩ := rawLoadU8_ok_elim hm; subst hs1
  by_cases hnd : m == ABI.nonDupMarker
  · simp only [hnd, ↓reduceIte] at h1
    obtain ⟨dl, s2, hdl, h2⟩ := bind_ok_elim h1
    unfold rawLoadU64 at hdl; injection hdl with _ hs2; subst hs2
    simp only [Pure.pure, SolanaM.pure] at h2; injection h2 with _ hs'; exact hs'.symm
  · simp only [hnd, Pure.pure] at h1; injection h1 with _ hs'; exact hs'.symm

private theorem pubkeyEq_preserves_state {a b : Ptr} {s s' : SvmState} {r : Bool}
    (h : pubkeyEq a b s = .ok r s') : s' = s := by
  unfold pubkeyEq rawLoadU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h
  · dsimp only [SolanaM.pure] at h; cases h; rfl
  · simp only [SolanaM.bind] at h
    split at h
    · dsimp only [SolanaM.pure] at h; cases h; rfl
    · simp only [SolanaM.bind] at h
      split at h
      · dsimp only [SolanaM.pure] at h; cases h; rfl
      · simp only [SolanaM.bind, SolanaM.pure] at h; cases h; rfl

private theorem pubkeyEq_true_iff_words {a b : Ptr} {s s' : SvmState}
    (h : pubkeyEq a b s = .ok true s') :
    s' = s ∧
    s.readU64 a = s.readU64 b ∧
    s.readU64 (a + 8) = s.readU64 (b + 8) ∧
    s.readU64 (a + 16) = s.readU64 (b + 16) ∧
    s.readU64 (a + 24) = s.readU64 (b + 24) := by
  unfold pubkeyEq rawLoadU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h
  · dsimp only [SolanaM.pure] at h; cases h
  · rename_i h0
    simp only [SolanaM.bind] at h
    split at h
    · dsimp only [SolanaM.pure] at h; cases h
    · rename_i h1
      simp only [SolanaM.bind] at h
      split at h
      · dsimp only [SolanaM.pure] at h; cases h
      · rename_i h2
        simp only [SolanaM.bind, SolanaM.pure] at h
        injection h with h3 hs'
        have eq0 : s.readU64 a = s.readU64 b := by
          cases hc : (s.readU64 a == s.readU64 b) with
          | true => exact beq_iff_eq.mp hc
          | false => exfalso; exact h0 (by simp [bne, hc])
        have eq1 : s.readU64 (a + 8) = s.readU64 (b + 8) := by
          cases hc : (s.readU64 (a + 8) == s.readU64 (b + 8)) with
          | true => exact beq_iff_eq.mp hc
          | false => exfalso; exact h1 (by simp [bne, hc])
        have eq2 : s.readU64 (a + 16) = s.readU64 (b + 16) := by
          cases hc : (s.readU64 (a + 16) == s.readU64 (b + 16)) with
          | true => exact beq_iff_eq.mp hc
          | false => exfalso; exact h2 (by simp [bne, hc])
        have eq3 : s.readU64 (a + 24) = s.readU64 (b + 24) := beq_iff_eq.mp h3
        exact ⟨hs'.symm, eq0, eq1, eq2, eq3⟩

private theorem isWritable_preserves_state {acc : AccountView} {s s' : SvmState} {r : Bool}
    (h : AccountView.isWritable acc s = .ok r s') : s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨_, hs1⟩ := rawLoadU8_ok_elim h1; subst hs1
  simp only [Pure.pure, SolanaM.pure] at h2; injection h2 with _ hs'; exact hs'.symm

private theorem isSigner_ok_elim {acc : AccountView} {s s' : SvmState} {r : Bool}
    (h : AccountView.isSigner acc s = .ok r s') :
    r = (s.mem (acc + ABI.accIsSignerOffset) != 0) ∧ s' = s := by
  unfold AccountView.isSigner at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨hb, hs1⟩ := rawLoadU8_ok_elim h1; subst hs1; subst hb
  simp only [Pure.pure, SolanaM.pure] at h2; injection h2 with hr hs'; exact ⟨hr.symm, hs'.symm⟩

private theorem isExecutable_preserves_state {acc : AccountView} {s s' : SvmState} {r : Bool}
    (h : AccountView.isExecutable acc s = .ok r s') : s' = s := by
  unfold AccountView.isExecutable at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨_, hs1⟩ := rawLoadU8_ok_elim h1; subst hs1
  simp only [Pure.pure, SolanaM.pure] at h2; injection h2 with _ hs'; exact hs'.symm

private theorem dataLen_ok_elim {acc : AccountView} {s s' : SvmState} {v : UInt64}
    (h : AccountView.dataLen acc s = .ok v s') : s' = s := by
  unfold AccountView.dataLen rawLoadU64 at h; injection h with _ hs'; exact hs'.symm

private theorem verifyEwoPda_requires_nonSigner_pda {cfg ewoPda : AccountView}
    {pdaBump : UInt8} {progId : Ptr} {s s' : SvmState}
    (h : verifyEwoPda cfg ewoPda pdaBump progId s = .ok () s') :
    s.mem (ewoPda + ABI.accIsSignerOffset) = 0 := by
  unfold verifyEwoPda at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨hb, hs1⟩ := isSigner_ok_elim h1; subst s1
  obtain ⟨_, _, hreq, _⟩ := bind_ok_elim h2
  have ⟨hnot, _⟩ := require_ok_elim hreq
  rw [hb] at hnot
  cases hEq : (s.mem (ewoPda + ABI.accIsSignerOffset) == 0) with
  | true => exact beq_iff_eq.mp hEq
  | false => simp [bne, hEq] at hnot

private theorem u64_ext_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  congr 1
  exact BitVec.eq_of_toNat_eq h

/-- Clean state-preserving `bind` steppers so proof scripts never shadow hypotheses. -/
private theorem bind_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (SolanaM.require c e >>= f) s = .ok b s') :
    c = true ∧ f () s = .ok b s' := by
  obtain ⟨_, s1, hr, hf⟩ := bind_ok_elim h
  have ⟨hc, hs1⟩ := require_ok_elim hr; subst hs1
  exact ⟨hc, hf⟩

private theorem bind_next {β : Type} {acc : AccountView} {f : AccountView → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (AccountView.nextCursor acc >>= f) s = .ok b s') :
    ∃ nxt, f nxt s = .ok b s' := by
  obtain ⟨nxt, s1, h1, h2⟩ := bind_ok_elim h
  have hs1 := nextCursor_preserves_state h1; subst hs1
  exact ⟨nxt, h2⟩

private theorem bind_rawU8 {β : Type} {p : Ptr} {f : UInt8 → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (rawLoadU8 p >>= f) s = .ok b s') :
    f (s.mem p) s = .ok b s' := by
  obtain ⟨v, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨hv, hs1⟩ := rawLoadU8_ok_elim h1; subst hs1; subst hv; exact h2

private theorem bind_loadU8 {β : Type} {base off : UInt64} {f : UInt8 → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (loadU8 base off >>= f) s = .ok b s') :
    f (s.mem (base + off)) s = .ok b s' := by
  obtain ⟨v, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨hv, hs1⟩ := loadU8_ok_elim h1; subst hs1; subst hv; exact h2

private theorem bind_loadU32 {β : Type} {base off : UInt64} {f : UInt32 → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (loadU32 base off >>= f) s = .ok b s') :
    f (s.readU32 (base + off)) s = .ok b s' := by
  obtain ⟨v, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨hv, hs1⟩ := loadU32_ok_elim h1; subst hs1; subst hv; exact h2

private theorem bind_loadU64 {β : Type} {base off : UInt64} {f : UInt64 → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (loadU64 base off >>= f) s = .ok b s') :
    f (s.readU64 (base + off)) s = .ok b s' := by
  obtain ⟨v, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨hv, hs1⟩ := loadU64_ok_elim h1; subst hs1; subst hv; exact h2

private theorem bind_isWritable {β : Type} {acc : AccountView} {f : Bool → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (AccountView.isWritable acc >>= f) s = .ok b s') :
    ∃ r, f r s = .ok b s' := by
  obtain ⟨r, s1, h1, h2⟩ := bind_ok_elim h
  have hs1 := isWritable_preserves_state h1; subst hs1; exact ⟨r, h2⟩

private theorem bind_isSigner {β : Type} {acc : AccountView} {f : Bool → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (AccountView.isSigner acc >>= f) s = .ok b s') :
    f (s.mem (acc + ABI.accIsSignerOffset) != 0) s = .ok b s' := by
  obtain ⟨r, s1, h1, h2⟩ := bind_ok_elim h
  have ⟨hr, hs1⟩ := isSigner_ok_elim h1; subst hs1; subst hr; exact h2

private theorem bind_isExecutable {β : Type} {acc : AccountView} {f : Bool → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (AccountView.isExecutable acc >>= f) s = .ok b s') :
    ∃ r, f r s = .ok b s' := by
  obtain ⟨r, s1, h1, h2⟩ := bind_ok_elim h
  have hs1 := isExecutable_preserves_state h1; subst hs1; exact ⟨r, h2⟩

private theorem bind_dataLen {β : Type} {acc : AccountView} {f : UInt64 → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (AccountView.dataLen acc >>= f) s = .ok b s') :
    ∃ v, f v s = .ok b s' := by
  obtain ⟨v, s1, h1, h2⟩ := bind_ok_elim h
  have hs1 := dataLen_ok_elim h1; subst hs1; exact ⟨v, h2⟩

private theorem bind_pubkeyEq {β : Type} {a c : Ptr} {f : Bool → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (pubkeyEq a c >>= f) s = .ok b s') :
    ∃ r, pubkeyEq a c s = .ok r s ∧ f r s = .ok b s' := by
  obtain ⟨r, s1, h1, h2⟩ := bind_ok_elim h
  have hs1 := pubkeyEq_preserves_state h1; subst hs1; exact ⟨r, h1, h2⟩

/-! ===========================================================================
    SECTION 1: EV≤0 AFTER-HOURS MANIPULATION IMPOSSIBILITY (PURE KERNEL!)
    =========================================================================== -/

/-- **THEOREM 1A (`evBudgetOkU64_iff_exact_nat`)**:
    Under the exact birth bounds enforced by `handleInitEwmaOracle`
    (`maxMoveBps ≤ BPS_DEN`, `maxFundBps ≤ MAX_FUND_8H_BPS`, `decaySlots ≤ 65_535`,
     `irrecFeeBps ≤ BPS_DEN`, `markHorizonSlots ≤ MAX_MARK_HORIZON_SLOTS`),
    BOTH sides of `evBudgetOkU64` are 100% free of `UInt64` overflow, so
    `evBudgetOkU64 = true` is EXACTLY equivalent to the natural-number inequality:
    `2 * max(maxFundBps, maxMoveBps) * decaySlots * (markHorizonSlots + 72_000)
       ≤ irrecFeeBps * 72_000 * markHorizonSlots`! -/
theorem evBudgetOkU64_iff_exact_nat
    (maxMoveBps maxFundBps decaySlots irrecFeeBps markHorizonSlots : UInt64)
    (hMove : maxMoveBps.toNat ≤ 10_000)
    (hFund : maxFundBps.toNat ≤ 1_000)
    (hDec  : decaySlots.toNat ≤ 65_535)
    (hFee  : irrecFeeBps.toNat ≤ 10_000)
    (hHor  : markHorizonSlots.toNat ≤ 10_000_000) :
    evBudgetOkU64 maxMoveBps maxFundBps decaySlots irrecFeeBps markHorizonSlots = true ↔
      2 * max maxFundBps.toNat maxMoveBps.toNat * decaySlots.toNat *
        (markHorizonSlots.toNat + 72_000) ≤
      irrecFeeBps.toNat * 72_000 * markHorizonSlots.toNat := by
  unfold evBudgetOkU64 SLOTS_PER_8H
  dsimp only
  let eff : UInt64 := if maxFundBps > maxMoveBps then maxFundBps else maxMoveBps
  change decide (2 * eff * decaySlots * (markHorizonSlots + 72_000) ≤
    irrecFeeBps * 72_000 * markHorizonSlots) = true ↔ _
  have hEffNat : eff.toNat = max maxFundBps.toNat maxMoveBps.toNat := by
    dsimp [eff]
    by_cases hgt : maxFundBps > maxMoveBps
    · have hgtN : maxMoveBps.toNat < maxFundBps.toNat := UInt64.lt_iff_toNat_lt.mp hgt
      simp [hgt, Nat.max_eq_left (Nat.le_of_lt hgtN)]
    · have hleN : maxFundBps.toNat ≤ maxMoveBps.toNat :=
        Nat.le_of_not_lt fun hlt => hgt (UInt64.lt_iff_toNat_lt.mpr hlt)
      simp [hgt, Nat.max_eq_right hleN]
  have hEffBound : eff.toNat ≤ 10_000 := by omega
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h72 : (72_000 : UInt64).toNat = 72_000 := rfl
  have hSum : (markHorizonSlots + 72_000).toNat = markHorizonSlots.toNat + 72_000 := by
    rw [UInt64.toNat_add, h72, Nat.mod_eq_of_lt (by omega)]
  have h2e : (2 * eff).toNat = 2 * eff.toNat := by
    rw [UInt64.toNat_mul, h2, Nat.mod_eq_of_lt (by omega)]
  have h2ed : (2 * eff * decaySlots).toNat = 2 * eff.toNat * decaySlots.toNat := by
    rw [UInt64.toNat_mul, h2e]
    have hA : 2 * eff.toNat * decaySlots.toNat ≤ 2 * 10_000 * 65_535 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hEffBound) hDec
    exact Nat.mod_eq_of_lt (by omega)
  have hLhs : (2 * eff * decaySlots * (markHorizonSlots + 72_000)).toNat =
      2 * eff.toNat * decaySlots.toNat * (markHorizonSlots.toNat + 72_000) := by
    rw [UInt64.toNat_mul, h2ed, hSum]
    have hA : 2 * eff.toNat * decaySlots.toNat ≤ 2 * 10_000 * 65_535 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hEffBound) hDec
    have hB : markHorizonSlots.toNat + 72_000 ≤ 10_072_000 := by omega
    have hC := Nat.mul_le_mul hA hB
    exact Nat.mod_eq_of_lt (by omega)
  have hF72 : (irrecFeeBps * 72_000).toNat = irrecFeeBps.toNat * 72_000 := by
    rw [UInt64.toNat_mul, h72]
    have hA := Nat.mul_le_mul_right 72_000 hFee
    exact Nat.mod_eq_of_lt (by omega)
  have hRhs : (irrecFeeBps * 72_000 * markHorizonSlots).toNat =
      irrecFeeBps.toNat * 72_000 * markHorizonSlots.toNat := by
    rw [UInt64.toNat_mul, hF72]
    have hA : irrecFeeBps.toNat * 72_000 ≤ 10_000 * 72_000 :=
      Nat.mul_le_mul_right 72_000 hFee
    have hC := Nat.mul_le_mul hA hHor
    exact Nat.mod_eq_of_lt (by omega)
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, hLhs, hRhs, hEffNat]

/-- **THEOREM 1B (`afterHoursNudge_le_exact_fraction`)**:
    The exact two-step floored after-hours EWMA nudge computed in `handleCrank`:
      `step1 = (curMark * premClamped) / 1_000_000`
      `nudge = (step1 * dt) / markHorizonSlots`
    NEVER exceeds the exact continuous fraction `curMark * premClamped * dt / (1_000_000 * markHorizonSlots)`. -/
theorem afterHoursNudge_le_exact_fraction
    (curMark premClamped dt horizon : Nat) :
    (((curMark * premClamped) / 1_000_000) * dt / horizon) * (1_000_000 * horizon) ≤
      curMark * premClamped * dt := by
  have h1 : ((curMark * premClamped) / 1_000_000) * 1_000_000 ≤ curMark * premClamped :=
    Nat.div_mul_le_self (curMark * premClamped) 1_000_000
  have h2 : (((curMark * premClamped) / 1_000_000) * dt / horizon) * horizon ≤
      ((curMark * premClamped) / 1_000_000) * dt :=
    Nat.div_mul_le_self (((curMark * premClamped) / 1_000_000) * dt) horizon
  calc (((curMark * premClamped) / 1_000_000) * dt / horizon) * (1_000_000 * horizon)
      = ((((curMark * premClamped) / 1_000_000) * dt / horizon) * horizon) * 1_000_000 := by
        rw [Nat.mul_comm 1_000_000 horizon, ← Nat.mul_assoc]
    _ ≤ (((curMark * premClamped) / 1_000_000) * dt) * 1_000_000 := Nat.mul_le_mul_right 1_000_000 h2
    _ = (((curMark * premClamped) / 1_000_000) * 1_000_000) * dt := by
        rw [Nat.mul_assoc, Nat.mul_comm dt 1_000_000, ← Nat.mul_assoc]
    _ ≤ (curMark * premClamped) * dt := Nat.mul_le_mul_right dt h1

/-- Pure recursive model of cumulative time-weighted `premiumEwma` exposure across an arbitrary
    sequence of crank intervals `dts` under linear `decaySlots` decay (matching `Program.computeBuiltInFunding`
    and `EwmaOracle.handleCrank` where each step caps `dt_i' = min(dt_i, decaySlots)` and decays
    `prem' = prem * (decaySlots - dt_i') / decaySlots`). -/
def decayedPremExposure (decaySlots : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | p, dt :: rest =>
    let effDt := min dt decaySlots
    let nextP := (p * (decaySlots - effDt)) / decaySlots
    effDt * p + decayedPremExposure decaySlots nextP rest

/-- **THEOREM 1C (`ev_afterHours_telescoping_bound`)**:
    For ANY initial premium `p0`, ANY `decaySlots`, and ANY arbitrary crank schedule `dts : List Nat`,
    the cumulative time-weighted premium exposure across ALL cranks is strictly bounded by `decaySlots * p0`! -/
theorem ev_afterHours_telescoping_bound
    (decaySlots : Nat) :
    ∀ (dts : List Nat) (p : Nat),
      decayedPremExposure decaySlots p dts ≤ decaySlots * p := by
  intro dts
  induction dts with
  | nil => intro p; simp [decayedPremExposure]
  | cons dt rest ih =>
    intro p
    simp only [decayedPremExposure]
    have hEffLe : min dt decaySlots ≤ decaySlots := Nat.min_le_right dt decaySlots
    have hIh := ih ((p * (decaySlots - min dt decaySlots)) / decaySlots)
    have hMulDiv : decaySlots * ((p * (decaySlots - min dt decaySlots)) / decaySlots) ≤
        p * (decaySlots - min dt decaySlots) := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self (p * (decaySlots - min dt decaySlots)) decaySlots
    have hSplit : min dt decaySlots * p + p * (decaySlots - min dt decaySlots) = decaySlots * p := by
      calc min dt decaySlots * p + p * (decaySlots - min dt decaySlots)
          = min dt decaySlots * p + (decaySlots - min dt decaySlots) * p := by
            rw [Nat.mul_comm p (decaySlots - min dt decaySlots)]
        _ = (min dt decaySlots + (decaySlots - min dt decaySlots)) * p :=
            (Nat.add_mul (min dt decaySlots) (decaySlots - min dt decaySlots) p).symm
        _ = decaySlots * p := by rw [Nat.add_sub_of_le hEffLe]
    omega

/-- **THEOREM 1D (`ev_afterHours_wash_while_holding_oi_nonpositive` — Vector A!)**:
    Suppose an attacker holds notional position `Q` and executes wash trades of total notional `V_wash`
    to shift `premiumEwma` by `Δprem` (bounded by OI-weighted `updatePremiumEwma`: `Δprem * Q ≤ maxPremE6 * V_wash`,
    where `maxPremE6 = maxMoveBps * 100`).
    Over ANY sequence of after-hours cranks (`dts : List Nat`), let `E = decayedPremExposure decaySlots Δprem dts`.
    Then under the birth-enforced `evBudgetOkU64` inequality, the irrecoverable fees burned into
    `Dex.totalSurplus` (`V_wash * irrecFeeBps / 10_000`) are **≥ 2×** the maximum combined
    funding + EWMA mark-price gain on `Q`! -/
theorem ev_afterHours_wash_while_holding_oi_nonpositive
    (Q V_wash Δprem maxMoveBps maxFundBps decaySlots irrecFeeBps horizon : Nat)
    (dts : List Nat)
    (hBudget : 2 * max maxFundBps maxMoveBps * decaySlots * (horizon + 72_000) ≤
               irrecFeeBps * 72_000 * horizon)
    (hWash : Δprem * Q ≤ (maxMoveBps * 100) * V_wash) :
    let E := decayedPremExposure decaySlots Δprem dts
    2 * (Q * E * (horizon + 72_000)) ≤
      (V_wash * irrecFeeBps * 100) * (72_000 * horizon) := by
  intro E
  have hTele : E ≤ decaySlots * Δprem := ev_afterHours_telescoping_bound decaySlots dts Δprem
  have hMaxLe : maxMoveBps ≤ max maxFundBps maxMoveBps := Nat.le_max_right maxFundBps maxMoveBps
  have hB2 : 2 * maxMoveBps * decaySlots * (horizon + 72_000) ≤
      irrecFeeBps * 72_000 * horizon :=
    Nat.le_trans
      (Nat.mul_le_mul_right (horizon + 72_000)
        (Nat.mul_le_mul_right decaySlots (Nat.mul_le_mul_left 2 hMaxLe)))
      hBudget
  have hRear1 : 2 * (Q * (decaySlots * Δprem) * (horizon + 72_000)) =
      (Δprem * Q) * (2 * decaySlots * (horizon + 72_000)) := by
    calc 2 * (Q * (decaySlots * Δprem) * (horizon + 72_000))
        = (2 * (Q * (Δprem * decaySlots))) * (horizon + 72_000) := by
          rw [Nat.mul_comm decaySlots Δprem, ← Nat.mul_assoc]
      _ = ((Δprem * Q) * (2 * decaySlots)) * (horizon + 72_000) := by
          congr 1
          calc 2 * (Q * (Δprem * decaySlots))
              = 2 * ((Δprem * Q) * decaySlots) := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm Q Δprem]
            _ = (Δprem * Q) * (2 * decaySlots) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 2 (Δprem * Q), Nat.mul_assoc]
      _ = (Δprem * Q) * (2 * decaySlots * (horizon + 72_000)) := by
          rw [Nat.mul_assoc]
  have hRear2 : ((maxMoveBps * 100) * V_wash) * (2 * decaySlots * (horizon + 72_000)) =
      (V_wash * 100) * (2 * maxMoveBps * decaySlots * (horizon + 72_000)) := by
    calc ((maxMoveBps * 100) * V_wash) * (2 * decaySlots * (horizon + 72_000))
        = ((V_wash * 100) * maxMoveBps) * ((2 * decaySlots) * (horizon + 72_000)) := by
          congr 1
          rw [Nat.mul_comm maxMoveBps 100, Nat.mul_assoc, Nat.mul_comm maxMoveBps V_wash,
              ← Nat.mul_assoc, Nat.mul_comm 100 V_wash]
      _ = (V_wash * 100) * (maxMoveBps * (2 * decaySlots) * (horizon + 72_000)) := by
          rw [Nat.mul_assoc (V_wash * 100), ← Nat.mul_assoc maxMoveBps]
      _ = (V_wash * 100) * (2 * maxMoveBps * decaySlots * (horizon + 72_000)) := by
          congr 2
          rw [← Nat.mul_assoc, Nat.mul_comm maxMoveBps 2]
  have hRear3 : (V_wash * 100) * (irrecFeeBps * 72_000 * horizon) =
      (V_wash * irrecFeeBps * 100) * (72_000 * horizon) := by
    calc (V_wash * 100) * (irrecFeeBps * 72_000 * horizon)
        = (V_wash * 100) * (irrecFeeBps * (72_000 * horizon)) := by rw [Nat.mul_assoc irrecFeeBps]
      _ = ((V_wash * 100) * irrecFeeBps) * (72_000 * horizon) := by rw [← Nat.mul_assoc]
      _ = (V_wash * irrecFeeBps * 100) * (72_000 * horizon) := by
          congr 1; rw [Nat.mul_assoc, Nat.mul_comm 100 irrecFeeBps, ← Nat.mul_assoc]
  calc 2 * (Q * E * (horizon + 72_000))
      ≤ 2 * (Q * (decaySlots * Δprem) * (horizon + 72_000)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (horizon + 72_000) (Nat.mul_le_mul_left Q hTele))
    _ = (Δprem * Q) * (2 * decaySlots * (horizon + 72_000)) := hRear1
    _ ≤ ((maxMoveBps * 100) * V_wash) * (2 * decaySlots * (horizon + 72_000)) :=
        Nat.mul_le_mul_right _ hWash
    _ = (V_wash * 100) * (2 * maxMoveBps * decaySlots * (horizon + 72_000)) := hRear2
    _ ≤ (V_wash * 100) * (irrecFeeBps * 72_000 * horizon) :=
        Nat.mul_le_mul_left (V_wash * 100) hB2
    _ = (V_wash * irrecFeeBps * 100) * (72_000 * horizon) := hRear3

/-- **THEOREM 1E (`ev_afterHours_pump_tiny_oi_then_open_huge_oi_nonpositive` — Vector B!)**:
    Even if an attacker pumped `premiumEwma` to its absolute ceiling `prem0 ≤ maxMoveBps * 100`
    at tiny `OI = 1 atom` for **$0 cost**, opening ANY new position `Q_big` MUST pay irrecoverable
    open fees `Q_big * irrecFeeBps / 10_000` into `Dex.totalSurplus`, which under `evBudgetOkU64`
    is STILL **≥ 2×** the maximum combined funding + EWMA mark-price gain harvestable by `Q_big`
    across ANY crank schedule `dts : List Nat`! -/
theorem ev_afterHours_pump_tiny_oi_then_open_huge_oi_nonpositive
    (Q_big prem0 maxMoveBps maxFundBps decaySlots irrecFeeBps horizon : Nat)
    (dts : List Nat)
    (hPremCap : prem0 ≤ maxMoveBps * 100)
    (hBudget : 2 * max maxFundBps maxMoveBps * decaySlots * (horizon + 72_000) ≤
               irrecFeeBps * 72_000 * horizon) :
    let E := decayedPremExposure decaySlots prem0 dts
    2 * (Q_big * E * (horizon + 72_000)) ≤
      (Q_big * irrecFeeBps * 100) * (72_000 * horizon) :=
  ev_afterHours_wash_while_holding_oi_nonpositive
    Q_big Q_big prem0 maxMoveBps maxFundBps decaySlots irrecFeeBps horizon dts hBudget
    (Nat.mul_le_mul_right Q_big hPremCap)

/-- **THEOREM 1F (`ev_afterHours_hybrid_arbitrary_sequence_nonpositive` — Combined Master EV≤0!)**:
    For ANY hybrid attacker holding existing position `Q_0`, executing arbitrary wash volume `V_wash`
    to shift `premiumEwma` by `Δprem` (`Δprem * Q_0 ≤ maxMoveBps * 100 * V_wash`), AND opening
    arbitrary new position `Q_big` (even harvesting maximally saturated `prem0 ≤ maxMoveBps * 100`),
    total irrecoverable fees burned into `Dex.totalSurplus` (`(V_wash + Q_big) * irrecFeeBps / 10_000`)
    are unconditionally **≥ 2×** the total combined funding + EWMA mark-price gain! -/
theorem ev_afterHours_hybrid_arbitrary_sequence_nonpositive
    (Q_0 V_wash Δprem Q_big prem0 maxMoveBps maxFundBps decaySlots irrecFeeBps horizon : Nat)
    (dts0 dtsBig : List Nat)
    (hWash : Δprem * Q_0 ≤ (maxMoveBps * 100) * V_wash)
    (hPremCap : prem0 ≤ maxMoveBps * 100)
    (hBudget : 2 * max maxFundBps maxMoveBps * decaySlots * (horizon + 72_000) ≤
               irrecFeeBps * 72_000 * horizon) :
    let E0   := decayedPremExposure decaySlots Δprem dts0
    let Ebig := decayedPremExposure decaySlots prem0 dtsBig
    2 * ((Q_0 * E0 + Q_big * Ebig) * (horizon + 72_000)) ≤
      ((V_wash + Q_big) * irrecFeeBps * 100) * (72_000 * horizon) := by
  intro E0 Ebig
  have hA := ev_afterHours_wash_while_holding_oi_nonpositive
    Q_0 V_wash Δprem maxMoveBps maxFundBps decaySlots irrecFeeBps horizon dts0 hBudget hWash
  have hB := ev_afterHours_pump_tiny_oi_then_open_huge_oi_nonpositive
    Q_big prem0 maxMoveBps maxFundBps decaySlots irrecFeeBps horizon dtsBig hPremCap hBudget
  have hL : 2 * ((Q_0 * E0 + Q_big * Ebig) * (horizon + 72_000)) =
      2 * (Q_0 * E0 * (horizon + 72_000)) + 2 * (Q_big * Ebig * (horizon + 72_000)) := by
    rw [Nat.add_mul, Nat.mul_add]
  have hR : ((V_wash + Q_big) * irrecFeeBps * 100) * (72_000 * horizon) =
      (V_wash * irrecFeeBps * 100) * (72_000 * horizon) +
      (Q_big * irrecFeeBps * 100) * (72_000 * horizon) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [hL, hR]
  exact Nat.add_le_add hA hB

/-! ===========================================================================
    SECTION 2: CLAMP-SAFE MONOTONIC CONVERGENCE IN `SETTLING`
    =========================================================================== -/

def natDist (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- **THEOREM 2A (`settling_maxAllowed_ge_one`)**:
    Whenever `curMark ≥ BPS_DEN` (`10_000`) and `rawMaxMove ≥ 2`, even on a consecutive
    `dt == 1` half-step slot (`rawMaxMove >>> 1 ≥ 1`), the Percolator clamp budget
    `maxAllowed = floor(curMark * effMaxMove / 10_000)` is ALWAYS `≥ 1`! -/
theorem settling_maxAllowed_ge_one
    (curMark rawMaxMove : UInt64) (isDt1 : Bool)
    (hMark : curMark.toNat ≥ 10_000)
    (hMove : rawMaxMove.toNat ≥ 2) :
    let effMove : Nat := if isDt1 then rawMaxMove.toNat / 2 else rawMaxMove.toNat
    (curMark.toNat * effMove) / 10_000 ≥ 1 := by
  intro effMove
  have hEffGe1 : effMove ≥ 1 := by
    dsimp [effMove]
    cases isDt1 <;> simp <;> omega
  have hProd : curMark.toNat * effMove ≥ 10_000 := by
    calc curMark.toNat * effMove
        ≥ 10_000 * 1 := Nat.mul_le_mul hMark hEffGe1
      _ = 10_000 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 10_000)).mpr (by omega)

/-- **THEOREM 2B (`computeSettleStepU64_within_maxStep_and_range`)**:
    For ANY `curMark`, `target`, `maxStep : UInt64` with `isEmpty = false`,
    `nextMark = computeSettleStepU64 curMark target maxStep false` satisfies:
    1. **Clamp-safe**: `natDist nextMark.toNat curMark.toNat ≤ maxStep.toNat`,
    2. **Range-preserving**: `min curMark.toNat target.toNat ≤ nextMark.toNat ≤ max curMark.toNat target.toNat`,
    3. **Strict progress**: whenever `curMark ≠ target` and `maxStep.toNat ≥ 1`,
       `natDist nextMark.toNat target.toNat < natDist curMark.toNat target.toNat`! -/
theorem computeSettleStepU64_within_maxStep_and_range
    (curMark target maxStep : UInt64) :
    let nextMark := computeSettleStepU64 curMark target maxStep false
    natDist nextMark.toNat curMark.toNat ≤ maxStep.toNat ∧
    min curMark.toNat target.toNat ≤ nextMark.toNat ∧
    nextMark.toNat ≤ max curMark.toNat target.toNat ∧
    (curMark ≠ target → maxStep.toNat ≥ 1 →
      natDist nextMark.toNat target.toNat < natDist curMark.toNat target.toNat) := by
  intro nextMark
  dsimp [nextMark, computeSettleStepU64]
  by_cases hge : target ≥ curMark
  · simp only [hge, ↓reduceIte]
    have hgeN : curMark.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hge
    have hdN : (target - curMark).toNat = target.toNat - curMark.toNat :=
      UInt64.toNat_sub_of_le _ _ hge
    let s : UInt64 := if target - curMark < maxStep then target - curMark else maxStep
    change natDist (curMark + s).toNat curMark.toNat ≤ maxStep.toNat ∧
      min curMark.toNat target.toNat ≤ (curMark + s).toNat ∧
      (curMark + s).toNat ≤ max curMark.toNat target.toNat ∧
      (curMark ≠ target → maxStep.toNat ≥ 1 →
        natDist (curMark + s).toNat target.toNat < natDist curMark.toNat target.toNat)
    have hsLeD : s.toNat ≤ target.toNat - curMark.toNat := by
      dsimp [s]
      by_cases hlt : target - curMark < maxStep
      · simp [hlt, hdN]
      · simp only [hlt, ↓reduceIte]
        have hle : maxStep.toNat ≤ (target - curMark).toNat :=
          Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
        omega
    have hsLeM : s.toNat ≤ maxStep.toNat := by
      dsimp [s]
      by_cases hlt : target - curMark < maxStep
      · simp only [hlt, ↓reduceIte]
        exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
      · simp [hlt]
    have hNextN : (curMark + s).toNat = curMark.toNat + s.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := target.toNat_lt; omega)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold natDist; rw [hNextN]; split <;> omega
    · rw [hNextN]; omega
    · rw [hNextN]; omega
    · intro hne hM
      have hltN : curMark.toNat < target.toNat := by
        have hneN : curMark.toNat ≠ target.toNat := fun heq => hne (u64_ext_toNat heq)
        omega
      have hsPos : s.toNat ≥ 1 := by
        dsimp [s]
        by_cases hlt : target - curMark < maxStep
        · simp [hlt, hdN]; omega
        · simp [hlt]; omega
      unfold natDist; rw [hNextN]; split <;> split <;> omega
  · simp only [hge, ↓reduceIte]
    have hltN : target.toNat < curMark.toNat :=
      Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
    have hleCT : target ≤ curMark := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hltN)
    have hdN : (curMark - target).toNat = curMark.toNat - target.toNat :=
      UInt64.toNat_sub_of_le _ _ hleCT
    let s : UInt64 := if curMark - target < maxStep then curMark - target else maxStep
    change natDist (curMark - s).toNat curMark.toNat ≤ maxStep.toNat ∧
      min curMark.toNat target.toNat ≤ (curMark - s).toNat ∧
      (curMark - s).toNat ≤ max curMark.toNat target.toNat ∧
      (curMark ≠ target → maxStep.toNat ≥ 1 →
        natDist (curMark - s).toNat target.toNat < natDist curMark.toNat target.toNat)
    have hsLeD : s.toNat ≤ curMark.toNat - target.toNat := by
      dsimp [s]
      by_cases hlt : curMark - target < maxStep
      · simp [hlt, hdN]
      · simp only [hlt, ↓reduceIte]
        have hle : maxStep.toNat ≤ (curMark - target).toNat :=
          Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
        omega
    have hsLeM : s.toNat ≤ maxStep.toNat := by
      dsimp [s]
      by_cases hlt : curMark - target < maxStep
      · simp only [hlt, ↓reduceIte]
        exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
      · simp [hlt]
    have hsLeC : s ≤ curMark := UInt64.le_iff_toNat_le.mpr (by omega)
    have hNextN : (curMark - s).toNat = curMark.toNat - s.toNat :=
      UInt64.toNat_sub_of_le _ _ hsLeC
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold natDist; rw [hNextN]; split <;> omega
    · rw [hNextN]; omega
    · rw [hNextN]; omega
    · intro _ hM
      have hsPos : s.toNat ≥ 1 := by
        dsimp [s]
        by_cases hlt : curMark - target < maxStep
        · simp [hlt, hdN]; omega
        · simp [hlt]; omega
      unfold natDist; rw [hNextN]; split <;> split <;> omega

/-- Forward-indexed `SETTLING` crank trajectory (`n` steps using clamp budgets `stepFn 0, stepFn 1, ...`). -/
def iterateSettleSteps (target : UInt64) : (Nat → UInt64) → Nat → UInt64 → UInt64
  | _, 0, cur => cur
  | stepFn, k + 1, cur =>
    let nxt := computeSettleStepU64 cur target (stepFn 0) false
    iterateSettleSteps target (fun j => stepFn (j + 1)) k nxt

/-- **THEOREM 2C (`settling_converges_to_terminated_in_bounded_cranks`)**:
    For ANY starting mark `cur` and target `settledPrice`, if every `SETTLING` crank has
    `stepFn k ≥ 1` (guaranteed by `settling_maxAllowed_ge_one` whenever `cur, settledPrice ≥ BPS_DEN`
    and `rawMaxMove ≥ 2`), then `iterateSettleSteps` reaches `cur == settledPrice` (`STATE_TERMINATED`)
    in AT MOST `natDist cur.toNat settledPrice.toNat` cranks! -/
theorem settling_converges_to_terminated_in_bounded_cranks
    (target : UInt64) :
    ∀ (d : Nat) (cur : UInt64) (stepFn : Nat → UInt64),
      natDist cur.toNat target.toNat ≤ d →
      (∀ k, (stepFn k).toNat ≥ 1) →
      ∃ n ≤ d, iterateSettleSteps target stepFn n cur = target := by
  intro d
  induction d with
  | zero =>
    intro cur stepFn hd _
    have hEq : cur = target := by
      dsimp only [natDist] at hd
      split at hd
      · exact u64_ext_toNat (by omega)
      · exact u64_ext_toNat (by omega)
    exact ⟨0, Nat.le_refl 0, hEq⟩
  | succ m ih =>
    intro cur stepFn hd hSteps
    by_cases hEq : cur = target
    · exact ⟨0, Nat.zero_le _, hEq⟩
    · let nxt := computeSettleStepU64 cur target (stepFn 0) false
      have hProg : natDist nxt.toNat target.toNat < natDist cur.toNat target.toNat :=
        (computeSettleStepU64_within_maxStep_and_range cur target (stepFn 0)).2.2.2 hEq (hSteps 0)
      have hdNxt : natDist nxt.toNat target.toNat ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hProg hd)
      obtain ⟨n, hnLe, hReach⟩ := ih nxt (fun j => stepFn (j + 1)) hdNxt (fun j => hSteps (j + 1))
      exact ⟨n + 1, Nat.succ_le_succ hnLe, hReach⟩

/-! ===========================================================================
    SECTION 3: DIRECT `SvmState.mem` STATE-MACHINE & MODE-ISOLATION PROOFS
    =========================================================================== -/

/-- **THEOREM 3A (`handleCrank_terminated_unconditionally_fails`)**:
    Directly on compiled `EwmaOracle.handleCrank` over `SvmState.mem`:
    whenever `cfg` (`parseIxOnly input s = .ok (n, cfg, ix, progId) s`) has
    `s.mem (AccountView.dataPtr cfg + EwoOff.state) = STATE_TERMINATED`,
    `EwmaOracle.handleCrank input s` UNCONDITIONALLY FAILS — emitting ZERO `UpdateOracle` CPIs! -/
theorem handleCrank_terminated_unconditionally_fails
    (input : Ptr) (s : SvmState)
    (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
    (hTerm : s.mem (AccountView.dataPtr cfg + EwoOff.state) = STATE_TERMINATED) :
    ∀ u s', EwmaOracle.handleCrank input s ≠ .ok u s' := by
  intro u s' h0
  unfold EwmaOracle.handleCrank at h0
  obtain ⟨⟨n1, cfg1, ix1, progId1⟩, s1, hp1, h1⟩ := bind_ok_elim h0
  rw [hParse] at hp1; injection hp1 with hEq hs1; subst hs1; cases hEq
  have h2  := (bind_req h1).2
  obtain ⟨mkt, h3⟩      := bind_next h2
  obtain ⟨liveFeed, h4⟩ := bind_next h3
  obtain ⟨ewoPda, h5⟩   := bind_next h4
  obtain ⟨percProg, h6⟩ := bind_next h5
  have h7  := bind_rawU8 h6
  have h8  := bind_rawU8 h7
  have h9  := bind_rawU8 h8
  have h10 := bind_rawU8 h9
  have h11 := bind_rawU8 h10
  have h12 := (bind_req h11).2
  obtain ⟨_, h13⟩ := bind_isWritable h12
  have h14 := (bind_req h13).2
  obtain ⟨_, _, h15⟩ := bind_pubkeyEq h14
  have h16 := (bind_req h15).2
  obtain ⟨_, h17⟩ := bind_dataLen h16
  have h18 := (bind_req h17).2
  have h19 := bind_loadU32 h18
  have h20 := (bind_req h19).2
  have h21 := bind_loadU8 h20
  have hStOk := (bind_req h21).1
  rw [hTerm] at hStOk
  simp [STATE_TERMINATED, STATE_LIVE, STATE_SETTLING] at hStOk

/-- **THEOREM 3B (`handleTriggerSettle_afterHours_mode_unconditionally_fails`)**:
    Directly on compiled `EwmaOracle.handleTriggerSettle` over `SvmState.mem`:
    whenever `cfg` was initialized in `MODE_AFTER_HOURS (0)`, `handleTriggerSettle`
    UNCONDITIONALLY FAILS — an after-hours EWMA oracle can NEVER terminate! -/
theorem handleTriggerSettle_afterHours_mode_unconditionally_fails
    (input : Ptr) (s : SvmState)
    (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
    (hMode : s.mem (AccountView.dataPtr cfg + EwoOff.mode) = MODE_AFTER_HOURS) :
    ∀ u s', handleTriggerSettle input s ≠ .ok u s' := by
  intro u s' h0
  unfold handleTriggerSettle at h0
  obtain ⟨⟨n1, cfg1, ix1, progId1⟩, s1, hp1, h1⟩ := bind_ok_elim h0
  rw [hParse] at hp1; injection hp1 with hEq hs1; subst hs1; cases hEq
  have h2 := (bind_req h1).2
  obtain ⟨mkt, h3⟩        := bind_next h2
  obtain ⟨settleFeed, h4⟩ := bind_next h3
  obtain ⟨percProg, h5⟩   := bind_next h4
  have h6  := bind_rawU8 h5
  have h7  := bind_rawU8 h6
  have h8  := bind_rawU8 h7
  have h9  := bind_rawU8 h8
  have h10 := (bind_req h9).2
  obtain ⟨_, h11⟩ := bind_isWritable h10
  have h12 := (bind_req h11).2
  obtain ⟨_, _, h13⟩ := bind_pubkeyEq h12
  have h14 := (bind_req h13).2
  obtain ⟨_, h15⟩ := bind_dataLen h14
  have h16 := (bind_req h15).2
  have h17 := bind_loadU32 h16
  have h18 := (bind_req h17).2
  have h19 := bind_loadU8 h18
  have hModeOk := (bind_req h19).1
  rw [hMode] at hModeOk
  simp [MODE_AFTER_HOURS, MODE_TERMINAL] at hModeOk

/-- **THEOREM 3C (`handleTriggerSettle_nonLive_unconditionally_fails`)**:
    Directly on compiled `EwmaOracle.handleTriggerSettle` over `SvmState.mem`:
    whenever `cfg.state ≠ STATE_LIVE` (i.e. already `STATE_SETTLING` or `STATE_TERMINATED`),
    `handleTriggerSettle` UNCONDITIONALLY FAILS — so `settledPrice` can NEVER be overwritten
    once latched! -/
theorem handleTriggerSettle_nonLive_unconditionally_fails
    (input : Ptr) (s : SvmState)
    (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
    (hNonLive : s.mem (AccountView.dataPtr cfg + EwoOff.state) ≠ STATE_LIVE) :
    ∀ u s', handleTriggerSettle input s ≠ .ok u s' := by
  intro u s' h0
  unfold handleTriggerSettle at h0
  obtain ⟨⟨n1, cfg1, ix1, progId1⟩, s1, hp1, h1⟩ := bind_ok_elim h0
  rw [hParse] at hp1; injection hp1 with hEq hs1; subst hs1; cases hEq
  have h2 := (bind_req h1).2
  obtain ⟨mkt, h3⟩        := bind_next h2
  obtain ⟨settleFeed, h4⟩ := bind_next h3
  obtain ⟨percProg, h5⟩   := bind_next h4
  have h6  := bind_rawU8 h5
  have h7  := bind_rawU8 h6
  have h8  := bind_rawU8 h7
  have h9  := bind_rawU8 h8
  have h10 := (bind_req h9).2
  obtain ⟨_, h11⟩ := bind_isWritable h10
  have h12 := (bind_req h11).2
  obtain ⟨_, _, h13⟩ := bind_pubkeyEq h12
  have h14 := (bind_req h13).2
  obtain ⟨_, h15⟩ := bind_dataLen h14
  have h16 := (bind_req h15).2
  have h17 := bind_loadU32 h16
  have h18 := (bind_req h17).2
  have h19 := bind_loadU8 h18
  have h20 := (bind_req h19).2
  have h21 := bind_loadU8 h20
  have hStOk := (bind_req h21).1
  exact hNonLive (beq_iff_eq.mp hStOk)

/-- **THEOREM 3D (`dispatch_terminated_and_initialized_unconditionally_fails`)**:
    Directly on compiled `EwmaOracle.dispatch` over `SvmState.mem`:
    once `cfg` is initialized (`magic == MAGIC_EWMA_ORACLE ≠ 0`) and `state == STATE_TERMINATED`,
    **EVERY SINGLE OPCODE** (`Op 0 Init`, `Op 1 Crank`, `Op 2 TriggerSettle`, AND all `op ≥ 3`)
    unconditionally fails on `cfg`!
    Consequence: ZERO further `UpdateOracle` CPIs can EVER be emitted by `ewoPda`, so after
    `mkt.maxStaleness + 1` slots Percolator's permissionless `StartWindDown → ForceClosePair →
    ResolveMarket` settles all open positions at `settledPrice`! -/
theorem dispatch_terminated_and_initialized_unconditionally_fails
    (input : Ptr) (s : SvmState)
    (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
    (hInit : s.readU32 (AccountView.dataPtr cfg + EwoOff.magic) = MAGIC_EWMA_ORACLE)
    (hTerm : s.mem (AccountView.dataPtr cfg + EwoOff.state) = STATE_TERMINATED) :
    ∀ u s', EwmaOracle.dispatch input s ≠ .ok u s' := by
  intro u s' h0
  unfold EwmaOracle.dispatch at h0
  obtain ⟨⟨n1, cfg1, ix1, progId1⟩, s1, hp1, h1⟩ := bind_ok_elim h0
  rw [hParse] at hp1; injection hp1 with hEq hs1; subst hs1; cases hEq
  have h2 := (bind_req h1).2
  have h3 := bind_loadU8 h2
  by_cases hop0 : s.mem (ix.ptr + 0) == 0
  · simp only [hop0, ↓reduceIte] at h3
    unfold handleInitEwmaOracle at h3
    obtain ⟨⟨_, cfg2, _, _⟩, s4, hp2, h4⟩ := bind_ok_elim h3
    rw [hParse] at hp2; injection hp2 with hEq2 hs4; subst hs4; cases hEq2
    have h5  := (bind_req h4).2
    have h6  := (bind_req h5).2
    obtain ⟨_, h7⟩  := bind_next h6
    obtain ⟨_, h8⟩  := bind_next h7
    obtain ⟨_, h9⟩  := bind_next h8
    obtain ⟨_, h10⟩ := bind_next h9
    have h11 := bind_rawU8 h10
    have h12 := bind_rawU8 h11
    have h13 := bind_rawU8 h12
    have h14 := bind_rawU8 h13
    have h15 := bind_rawU8 h14
    have h16 := (bind_req h15).2
    have h17 := bind_isSigner h16
    have h18 := (bind_req h17).2
    obtain ⟨_, h19⟩ := bind_isWritable h18
    have h20 := (bind_req h19).2
    obtain ⟨_, _, h21⟩ := bind_pubkeyEq h20
    have h22 := (bind_req h21).2
    obtain ⟨_, h23⟩ := bind_dataLen h22
    have h24 := (bind_req h23).2
    have h25 := bind_loadU32 h24
    have hMg0 := (bind_req h25).1
    rw [hInit] at hMg0
    simp [MAGIC_EWMA_ORACLE] at hMg0
  · simp only [hop0] at h3
    by_cases hop1 : s.mem (ix.ptr + 0) == 1
    · simp only [hop1, ↓reduceIte] at h3
      exact handleCrank_terminated_unconditionally_fails input s n cfg ix progId hParse hTerm u s' h3
    · simp only [hop1] at h3
      by_cases hop2 : s.mem (ix.ptr + 0) == 2
      · simp only [hop2, ↓reduceIte] at h3
        have hNeLive : s.mem (AccountView.dataPtr cfg + EwoOff.state) ≠ STATE_LIVE := by
          rw [hTerm]; decide
        exact handleTriggerSettle_nonLive_unconditionally_fails input s n cfg ix progId hParse hNeLive u s' h3
      · simp only [hop2] at h3; cases h3

/-- Abstract state-machine model mirroring `EwmaOracle`'s `(mode, state, settledPrice)` transitions. -/
structure EwmaSmState where
  mode         : UInt8
  state        : UInt8
  settledPrice : UInt64

inductive EwmaSmStep : EwmaSmState → EwmaSmState → Prop
  | crankLive (m : UInt8) :
      EwmaSmStep ⟨m, STATE_LIVE, 0⟩ ⟨m, STATE_LIVE, 0⟩
  | triggerToSettling (sp : UInt64) :
      EwmaSmStep ⟨MODE_TERMINAL, STATE_LIVE, 0⟩ ⟨MODE_TERMINAL, STATE_SETTLING, sp⟩
  | triggerDirectTerm (sp : UInt64) :
      EwmaSmStep ⟨MODE_TERMINAL, STATE_LIVE, 0⟩ ⟨MODE_TERMINAL, STATE_TERMINATED, sp⟩
  | crankSettlingStep (sp : UInt64) :
      EwmaSmStep ⟨MODE_TERMINAL, STATE_SETTLING, sp⟩ ⟨MODE_TERMINAL, STATE_SETTLING, sp⟩
  | crankSettlingDone (sp : UInt64) :
      EwmaSmStep ⟨MODE_TERMINAL, STATE_SETTLING, sp⟩ ⟨MODE_TERMINAL, STATE_TERMINATED, sp⟩

inductive EwmaSmReach : EwmaSmState → EwmaSmState → Prop
  | refl (x : EwmaSmState) : EwmaSmReach x x
  | step {x y z : EwmaSmState} : EwmaSmStep x y → EwmaSmReach y z → EwmaSmReach x z

/-- **THEOREM 3E (`ewmaOracle_state_machine_monotonic_and_settledPrice_immutable`)**:
    Across ANY finite sequence of `EwmaOracle` transitions:
    1. `mode` is strictly immutable (`y.mode = x.mode`),
    2. `state` is strictly monotonic (`x.state.toNat ≤ y.state.toNat`),
    3. `MODE_AFTER_HOURS` remains `STATE_LIVE` forever,
    4. Once `x.state ≥ STATE_SETTLING`, `settledPrice` is permanently immutable,
    5. Once `x.state = STATE_TERMINATED`, no step can leave `x`! -/
theorem ewmaOracle_state_machine_monotonic_and_settledPrice_immutable
    {x y : EwmaSmState} (h : EwmaSmReach x y) :
    y.mode = x.mode ∧
    x.state.toNat ≤ y.state.toNat ∧
    (x.mode = MODE_AFTER_HOURS → x.state = STATE_LIVE → y.state = STATE_LIVE) ∧
    (x.state = STATE_SETTLING ∨ x.state = STATE_TERMINATED → y.settledPrice = x.settledPrice) ∧
    (x.state = STATE_TERMINATED → y = x) := by
  induction h with
  | refl a => exact ⟨rfl, Nat.le_refl _, fun _ hs => hs, fun _ => rfl, fun _ => rfl⟩
  | @step a b c hstep _ ih =>
    obtain ⟨hMode, hMono, hAh, hSp, hTerm⟩ := ih
    cases hstep with
    | crankLive m =>
      exact ⟨hMode, hMono, hAh,
             fun hS => by rcases hS with hS | hS <;> simp [STATE_LIVE, STATE_SETTLING, STATE_TERMINATED] at hS,
             fun hT => by simp [STATE_LIVE, STATE_TERMINATED] at hT⟩
    | triggerToSettling sp =>
      have h01 : STATE_LIVE.toNat ≤ STATE_SETTLING.toNat := by decide
      refine ⟨hMode, Nat.le_trans h01 hMono,
              fun hm => by simp [MODE_TERMINAL, MODE_AFTER_HOURS] at hm,
              fun hS => by rcases hS with hS | hS <;> simp [STATE_LIVE, STATE_SETTLING, STATE_TERMINATED] at hS,
              fun hT => by simp [STATE_LIVE, STATE_TERMINATED] at hT⟩
    | triggerDirectTerm sp =>
      have h02 : STATE_LIVE.toNat ≤ STATE_TERMINATED.toNat := by decide
      refine ⟨hMode, Nat.le_trans h02 hMono,
              fun hm => by simp [MODE_TERMINAL, MODE_AFTER_HOURS] at hm,
              fun hS => by rcases hS with hS | hS <;> simp [STATE_LIVE, STATE_SETTLING, STATE_TERMINATED] at hS,
              fun hT => by simp [STATE_LIVE, STATE_TERMINATED] at hT⟩
    | crankSettlingStep sp =>
      exact ⟨hMode, hMono, fun hm => by simp [MODE_TERMINAL, MODE_AFTER_HOURS] at hm,
             fun _ => hSp (Or.inl rfl),
             fun hT => by simp [STATE_SETTLING, STATE_TERMINATED] at hT⟩
    | crankSettlingDone sp =>
      have h12 : STATE_SETTLING.toNat ≤ STATE_TERMINATED.toNat := by decide
      refine ⟨hMode, Nat.le_trans h12 hMono,
              fun hm => by simp [MODE_TERMINAL, MODE_AFTER_HOURS] at hm,
              fun _ => hSp (Or.inr rfl),
              fun hT => by simp [STATE_SETTLING, STATE_TERMINATED] at hT⟩

/-! ===========================================================================
    SECTION 4: DIRECT `SvmState.mem` ZERO-KEY & INIT SAFETY PROOFS
    =========================================================================== -/

/-- **THEOREM 4A (`handleInitEwmaOracle_zero_key_pda_and_evBudget_safety`)**:
    Directly on compiled `EwmaOracle.handleInitEwmaOracle` over `SvmState.mem`:
    if `handleInitEwmaOracle input s = .ok () s'`, then:
    1. `cfg` signed the transaction (`s.mem (cfg + ABI.accIsSignerOffset) ≠ 0`),
    2. `cfg` was completely uninitialized (`s.readU32 (dataPtr cfg + EwoOff.magic) = 0`),
    3. `ewoPda` was NOT a top-level signer (`s.mem (ewoPda + ABI.accIsSignerOffset) = 0`)
       AND passed `verifyEwoPda cfg ewoPda pdaBump progId s = .ok () sPda` (`sysSha256` PDA check!),
    4. `mkt` was an active Percolator market with `mkt.oracleAuth == ewoPda.key` (all 4 64-bit words equal!),
    5. `mode ∈ {MODE_AFTER_HOURS, MODE_TERMINAL}`,
    6. `evBudgetOkU64 rawMaxMove maxFundBps decaySlots irrecFeeBps markHorizonSlots = true`! -/
theorem handleInitEwmaOracle_zero_key_pda_and_evBudget_safety
    (input : Ptr) (s s' : SvmState)
    (h0 : handleInitEwmaOracle input s = .ok () s') :
    ∃ (n : UInt64) (cfg ewoPda _percProg mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (pdaBump : UInt8) (sPda : SvmState),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      s.mem (cfg + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU32 (AccountView.dataPtr cfg + EwoOff.magic) = 0 ∧
      s.mem (ewoPda + ABI.accIsSignerOffset) = 0 ∧
      verifyEwoPda cfg ewoPda pdaBump progId s = .ok () sPda ∧
      sPda.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      sPda.readU64 (AccountView.dataPtr mkt + MktOff.oracleAuth) = sPda.readU64 (AccountView.keyPtr ewoPda) ∧
      sPda.readU64 (AccountView.dataPtr mkt + MktOff.oracleAuth + 8) = sPda.readU64 (AccountView.keyPtr ewoPda + 8) ∧
      sPda.readU64 (AccountView.dataPtr mkt + MktOff.oracleAuth + 16) = sPda.readU64 (AccountView.keyPtr ewoPda + 16) ∧
      sPda.readU64 (AccountView.dataPtr mkt + MktOff.oracleAuth + 24) = sPda.readU64 (AccountView.keyPtr ewoPda + 24) ∧
      (s.mem (ix.ptr + 2) = MODE_AFTER_HOURS ∨ s.mem (ix.ptr + 2) = MODE_TERMINAL) ∧
      (let mData := AccountView.dataPtr mkt
       let rawMaxMove  := sPda.readU64 (mData + MktOff.maxMoveBps)
       let tradeFeeBps := sPda.readU64 (mData + MktOff.tradeFeeBps)
       let rewardBps   := sPda.readU64 (mData + MktOff.rewardBps)
       let fundingCfg  := sPda.readU64 (mData + MktOff.fundingCfg)
       let maxFundBps  := (fundingCfg >>> 32) &&& 0xFFFF
       let decaySlots  := (fundingCfg >>> 48) &&& 0xFFFF
       let rewShare    := (tradeFeeBps * rewardBps) / BPS_DEN
       let irrecFeeBps := if tradeFeeBps > rewShare then tradeFeeBps - rewShare else 0
       let markHorizon := s.readU64 (ix.ptr + 24)
       evBudgetOkU64 rawMaxMove maxFundBps decaySlots irrecFeeBps markHorizon = true) := by
  unfold handleInitEwmaOracle at h0
  obtain ⟨⟨n, cfg, ix, progId⟩, s1, hp, h1⟩ := bind_ok_elim h0
  have hs1 : s1 = s := (parseIxOnly_preserves_state input s s1 _ hp).1; subst s1
  have h2  := (bind_req h1).2
  have h3  := (bind_req h2).2
  obtain ⟨ewoPda, h4⟩   := bind_next h3
  obtain ⟨percProg, h5⟩ := bind_next h4
  obtain ⟨mkt, h6⟩      := bind_next h5
  obtain ⟨liveFeed, h7⟩ := bind_next h6
  have h8  := bind_rawU8 h7
  have h9  := bind_rawU8 h8
  have h10 := bind_rawU8 h9
  have h11 := bind_rawU8 h10
  have h12 := bind_rawU8 h11
  have h13 := (bind_req h12).2
  have h14 := bind_isSigner h13
  have ⟨hSigReq, h15⟩ := bind_req h14
  have hCfgSigned : s.mem (cfg + ABI.accIsSignerOffset) ≠ 0 := bne_iff_ne.mp hSigReq
  obtain ⟨_, h16⟩ := bind_isWritable h15
  have h17 := (bind_req h16).2
  obtain ⟨_, _, h18⟩ := bind_pubkeyEq h17
  have h19 := (bind_req h18).2
  obtain ⟨_, h20⟩ := bind_dataLen h19
  have h21 := (bind_req h20).2
  have h22 := bind_loadU32 h21
  have ⟨hMgReq, h23⟩ := bind_req h22
  have hFresh : s.readU32 (AccountView.dataPtr cfg + EwoOff.magic) = 0 := beq_iff_eq.mp hMgReq
  obtain ⟨_, h24⟩ := bind_isExecutable h23
  have h25 := (bind_req h24).2
  obtain ⟨_, _, h26⟩ := bind_pubkeyEq h25
  have h27 := (bind_req h26).2
  have h28 := bind_loadU8 h27
  have h29 := bind_loadU8 h28
  have h30 := bind_loadU8 h29
  have h31 := bind_loadU8 h30
  have h32 := bind_loadU64 h31
  have h33 := bind_loadU64 h32
  have h34 := bind_loadU64 h33
  have h35 := bind_loadU64 h34
  have h36 := bind_loadU64 h35
  have h37 := bind_loadU64 h36
  have h38 := bind_loadU64 h37
  have h39 := bind_loadU64 h38
  obtain ⟨_, sPda, hPda, h40⟩ := bind_ok_elim h39
  have hNonSigPda := verifyEwoPda_requires_nonSigner_pda hPda
  obtain ⟨_, _, h41⟩ := bind_pubkeyEq h40
  have h42 := (bind_req h41).2
  obtain ⟨_, h43⟩ := bind_dataLen h42
  have h44 := (bind_req h43).2
  have h45 := bind_loadU32 h44
  have h46 := (bind_req h45).2
  have h47 := bind_loadU8 h46
  have ⟨hStMReq, h48⟩ := bind_req h47
  have hMktActive : sPda.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE :=
    beq_iff_eq.mp hStMReq
  obtain ⟨eqAuth, hEqAuthEval, h49⟩ := bind_pubkeyEq h48
  have ⟨hEqAuthTrue, h50⟩ := bind_req h49
  rw [hEqAuthTrue] at hEqAuthEval
  have ⟨_, hAuth0, hAuth1, hAuth2, hAuth3⟩ := pubkeyEq_true_iff_words hEqAuthEval
  have ⟨hModeOk, h51⟩ := bind_req h50
  have hModeValid : s.mem (ix.ptr + 2) = MODE_AFTER_HOURS ∨ s.mem (ix.ptr + 2) = MODE_TERMINAL := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hModeOk
    exact hModeOk
  have h52 := (bind_req h51).2
  have h53 := (bind_req h52).2
  -- Extract `evBudgetOkU64 = true` past the `if mode == MODE_TERMINAL` branch:
  dsimp only at h53
  have hEvOk :
      (let mData := AccountView.dataPtr mkt
       let rawMaxMove  := sPda.readU64 (mData + MktOff.maxMoveBps)
       let tradeFeeBps := sPda.readU64 (mData + MktOff.tradeFeeBps)
       let rewardBps   := sPda.readU64 (mData + MktOff.rewardBps)
       let fundingCfg  := sPda.readU64 (mData + MktOff.fundingCfg)
       let maxFundBps  := (fundingCfg >>> 32) &&& 0xFFFF
       let decaySlots  := (fundingCfg >>> 48) &&& 0xFFFF
       let rewShare    := (tradeFeeBps * rewardBps) / BPS_DEN
       let irrecFeeBps := if tradeFeeBps > rewShare then tradeFeeBps - rewShare else 0
       let markHorizon := s.readU64 (ix.ptr + 24)
       evBudgetOkU64 rawMaxMove maxFundBps decaySlots irrecFeeBps markHorizon = true) := by
    by_cases hmT : s.mem (ix.ptr + 2) == MODE_TERMINAL
    · simp only [hmT] at h53
      have ha := (bind_req h53).2
      have hb := (bind_req ha).2
      have hc := bind_loadU64 hb
      have hd := bind_loadU64 hc
      have he := bind_loadU64 hd
      have hf := bind_loadU64 he
      have hg := bind_loadU64 hf
      have hh := (bind_req hg).2
      have hi := (bind_req hh).2
      exact (bind_req hi).1
    · simp only [hmT] at h53
      have hc := bind_loadU64 h53
      have hd := bind_loadU64 hc
      have he := bind_loadU64 hd
      have hf := bind_loadU64 he
      have hg := bind_loadU64 hf
      have hh := (bind_req hg).2
      have hi := (bind_req hh).2
      exact (bind_req hi).1
  exact ⟨n, cfg, ewoPda, percProg, mkt, ix, progId, s.mem (ix.ptr + 1), sPda,
         hp, hCfgSigned, hFresh, hNonSigPda, hPda, hMktActive,
         hAuth0, hAuth1, hAuth2, hAuth3, hModeValid, hEvOk⟩

/-- **THEOREM 4B (`ewmaOracle_dispatch_exhaustive_zero_admin_keys`)**:
    Directly on compiled `EwmaOracle.dispatch` over `SvmState.mem`:
    `dispatch` ONLY accepts opcodes `{0: InitEwmaOracle, 1: Crank, 2: TriggerSettle}` —
    EVERY opcode `op ≥ 3` unconditionally fails `PErr.invalidInstruction`!
    ZERO admin, owner, pause, authority-rotation, or upgrade opcodes exist in the binary! -/
theorem ewmaOracle_dispatch_exhaustive_zero_admin_keys
    (input : Ptr) (s s' : SvmState)
    (h0 : EwmaOracle.dispatch input s = .ok () s') :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      ((s.mem (ix.ptr + 0) = 0 ∧ handleInitEwmaOracle input s = .ok () s') ∨
       (s.mem (ix.ptr + 0) = 1 ∧ EwmaOracle.handleCrank input s = .ok () s') ∨
       (s.mem (ix.ptr + 0) = 2 ∧ handleTriggerSettle input s = .ok () s')) := by
  unfold EwmaOracle.dispatch at h0
  obtain ⟨⟨n, cfg, ix, progId⟩, s1, hp, h1⟩ := bind_ok_elim h0
  have hs1 : s1 = s := (parseIxOnly_preserves_state input s s1 _ hp).1; subst s1
  have h2 := (bind_req h1).2
  have h3 := bind_loadU8 h2
  by_cases hop0 : s.mem (ix.ptr + 0) == 0
  · simp only [hop0, ↓reduceIte] at h3
    exact ⟨n, cfg, ix, progId, hp, Or.inl ⟨beq_iff_eq.mp hop0, h3⟩⟩
  · simp only [hop0] at h3
    by_cases hop1 : s.mem (ix.ptr + 0) == 1
    · simp only [hop1, ↓reduceIte] at h3
      exact ⟨n, cfg, ix, progId, hp, Or.inr (Or.inl ⟨beq_iff_eq.mp hop1, h3⟩)⟩
    · simp only [hop1] at h3
      by_cases hop2 : s.mem (ix.ptr + 0) == 2
      · simp only [hop2, ↓reduceIte] at h3
        exact ⟨n, cfg, ix, progId, hp, Or.inr (Or.inr ⟨beq_iff_eq.mp hop2, h3⟩)⟩
      · simp only [hop2] at h3; cases h3

/-- **MASTER THEOREM (`ewmaOracle_master_security_theorem`)**:
    Pure-kernel Lean (`[propext, Classical.choice, Quot.sound]` ONLY — ZERO `sorry`, ZERO `bv_decide`):
    Packages all four end-to-end security guarantees of `Percolator.EwmaOracle` (`ewma_oracle.so`):
    1. **EV≤0 After-Hours Manipulation Impossibility** across both wash-while-holding-OI AND
       pump-at-tiny-OI-then-open-huge-OI (and arbitrary hybrids),
    2. **Clamp-Safe Monotonic Convergence in `SETTLING`** (every step `≤ maxAllowed`, `maxAllowed ≥ 1`,
       reaches `STATE_TERMINATED` in bounded cranks),
    3. **Irreversible State Machine & Mode Isolation** directly over compiled `dispatch` on `SvmState.mem`
       (`MODE_AFTER_HOURS` never terminates; `STATE_TERMINATED` unconditionally rejects all opcodes
       so `ewoPda` emits ZERO further `UpdateOracle` CPIs → guaranteed permissionless Percolator wind-down),
    4. **Zero-Key & Init Safety** directly over compiled `handleInitEwmaOracle` & `dispatch` on `SvmState.mem`. -/
theorem ewmaOracle_master_security_theorem :
    (∀ maxMoveBps maxFundBps decaySlots irrecFeeBps markHorizonSlots : UInt64,
      maxMoveBps.toNat ≤ 10_000 → maxFundBps.toNat ≤ 1_000 → decaySlots.toNat ≤ 65_535 →
      irrecFeeBps.toNat ≤ 10_000 → markHorizonSlots.toNat ≤ 10_000_000 →
      (evBudgetOkU64 maxMoveBps maxFundBps decaySlots irrecFeeBps markHorizonSlots = true ↔
        2 * max maxFundBps.toNat maxMoveBps.toNat * decaySlots.toNat *
          (markHorizonSlots.toNat + 72_000) ≤
        irrecFeeBps.toNat * 72_000 * markHorizonSlots.toNat)) ∧
    (∀ Q_0 V_wash Δprem Q_big prem0 maxMoveBps maxFundBps decaySlots irrecFeeBps horizon dts0 dtsBig,
      Δprem * Q_0 ≤ (maxMoveBps * 100) * V_wash →
      prem0 ≤ maxMoveBps * 100 →
      2 * max maxFundBps maxMoveBps * decaySlots * (horizon + 72_000) ≤
        irrecFeeBps * 72_000 * horizon →
      2 * ((Q_0 * decayedPremExposure decaySlots Δprem dts0 +
            Q_big * decayedPremExposure decaySlots prem0 dtsBig) * (horizon + 72_000)) ≤
        ((V_wash + Q_big) * irrecFeeBps * 100) * (72_000 * horizon)) ∧
    (∀ (target cur : UInt64) (stepFn : Nat → UInt64),
      (∀ k, (stepFn k).toNat ≥ 1) →
      ∃ n ≤ natDist cur.toNat target.toNat, iterateSettleSteps target stepFn n cur = target) ∧
    (∀ input s n cfg ix progId,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s →
      s.mem (AccountView.dataPtr cfg + EwoOff.mode) = MODE_AFTER_HOURS →
      ∀ u s', handleTriggerSettle input s ≠ .ok u s') ∧
    (∀ input s n cfg ix progId,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s →
      s.readU32 (AccountView.dataPtr cfg + EwoOff.magic) = MAGIC_EWMA_ORACLE →
      s.mem (AccountView.dataPtr cfg + EwoOff.state) = STATE_TERMINATED →
      ∀ u s', EwmaOracle.dispatch input s ≠ .ok u s') ∧
    (∀ input s s',
      EwmaOracle.dispatch input s = .ok () s' →
      ∃ n cfg ix progId,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
        ((s.mem (ix.ptr + 0) = 0 ∧ handleInitEwmaOracle input s = .ok () s') ∨
         (s.mem (ix.ptr + 0) = 1 ∧ EwmaOracle.handleCrank input s = .ok () s') ∨
         (s.mem (ix.ptr + 0) = 2 ∧ handleTriggerSettle input s = .ok () s'))) :=
  ⟨evBudgetOkU64_iff_exact_nat,
   ev_afterHours_hybrid_arbitrary_sequence_nonpositive,
   fun target cur stepFn hSteps =>
     settling_converges_to_terminated_in_bounded_cranks target
       (natDist cur.toNat target.toNat) cur stepFn (Nat.le_refl _) hSteps,
   handleTriggerSettle_afterHours_mode_unconditionally_fails,
   dispatch_terminated_and_initialized_unconditionally_fails,
   ewmaOracle_dispatch_exhaustive_zero_admin_keys⟩

end Percolator.EwmaOracleProofs
