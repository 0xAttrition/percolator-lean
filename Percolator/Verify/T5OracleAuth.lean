/-
  Percolator.Verify.T5OracleAuth
  **T5 + P3 (`op4_updateOracle_authenticated`, `checkFundingCfg_ok_spec`,
             `oracleAdapter_op{2,3,4}_always_fails`, `oracleAmm_op{1,3}_always_fails`,
             `oracleAdapter_crank_pins_market_and_prog`,
             `p3_compiled_handleUpdateOracle_speed_limit`,
             `p3_compiled_oracle_clamp_and_survival_slots`)**:

  Formal verification of oracle authentication, birth-frozen funding-config enforcement
  (`MktOff.size = 464`, 1-arg `Program.checkFundingCfg`), external-funding safety budgets,
  zero-admin dispatch surfaces, and P3 compiled price speed-limit & survival-slot bounds
  directly on compiled `percolator-lean` v2:
    1. `Percolator.Program.handleUpdateOracle` (`Op 4`):
       - `oracleAuth` signed (`oracleAuth.isSigner ≠ 0`),
       - `mkt` owned by `progId` with `magic = MAGIC_MARKET` and `status = STATUS_ACTIVE`,
       - `accKey oracleAuth = mkt.oracleAuth` (birth-immutable; `Op 3` deleted → `PErr.invalidInstruction`),
       - `curSlot > mkt.lastOracleSlot` (strictly at most 1 oracle update per slot),
       - `0 < newPrice ≤ MAX_PRICE`,
       - **Empty-market fast-snap**: when `oiL = 0 ∧ oiS = 0 ∧ rL = 0 ∧ rS = 0`,
         `fundSign = 0 ∧ fundE6 = 0` is enforced and `markPrice` snaps directly,
       - **Non-empty market (`fundingCfg = 0`)**: external `fundSign = 0 ∧ fundE6 = 0`
         and `diff ≤ maxAllowed` (`op4_updateOracle_nonempty_cfg0_zero_funding`,
         `op4_updateOracle_fundingCfg0_zero_funding`),
       - **Non-empty market (`fundingCfg ≠ 0`)**: `diff ≤ maxAllowed`, `fundSign ≤ 1`,
         `diff + fundE6 ≤ maxAllowed` (combined price + funding budget), and
         `fundE6 ≤ maxFundDelta` (birth-frozen `maxFund8hBps` rate cap over `dtCap = min dt (10 * SLOTS_PER_8H)`),
       - **P3**: loaded markets enforce `dt = 1` half-step pacing (`maxMoveBps >>> 1`),
         `natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN`, and 1-slot &
         `k`-slot survival above MM from IM.
    2. `Percolator.OracleAdapter` (`AdpOff`, 312 B standard or 328 B hybrid):
       - `OracleAdapter.dispatch` unconditionally returns `PErr.invalidInstruction` on Ops `2, 3, 4`
         and every `op ≥ 2` (ZERO admin/operator surface!).
       - `handleCrank` (`Op 1`) pins `adp.owner = progId`, a supported adapter length,
         `adp.magic = MAGIC_ADAPTER`, `percProg.key = adp.percProg`, and `mkt.key = adp.market`.
    3. `Percolator.OracleAmmMatcher` (`AmmOff`, compact `1712 B`):
       - `OracleAmmMatcher.dispatch` unconditionally returns `PErr.invalidInstruction` on Ops `1, 3`
         and every `op ∉ {0, 2}` (ZERO admin/operator surface!).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.OracleAdapter
import Percolator.Verify.TypedCompanionFixes
import Percolator.OracleAmmMatcher

namespace Percolator.Verify.T5

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.TypedCompanionFixes

/-! ===========================================================================
    SECTION 0: PURE ARITHMETIC ALIASES & HELPERS (VIA `LeanSVM.Verify.MathSpecs`)
    =========================================================================== -/

/-- Exact natural-number absolute difference `|a - b|` (delegated to `MathSpecs.natAbsDiff`). -/
abbrev natAbsDiff := MathSpecs.natAbsDiff

/-- Exact integer ceiling division `⌈a / b⌉` (delegated to `MathSpecs.ceilDiv`). -/
abbrev ceilDiv := MathSpecs.ceilDiv

private theorem ceilDiv_le_of_le_mul {a d K : Nat} (hd : 0 < d) (hle : a ≤ K * d) :
    ceilDiv a d ≤ K := by
  unfold ceilDiv MathSpecs.ceilDiv
  have hlt : (a + d - 1) / d < K + 1 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
  omega

private theorem floor_add_ceilDiv_le {a b d : Nat} (hd : 0 < d) :
    a / d + ceilDiv b d ≤ ceilDiv (a + b) d := by
  unfold ceilDiv MathSpecs.ceilDiv
  have hma := Nat.mul_div_le a d
  have hmb := Nat.mul_div_le (b + d - 1) d
  exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm, Nat.mul_add]; omega)

private theorem oracle_clamp_up_compound (P : Nat → Nat) (stepBps : Nat)
    (hStep : ∀ i, P (i + 1) * BPS_DEN.toNat ≤ P i * (BPS_DEN.toNat + stepBps)) :
    ∀ n : Nat, P n * BPS_DEN.toNat ^ n ≤ P 0 * (BPS_DEN.toNat + stepBps) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    calc P (k + 1) * BPS_DEN.toNat ^ (k + 1)
        = P (k + 1) * BPS_DEN.toNat * BPS_DEN.toNat ^ k := by
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
      _ ≤ P k * (BPS_DEN.toNat + stepBps) * BPS_DEN.toNat ^ k := Nat.mul_le_mul_right _ (hStep k)
      _ = P k * BPS_DEN.toNat ^ k * (BPS_DEN.toNat + stepBps) := Nat.mul_right_comm _ _ _
      _ ≤ P 0 * (BPS_DEN.toNat + stepBps) ^ k * (BPS_DEN.toNat + stepBps) := Nat.mul_le_mul_right _ ih
      _ = P 0 * (BPS_DEN.toNat + stepBps) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem oracle_clamp_down_compound (P : Nat → Nat) (stepBps : Nat)
    (hStep : ∀ i, P i * (BPS_DEN.toNat - stepBps) ≤ P (i + 1) * BPS_DEN.toNat) :
    ∀ n : Nat, P 0 * (BPS_DEN.toNat - stepBps) ^ n ≤ P n * BPS_DEN.toNat ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    calc P 0 * (BPS_DEN.toNat - stepBps) ^ (k + 1)
        = P 0 * (BPS_DEN.toNat - stepBps) ^ k * (BPS_DEN.toNat - stepBps) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ P k * BPS_DEN.toNat ^ k * (BPS_DEN.toNat - stepBps) := Nat.mul_le_mul_right _ ih
      _ = P k * (BPS_DEN.toNat - stepBps) * BPS_DEN.toNat ^ k := Nat.mul_right_comm _ _ _
      _ ≤ P (k + 1) * BPS_DEN.toNat * BPS_DEN.toNat ^ k := Nat.mul_le_mul_right _ (hStep k)
      _ = P (k + 1) * BPS_DEN.toNat ^ (k + 1) := by
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]

private theorem solanaM_bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s s1 : SvmState} (hm : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  change SolanaM.bind m f s = f a s1; unfold SolanaM.bind; rw [hm]

private theorem u64_and_ffff_toNat_le (x : UInt64) : (x &&& 0xFFFF).toNat ≤ 65535 := by
  rw [UInt64.toNat_and]
  have hMask : (0xFFFF : UInt64).toNat = 65535 := rfl
  rw [hMask]
  exact Nat.and_le_right

private theorem u64_mul_toNat_noWrap {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

private theorem readU64_of_stack_frame {base off size : UInt64} {s1 s2 : SvmState}
    (hHi : STACK_MEM_HI.toNat ≤ base.toNat) (hNW : base.toNat + size.toNat < 2 ^ 64)
    (hFr : memEqOutside s2.mem s1.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hFit : off.toNat + 8 ≤ size.toNat) :
    s2.readU64 (base + off) = s1.readU64 (base + off) := by
  have ha := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact readU64_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega)

private theorem readU8_of_stack_frame {base off size : UInt64} {s1 s2 : SvmState}
    (hHi : STACK_MEM_HI.toNat ≤ base.toNat) (hNW : base.toNat + size.toNat < 2 ^ 64)
    (hFr : memEqOutside s2.mem s1.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hFit : off.toNat + 1 ≤ size.toNat) :
    s2.readU8 (base + off) = s1.readU8 (base + off) := by
  have ha := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact readU8_eq_of_mem_eq_outside hFr (by omega)

private theorem do_if_unit_ok {P : Prop} [Decidable P] {α : Type}
    {t : SolanaM Unit} {k : Unit → SolanaM α} {s s' : SvmState} {a : α}
    (h : (if P then do let r ← t; k r else k ()) s = .ok a s') :
    ∃ s1, ((P ∧ t s = .ok () s1) ∨ (¬ P ∧ s1 = s)) ∧ k () s1 = .ok a s' := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h
    rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, ht, hk⟩
    exact ⟨s1, Or.inl ⟨hp, ht⟩, hk⟩
  · simp only [hp, ↓reduceIte] at h
    exact ⟨s, Or.inr ⟨hp, rfl⟩, h⟩

private theorem do_if2_unit_ok {P Q : Prop} [Decidable P] [Decidable Q] {α : Type}
    {t1 t2 : SolanaM Unit} {k : Unit → SolanaM α} {s s' : SvmState} {a : α}
    (h : (if P then do let r ← t1; k r else if Q then do let r ← t2; k r else k ()) s = .ok a s') :
    ∃ s1, ((P ∧ t1 s = .ok () s1) ∨ (¬ P ∧ Q ∧ t2 s = .ok () s1) ∨ (¬ P ∧ ¬ Q ∧ s1 = s)) ∧
      k () s1 = .ok a s' := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h
    rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, ht, hk⟩
    exact ⟨s1, Or.inl ⟨hp, ht⟩, hk⟩
  · simp only [hp, ↓reduceIte] at h
    rcases do_if_unit_ok h with ⟨s1, ⟨hq, ht⟩ | ⟨hnq, rfl⟩, hk⟩
    · exact ⟨s1, Or.inr (Or.inl ⟨hp, hq, ht⟩), hk⟩
    · exact ⟨s1, Or.inr (Or.inr ⟨hp, hnq, rfl⟩), hk⟩

private theorem do_if_val_ok {P : Prop} [Decidable P] {α β : Type}
    {t e : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (if P then t >>= k else e >>= k) s = .ok b s') :
    ∃ a s1, (if P then t else e) s = .ok a s1 ∧ k a s1 = .ok b s' := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h ⊢; exact (do_bind_ok_iff ..).mp h
  · simp only [hp, ↓reduceIte] at h ⊢; exact (do_bind_ok_iff ..).mp h

private theorem ite_sol_cases {P : Prop} [Decidable P] {α : Type} {t e : SolanaM α}
    {s s' : SvmState} {a : α} (h : (if P then t else e) s = .ok a s') :
    (P ∧ t s = .ok a s') ∨ (¬ P ∧ e s = .ok a s') := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact Or.inr ⟨hp, h⟩

/-! ===========================================================================
    SECTION 1: `checkFundingCfg` & `Program.handleUpdateOracle` (`Op 4`)
    =========================================================================== -/

/-- **Funding-Config Validation (`checkFundingCfg_ok_spec`)**:
    Directly on compiled 1-arg `Program.checkFundingCfg`:
    Pure guard (`s' = s`) that, whenever `fundingCfg ≠ 0`, enforces
    `1 ≤ maxFund8hBps ≤ MAX_FUND_8H_BPS` where `maxFund8hBps = (fundingCfg >>> 32) &&& 0xFFFF`. -/
theorem checkFundingCfg_ok_spec (fundingCfg : UInt64)
    (s s' : SvmState)
    (h : Program.checkFundingCfg fundingCfg s = .ok () s') :
    s' = s ∧
    (fundingCfg ≠ 0 →
      let maxFundBps := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
      1 ≤ maxFundBps ∧ maxFundBps ≤ MAX_FUND_8H_BPS.toNat) := by
  unfold Program.checkFundingCfg at h
  by_cases hnz : fundingCfg != 0
  · simp only [hnz, ↓reduceIte] at h
    rcases (do_require_ok_iff ..).mp h with ⟨hReq, hs'⟩
    refine ⟨hs', fun _ => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
    exact ⟨UInt64.le_iff_toNat_le.mp hReq.1, UInt64.le_iff_toNat_le.mp hReq.2⟩
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
    rcases (do_pure_ok_iff ..).mp h with ⟨_, hs'⟩
    refine ⟨hs', fun hne => absurd (bne_iff_ne.mpr hne) hnz⟩

/-- Shared compiled core decomposition of v2 `Program.handleUpdateOracle` (`Op 4`),
    extracting authentication, slot monotonicity, final `(markPrice, lastOracleSlot)` writes,
    P3 loaded-market speed-limit bounds, AND external-funding budget/cap enforcement. -/
private theorem handleUpdateOracle_core_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (newPrice : UInt64) (fundSign : UInt8) (fundE6 : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s mkt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
        newPrice = s.readU64 (ix.ptr + 1) ∧
        fundSign = s.readU8 (ix.ptr + 9) ∧
        fundE6 = s.readU64 (ix.ptr + 10)) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
        let mData := AccountView.dataPtr mkt
        let oldPrice := s.readU64 (mData + MktOff.markPrice)
        let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
        let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
        let effMaxMove := if s.slot == lastSlot + 1 && maxMoveBps > 1 then maxMoveBps >>> 1 else maxMoveBps
        let maxAllowed := (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        lastSlot.toNat < s.slot.toNat ∧
        0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
        (((s.readU64 (mData + MktOff.oiLong)).toNat = 0 ∧
          (s.readU64 (mData + MktOff.oiShort)).toNat = 0 ∧
          (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 ∧
          (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0) →
          fundSign = 0 ∧ fundE6 = 0) ∧
        ((0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
          diff ≤ maxAllowed ∧
          diff ≤ (oldPrice.toNat * maxMoveBps.toNat) / BPS_DEN.toNat ∧
          (s.slot.toNat = lastSlot.toNat + 1 → 1 < maxMoveBps.toNat →
            diff ≤ (oldPrice.toNat * (maxMoveBps.toNat / 2)) / BPS_DEN.toNat) ∧
          (s.readU64 (mData + MktOff.fundingCfg) = 0 →
            fundSign = 0 ∧ fundE6 = 0) ∧
          (s.readU64 (mData + MktOff.fundingCfg) ≠ 0 →
            let fCfg := s.readU64 (mData + MktOff.fundingCfg)
            let maxFundE6 := ((fCfg >>> 32) &&& 0xFFFF).toNat * 100
            let dtCap := min (s.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10)
            let maxFundDelta :=
              mulDivNat oldPrice.toNat (maxFundE6 * dtCap) (POS_SCALE.toNat * SLOTS_PER_8H.toNat)
            fundSign.toNat ≤ 1 ∧
            diff + fundE6.toNat ≤ maxAllowed ∧
            fundE6.toNat ≤ maxFundDelta))) := by
  unfold Program.handleUpdateOracle at h
  rw [do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts)] at h
  rcases h with ⟨⟨mkt, oracleAuth, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_requireSigner _)] at k; rcases k with ⟨_, h2, k⟩
  have hSig := ((prog_requireSigner_ok_iff ..).mp h2).1
  rw [do_bind_pure_ok_iff (pureM_prog_requireWritable _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_checkOwnedMagic _ _ _ _)] at k; rcases k with ⟨_, h4, k⟩
  have ⟨hOwn, _, hMag, _⟩ := (prog_checkOwnedMagic_ok_iff ..).mp h4
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨_, h5, k⟩
  have hStEq := (do_readU8_ok h5).1; subst hStEq
  rw [do_require_bind_ok] at k; rcases k with ⟨hActB, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _)] at k; rcases k with ⟨_, h7, k⟩
  have hAuthEq := ((prog_requireKeyEq_ok_iff ..).mp h7).1
  rw [do_bind_ok_iff] at k; rcases k with ⟨curSl, a1, ha1, k⟩
  have ⟨hSlotEq, hSlotA1, hSpA1, hClkFrame, _⟩ :=
    do_getSlot_ok (by omega) hSpHi ((prog_getClockSlot_ok_iff_leanSVM curSl s a1).mp ha1)
  subst hSlotEq
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨lastSlot, ha2, k⟩; have hLsEq := (do_readU64_ok ha2).1
  rw [do_require_bind_ok] at k; rcases k with ⟨hGtB, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨newPrice, ha4, k⟩; have hNpEq := (do_readU64_ok ha4).1
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨fundSign, ha5, k⟩; have hFsEq := (do_readU8_ok ha5).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨fundE6, ha6, k⟩; have hFeEq := (do_readU64_ok ha6).1
  rw [do_require_bind_ok] at k; rcases k with ⟨hPB, k⟩
  rcases Bool.and_eq_true _ _ |>.mp hPB with ⟨hPosB, hMaxB⟩
  have hNpPos : 0 < newPrice.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPosB)
  have hNpMax : newPrice.toNat ≤ MAX_PRICE.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMaxB)
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oldPrice, ha8, k⟩; have hOpEq := (do_readU64_ok ha8).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiL, ha9, k⟩; have hOiLEq := (do_readU64_ok ha9).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiS, ha10, k⟩; have hOiSEq := (do_readU64_ok ha10).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rL, ha11, k⟩; have hRLEq := (do_readU64_ok ha11).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rS, ha12, k⟩; have hRSEq := (do_readU64_ok ha12).1
  refine ⟨mkt, oracleAuth, ix, progId, newPrice, fundSign, fundE6,
    h0, hSig, hOwn, hMag, beq_iff_eq.mp hActB, hAuthEq, ?_, ?_⟩
  · intro hixHi hixNW
    refine ⟨?_, ?_, ?_⟩
    · rw [hNpEq]
      exact readU64_of_stack_frame (size := 18) hixHi hixNW hClkFrame (by decide)
    · rw [hFsEq]
      exact readU8_of_stack_frame (size := 18) hixHi hixNW hClkFrame (by decide)
    · rw [hFeEq]
      exact readU64_of_stack_frame (size := 18) hixHi hixNW hClkFrame (by decide)
  · intro hmHi hmNW
    let mData := AccountView.dataPtr mkt
    have hmHi' : STACK_MEM_HI.toNat ≤ mData.toNat := hmHi
    have hmNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hmNW
    have hReadOutside : ∀ {st : SvmState},
        memEqOutside st.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) →
        ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        st.readU64 (mData + off) = s.readU64 (mData + off) := fun hFr _ hfit =>
      readU64_of_stack_frame hmHi' hmNW' hFr hfit
    have hLsS : lastSlot = s.readU64 (mData + MktOff.lastOracleSlot) := hLsEq.trans (hReadOutside hClkFrame _ (by decide))
    have hOpS : oldPrice = s.readU64 (mData + MktOff.markPrice) := hOpEq.trans (hReadOutside hClkFrame _ (by decide))
    have hOiLS : oiL = s.readU64 (mData + MktOff.oiLong) := hOiLEq.trans (hReadOutside hClkFrame _ (by decide))
    have hOiSS : oiS = s.readU64 (mData + MktOff.oiShort) := hOiSEq.trans (hReadOutside hClkFrame _ (by decide))
    have hRLS : rL = s.readU64 (mData + MktOff.rawBasisLong) := hRLEq.trans (hReadOutside hClkFrame _ (by decide))
    have hRSS : rS = s.readU64 (mData + MktOff.rawBasisShort) := hRSEq.trans (hReadOutside hClkFrame _ (by decide))
    have hSlotLt : (s.readU64 (mData + MktOff.lastOracleSlot)).toNat < s.slot.toNat := by
      rw [← hLsS]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtB)
    let diffU := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
    let tailAfter : SolanaM Unit := do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then do
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      if newPrice > oldPrice then
        Program.applySidePay mData true diffU
      else if oldPrice > newPrice then
        Program.applySidePay mData false diffU
      if fundE6 > 0 then
        Program.applySidePay mData (fundSign != 0) fundE6
      storeU64 mData MktOff.markPrice newPrice
      storeU64 mData MktOff.lastOracleSlot s.slot
    have hPostTail : ∀ (sA : SvmState),
        tailAfter sA = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sA hT; dsimp only [tailAfter] at hT
      have ⟨sB, hT⟩ : ∃ sB, (do
          if newPrice > oldPrice then Program.applySidePay mData true diffU
          else if oldPrice > newPrice then Program.applySidePay mData false diffU
          if fundE6 > 0 then Program.applySidePay mData (fundSign != 0) fundE6
          storeU64 mData MktOff.markPrice newPrice
          storeU64 mData MktOff.lastOracleSlot s.slot) sB = .ok () s' := by
        by_cases hMo : (if oiL > oiS then oiL else oiS) > 0
        · simp only [hMo, ↓reduceIte] at hT
          rw [do_bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
          rw [do_bind_ok_iff] at hT; rcases hT with ⟨_, sB, _, hT⟩
          exact ⟨sB, hT⟩
        · simp only [hMo, ↓reduceIte] at hT; exact ⟨sA, hT⟩
      rcases do_if2_unit_ok hT with ⟨_, _, hT⟩
      rcases do_if_unit_ok hT with ⟨sF, _, hFin⟩
      simp only [do_bind_ok_iff, storeU64_ok_iff] at hFin
      rcases hFin with ⟨_, sG, hsG, hs'⟩
      have hMpFit : MktOff.markPrice.toNat + 8 ≤ MktOff.size.toNat := by decide
      have hLsFit : MktOff.lastOracleSlot.toNat + 8 ≤ MktOff.size.toNat := by decide
      exact ⟨by rw [hs', readU64_writeU64_field_disj sG mData MktOff.markPrice MktOff.lastOracleSlot s.slot
                      (by decide) (by omega) (by omega), hsG, SvmState.readU64_writeU64_same],
             by rw [hs', SvmState.readU64_writeU64_same]⟩
    by_cases hEmp : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
    · simp only [hEmp, ↓reduceIte] at k
      rw [do_require_bind_ok] at k; rcases k with ⟨hEmpReq, k⟩
      have ⟨hMp', hLs'⟩ := hPostTail _ k
      simp only [Bool.and_eq_true, beq_iff_eq] at hEmp hEmpReq
      rcases hEmp with ⟨⟨⟨hE1, hE2⟩, hE3⟩, hE4⟩
      have h0L : (s.readU64 (mData + MktOff.oiLong)).toNat = 0 := by rw [← hOiLS, hE1]; rfl
      have h0S : (s.readU64 (mData + MktOff.oiShort)).toNat = 0 := by rw [← hOiSS, hE2]; rfl
      have h0RL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 := by rw [← hRLS, hE3]; rfl
      have h0RS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0 := by rw [← hRSS, hE4]; rfl
      exact ⟨hSlotLt, hNpPos, hNpMax, hMp', hLs', fun _ => hEmpReq, fun hNonEmp => by
        dsimp only [mData] at h0L h0S h0RL h0RS
        rcases hNonEmp with h | h | h | h <;> omega⟩
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at k
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rawMaxMove, ht1, k⟩
      have hMmEq := (do_readU64_ok ht1).1
      have hMmS : rawMaxMove = s.readU64 (mData + MktOff.maxMoveBps) :=
        hMmEq.trans (hReadOutside hClkFrame _ (by decide))
      let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
      rw [do_bind_ok_iff] at k; rcases k with ⟨maxAllowed, aM, haM, k⟩
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hSpA1Nat : a1.stackSp.toNat = s.stackSp.toNat - 40 := by
        rw [hSpA1]; exact u64_sub_toNat_noWrap (by omega)
      have hRoomA1 : StackRoom a1 16 := ⟨by omega, by omega⟩
      have ⟨_, hMaEq, _, _, hStM, hMemM, _, _⟩ :=
        mulDiv64_full_spec oldPrice effMaxMove BPS_DEN maxAllowed a1 aM (hRoomA1.mono (by omega)) haM
      have hFrameAM : memEqOutside aM.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
        memEqOutside_trans hMemM hClkFrame
      rw [do_require_bind_ok] at k; rcases k with ⟨hClB, k⟩
      have hDiffLeMa : diffU.toNat ≤ maxAllowed.toNat :=
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClB)
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨fundingCfg, ht2, k⟩
      have hFcEq := (do_readU64_ok ht2).1
      have hFcS : fundingCfg = s.readU64 (mData + MktOff.fundingCfg) :=
        hFcEq.trans (hReadOutside hFrameAM _ (by decide))
      have hDiffEq : diffU.toNat = natAbsDiff newPrice.toNat oldPrice.toNat := by
        dsimp only [diffU]; unfold natAbsDiff MathSpecs.natAbsDiff
        by_cases hge : newPrice ≥ oldPrice
        · have hgeN : newPrice.toNat ≥ oldPrice.toNat := UInt64.le_iff_toNat_le.mp hge
          simp only [hge, hgeN, ↓reduceIte]; exact u64_sub_toNat_noWrap hgeN
        · have hltN : ¬ newPrice.toNat ≥ oldPrice.toNat := fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
          simp only [hge, hltN, ↓reduceIte]; exact u64_sub_toNat_noWrap (by omega)
      have hBranch :
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
          (fundingCfg = 0 → fundSign = 0 ∧ fundE6 = 0) ∧
          (fundingCfg ≠ 0 →
            let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100
            let dtCap := min (s.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10)
            let maxFundDelta :=
              mulDivNat oldPrice.toNat (maxFundE6 * dtCap) (POS_SCALE.toNat * SLOTS_PER_8H.toNat)
            fundSign.toNat ≤ 1 ∧
            diffU.toNat + fundE6.toNat ≤ maxAllowed.toNat ∧
            fundE6.toNat ≤ maxFundDelta) := by
        by_cases hFc0 : (fundingCfg == 0) = true
        · simp only [hFc0, ↓reduceIte] at k
          rw [do_require_bind_ok] at k; rcases k with ⟨hZeroReq, k⟩
          have ⟨hMp', hLs'⟩ := hPostTail _ k
          simp only [Bool.and_eq_true, beq_iff_eq] at hZeroReq
          exact ⟨hMp', hLs', fun _ => hZeroReq, fun hne => absurd (beq_iff_eq.mp hFc0) hne⟩
        · simp only [hFc0, Bool.false_eq_true, ↓reduceIte] at k
          let maxFundE6U := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
          let remBudget := maxAllowed - diffU
          let dt := s.slot - lastSlot
          let dtCapU := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
          rcases do_if_val_ok k with ⟨maxFundDeltaU, sFD, hFD, k⟩
          rw [do_require_bind_ok] at k; rcases k with ⟨hFundReq, k⟩
          have ⟨hMp', hLs'⟩ := hPostTail _ k
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFundReq
          have hFsLe1 : fundSign.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp hFundReq.1
          have hFeLeCap : fundE6.toNat ≤
              (if maxFundDeltaU < remBudget then maxFundDeltaU else remBudget).toNat :=
            UInt64.le_iff_toNat_le.mp hFundReq.2
          have hFeLeRem : fundE6.toNat ≤ remBudget.toNat := by
            by_cases hlt : maxFundDeltaU < remBudget
            · simp only [hlt, ↓reduceIte] at hFeLeCap
              exact Nat.le_trans hFeLeCap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))
            · simp only [hlt, ↓reduceIte] at hFeLeCap; exact hFeLeCap
          have hFeLeFD : fundE6.toNat ≤ maxFundDeltaU.toNat := by
            by_cases hlt : maxFundDeltaU < remBudget
            · simp only [hlt, ↓reduceIte] at hFeLeCap; exact hFeLeCap
            · simp only [hlt, ↓reduceIte] at hFeLeCap
              have hle : remBudget.toNat ≤ maxFundDeltaU.toNat :=
                Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
              exact Nat.le_trans hFeLeCap hle
          have hRemNat : remBudget.toNat = maxAllowed.toNat - diffU.toNat :=
            u64_sub_toNat_noWrap hDiffLeMa
          have hDtCapNat : dtCapU.toNat = min (s.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10) := by
            dsimp only [dtCapU, dt]
            have hDtEq : (s.slot - lastSlot).toNat = s.slot.toNat - lastSlot.toNat := by
              rw [u64_sub_toNat_noWrap (by rw [hLsS]; exact Nat.le_of_lt hSlotLt)]
            have hTen : (SLOTS_PER_8H * 10 : UInt64).toNat = SLOTS_PER_8H.toNat * 10 := by decide
            by_cases hlt : s.slot - lastSlot < SLOTS_PER_8H * 10
            · simp only [hlt, ↓reduceIte]
              have hltN : (s.slot - lastSlot).toNat < (SLOTS_PER_8H * 10 : UInt64).toNat :=
                UInt64.lt_iff_toNat_lt.mp hlt
              rw [hDtEq]; rw [hDtEq, hTen] at hltN; exact (Nat.min_eq_left (Nat.le_of_lt hltN)).symm
            · simp only [hlt, ↓reduceIte]
              have hgeN : (SLOTS_PER_8H * 10 : UInt64).toNat ≤ (s.slot - lastSlot).toNat :=
                Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
              rw [hTen]; rw [hDtEq, hTen] at hgeN; exact (Nat.min_eq_right hgeN).symm
          have hMfLe65 : ((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := u64_and_ffff_toNat_le _
          have h100N : (100 : UInt64).toNat = 100 := rfl
          have hMfE6Nat : maxFundE6U.toNat = ((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 := by
            dsimp only [maxFundE6U]
            rw [u64_mul_toNat_noWrap (by rw [h100N]; omega), h100N]
          have hFDLe : maxFundDeltaU.toNat ≤
              mulDivNat oldPrice.toNat (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dtCapU.toNat)
                (POS_SCALE.toNat * SLOTS_PER_8H.toNat) := by
            rcases ite_sol_cases hFD with ⟨_, hFD⟩ | ⟨_, hFD⟩
            · rcases (do_pure_ok_iff ..).mp hFD with ⟨rfl, _⟩
              exact Nat.zero_le _
            · have hRoomAM : StackRoom aM 8 := hStM.room_after (need := 8) hRoomA1
              have ⟨_, hFDEq, _, _, _, _, _, _⟩ :=
                mulDiv64_full_spec oldPrice (maxFundE6U * dtCapU) (POS_SCALE * SLOTS_PER_8H)
                  maxFundDeltaU aM sFD hRoomAM hFD
              have hDtCapLe : dtCapU.toNat ≤ SLOTS_PER_8H.toNat * 10 := by
                rw [hDtCapNat]; exact Nat.min_le_right _ _
              have hSl8hN : SLOTS_PER_8H.toNat = 72000 := rfl
              have hMulNW : maxFundE6U.toNat * dtCapU.toNat < 2 ^ 64 := by
                have := Nat.mul_le_mul (show maxFundE6U.toNat ≤ 65535 * 100 by omega) hDtCapLe
                omega
              have hDenEq : (POS_SCALE * SLOTS_PER_8H).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := by decide
              rw [hFDEq, MathSpecs.floorMulDiv_eq_mulDivNat, hDenEq,
                  u64_mul_toNat_noWrap hMulNW, hMfE6Nat]
              exact Nat.le_refl _
          refine ⟨hMp', hLs', fun h0 => absurd (beq_iff_eq.mpr h0) hFc0, fun _ => ?_⟩
          refine ⟨hFsLe1, by omega, ?_⟩
          rw [← hDtCapNat]
          exact Nat.le_trans hFeLeFD hFDLe
      obtain ⟨hMp', hLs', hCfg0Out, hCfgNzOut⟩ := hBranch
      have hShr1 : ∀ v : UInt64, (v >>> 1).toNat = v.toNat / 2 := fun v => by
        rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      have hEffLeRaw : effMaxMove.toNat ≤ rawMaxMove.toNat := by
        dsimp only [effMaxMove]
        by_cases hc : (s.slot == lastSlot + 1 && rawMaxMove > 1) = true
        · simp only [hc, ↓reduceIte, hShr1]; omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
      have hB1 : natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat := by
        rw [← hDiffEq]; rw [hMaEq] at hDiffLeMa; exact hDiffLeMa
      have hB2 : natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * rawMaxMove.toNat) / BPS_DEN.toNat :=
        Nat.le_trans hB1 (Nat.div_le_div_right (Nat.mul_le_mul_left _ hEffLeRaw))
      refine ⟨hSlotLt, hNpPos, hNpMax, hMp', hLs', fun hEmpFields => ?_, fun _ => ?_⟩
      · exfalso
        have h1L : oiL = 0 := UInt64.toNat_inj.mp (by rw [hOiLS]; exact hEmpFields.1)
        have h1S : oiS = 0 := UInt64.toNat_inj.mp (by rw [hOiSS]; exact hEmpFields.2.1)
        have h1RL : rL = 0 := UInt64.toNat_inj.mp (by rw [hRLS]; exact hEmpFields.2.2.1)
        have h1RS : rS = 0 := UInt64.toNat_inj.mp (by rw [hRSS]; exact hEmpFields.2.2.2)
        have hT : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true := by
          simp [h1L, h1S, h1RL, h1RS]
        exact hEmp hT
      · rw [← hOpS, ← hMmS, ← hLsS, ← hFcS]
        refine ⟨hB1, hB2, fun hDt1 hGt1 => ?_, hCfg0Out, fun hFcNe => ?_⟩
        · have hDt1U : s.slot = lastSlot + 1 := UInt64.toNat_inj.mp (by
            have h1n : (1 : UInt64).toNat = 1 := rfl
            rw [u64_add_toNat_noWrap (by have := s.slot.toNat_lt; omega), h1n]
            exact hDt1)
          have hCond : (s.slot == lastSlot + 1 && rawMaxMove > 1) = true := by
            rw [Bool.and_eq_true]
            exact ⟨beq_iff_eq.mpr hDt1U, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hGt1)⟩
          have hEffHalf : effMaxMove.toNat = rawMaxMove.toNat / 2 := by
            dsimp only [effMaxMove]; simp only [hCond, ↓reduceIte, hShr1]
          rwa [hEffHalf] at hB1
        · have hNz := hCfgNzOut hFcNe
          have hMaDiv : maxAllowed.toNat = oldPrice.toNat * effMaxMove.toNat / BPS_DEN.toNat :=
            hMaEq.trans (MathSpecs.floorMulDiv_eq_mulDivNat _ _ _)
          refine ⟨hNz.1, ?_, hNz.2.2⟩
          rw [← hDiffEq, ← hMaDiv]
          exact hNz.2.1

/-- **T5A (`op4_updateOracle_authenticated`)**:
    Directly on compiled v2 `Percolator.Program.handleUpdateOracle` (`MktOff.size = 464`):
    EVERY succeeding `Op 4` update proves:
      1. `oracleAuth` signed the tx (`oracleAuth.isSigner ≠ 0`),
      2. `mkt` is owned by `progId` with `magic = MAGIC_MARKET` and `status = STATUS_ACTIVE`,
      3. `accKey s oracleAuth = readPubkey s (mkt.dataPtr + MktOff.oracleAuth)` (birth-immutable!),
      4. `s.slot > s.readU64 (mkt.dataPtr + MktOff.lastOracleSlot)` (strictly 1 step per slot!),
      5. `0 < newPrice ≤ MAX_PRICE`,
      6. Empty market ⇒ `fundSign = 0 ∧ fundE6 = 0`;
         Non-empty & `fundingCfg = 0` ⇒ `fundSign = 0 ∧ fundE6 = 0`;
         Non-empty & `fundingCfg ≠ 0` ⇒ `fundSign ≤ 1 ∧ diff + fundE6 ≤ maxAllowed ∧ fundE6 ≤ maxFundDelta`! -/
theorem op4_updateOracle_authenticated {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (newPrice : UInt64) (fundSign : UInt8) (fundE6 : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s mkt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let oldPrice := s.readU64 (mData + MktOff.markPrice)
       let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
       let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
       let effMaxMove := if s.slot == lastSlot + 1 && maxMoveBps > 1 then maxMoveBps >>> 1 else maxMoveBps
       let maxAllowed := (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat
       let diff := natAbsDiff newPrice.toNat oldPrice.toNat
       s.slot > lastSlot ∧
       newPrice = s.readU64 (ix.ptr + 1) ∧
       fundSign = s.readU8 (ix.ptr + 9) ∧
       fundE6 = s.readU64 (ix.ptr + 10) ∧
       0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
       (((s.readU64 (mData + MktOff.oiLong)).toNat = 0 ∧
         (s.readU64 (mData + MktOff.oiShort)).toNat = 0 ∧
         (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 ∧
         (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0) →
         fundSign = 0 ∧ fundE6 = 0) ∧
       ((0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
         0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
         0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
         0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
        (s.readU64 (mData + MktOff.fundingCfg) = 0 →
          fundSign = 0 ∧ fundE6 = 0 ∧ diff ≤ maxAllowed) ∧
        (s.readU64 (mData + MktOff.fundingCfg) ≠ 0 →
          let fCfg := s.readU64 (mData + MktOff.fundingCfg)
          let maxFundE6 := ((fCfg >>> 32) &&& 0xFFFF).toNat * 100
          let dtCap := min (s.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10)
          let maxFundDelta :=
            mulDivNat oldPrice.toNat (maxFundE6 * dtCap) (POS_SCALE.toNat * SLOTS_PER_8H.toNat)
          fundSign.toNat ≤ 1 ∧
          diff + fundE6.toNat ≤ maxAllowed ∧
          fundE6.toNat ≤ maxFundDelta))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, fundSign, fundE6,
    h0, hSig, hOwn, hMag, hAct, hAuth, hIx, hMkt⟩ :=
    handleUpdateOracle_core_spec hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, newPrice, fundSign, fundE6,
    h0, hSig, hOwn, hMag, hAct, hAuth, fun hmHi hmNW hixHi hixNW => ?_⟩
  obtain ⟨hNp, hFs, hFe⟩ := hIx hixHi hixNW
  obtain ⟨hSl, hPos, hMax, _, _, hEmp, hLoaded⟩ := hMkt hmHi hmNW
  refine ⟨UInt64.lt_iff_toNat_lt.mpr hSl, hNp, hFs, hFe, hPos, hMax, hEmp, fun hNE => ?_⟩
  obtain ⟨hDiff, _, _, hCfg0, hCfgNz⟩ := hLoaded hNE
  exact ⟨fun h0 => ⟨(hCfg0 h0).1, (hCfg0 h0).2, hDiff⟩, hCfgNz⟩

/-! ===========================================================================
    SECTION 2: ZERO-ADMIN SURFACE OF `OracleAdapter` & `OracleAmmMatcher`
    =========================================================================== -/

/-- **T5B (`oracleAdapter_op_ge2_always_fails`)**:
    Directly on compiled v2 `OracleAdapter.dispatch`: EVERY opcode `op ≥ 2` (including deleted
    `Op 2 InitEwma`, `Op 3 PushEwmaMark`, `Op 4 BurnAdmin`) unconditionally returns
    `PErr.invalidInstruction`! -/
theorem oracleAdapter_op_ge2_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : 2 ≤ (s.readU8 ix.ptr).toNat) :
    OracleAdapter.dispatch input s = .err PErr.invalidInstruction s := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse
  subst s1
  unfold OracleAdapter.dispatch
  rw [solanaM_bind_ok hParse]; dsimp only
  have hGe : decide (ix.len ≥ 1) = true :=
    decide_eq_true ((UInt64.le_iff_toNat_le (a := 1) (b := ix.len)).mpr hLen)
  rw [solanaM_bind_ok (require_succeeds _ _ s hGe)]
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by unfold loadU8; rw [u64_add_0]; rfl
  rw [solanaM_bind_ok hLd]
  have hNe0 : (s.readU8 ix.ptr == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hOp; exact absurd hOp (by decide)
  have hNe1 : (s.readU8 ix.ptr == 1) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hOp; exact absurd hOp (by decide)
  simp only [hNe0, hNe1, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem oracleAdapter_op2_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 2) :
    OracleAdapter.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAdapter_op_ge2_always_fails input s s1 n acc0 ix progId hParse hLen (by rw [hOp]; decide)

theorem oracleAdapter_op3_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 3) :
    OracleAdapter.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAdapter_op_ge2_always_fails input s s1 n acc0 ix progId hParse hLen (by rw [hOp]; decide)

theorem oracleAdapter_op4_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 4) :
    OracleAdapter.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAdapter_op_ge2_always_fails input s s1 n acc0 ix progId hParse hLen (by rw [hOp]; decide)

/-- **T5C (`oracleAmm_dead_ops_always_fails`)**:
    Directly on compiled v2 `OracleAmmMatcher.dispatch`: EVERY opcode outside `{0, 2}`
    (including deleted `Op 1 UpdateOracleAmm` and `Op 3 BurnAmmOwner`) unconditionally
    returns `PErr.invalidInstruction`! -/
theorem oracleAmm_dead_ops_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hNe0 : s.readU8 ix.ptr ≠ 0) (hNe2 : s.readU8 ix.ptr ≠ 2) :
    OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse
  subst s1
  unfold OracleAmmMatcher.dispatch
  rw [solanaM_bind_ok hParse]; dsimp only
  have hGe : decide (ix.len ≥ 1) = true :=
    decide_eq_true ((UInt64.le_iff_toNat_le (a := 1) (b := ix.len)).mpr hLen)
  rw [solanaM_bind_ok (require_succeeds _ _ s hGe)]
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by unfold loadU8; rw [u64_add_0]; rfl
  rw [solanaM_bind_ok hLd]
  have hb0 : (s.readU8 ix.ptr == 0) = false := beq_eq_false_iff_ne.mpr hNe0
  have hb2 : (s.readU8 ix.ptr == 2) = false := beq_eq_false_iff_ne.mpr hNe2
  simp only [hb0, hb2, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem oracleAmm_op1_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 1) :
    OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAmm_dead_ops_always_fails input s s1 n acc0 ix progId hParse hLen
    (by rw [hOp]; decide) (by rw [hOp]; decide)

theorem oracleAmm_op3_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 3) :
    OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAmm_dead_ops_always_fails input s s1 n acc0 ix progId hParse hLen
    (by rw [hOp]; decide) (by rw [hOp]; decide)

/-- **T5D (`oracleAdapter_crank_pins_market_and_prog`)**:
    Directly on `OracleAdapter.handleCrank` for both supported adapter layouts:
    EVERY succeeding crank proves `adp` is owned by `progId` with a supported length and
    `magic = MAGIC_ADAPTER`, and `(percProg, mkt)` match the birth-immutable pubkeys pinned inside `adp`! -/
theorem oracleAdapter_crank_pins_market_and_prog {input : Ptr} {s s' : SvmState}
    (h : OracleAdapter.handleCrank input s = .ok () s') :
    ∃ (n : UInt64) (adp mkt feed oracAuthPda percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
      AccountView.nextCursor adp s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok feed s ∧
      AccountView.nextCursor feed s = .ok oracAuthPda s ∧
      AccountView.nextCursor oracAuthPda s = .ok percProg s ∧
      accOwner s adp = readPubkey s progId ∧
      OracleAdapter.validAdapterSize (s.readU64 (adp + ABI.accDataLenOffset)) = true ∧
      s.readU32 (AccountView.dataPtr adp + OracleAdapter.AdpOff.magic) = OracleAdapter.MAGIC_ADAPTER ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr adp + OracleAdapter.AdpOff.percProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr adp + OracleAdapter.AdpOff.market) := by
  unfold OracleAdapter.handleCrank at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h; rcases h with ⟨⟨n, adp, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor adp)] at k; rcases k with ⟨mkt, h2, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor mkt)] at k; rcases k with ⟨feed, h3, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor feed)] at k; rcases k with ⟨oracAuthPda, h4, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor oracAuthPda)] at k; rcases k with ⟨percProg, h5, k⟩
  repeat (rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hr, k⟩; rcases do_rawReadU8_ok hr with ⟨_, rfl⟩)
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h12, k⟩; rcases (pubkeyEq_ok_iff ..).mp h12 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hOwnB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h14, k⟩; unfold AccountView.dataLen at h14; rcases do_rawReadU64_ok h14 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hLenB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h16, k⟩; rcases do_readU32_ok h16 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMagB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h18, k⟩; rcases (pubkeyEq_ok_iff ..).mp h18 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hProgB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h20, k⟩; rcases (pubkeyEq_ok_iff ..).mp h20 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMktB, _⟩
  exact ⟨n, adp, mkt, feed, oracAuthPda, percProg, ix, progId, h0, h2, h3, h4, h5,
    of_decide_eq_true hOwnB, hLenB, beq_iff_eq.mp hMagB,
    of_decide_eq_true hProgB, of_decide_eq_true hMktB⟩

private theorem pureM_divU128By64 (hi lo denom : UInt64) :
    PureM (OracleAdapter.divU128By64 hi lo denom) := by
  intro s r s' h
  unfold OracleAdapter.divU128By64 at h
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  by_cases hz : (hi == 0) = true
  · simp only [hz, ↓reduceIte] at h; exact ((do_pure_ok_iff ..).mp h).2
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
    exact ((do_pure_ok_iff ..).mp h).2

private theorem scaleU64ToE6_ok_spec {val negExp res : UInt64} {s s' : SvmState}
    (h : OracleAdapter.scaleU64ToE6 val negExp s = .ok res s') :
    s' = s ∧ negExp.toNat ≤ 18 := by
  unfold OracleAdapter.scaleU64ToE6 at h
  rw [do_require_bind_ok] at h; rcases h with ⟨hLe, k⟩
  have hLeN : negExp.toNat ≤ 18 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLe)
  by_cases h6 : (negExp == 6) = true
  · simp only [h6, ↓reduceIte] at k; exact ⟨((do_pure_ok_iff ..).mp k).2, hLeN⟩
  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at k
    by_cases hgt : negExp > 6
    · simp only [hgt, ↓reduceIte] at k; exact ⟨((do_pure_ok_iff ..).mp k).2, hLeN⟩
    · simp only [hgt, ↓reduceIte] at k
      rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
      exact ⟨((do_pure_ok_iff ..).mp k).2, hLeN⟩

private theorem pureM_scaleU64ToE6 (val negExp : UInt64) :
    PureM (OracleAdapter.scaleU64ToE6 val negExp) :=
  fun _ _ _ h => (scaleU64ToE6_ok_spec h).1

private theorem pureM_scaleU128ToE6 (hi lo dec : UInt64) :
    PureM (OracleAdapter.scaleU128ToE6 hi lo dec) := by
  intro s r s' h
  unfold OracleAdapter.scaleU128ToE6 at h
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  by_cases hge : dec >= 6
  · simp only [hge, ↓reduceIte] at h
    by_cases h6 : (dec == 6) = true
    · simp only [h6, ↓reduceIte] at h
      rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
      exact ((do_pure_ok_iff ..).mp h).2
    · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
      exact pureM_divU128By64 _ _ _ s r s' h
  · simp only [hge, ↓reduceIte] at h
    rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
    exact pureM_scaleU64ToE6 _ _ s r s' h

private theorem pureM_parseOracleFeed (feed : AccountView) (expKeyPtr expOwnerPtr expFidPtr : Ptr)
    (feedType : UInt8) (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed expKeyPtr expOwnerPtr expFidPtr
             feedType pinFid allowStale maxAge curSlot curTs) := by
  intro s r s' h
  unfold OracleAdapter.parseOracleFeed AccountView.dataLen at h
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨_, _, h⟩
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨_, _, h⟩
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU64 _)] at h; rcases h with ⟨_, _, h⟩
  by_cases hf0 : (feedType == OracleAdapter.FEED_CUSTOM) = true
  · simp only [hf0, ↓reduceIte] at h
    rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
    rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at h; rcases h with ⟨_, _, h⟩
    rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
    split at h
    · split at h
      · exact ((do_pure_ok_iff ..).mp h).2
      · simp only [bind_ok_iff] at h; rcases h with ⟨_, _, hf, _⟩; cases hf
    · rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
      exact ((do_pure_ok_iff ..).mp h).2
  · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hf1 : (feedType == OracleAdapter.FEED_PYTH_V2) = true
    · simp only [hf1, ↓reduceIte] at h
      rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
      rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
      rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at h; rcases h with ⟨_, _, h⟩
      rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
      have hRest : ∃ st, st = s ∧ (do
          let rawPrice ← loadU64 feed.dataPtr OracleAdapter.PythOff.price
          let rawConf  ← loadU64 feed.dataPtr OracleAdapter.PythOff.conf
          let rawExpo  ← loadU32 feed.dataPtr OracleAdapter.PythOff.expo
          let pubTime  ← loadU64 feed.dataPtr OracleAdapter.PythOff.publishTime
          let postSlot ← loadU64 feed.dataPtr OracleAdapter.PythOff.postedSlot
          SolanaM.require (rawPrice > 0 && (rawPrice >>> 63) == 0) OracleAdapter.OErr.badFeedFormat
          let fresh := (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
            ((curTs >= pubTime && (curTs - pubTime) <= maxAge) ||
             (pubTime > curTs && (pubTime - curTs) <= 30)) &&
            postSlot <= curSlot
          if !fresh then
            if allowStale then return (0, 0) else SolanaM.fail OracleAdapter.OErr.feedStale
          if (rawExpo &&& 0x80000000) != 0 then
            let negExp := (0 - rawExpo).toUInt64
            let pE6 ← OracleAdapter.scaleU64ToE6 rawPrice negExp
            let cE6 ← OracleAdapter.scaleU64ToE6 rawConf negExp
            SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
            return (pE6, cE6)
          else
            let posExp := rawExpo.toUInt64
            SolanaM.require (posExp <= 6) OracleAdapter.OErr.badFeedFormat
            let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
            let pE6 := rawPrice * mult
            let cE6 := rawConf * mult
            SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
            SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
            return (pE6, cE6)) st = .ok r s' := by
        by_cases hpf : pinFid = true
        · simp only [hpf, ↓reduceIte] at h
          rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
          exact ⟨s, rfl, h⟩
        · simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨s, rfl, h⟩
      rcases hRest with ⟨st, hStEq, h2⟩
      rw [hStEq] at h2
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h2; rcases h2 with ⟨_, _, h2⟩
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h2; rcases h2 with ⟨_, _, h2⟩
      rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at h2; rcases h2 with ⟨_, _, h2⟩
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h2; rcases h2 with ⟨_, _, h2⟩
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h2; rcases h2 with ⟨_, _, h2⟩
      rw [do_require_bind_ok] at h2; rcases h2 with ⟨_, h2⟩
      split at h2
      · split at h2
        · exact ((do_pure_ok_iff ..).mp h2).2
        · simp only [bind_ok_iff] at h2; rcases h2 with ⟨_, _, hf, _⟩; cases hf
      · split at h2
        · rw [do_bind_pure_ok_iff (pureM_scaleU64ToE6 _ _)] at h2; rcases h2 with ⟨_, _, h2⟩
          rw [do_bind_pure_ok_iff (pureM_scaleU64ToE6 _ _)] at h2; rcases h2 with ⟨_, _, h2⟩
          rw [do_require_bind_ok] at h2; rcases h2 with ⟨_, h2⟩
          exact ((do_pure_ok_iff ..).mp h2).2
        · rw [do_require_bind_ok] at h2; rcases h2 with ⟨_, h2⟩
          rw [do_require_bind_ok] at h2; rcases h2 with ⟨_, h2⟩
          rw [do_require_bind_ok] at h2; rcases h2 with ⟨_, h2⟩
          exact ((do_pure_ok_iff ..).mp h2).2
    · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hf2 : (feedType == OracleAdapter.FEED_CHAINLINK) = true
      · simp only [hf2, ↓reduceIte] at h
        rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
        rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
        rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
        split at h
        · split at h
          · exact ((do_pure_ok_iff ..).mp h).2
          · simp only [bind_ok_iff] at h; rcases h with ⟨_, _, hf, _⟩; cases hf
        · rw [do_bind_pure_ok_iff (pureM_scaleU128ToE6 _ _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
          exact ((do_pure_ok_iff ..).mp h).2
      · simp only [hf2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hf3 : (feedType == OracleAdapter.FEED_SWITCHBOARD) = true
        · simp only [hf3, ↓reduceIte] at h
          rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
          rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
          rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨_, _, h⟩
          rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
          rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
          rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
          split at h
          · split at h
            · exact ((do_pure_ok_iff ..).mp h).2
            · simp only [bind_ok_iff] at h; rcases h with ⟨_, _, hf, _⟩; cases hf
          · rw [do_bind_pure_ok_iff (pureM_divU128By64 _ _ _)] at h; rcases h with ⟨_, _, h⟩
            rw [do_bind_pure_ok_iff (pureM_divU128By64 _ _ _)] at h; rcases h with ⟨_, _, h⟩
            rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
            exact ((do_pure_ok_iff ..).mp h).2
        · simp only [hf3, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem getClockSlotAndTs_ok_spec {s s' : SvmState} {r : UInt64 × UInt64}
    (hSp : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : OracleAdapter.getClockSlotAndTs s = .ok r s') :
    r = (s.slot, s.unixTimestamp) ∧
    StackStep s s' 40 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated := by
  unfold OracleAdapter.getClockSlotAndTs stackAlloc rawStackAlloc sysGetClock at h
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, pure_ok_iff] at h
  rcases h with ⟨buf, _, hA, rc, _, hC, _, _, ⟨hRc0, rfl⟩, sl, _, ⟨hSl, rfl⟩, ts, _, ⟨hTs, rfl⟩, hR, rfl⟩
  cases hA
  have h40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have hHi64 : STACK_MEM_HI.toNat + 40 < 2 ^ 64 := by decide
  let b := s.stackSp - ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)
  have hbNat : b.toNat = s.stackSp.toNat - 40 := by
    change (s.stackSp - ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)).toNat = _
    rw [h40, u64_sub_toNat_noWrap (by change 40 ≤ s.stackSp.toNat; omega)]; rfl
  split at hC
  · cases hC; simp at hRc0
  · split at hC
    · cases hC
    · cases hC
      have hb8  : (b + 8).toNat  = b.toNat + 8  := u64_add_toNat_noWrap (by change b.toNat + 8  < 2 ^ 64; omega)
      have hb16 : (b + 16).toNat = b.toNat + 16 := u64_add_toNat_noWrap (by change b.toNat + 16 < 2 ^ 64; omega)
      have hb24 : (b + 24).toNat = b.toNat + 24 := u64_add_toNat_noWrap (by change b.toNat + 24 < 2 ^ 64; omega)
      have hb32 : (b + 32).toNat = b.toNat + 32 := u64_add_toNat_noWrap (by change b.toNat + 32 < 2 ^ 64; omega)
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hSlEq : sl = s.slot := by
        rw [hSl, u64_add_0]
        change (((((({ s with stackSp := b }.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64 (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).readU64 b) = s.slot
        rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)), SvmState.readU64_writeU64_same]
      have hTsEq : ts = s.unixTimestamp := by rw [hTs]; exact SvmState.readU64_writeU64_same _ _ _
      refine ⟨by rw [hR, hSlEq, hTsEq], ⟨by change s.stackSp.toNat - 40 ≤ b.toNat; omega,
              by change b.toNat ≤ s.stackSp.toNat; omega⟩, fun a ha => ?_, rfl, rfl, rfl, rfl⟩
      change (((((({ s with stackSp := b }.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64 (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).mem a) = s.mem a
      rw [mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega)]

/-- **T5E (`parseOracleFeed_pythV2_ok_spec`)**:
    Directly on compiled `OracleAdapter.parseOracleFeed` with `FEED_PYTH_V2`:
    Pure read-only parser (`s' = s`) that enforces `feed.key`, `feed.owner = expectedOwnerPtr`
    (expected Pyth Receiver program), `dataLen ≥ PythOff.minSize (133)`, Anchor `DISC_PYTH_V2`,
    `VerificationLevel::Full (1)`, pinned `feedId` (when `pinFid = true`), strictly positive `i64`
    price (`rawPrice > 0 ∧ rawPrice >>> 63 = 0`), fresh publish time & slot (unless `allowStale = true`
    returning `(0, 0)`), valid `i32` exponent (`[-18, -1]` or `[0, 6]`), and `0 < pE6 ≤ MAX_PRICE`. -/
theorem parseOracleFeed_pythV2_ok_spec
    (feed : AccountView) (expectedKeyPtr expectedOwnerPtr expectedFidPtr : Ptr)
    (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64)
    {pE6 cE6 : UInt64} {s s' : SvmState}
    (h : OracleAdapter.parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
           OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs s = .ok (pE6, cE6) s') :
    s' = s ∧
    accKey s feed = readPubkey s expectedKeyPtr ∧
    accOwner s feed = readPubkey s expectedOwnerPtr ∧
    OracleAdapter.PythOff.minSize.toNat ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat ∧
    let fData    := AccountView.dataPtr feed
    let rawPrice := s.readU64 (fData + OracleAdapter.PythOff.price)
    let rawExpo  := s.readU32 (fData + OracleAdapter.PythOff.expo)
    let pubTime  := s.readU64 (fData + OracleAdapter.PythOff.publishTime)
    let postSlot := s.readU64 (fData + OracleAdapter.PythOff.postedSlot)
    let isFresh  : Prop :=
      (pubTime >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
      ((pubTime.toNat ≤ curTs.toNat ∧ curTs.toNat - pubTime.toNat ≤ maxAge.toNat) ∨
       (curTs.toNat < pubTime.toNat ∧ pubTime.toNat - curTs.toNat ≤ 30)) ∧
      postSlot.toNat ≤ curSlot.toNat
    let validExpo : Prop :=
      if (rawExpo &&& 0x80000000) ≠ 0 then (0 - rawExpo).toUInt64.toNat ≤ 18
      else rawExpo.toUInt64.toNat ≤ 6
    s.readU64 fData = OracleAdapter.DISC_PYTH_V2 ∧
    s.readU8 (fData + OracleAdapter.PythOff.verLevel) = 1 ∧
    (pinFid = true → readPubkey s (fData + OracleAdapter.PythOff.feedId) = readPubkey s expectedFidPtr) ∧
    0 < rawPrice.toNat ∧ (rawPrice >>> 63) = 0 ∧
    ((allowStale = true ∧ pE6 = 0 ∧ cE6 = 0 ∧ ¬ isFresh) ∨
     (isFresh ∧ validExpo ∧ 0 < pE6.toNat ∧ pE6.toNat ≤ MAX_PRICE.toNat)) := by
  have hsEq : s' = s := pureM_parseOracleFeed _ _ _ _ _ _ _ _ _ _ s (pE6, cE6) s' h
  rw [hsEq] at h
  unfold OracleAdapter.parseOracleFeed AccountView.dataLen at h
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨b1, h1, h⟩; rw [((pubkeyEq_ok_iff ..).mp h1).1] at h
  rw [do_require_bind_ok] at h; rcases h with ⟨hKeyB, h⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨b2, h2, h⟩; rw [((pubkeyEq_ok_iff ..).mp h2).1] at h
  rw [do_require_bind_ok] at h; rcases h with ⟨hOwnB, h⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU64 _)] at h; rcases h with ⟨dLen, h3, h⟩; rw [(do_rawReadU64_ok h3).1] at h
  have hF0 : (OracleAdapter.FEED_PYTH_V2 == OracleAdapter.FEED_CUSTOM) = false := by decide
  have hF1 : (OracleAdapter.FEED_PYTH_V2 == OracleAdapter.FEED_PYTH_V2) = true := by decide
  simp only [hF0, hF1, Bool.false_eq_true, ↓reduceIte] at h
  rw [do_require_bind_ok] at h; rcases h with ⟨hLenB, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨disc, h4, h⟩; rw [(do_readU64_ok h4).1] at h
  rw [do_require_bind_ok] at h; rcases h with ⟨hDiscB, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at h; rcases h with ⟨vl, h5, h⟩; rw [(do_readU8_ok h5).1] at h
  rw [do_require_bind_ok] at h; rcases h with ⟨hVerB, h⟩
  have hAfterFid : (pinFid = true →
        readPubkey s (AccountView.dataPtr feed + OracleAdapter.PythOff.feedId) =
          readPubkey s expectedFidPtr) ∧
      (do
        let rawPrice ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.price
        let rawConf  ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.conf
        let rawExpo  ← loadU32 (AccountView.dataPtr feed) OracleAdapter.PythOff.expo
        let pubTime  ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.publishTime
        let postSlot ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.postedSlot
        SolanaM.require (rawPrice > 0 && (rawPrice >>> 63) == 0) OracleAdapter.OErr.badFeedFormat
        let fresh := (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
          ((curTs >= pubTime && (curTs - pubTime) <= maxAge) ||
           (pubTime > curTs && (pubTime - curTs) <= 30)) &&
          postSlot <= curSlot
        if !fresh then
          if allowStale then return (0, 0) else SolanaM.fail OracleAdapter.OErr.feedStale
        if (rawExpo &&& 0x80000000) != 0 then
          let negExp := (0 - rawExpo).toUInt64
          let pE6 ← OracleAdapter.scaleU64ToE6 rawPrice negExp
          let cE6 ← OracleAdapter.scaleU64ToE6 rawConf negExp
          SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
          return (pE6, cE6)
        else
          let posExp := rawExpo.toUInt64
          SolanaM.require (posExp <= 6) OracleAdapter.OErr.badFeedFormat
          let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
          let pE6 := rawPrice * mult
          let cE6 := rawConf * mult
          SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
          SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
          return (pE6, cE6)) s = .ok (pE6, cE6) s := by
    by_cases hpf : pinFid = true
    · simp only [hpf, ↓reduceIte] at h
      rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨b6, h6, h⟩; rw [((pubkeyEq_ok_iff ..).mp h6).1] at h
      rw [do_require_bind_ok] at h; rcases h with ⟨hFidB, h⟩
      exact ⟨fun _ => of_decide_eq_true hFidB, h⟩
    · simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨fun hp => absurd hp hpf, h⟩
  rcases hAfterFid with ⟨hFidCond, h⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨rawPrice, h7, h⟩; rw [(do_readU64_ok h7).1] at h
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨rawConf, h8, h⟩; rw [(do_readU64_ok h8).1] at h
  rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at h; rcases h with ⟨rawExpo, h9, h⟩; rw [(do_readU32_ok h9).1] at h
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨pubTime, h10, h⟩; rw [(do_readU64_ok h10).1] at h
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨postSlot, h11, h⟩; rw [(do_readU64_ok h11).1] at h
  rw [do_require_bind_ok] at h; rcases h with ⟨hPriceB, h⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPriceB
  rcases hPriceB with ⟨hPricePos, hPriceSign⟩
  have hPricePosN : 0 < (s.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.price)).toNat :=
    UInt64.lt_iff_toNat_lt.mp hPricePos
  let fData := AccountView.dataPtr feed
  let pubT  := s.readU64 (fData + OracleAdapter.PythOff.publishTime)
  let postS := s.readU64 (fData + OracleAdapter.PythOff.postedSlot)
  let freshB : Bool :=
    (pubT >>> 63) == 0 && (curTs >>> 63) == 0 &&
    ((curTs >= pubT && (curTs - pubT) <= maxAge) ||
     (pubT > curTs && (pubT - curTs) <= 30)) &&
    postS <= curSlot
  have hFreshIff : freshB = true ↔
      ((pubT >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
       ((pubT.toNat ≤ curTs.toNat ∧ curTs.toNat - pubT.toNat ≤ maxAge.toNat) ∨
        (curTs.toNat < pubT.toNat ∧ pubT.toNat - curTs.toNat ≤ 30)) ∧
       postS.toNat ≤ curSlot.toNat) := by
    dsimp only [freshB]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩⟩, h4⟩
      · exact ⟨h1, h2, Or.inl ⟨UInt64.le_iff_toNat_le.mp h3a, by
          have := UInt64.le_iff_toNat_le.mp h3b
          rwa [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h3a)] at this⟩,
          UInt64.le_iff_toNat_le.mp h4⟩
      · exact ⟨h1, h2, Or.inr ⟨UInt64.lt_iff_toNat_lt.mp h3a, by
          have := UInt64.le_iff_toNat_le.mp h3b
          rwa [u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h3a))] at this⟩,
          UInt64.le_iff_toNat_le.mp h4⟩
    · rintro ⟨h1, h2, ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩, h4⟩
      · refine ⟨⟨⟨h1, h2⟩, Or.inl ⟨UInt64.le_iff_toNat_le.mpr h3a, UInt64.le_iff_toNat_le.mpr ?_⟩⟩,
          UInt64.le_iff_toNat_le.mpr h4⟩
        rw [u64_sub_toNat_noWrap h3a]; exact h3b
      · refine ⟨⟨⟨h1, h2⟩, Or.inr ⟨UInt64.lt_iff_toNat_lt.mpr h3a, UInt64.le_iff_toNat_le.mpr ?_⟩⟩,
          UInt64.le_iff_toNat_le.mpr h4⟩
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt h3a)]; exact h3b
  refine ⟨hsEq, of_decide_eq_true hKeyB, of_decide_eq_true hOwnB,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLenB),
    by rw [u64_add_0] at hDiscB; exact beq_iff_eq.mp hDiscB,
    beq_iff_eq.mp hVerB, hFidCond, hPricePosN, hPriceSign, ?_⟩
  split at h
  · rename_i hNotFr
    have hNotFrProp : ¬ ((pubT >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
        ((pubT.toNat ≤ curTs.toNat ∧ curTs.toNat - pubT.toNat ≤ maxAge.toNat) ∨
         (curTs.toNat < pubT.toNat ∧ pubT.toNat - curTs.toNat ≤ 30)) ∧
        postS.toNat ≤ curSlot.toNat) := by
      intro hp
      have hT : freshB = true := hFreshIff.mpr hp
      change (!freshB) = true at hNotFr
      rw [hT] at hNotFr
      cases hNotFr
    by_cases hAl : allowStale = true
    · simp only [hAl, ↓reduceIte] at h
      rcases (do_pure_ok_iff ..).mp h with ⟨hPair, _⟩
      injection hPair with hp hc; subst hp hc
      exact Or.inl ⟨hAl, rfl, rfl, hNotFrProp⟩
    · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at h
      simp only [bind_ok_iff] at h; rcases h with ⟨_, _, hf, _⟩; cases hf
  · rename_i hFr
    have hFrProp : ((pubT >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
        ((pubT.toNat ≤ curTs.toNat ∧ curTs.toNat - pubT.toNat ≤ maxAge.toNat) ∨
         (curTs.toNat < pubT.toNat ∧ pubT.toNat - curTs.toNat ≤ 30)) ∧
        postS.toNat ≤ curSlot.toNat) := by
      apply hFreshIff.mp
      change ¬ (!freshB) = true at hFr
      cases hFb : freshB
      · rw [hFb] at hFr; exact absurd rfl hFr
      · rfl
    right
    by_cases hNegExp : ((s.readU32 (AccountView.dataPtr feed + OracleAdapter.PythOff.expo) &&& 0x80000000) != 0) = true
    · simp only [hNegExp, ↓reduceIte] at h
      rw [do_bind_pure_ok_iff (pureM_scaleU64ToE6 _ _)] at h; rcases h with ⟨p1, hSc1, h⟩
      have hExp18 := (scaleU64ToE6_ok_spec hSc1).2
      rw [do_bind_pure_ok_iff (pureM_scaleU64ToE6 _ _)] at h; rcases h with ⟨c1, hSc2, h⟩
      rw [do_require_bind_ok] at h; rcases h with ⟨hP1, h⟩
      rcases (do_pure_ok_iff ..).mp h with ⟨hPair, _⟩
      injection hPair with hp hc; subst hp hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hP1
      have hNegNe : (s.readU32 (AccountView.dataPtr feed + OracleAdapter.PythOff.expo) &&& 0x80000000) ≠ 0 :=
        bne_iff_ne.mp hNegExp
      exact ⟨hFrProp, by split; exact hExp18; contradiction,
        UInt64.lt_iff_toNat_lt.mp hP1.1, UInt64.le_iff_toNat_le.mp hP1.2⟩
    · simp only [hNegExp, Bool.false_eq_true, ↓reduceIte] at h
      rw [do_require_bind_ok] at h; rcases h with ⟨hPosExpB, h⟩
      rw [do_require_bind_ok] at h; rcases h with ⟨hP1, h⟩
      rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
      rcases (do_pure_ok_iff ..).mp h with ⟨hPair, _⟩
      injection hPair with hp hc; subst hp hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hP1
      have hNegEq : ¬ ((s.readU32 (AccountView.dataPtr feed + OracleAdapter.PythOff.expo) &&& 0x80000000) ≠ 0) :=
        fun hne => absurd (bne_iff_ne.mpr hne) hNegExp
      exact ⟨hFrProp, by split; contradiction; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hPosExpB),
        UInt64.lt_iff_toNat_lt.mp hP1.1.2, UInt64.le_iff_toNat_le.mp hP1.2⟩

/-- **T5F (`parseOracleFeed_pythV2_rejects`)**:
    Non-vacuous compiled rejection theorem for `OracleAdapter.parseOracleFeed` (`FEED_PYTH_V2`):
    unconditionally rejects mismatched Pyth Receiver owner, short `dataLen < 133`, mismatched
    pinned `feedId`, non-positive `i64` price (`≤ 0`), invalid/out-of-range `i32` exponent,
    and stale publish time / posted slot (when `allowStale = false`). -/
theorem parseOracleFeed_pythV2_rejects
    (feed : AccountView) (expectedKeyPtr expectedOwnerPtr expectedFidPtr : Ptr)
    (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64)
    (r : UInt64 × UInt64) (s s' : SvmState) :
    let fData    := AccountView.dataPtr feed
    let rawPrice := s.readU64 (fData + OracleAdapter.PythOff.price)
    let rawExpo  := s.readU32 (fData + OracleAdapter.PythOff.expo)
    let pubTime  := s.readU64 (fData + OracleAdapter.PythOff.publishTime)
    let postSlot := s.readU64 (fData + OracleAdapter.PythOff.postedSlot)
    let isFresh  : Prop :=
      (pubTime >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
      ((pubTime.toNat ≤ curTs.toNat ∧ curTs.toNat - pubTime.toNat ≤ maxAge.toNat) ∨
       (curTs.toNat < pubTime.toNat ∧ pubTime.toNat - curTs.toNat ≤ 30)) ∧
      postSlot.toNat ≤ curSlot.toNat
    let validExpo : Prop :=
      if (rawExpo &&& 0x80000000) ≠ 0 then (0 - rawExpo).toUInt64.toNat ≤ 18
      else rawExpo.toUInt64.toNat ≤ 6
    (accOwner s feed ≠ readPubkey s expectedOwnerPtr →
      OracleAdapter.parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
        OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs s ≠ .ok r s') ∧
    ((s.readU64 (feed + ABI.accDataLenOffset)).toNat < OracleAdapter.PythOff.minSize.toNat →
      OracleAdapter.parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
        OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs s ≠ .ok r s') ∧
    (pinFid = true →
      readPubkey s (fData + OracleAdapter.PythOff.feedId) ≠ readPubkey s expectedFidPtr →
      OracleAdapter.parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
        OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs s ≠ .ok r s') ∧
    (rawPrice = 0 ∨ (rawPrice >>> 63) ≠ 0 →
      OracleAdapter.parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
        OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs s ≠ .ok r s') ∧
    ((allowStale = false ∨ isFresh) → ¬ validExpo →
      OracleAdapter.parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
        OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs s ≠ .ok r s') ∧
    (allowStale = false → ¬ isFresh →
      OracleAdapter.parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
        OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs s ≠ .ok r s') := by
  rcases r with ⟨pE6, cE6⟩
  refine ⟨fun hBad hOk => ?_, fun hBad hOk => ?_, fun hPin hBad hOk => ?_,
      fun hBad hOk => ?_, fun hMod hBad hOk => ?_, fun hMod hBad hOk => ?_⟩
  · have hSpec := parseOracleFeed_pythV2_ok_spec feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
      pinFid allowStale maxAge curSlot curTs hOk
    exact hBad hSpec.2.2.1
  · have hSpec := parseOracleFeed_pythV2_ok_spec feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
      pinFid allowStale maxAge curSlot curTs hOk
    exact absurd hSpec.2.2.2.1 (Nat.not_le_of_gt hBad)
  · have hSpec := parseOracleFeed_pythV2_ok_spec feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
      pinFid allowStale maxAge curSlot curTs hOk
    exact hBad (hSpec.2.2.2.2.2.2.1 hPin)
  · have hSpec := parseOracleFeed_pythV2_ok_spec feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
      pinFid allowStale maxAge curSlot curTs hOk
    rcases hBad with h0 | hNeg
    · have := hSpec.2.2.2.2.2.2.2.1; rw [h0] at this; exact absurd this (by decide)
    · exact hNeg hSpec.2.2.2.2.2.2.2.2.1
  · have hSpec := parseOracleFeed_pythV2_ok_spec feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
      pinFid allowStale maxAge curSlot curTs hOk
    rcases hSpec.2.2.2.2.2.2.2.2.2 with ⟨hAl, _, _, hNotFr⟩ | ⟨_, hV, _⟩
    · rcases hMod with hAlF | hFrT
      · rw [hAl] at hAlF; cases hAlF
      · exact hNotFr hFrT
    · exact hBad hV
  · have hSpec := parseOracleFeed_pythV2_ok_spec feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
      pinFid allowStale maxAge curSlot curTs hOk
    rcases hSpec.2.2.2.2.2.2.2.2.2 with ⟨hAl, _⟩ | ⟨hFr, _⟩
    · rw [hAl] at hMod; cases hMod
    · exact hBad hFr

private theorem scaleU64ToE6_state_indep {val negExp res : UInt64} (sA sB : SvmState)
    (h : OracleAdapter.scaleU64ToE6 val negExp sA = .ok res sA) :
    OracleAdapter.scaleU64ToE6 val negExp sB = .ok res sB := by
  unfold OracleAdapter.scaleU64ToE6 at h ⊢
  rw [do_require_bind_ok] at h; rcases h with ⟨hLe, h⟩
  rw [solanaM_bind_ok (require_succeeds _ _ sB hLe)]
  by_cases h6 : (negExp == 6) = true
  · simp only [h6, ↓reduceIte] at h ⊢
    rcases (do_pure_ok_iff ..).mp h with ⟨hEq, _⟩; rw [hEq]; rfl
  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hgt : negExp > 6
    · simp only [hgt, ↓reduceIte] at h ⊢
      rcases (do_pure_ok_iff ..).mp h with ⟨hEq, _⟩; rw [hEq]; rfl
    · simp only [hgt, ↓reduceIte] at h ⊢
      rw [do_require_bind_ok] at h; rcases h with ⟨hOv, h⟩
      rw [solanaM_bind_ok (require_succeeds _ _ sB hOv)]
      rcases (do_pure_ok_iff ..).mp h with ⟨hEq, _⟩; rw [hEq]; rfl

private theorem parseOracleFeed_pythV2_of_stack_frame
    {feed : AccountView} {expKeyPtr expOwnerPtr expFidPtr : Ptr}
    {pinFid allowStale : Bool} {maxAge curSlot curTs : UInt64}
    {r : UInt64 × UInt64} {sA sB : SvmState}
    (hFr : memEqOutside sA.mem sB.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hFeedLo : STACK_MEM_HI.toNat ≤ feed.toNat)
    (hFeedNW : feed.toNat + 88 + OracleAdapter.PythOff.minSize.toNat < 2 ^ 64)
    (hKeyLo : STACK_MEM_HI.toNat ≤ expKeyPtr.toNat) (hKeyNW : expKeyPtr.toNat + 32 < 2 ^ 64)
    (hOwnLo : STACK_MEM_HI.toNat ≤ expOwnerPtr.toNat) (hOwnNW : expOwnerPtr.toNat + 32 < 2 ^ 64)
    (hFidLo : STACK_MEM_HI.toNat ≤ expFidPtr.toNat) (hFidNW : expFidPtr.toNat + 32 < 2 ^ 64)
    (h : OracleAdapter.parseOracleFeed feed expKeyPtr expOwnerPtr expFidPtr
           OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs sA = .ok r sA) :
    OracleAdapter.parseOracleFeed feed expKeyPtr expOwnerPtr expFidPtr
      OracleAdapter.FEED_PYTH_V2 pinFid allowStale maxAge curSlot curTs sB = .ok r sB := by
  have hPk : ∀ {p q : Ptr}, STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 →
      STACK_MEM_HI.toNat ≤ q.toNat → q.toNat + 32 < 2 ^ 64 →
      ∀ b, pubkeyEq p q sA = .ok b sA → pubkeyEq p q sB = .ok b sB := fun hpL hpN hqL hqN b hEq => by
    rw [pubkeyEq_ok_iff] at hEq ⊢
    refine ⟨?_, rfl⟩
    rw [← readPubkey_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega),
        ← readPubkey_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega),
        hEq.1]
  have hKP : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr feed).toNat ∧
      (AccountView.keyPtr feed).toNat + 32 < 2 ^ 64 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := feed) (b := 8) (by change feed.toNat + 8 < 2 ^ 64; omega)
    change STACK_MEM_HI.toNat ≤ (feed + 8).toNat ∧ (feed + 8).toNat + 32 < 2 ^ 64; omega
  have hOP : STACK_MEM_HI.toNat ≤ (AccountView.ownerPtr feed).toNat ∧
      (AccountView.ownerPtr feed).toNat + 32 < 2 ^ 64 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have := u64_add_toNat_noWrap (a := feed) (b := 40) (by change feed.toNat + 40 < 2 ^ 64; omega)
    change STACK_MEM_HI.toNat ≤ (feed + 40).toNat ∧ (feed + 40).toNat + 32 < 2 ^ 64; omega
  have hLP : STACK_MEM_HI.toNat ≤ (feed + ABI.accDataLenOffset).toNat ∧
      (feed + ABI.accDataLenOffset).toNat + 8 < 2 ^ 64 := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have := u64_add_toNat_noWrap (a := feed) (b := ABI.accDataLenOffset) (by change feed.toNat + 80 < 2 ^ 64; omega)
    omega
  have hfDataLo : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr feed).toNat := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have := u64_add_toNat_noWrap (a := feed) (b := 88) (by change feed.toNat + 88 < 2 ^ 64; omega)
    change STACK_MEM_HI.toNat ≤ (feed + 88).toNat; omega
  have hfDataNW : (AccountView.dataPtr feed).toNat + OracleAdapter.PythOff.minSize.toNat < 2 ^ 64 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have := u64_add_toNat_noWrap (a := feed) (b := 88) (by change feed.toNat + 88 < 2 ^ 64; omega)
    change (feed + 88).toNat + OracleAdapter.PythOff.minSize.toNat < 2 ^ 64; omega
  have hFP : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr feed + OracleAdapter.PythOff.feedId).toNat ∧
      (AccountView.dataPtr feed + OracleAdapter.PythOff.feedId).toNat + 32 < 2 ^ 64 := by
    have h41 : OracleAdapter.PythOff.feedId.toNat = 41 := rfl
    have h133 : OracleAdapter.PythOff.minSize.toNat = 133 := rfl
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr feed) (b := OracleAdapter.PythOff.feedId) (by omega)
    omega
  have r8 : ∀ off : UInt64, off.toNat + 1 ≤ OracleAdapter.PythOff.minSize.toNat →
      sB.readU8 (AccountView.dataPtr feed + off) = sA.readU8 (AccountView.dataPtr feed + off) := fun off hf => by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr feed) (b := off) (by omega)
    exact (hFr (AccountView.dataPtr feed + off) (by omega)).symm
  have r32 : ∀ off : UInt64, off.toNat + 4 ≤ OracleAdapter.PythOff.minSize.toNat →
      sB.readU32 (AccountView.dataPtr feed + off) = sA.readU32 (AccountView.dataPtr feed + off) := fun off hf => by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr feed) (b := off) (by omega)
    exact (readU32_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega)).symm
  have r64 : ∀ off : UInt64, off.toNat + 8 ≤ OracleAdapter.PythOff.minSize.toNat →
      sB.readU64 (AccountView.dataPtr feed + off) = sA.readU64 (AccountView.dataPtr feed + off) := fun off hf =>
    (readU64_of_stack_frame hfDataLo hfDataNW hFr hf).symm
  unfold OracleAdapter.parseOracleFeed AccountView.dataLen at h ⊢
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨b1, h1, h⟩
  rw [solanaM_bind_ok (hPk hKP.1 hKP.2 hKeyLo hKeyNW b1 h1)]
  rw [do_require_bind_ok] at h; rcases h with ⟨hK, h⟩
  rw [solanaM_bind_ok (require_succeeds _ _ sB hK)]
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨b2, h2, h⟩
  rw [solanaM_bind_ok (hPk hOP.1 hOP.2 hOwnLo hOwnNW b2 h2)]
  rw [do_require_bind_ok] at h; rcases h with ⟨hO, h⟩
  rw [solanaM_bind_ok (require_succeeds _ _ sB hO)]
  rw [do_bind_pure_ok_iff (PureM.rawLoadU64 _)] at h; rcases h with ⟨dLen, h3, h⟩
  rw [(do_rawReadU64_ok h3).1] at h
  have hdLenEq : sB.readU64 (feed + ABI.accDataLenOffset) = sA.readU64 (feed + ABI.accDataLenOffset) :=
    (readU64_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega)).symm
  rw [solanaM_bind_ok (show rawLoadU64 (feed + ABI.accDataLenOffset) sB = .ok (sA.readU64 (feed + ABI.accDataLenOffset)) sB by
    rw [← hdLenEq]; rfl)]
  have hF0 : (OracleAdapter.FEED_PYTH_V2 == OracleAdapter.FEED_CUSTOM) = false := by decide
  have hF1 : (OracleAdapter.FEED_PYTH_V2 == OracleAdapter.FEED_PYTH_V2) = true := by decide
  simp only [hF0, hF1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  rw [do_require_bind_ok] at h; rcases h with ⟨hL, h⟩
  rw [solanaM_bind_ok (require_succeeds _ _ sB hL)]
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨disc, h4, h⟩
  rw [(do_readU64_ok h4).1] at h
  rw [solanaM_bind_ok (show loadU64 (AccountView.dataPtr feed) 0 sB = .ok (sA.readU64 (AccountView.dataPtr feed + 0)) sB by
    rw [← r64 0 (by decide)]; rfl)]
  rw [do_require_bind_ok] at h; rcases h with ⟨hD, h⟩
  rw [solanaM_bind_ok (require_succeeds _ _ sB hD)]
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at h; rcases h with ⟨vl, h5, h⟩
  rw [(do_readU8_ok h5).1] at h
  rw [solanaM_bind_ok (show loadU8 (AccountView.dataPtr feed) OracleAdapter.PythOff.verLevel sB =
    .ok (sA.readU8 (AccountView.dataPtr feed + OracleAdapter.PythOff.verLevel)) sB by
    rw [← r8 _ (by decide)]; rfl)]
  rw [do_require_bind_ok] at h; rcases h with ⟨hV, h⟩
  rw [solanaM_bind_ok (require_succeeds _ _ sB hV)]
  have hAfterFid : (do
      let rawPrice ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.price
      let rawConf  ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.conf
      let rawExpo  ← loadU32 (AccountView.dataPtr feed) OracleAdapter.PythOff.expo
      let pubTime  ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.publishTime
      let postSlot ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.postedSlot
      SolanaM.require (rawPrice > 0 && (rawPrice >>> 63) == 0) OracleAdapter.OErr.badFeedFormat
      let fresh := (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
        ((curTs >= pubTime && (curTs - pubTime) <= maxAge) ||
         (pubTime > curTs && (pubTime - curTs) <= 30)) &&
        postSlot <= curSlot
      if !fresh then
        if allowStale then return (0, 0) else SolanaM.fail OracleAdapter.OErr.feedStale
      if (rawExpo &&& 0x80000000) != 0 then
        let negExp := (0 - rawExpo).toUInt64
        let pE6 ← OracleAdapter.scaleU64ToE6 rawPrice negExp
        let cE6 ← OracleAdapter.scaleU64ToE6 rawConf negExp
        SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
        return (pE6, cE6)
      else
        let posExp := rawExpo.toUInt64
        SolanaM.require (posExp <= 6) OracleAdapter.OErr.badFeedFormat
        let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
        let pE6 := rawPrice * mult
        let cE6 := rawConf * mult
        SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
        SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
        return (pE6, cE6)) sA = .ok r sA →
      (do
      let rawPrice ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.price
      let rawConf  ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.conf
      let rawExpo  ← loadU32 (AccountView.dataPtr feed) OracleAdapter.PythOff.expo
      let pubTime  ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.publishTime
      let postSlot ← loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.postedSlot
      SolanaM.require (rawPrice > 0 && (rawPrice >>> 63) == 0) OracleAdapter.OErr.badFeedFormat
      let fresh := (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
        ((curTs >= pubTime && (curTs - pubTime) <= maxAge) ||
         (pubTime > curTs && (pubTime - curTs) <= 30)) &&
        postSlot <= curSlot
      if !fresh then
        if allowStale then return (0, 0) else SolanaM.fail OracleAdapter.OErr.feedStale
      if (rawExpo &&& 0x80000000) != 0 then
        let negExp := (0 - rawExpo).toUInt64
        let pE6 ← OracleAdapter.scaleU64ToE6 rawPrice negExp
        let cE6 ← OracleAdapter.scaleU64ToE6 rawConf negExp
        SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
        return (pE6, cE6)
      else
        let posExp := rawExpo.toUInt64
        SolanaM.require (posExp <= 6) OracleAdapter.OErr.badFeedFormat
        let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
        let pE6 := rawPrice * mult
        let cE6 := rawConf * mult
        SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
        SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
        return (pE6, cE6)) sB = .ok r sB := by
    intro hRest
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at hRest; rcases hRest with ⟨rp, hr1, hRest⟩; rw [(do_readU64_ok hr1).1] at hRest
    rw [solanaM_bind_ok (show loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.price sB =
      .ok (sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.price)) sB by
      rw [← r64 _ (by decide)]; rfl)]
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at hRest; rcases hRest with ⟨rc, hr2, hRest⟩; rw [(do_readU64_ok hr2).1] at hRest
    rw [solanaM_bind_ok (show loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.conf sB =
      .ok (sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.conf)) sB by
      rw [← r64 _ (by decide)]; rfl)]
    rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at hRest; rcases hRest with ⟨re, hr3, hRest⟩; rw [(do_readU32_ok hr3).1] at hRest
    rw [solanaM_bind_ok (show loadU32 (AccountView.dataPtr feed) OracleAdapter.PythOff.expo sB =
      .ok (sA.readU32 (AccountView.dataPtr feed + OracleAdapter.PythOff.expo)) sB by
      rw [← r32 _ (by decide)]; rfl)]
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at hRest; rcases hRest with ⟨pt, hr4, hRest⟩; rw [(do_readU64_ok hr4).1] at hRest
    rw [solanaM_bind_ok (show loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.publishTime sB =
      .ok (sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.publishTime)) sB by
      rw [← r64 _ (by decide)]; rfl)]
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at hRest; rcases hRest with ⟨ps, hr5, hRest⟩; rw [(do_readU64_ok hr5).1] at hRest
    rw [solanaM_bind_ok (show loadU64 (AccountView.dataPtr feed) OracleAdapter.PythOff.postedSlot sB =
      .ok (sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.postedSlot)) sB by
      rw [← r64 _ (by decide)]; rfl)]
    rw [do_require_bind_ok] at hRest; rcases hRest with ⟨hPr, hRest⟩
    rw [solanaM_bind_ok (require_succeeds _ _ sB hPr)]
    by_cases hFr : (!((sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.publishTime) >>> 63) == 0 &&
        (curTs >>> 63) == 0 &&
        ((curTs >= sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.publishTime) &&
          curTs - sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.publishTime) <= maxAge) ||
         (sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.publishTime) > curTs &&
          sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.publishTime) - curTs <= 30)) &&
        sA.readU64 (AccountView.dataPtr feed + OracleAdapter.PythOff.postedSlot) <= curSlot)) = true
    · simp only [hFr, ↓reduceIte] at hRest ⊢
      by_cases hAl : allowStale = true
      · simp only [hAl, ↓reduceIte] at hRest ⊢
        rcases (do_pure_ok_iff ..).mp hRest with ⟨hEq, _⟩; rw [hEq]; rfl
      · simp only [hAl] at hRest ⊢; cases hRest
    · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
      by_cases hNeg : ((sA.readU32 (AccountView.dataPtr feed + OracleAdapter.PythOff.expo) &&& 0x80000000) != 0) = true
      · simp only [hNeg, ↓reduceIte] at hRest ⊢
        rw [do_bind_pure_ok_iff (pureM_scaleU64ToE6 _ _)] at hRest; rcases hRest with ⟨pE6, hSc1, hRest⟩
        rw [solanaM_bind_ok (scaleU64ToE6_state_indep sA sB hSc1)]
        rw [do_bind_pure_ok_iff (pureM_scaleU64ToE6 _ _)] at hRest; rcases hRest with ⟨cE6, hSc2, hRest⟩
        rw [solanaM_bind_ok (scaleU64ToE6_state_indep sA sB hSc2)]
        rw [do_require_bind_ok] at hRest; rcases hRest with ⟨hP1, hRest⟩
        rw [solanaM_bind_ok (require_succeeds _ _ sB hP1)]
        rcases (do_pure_ok_iff ..).mp hRest with ⟨hEq, _⟩; rw [hEq]; rfl
      · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
        rw [do_require_bind_ok] at hRest; rcases hRest with ⟨hPe, hRest⟩
        rw [solanaM_bind_ok (require_succeeds _ _ sB hPe)]
        rw [do_require_bind_ok] at hRest; rcases hRest with ⟨hP1, hRest⟩
        rw [solanaM_bind_ok (require_succeeds _ _ sB hP1)]
        rw [do_require_bind_ok] at hRest; rcases hRest with ⟨hP2, hRest⟩
        rw [solanaM_bind_ok (require_succeeds _ _ sB hP2)]
        rcases (do_pure_ok_iff ..).mp hRest with ⟨hEq, _⟩; rw [hEq]; rfl
  by_cases hpf : pinFid = true
  · simp only [hpf, ↓reduceIte] at h ⊢
    rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at h; rcases h with ⟨b6, h6, h⟩
    rw [solanaM_bind_ok (hPk hFP.1 hFP.2 hFidLo hFidNW b6 h6)]
    rw [do_require_bind_ok] at h; rcases h with ⟨hF, h⟩
    rw [solanaM_bind_ok (require_succeeds _ _ sB hF)]
    exact hAfterFid h
  · simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact hAfterFid h

/-- **T5G (`oracleAdapter_crank_pythV2_validated`)**:
    Directly on compiled `OracleAdapter.handleCrank` when configured with `feedType = FEED_PYTH_V2`:
    every succeeding crank enforces `feed.owner = adp.feedOwner`, `feed.dataLen ≥ PythOff.minSize`,
    `DISC_PYTH_V2`, `verLevel = 1`, `feed.feedId = adp.feedId` (when `FLAG_PIN_FID` set),
    positive `i64` price, AND (in standard non-hybrid mode `FLAG_HYBRID_AH = 0`) fresh publish
    time/slot, valid `i32` exponent, `0 < rawBaseP ≤ MAX_PRICE`, and `baseC ≤ ⌊rawBaseP * maxConfBps / BPS_DEN⌋`! -/
theorem oracleAdapter_crank_pythV2_validated {input : Ptr} {s s' : SvmState}
    (hSpLo : 80 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : OracleAdapter.handleCrank input s = .ok () s') :
    ∃ (n : UInt64) (adp mkt feed oracAuthPda percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
      AccountView.nextCursor adp s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok feed s ∧
      AccountView.nextCursor feed s = .ok oracAuthPda s ∧
      AccountView.nextCursor oracAuthPda s = .ok percProg s ∧
      (STACK_MEM_HI.toNat ≤ adp.toNat →
       adp.toNat + 88 + OracleAdapter.AdpOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ feed.toNat →
       feed.toNat + 88 + OracleAdapter.PythOff.minSize.toNat < 2 ^ 64 →
       let aData := AccountView.dataPtr adp
       let fData := AccountView.dataPtr feed
       s.readU8 (aData + OracleAdapter.AdpOff.feedType) = OracleAdapter.FEED_PYTH_V2 →
       let flags      := s.readU8  (aData + OracleAdapter.AdpOff.flags)
       let maxAge     := s.readU64 (aData + OracleAdapter.AdpOff.maxFeedAge)
       let maxConfBps := s.readU64 (aData + OracleAdapter.AdpOff.maxConfBps)
       let rawPrice   := s.readU64 (fData + OracleAdapter.PythOff.price)
       let rawExpo    := s.readU32 (fData + OracleAdapter.PythOff.expo)
       let pubTime    := s.readU64 (fData + OracleAdapter.PythOff.publishTime)
       let postSlot   := s.readU64 (fData + OracleAdapter.PythOff.postedSlot)
       let isFresh : Prop :=
         (pubTime >>> 63) = 0 ∧ (s.unixTimestamp >>> 63) = 0 ∧
         ((pubTime.toNat ≤ s.unixTimestamp.toNat ∧ s.unixTimestamp.toNat - pubTime.toNat ≤ maxAge.toNat) ∨
          (s.unixTimestamp.toNat < pubTime.toNat ∧ pubTime.toNat - s.unixTimestamp.toNat ≤ 30)) ∧
         postSlot.toNat ≤ s.slot.toNat
       let validExpo : Prop :=
         if (rawExpo &&& 0x80000000) ≠ 0 then (0 - rawExpo).toUInt64.toNat ≤ 18
         else rawExpo.toUInt64.toNat ≤ 6
       accOwner s feed = readPubkey s (aData + OracleAdapter.AdpOff.feedOwner) ∧
       OracleAdapter.PythOff.minSize.toNat ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat ∧
       s.readU64 fData = OracleAdapter.DISC_PYTH_V2 ∧
       s.readU8 (fData + OracleAdapter.PythOff.verLevel) = 1 ∧
       ((flags &&& OracleAdapter.FLAG_PIN_FID) ≠ 0 →
         readPubkey s (fData + OracleAdapter.PythOff.feedId) =
           readPubkey s (aData + OracleAdapter.AdpOff.feedId)) ∧
       0 < rawPrice.toNat ∧ (rawPrice >>> 63) = 0 ∧
       ((flags &&& OracleAdapter.FLAG_HYBRID_AH) = 0 →
         isFresh ∧ validExpo ∧
         ∃ rawBaseP baseC s1,
           OracleAdapter.parseOracleFeed feed
             (aData + OracleAdapter.AdpOff.feedAccount)
             (aData + OracleAdapter.AdpOff.feedOwner)
             (aData + OracleAdapter.AdpOff.feedId)
             OracleAdapter.FEED_PYTH_V2 ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0)
             false maxAge s.slot s.unixTimestamp s = .ok (rawBaseP, baseC) s1 ∧
           0 < rawBaseP.toNat ∧ rawBaseP.toNat ≤ MAX_PRICE.toNat ∧
           baseC.toNat ≤ (rawBaseP.toNat * maxConfBps.toNat) / BPS_DEN.toNat)) := by
  unfold OracleAdapter.handleCrank AccountView.dataLen at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h; rcases h with ⟨⟨n, adp, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor adp)] at k; rcases k with ⟨mkt, h2, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor mkt)] at k; rcases k with ⟨feed, h3, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor feed)] at k; rcases k with ⟨oracAuthPda, h4, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor oracAuthPda)] at k; rcases k with ⟨percProg, h5, k⟩
  repeat (rw [do_bind_pure_ok_iff (PureM.rawLoadU8 _)] at k; rcases k with ⟨_, _, k⟩)
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU64 _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨⟨curSlot, curTs⟩, sClk, hClk, k⟩
  have ⟨hClkRes, hStClk, hFrClk, _, _, _, _⟩ := getClockSlotAndTs_ok_spec (by omega) hSpHi hClk
  injection hClkRes with hSlEq hTsEq; subst hSlEq hTsEq
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨maxAge, hMa, k⟩
  have hMaEq := (do_readU64_ok hMa).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨maxConfBps, hMc, k⟩
  have hMcEq := (do_readU64_ok hMc).1
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨feedType, hFt, k⟩
  have hFtEq := (do_readU8_ok hFt).1
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨flags, hFl, k⟩
  have hFlEq := (do_readU8_ok hFl).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (pureM_parseOracleFeed _ _ _ _ _ _ _ _ _ _)] at k
  rcases k with ⟨⟨rawBaseP, baseC⟩, hPF, k⟩
  refine ⟨n, adp, mkt, feed, oracAuthPda, percProg, ix, progId, h0, h2, h3, h4, h5,
    fun hAdpLo hAdpNW hFeedLo hFeedNW hPyth => ?_⟩
  let aData := AccountView.dataPtr adp
  let fData := AccountView.dataPtr feed
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have haDataEq : aData.toNat = adp.toNat + 88 := by
    dsimp only [aData, AccountView.dataPtr]
    exact u64_add_toNat_noWrap (by change adp.toNat + 88 < 2 ^ 64; omega)
  have hfDataEq : fData.toNat = feed.toNat + 88 := by
    dsimp only [fData, AccountView.dataPtr]
    exact u64_add_toNat_noWrap (by change feed.toNat + 88 < 2 ^ 64; omega)
  have haDataLo : STACK_MEM_HI.toNat ≤ aData.toNat := by omega
  have haDataNW : aData.toNat + OracleAdapter.AdpOff.size.toNat < 2 ^ 64 := by omega
  have hfDataLo : STACK_MEM_HI.toNat ≤ fData.toNat := by omega
  have hfDataNW : fData.toNat + OracleAdapter.PythOff.minSize.toNat < 2 ^ 64 := by omega
  have ha8  : ∀ off : UInt64, off.toNat + 1 ≤ OracleAdapter.AdpOff.size.toNat →
      sClk.readU8 (aData + off) = s.readU8 (aData + off) := fun off hf => by
    have := u64_add_toNat_noWrap (a := aData) (b := off) (by omega)
    exact hFrClk (aData + off) (by omega)
  have ha64 : ∀ off : UInt64, off.toNat + 8 ≤ OracleAdapter.AdpOff.size.toNat →
      sClk.readU64 (aData + off) = s.readU64 (aData + off) := fun off hf =>
    readU64_of_stack_frame haDataLo haDataNW hFrClk hf
  have hMaS : maxAge = s.readU64 (aData + OracleAdapter.AdpOff.maxFeedAge) :=
    hMaEq.trans (ha64 _ (by decide))
  have hMcS : maxConfBps = s.readU64 (aData + OracleAdapter.AdpOff.maxConfBps) :=
    hMcEq.trans (ha64 _ (by decide))
  have hFtS : feedType = s.readU8 (aData + OracleAdapter.AdpOff.feedType) :=
    hFtEq.trans (ha8 _ (by decide))
  have hFlS : flags = s.readU8 (aData + OracleAdapter.AdpOff.flags) :=
    hFlEq.trans (ha8 _ (by decide))
  rw [hFtS, hPyth] at hPF
  have hPfSpec := parseOracleFeed_pythV2_ok_spec feed
    (aData + OracleAdapter.AdpOff.feedAccount)
    (aData + OracleAdapter.AdpOff.feedOwner)
    (aData + OracleAdapter.AdpOff.feedId)
    ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0)
    ((flags &&& OracleAdapter.FLAG_HYBRID_AH) != 0)
    maxAge s.slot s.unixTimestamp hPF
  have hAdpMem : ∀ off : UInt64, off.toNat + 32 ≤ OracleAdapter.AdpOff.size.toNat →
      readPubkey sClk (aData + off) = readPubkey s (aData + off) := fun off hf => by
    have := u64_add_toNat_noWrap (a := aData) (b := off) (by omega)
    exact readPubkey_eq_of_mem_eq_outside (by omega) hFrClk (fun x hx => by unfold inSpan at hx; omega)
  have hFeedOwn : accOwner sClk feed = accOwner s feed := by
    unfold accOwner AccountView.ownerPtr
    have h40' : ABI.accOwnerOffset.toNat = 40 := rfl
    have hOwnAdd := u64_add_toNat_noWrap (a := feed) (b := ABI.accOwnerOffset) (by omega)
    exact readPubkey_eq_of_mem_eq_outside (by omega) hFrClk (fun x hx => by unfold inSpan at hx; omega)
  have hFeedLen : sClk.readU64 (feed + ABI.accDataLenOffset) = s.readU64 (feed + ABI.accDataLenOffset) := by
    have := u64_add_toNat_noWrap (a := feed) (b := ABI.accDataLenOffset) (by omega)
    exact readU64_eq_of_mem_eq_outside (by omega) hFrClk (fun x hx => by unfold inSpan at hx; omega)
  have hf8 : ∀ off : UInt64, off.toNat + 1 ≤ OracleAdapter.PythOff.minSize.toNat →
      sClk.readU8 (fData + off) = s.readU8 (fData + off) := fun off hf => by
    have := u64_add_toNat_noWrap (a := fData) (b := off) (by omega)
    exact hFrClk (fData + off) (by omega)
  have hf32 : ∀ off : UInt64, off.toNat + 4 ≤ OracleAdapter.PythOff.minSize.toNat →
      sClk.readU32 (fData + off) = s.readU32 (fData + off) := fun off hf => by
    have := u64_add_toNat_noWrap (a := fData) (b := off) (by omega)
    exact readU32_eq_of_mem_eq_outside (by omega) hFrClk (fun x hx => by unfold inSpan at hx; omega)
  have hf64 : ∀ off : UInt64, off.toNat + 8 ≤ OracleAdapter.PythOff.minSize.toNat →
      sClk.readU64 (fData + off) = s.readU64 (fData + off) := fun off hf =>
    readU64_of_stack_frame hfDataLo hfDataNW hFrClk hf
  have hfPk : readPubkey sClk (fData + OracleAdapter.PythOff.feedId) =
      readPubkey s (fData + OracleAdapter.PythOff.feedId) := by
    have h41 : OracleAdapter.PythOff.feedId.toNat + 32 ≤ OracleAdapter.PythOff.minSize.toNat := by decide
    have := u64_add_toNat_noWrap (a := fData) (b := OracleAdapter.PythOff.feedId) (by omega)
    exact readPubkey_eq_of_mem_eq_outside (by omega) hFrClk (fun x hx => by unfold inSpan at hx; omega)
  have hDiscS : sClk.readU64 fData = s.readU64 fData := by
    simpa [u64_add_0] using hf64 0 (by decide)
  obtain ⟨_, _, hOwnE, hLenE, hDiscE, hVerE, hFidE, hPosE, hSignE, hMainE⟩ := hPfSpec
  rw [hFeedOwn, hAdpMem _ (by decide)] at hOwnE
  rw [hFeedLen] at hLenE
  rw [hDiscS] at hDiscE
  rw [hf8 _ (by decide)] at hVerE
  rw [hfPk, hAdpMem _ (by decide), hFlS] at hFidE
  rw [hf64 _ (by decide)] at hPosE hSignE
  refine ⟨hOwnE, hLenE, hDiscE, hVerE, fun hPin => hFidE (bne_iff_ne.mpr hPin), hPosE, hSignE, fun hNonHyb => ?_⟩
  have hHybF : ((flags &&& OracleAdapter.FLAG_HYBRID_AH) != 0) = false := by
    rw [hFlS]; exact bne_eq_false_iff_eq.mpr hNonHyb
  rw [hHybF] at hMainE
  rcases hMainE with ⟨hF, _⟩ | ⟨hFr, hExp, hPos, hMax⟩
  · cases hF
  · rw [hf64 _ (by decide), hf64 _ (by decide), hMaS] at hFr
    rw [hf32 _ (by decide)] at hExp
    have hGt0 : rawBaseP > 0 :=
      UInt64.lt_iff_toNat_lt.mpr (by change (0 : UInt64).toNat < rawBaseP.toNat; exact hPos)
    simp only [hGt0, ↓reduceIte] at k
    rw [do_bind_ok_iff] at k; rcases k with ⟨maxBaseC, sM, hMd, k⟩
    have hRoomClk : StackRoom sClk 8 := ⟨by have := hStClk.1; omega, by have := hStClk.2; omega⟩
    have ⟨_, hMbEq, _, _, _, _, _, _⟩ := mulDiv64_full_spec rawBaseP maxConfBps BPS_DEN maxBaseC sClk sM hRoomClk hMd
    have hConfLe : baseC.toNat ≤ (rawBaseP.toNat * maxConfBps.toNat) / BPS_DEN.toNat := by
      by_cases hBc : baseC ≤ maxBaseC
      · have h1 := UInt64.le_iff_toNat_le.mp hBc
        rw [hMbEq] at h1; exact h1
      · simp only [hBc, ↓reduceIte] at k
        rw [do_bind_pure_ok_iff (PureM.pure _)] at k
        rcases k with ⟨bRes, hbRes, k⟩
        have hbF : bRes = false := ((do_pure_ok_iff ..).mp hbRes).1
        rw [hbF] at k
        simp only [hHybF, Bool.false_eq_true, ↓reduceIte] at k
        rw [do_bind_pure_ok_iff (PureM.pure _)] at k
        rcases k with ⟨_, _, k⟩
        simp only [Bool.and_false] at k
        cases k
    have hPfSame : OracleAdapter.parseOracleFeed feed
        (aData + OracleAdapter.AdpOff.feedAccount)
        (aData + OracleAdapter.AdpOff.feedOwner)
        (aData + OracleAdapter.AdpOff.feedId)
        OracleAdapter.FEED_PYTH_V2 ((s.readU8 (aData + OracleAdapter.AdpOff.flags) &&& OracleAdapter.FLAG_PIN_FID) != 0)
        false (s.readU64 (aData + OracleAdapter.AdpOff.maxFeedAge)) s.slot s.unixTimestamp s =
        .ok (rawBaseP, baseC) s := by
      rw [hHybF, hMaS, hFlS] at hPF
      have h312 : OracleAdapter.AdpOff.size.toNat = 312 := rfl
      have h133 : OracleAdapter.PythOff.minSize.toNat = 133 := rfl
      have hFa  : OracleAdapter.AdpOff.feedAccount.toNat = 72 := rfl
      have hFo  : OracleAdapter.AdpOff.feedOwner.toNat = 128 := rfl
      have hFi  : OracleAdapter.AdpOff.feedId.toNat = 160 := rfl
      have hP1 := u64_add_toNat_noWrap (a := aData) (b := OracleAdapter.AdpOff.feedAccount) (by omega)
      have hP2 := u64_add_toNat_noWrap (a := aData) (b := OracleAdapter.AdpOff.feedOwner) (by omega)
      have hP3 := u64_add_toNat_noWrap (a := aData) (b := OracleAdapter.AdpOff.feedId) (by omega)
      exact parseOracleFeed_pythV2_of_stack_frame hFrClk hFeedLo (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hPF
    exact ⟨hFr, hExp, rawBaseP, baseC, s, hPfSame, hPos, hMax, by rw [← hMcS]; exact hConfLe⟩

/-- **T5H (`oracleAdapter_crank_pythV2_rejects`)**:
    Non-vacuous compiled rejection corollary on `OracleAdapter.handleCrank` when configured
    with `FEED_PYTH_V2`: unconditionally rejects mismatched Pyth Receiver owner, short
    `dataLen < 133`, mismatched pinned `feedId`, non-positive price (`≤ 0`), and (in standard
    non-hybrid mode) out-of-range exponent, stale publish time/slot, and excessive confidence
    (`conf > ⌊price * maxConfBps / BPS_DEN⌋`). -/
theorem oracleAdapter_crank_pythV2_rejects {input : Ptr} {s s' : SvmState}
    {n : UInt64} {adp mkt feed : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSpLo : 80 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAdpLo : STACK_MEM_HI.toNat ≤ adp.toNat)
    (hAdpNW : adp.toNat + 88 + OracleAdapter.AdpOff.size.toNat < 2 ^ 64)
    (hFeedLo : STACK_MEM_HI.toNat ≤ feed.toNat)
    (hFeedNW : feed.toNat + 88 + OracleAdapter.PythOff.minSize.toNat < 2 ^ 64)
    (h0 : parseIxOnly input s = .ok (n, adp, ix, progId) s)
    (h2 : AccountView.nextCursor adp s = .ok mkt s)
    (h3 : AccountView.nextCursor mkt s = .ok feed s)
    (hPyth : s.readU8 (AccountView.dataPtr adp + OracleAdapter.AdpOff.feedType) = OracleAdapter.FEED_PYTH_V2) :
    let aData      := AccountView.dataPtr adp
    let fData      := AccountView.dataPtr feed
    let flags      := s.readU8  (aData + OracleAdapter.AdpOff.flags)
    let maxAge     := s.readU64 (aData + OracleAdapter.AdpOff.maxFeedAge)
    let maxConfBps := s.readU64 (aData + OracleAdapter.AdpOff.maxConfBps)
    let rawPrice   := s.readU64 (fData + OracleAdapter.PythOff.price)
    let rawExpo    := s.readU32 (fData + OracleAdapter.PythOff.expo)
    let pubTime    := s.readU64 (fData + OracleAdapter.PythOff.publishTime)
    let postSlot   := s.readU64 (fData + OracleAdapter.PythOff.postedSlot)
    let isFresh : Prop :=
      (pubTime >>> 63) = 0 ∧ (s.unixTimestamp >>> 63) = 0 ∧
      ((pubTime.toNat ≤ s.unixTimestamp.toNat ∧ s.unixTimestamp.toNat - pubTime.toNat ≤ maxAge.toNat) ∨
       (s.unixTimestamp.toNat < pubTime.toNat ∧ pubTime.toNat - s.unixTimestamp.toNat ≤ 30)) ∧
      postSlot.toNat ≤ s.slot.toNat
    let validExpo : Prop :=
      if (rawExpo &&& 0x80000000) ≠ 0 then (0 - rawExpo).toUInt64.toNat ≤ 18
      else rawExpo.toUInt64.toNat ≤ 6
    (accOwner s feed ≠ readPubkey s (aData + OracleAdapter.AdpOff.feedOwner) →
      OracleAdapter.handleCrank input s ≠ .ok () s') ∧
    ((s.readU64 (feed + ABI.accDataLenOffset)).toNat < OracleAdapter.PythOff.minSize.toNat →
      OracleAdapter.handleCrank input s ≠ .ok () s') ∧
    ((flags &&& OracleAdapter.FLAG_PIN_FID) ≠ 0 →
      readPubkey s (fData + OracleAdapter.PythOff.feedId) ≠ readPubkey s (aData + OracleAdapter.AdpOff.feedId) →
      OracleAdapter.handleCrank input s ≠ .ok () s') ∧
    (rawPrice = 0 ∨ (rawPrice >>> 63) ≠ 0 →
      OracleAdapter.handleCrank input s ≠ .ok () s') ∧
    ((flags &&& OracleAdapter.FLAG_HYBRID_AH) = 0 → ¬ validExpo →
      OracleAdapter.handleCrank input s ≠ .ok () s') ∧
    ((flags &&& OracleAdapter.FLAG_HYBRID_AH) = 0 → ¬ isFresh →
      OracleAdapter.handleCrank input s ≠ .ok () s') ∧
    ((flags &&& OracleAdapter.FLAG_HYBRID_AH) = 0 →
      (∀ rawBaseP baseC s1,
        OracleAdapter.parseOracleFeed feed
          (aData + OracleAdapter.AdpOff.feedAccount)
          (aData + OracleAdapter.AdpOff.feedOwner)
          (aData + OracleAdapter.AdpOff.feedId)
          OracleAdapter.FEED_PYTH_V2 ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0)
          false maxAge s.slot s.unixTimestamp s = .ok (rawBaseP, baseC) s1 →
        (rawBaseP.toNat * maxConfBps.toNat) / BPS_DEN.toNat < baseC.toNat) →
      OracleAdapter.handleCrank input s ≠ .ok () s') := by
  have hUnpack : ∀ (hOk : OracleAdapter.handleCrank input s = .ok () s'),
      let aData := AccountView.dataPtr adp
      let fData := AccountView.dataPtr feed
      let flags      := s.readU8  (aData + OracleAdapter.AdpOff.flags)
      let maxAge     := s.readU64 (aData + OracleAdapter.AdpOff.maxFeedAge)
      let maxConfBps := s.readU64 (aData + OracleAdapter.AdpOff.maxConfBps)
      let rawPrice   := s.readU64 (fData + OracleAdapter.PythOff.price)
      let rawExpo    := s.readU32 (fData + OracleAdapter.PythOff.expo)
      let pubTime    := s.readU64 (fData + OracleAdapter.PythOff.publishTime)
      let postSlot   := s.readU64 (fData + OracleAdapter.PythOff.postedSlot)
      let isFresh : Prop :=
        (pubTime >>> 63) = 0 ∧ (s.unixTimestamp >>> 63) = 0 ∧
        ((pubTime.toNat ≤ s.unixTimestamp.toNat ∧ s.unixTimestamp.toNat - pubTime.toNat ≤ maxAge.toNat) ∨
         (s.unixTimestamp.toNat < pubTime.toNat ∧ pubTime.toNat - s.unixTimestamp.toNat ≤ 30)) ∧
        postSlot.toNat ≤ s.slot.toNat
      let validExpo : Prop :=
        if (rawExpo &&& 0x80000000) ≠ 0 then (0 - rawExpo).toUInt64.toNat ≤ 18
        else rawExpo.toUInt64.toNat ≤ 6
      accOwner s feed = readPubkey s (aData + OracleAdapter.AdpOff.feedOwner) ∧
      OracleAdapter.PythOff.minSize.toNat ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat ∧
      s.readU64 fData = OracleAdapter.DISC_PYTH_V2 ∧
      s.readU8 (fData + OracleAdapter.PythOff.verLevel) = 1 ∧
      ((flags &&& OracleAdapter.FLAG_PIN_FID) ≠ 0 →
        readPubkey s (fData + OracleAdapter.PythOff.feedId) =
          readPubkey s (aData + OracleAdapter.AdpOff.feedId)) ∧
      0 < rawPrice.toNat ∧ (rawPrice >>> 63) = 0 ∧
      ((flags &&& OracleAdapter.FLAG_HYBRID_AH) = 0 →
        isFresh ∧ validExpo ∧
        ∃ rawBaseP baseC s1,
          OracleAdapter.parseOracleFeed feed
            (aData + OracleAdapter.AdpOff.feedAccount)
            (aData + OracleAdapter.AdpOff.feedOwner)
            (aData + OracleAdapter.AdpOff.feedId)
            OracleAdapter.FEED_PYTH_V2 ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0)
            false maxAge s.slot s.unixTimestamp s = .ok (rawBaseP, baseC) s1 ∧
          0 < rawBaseP.toNat ∧ rawBaseP.toNat ≤ MAX_PRICE.toNat ∧
          baseC.toNat ≤ (rawBaseP.toNat * maxConfBps.toNat) / BPS_DEN.toNat) := by
    intro hOk
    obtain ⟨_, adp', mkt', feed', _, _, _, _, h0', h2', h3', _, _, hRest⟩ :=
      oracleAdapter_crank_pythV2_validated hSpLo hSpHi hOk
    rw [h0] at h0'; injection h0' with hTup
    have hAdpEq : adp' = adp := by cases hTup; rfl
    subst hAdpEq; rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'
    exact hRest hAdpLo hAdpNW hFeedLo hFeedNW hPyth
  refine ⟨fun hBad hOk => hBad (hUnpack hOk).1,
    fun hBad hOk => absurd (hUnpack hOk).2.1 (Nat.not_le_of_gt hBad),
    fun hPin hBad hOk => hBad ((hUnpack hOk).2.2.2.2.1 hPin),
    fun hBad hOk => ?_,
    fun hNH hBad hOk => hBad ((hUnpack hOk).2.2.2.2.2.2.2 hNH).2.1,
    fun hNH hBad hOk => hBad ((hUnpack hOk).2.2.2.2.2.2.2 hNH).1,
    fun hNH hBad hOk => ?_⟩
  · have hU := hUnpack hOk
    rcases hBad with hZ | hNeg
    · have := hU.2.2.2.2.2.1; rw [hZ] at this; exact absurd this (by decide)
    · exact hNeg hU.2.2.2.2.2.2.1
  · obtain ⟨rawBaseP, baseC, s1, hPf, _, _, hConf⟩ := ((hUnpack hOk).2.2.2.2.2.2.2 hNH).2.2
    exact absurd hConf (Nat.not_le_of_gt (hBad rawBaseP baseC s1 hPf))

private theorem writeOracPdaSeeds_ok_spec {sbuf adpKeyPtr : Ptr} {bump : UInt8} {r : Ptr} {s s' : SvmState}
    (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (h : OracleAdapter.writeOracPdaSeeds sbuf adpKeyPtr bump s = .ok r s') :
    r = sbuf + 56 ∧ s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) := by
  unfold OracleAdapter.writeOracPdaSeeds storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hs4  : (sbuf + 4).toNat = sbuf.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have hs8  : (sbuf + 8).toNat = sbuf.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hs56 : (sbuf + 56).toNat = sbuf.toNat + 56 := u64_add_toNat_noWrap (by omega)
  have hOut64 : ∀ (st : SvmState) (p v : UInt64) (x : UInt64),
      sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 72 → ¬ inSpanNat sbuf 72 x →
      (st.writeU64 p v).mem x = st.mem x := fun st p v x hp1 hp2 hx =>
    mem_writeU64_outside_span st p x v (by omega)
      (fun hin => by unfold inSpan at hin; exact hx ⟨by omega, by omega⟩)
  have hOut32 : ∀ (st : SvmState) (p : UInt64) (v : UInt32) (x : UInt64),
      sbuf.toNat ≤ p.toNat → p.toNat + 4 ≤ sbuf.toNat + 72 → ¬ inSpanNat sbuf 72 x →
      (st.writeU32 p v).mem x = st.mem x := fun st p v x hp1 hp2 hx => by
    unfold SvmState.writeU32 SvmState.writeU16
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have h2n : (2 : UInt64).toNat = 2 := rfl
    have hp1n := u64_add_toNat_noWrap (a := p) (b := 1) (by omega)
    have hp2n := u64_add_toNat_noWrap (a := p) (b := 2) (by omega)
    have hp21 := u64_add_toNat_noWrap (a := p + 2) (b := 1) (by omega)
    rw [mem_writeU8_ne _ _ _ _ (fun h => by subst h; exact hx ⟨by omega, by omega⟩),
        mem_writeU8_ne _ _ _ _ (fun h => by subst h; exact hx ⟨by omega, by omega⟩),
        mem_writeU8_ne _ _ _ _ (fun h => by subst h; exact hx ⟨by omega, by omega⟩),
        mem_writeU8_ne _ _ _ _ (fun h => by subst h; exact hx ⟨by omega, by omega⟩)]
  have hs56_8 := u64_add_toNat_noWrap (a := sbuf + 56) (b := 8) (by rw [hs56]; omega)
  have hs8_40 := u64_add_toNat_noWrap (a := sbuf + 8) (b := 40) (by rw [hs8]; omega)
  have hs8_32 := u64_add_toNat_noWrap (a := sbuf + 8) (b := 32) (by rw [hs8]; omega)
  have hs8_24 := u64_add_toNat_noWrap (a := sbuf + 8) (b := 24) (by rw [hs8]; omega)
  have hs8_16 := u64_add_toNat_noWrap (a := sbuf + 8) (b := 16) (by rw [hs8]; omega)
  have hs8_8  := u64_add_toNat_noWrap (a := sbuf + 8) (b := 8)  (by rw [hs8]; omega)
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  rw [hOut64 _ _ _ x (by rw [hs56_8, hs56]; omega) (by rw [hs56_8, hs56]; omega) hx,
      hOut64 _ _ _ x (by rw [u64_add_0, hs56]; omega) (by rw [u64_add_0, hs56]; omega) hx,
      hOut64 _ _ _ x (by rw [hs8_40, hs8]; omega) (by rw [hs8_40, hs8]; omega) hx,
      hOut64 _ _ _ x (by rw [hs8_32, hs8]; omega) (by rw [hs8_32, hs8]; omega) hx,
      hOut64 _ _ _ x (by rw [hs8_24, hs8]; omega) (by rw [hs8_24, hs8]; omega) hx,
      hOut64 _ _ _ x (by rw [hs8_16, hs8]; omega) (by rw [hs8_16, hs8]; omega) hx,
      hOut64 _ _ _ x (by rw [hs8_8, hs8]; omega)  (by rw [hs8_8, hs8]; omega) hx,
      hOut64 _ _ _ x (by rw [u64_add_0, hs8]; omega) (by rw [u64_add_0, hs8]; omega) hx,
      mem_writeU8_ne _ _ _ _ (fun h => by subst h; exact hx ⟨by omega, by omega⟩),
      hOut32 _ _ _ x (by rw [u64_add_0]; omega) (by rw [u64_add_0]; omega) hx]

private theorem u64_sub_ge_of_before {a base len : UInt64}
    (hLt : a.toNat < base.toNat) (hNW : base.toNat + len.toNat < 2 ^ 64) :
    len ≤ a - base := by
  have hSub : (a - base).toNat = 2 ^ 64 - base.toNat + a.toNat := by
    rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact UInt64.le_iff_toNat_le.mpr (by omega)

private theorem cpiAccountWritable_false_of_before_acc
    (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (acc a : UInt64)
    (hInfoPtr : info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat)
    (hLp : info.lamportsPtr = acc + ABI.accLamportsOffset)
    (hOp : info.ownerPtr = acc + ABI.accOwnerOffset)
    (hDp : info.dataPtr = AccountView.dataPtr acc)
    (hAccNW : acc.toNat + 88 + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hALo : ACC_MEM_LO.toNat ≤ a.toNat) (hABefore : a.toNat < acc.toNat) :
    cpiAccountWritable origMem proposedMem inv info a = false := by
  unfold cpiAccountWritable cpiWriteWindowOf
  by_cases hAllow : (!cpiMetaAllowsWrite origMem inv info) = true
  · simp only [hAllow, ↓reduceIte]
  · simp only [hAllow, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains]
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    have h16n : (16 : UInt64).toNat = 16 := rfl
    have hMaxInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hLpN : info.lamportsPtr.toNat = acc.toNat + 72 := by
      rw [hLp]; exact u64_add_toNat_noWrap (by omega)
    have hLp8N : (info.lamportsPtr + 8).toNat = acc.toNat + 80 := by
      have := u64_add_toNat_noWrap (a := info.lamportsPtr) (b := 8) (by omega); omega
    have hOpN : info.ownerPtr.toNat = acc.toNat + 40 := by
      rw [hOp]; exact u64_add_toNat_noWrap (by omega)
    have hDpN : info.dataPtr.toNat = acc.toNat + 88 := by
      rw [hDp]; change (acc + 88).toNat = acc.toNat + 88; exact u64_add_toNat_noWrap (by omega)
    have hIpN : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    let isOwned := memEq32 origMem info.ownerPtr inv.progKeyPtr
    let maxLen : UInt64 :=
      if !isOwned then 0
      else
        let newLen := memReadU64 proposedMem (info.infoPtr + 16)
        if newLen > info.dataLen then
          if newLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then newLen
          else info.dataLen + MAX_PERMITTED_DATA_INCREASE
        else info.dataLen
    have hMaxLenLe : maxLen.toNat ≤ info.dataLen.toNat + 10240 := by
      dsimp only [maxLen]; split
      · simp
      · split
        · split
          · rename_i hLe
            have := UInt64.le_iff_toNat_le.mp hLe
            rw [u64_add_toNat_noWrap (by omega)] at this; omega
          · rw [u64_add_toNat_noWrap (by omega)]; omega
        · omega
    have hMaxLenNW : info.dataPtr.toNat + maxLen.toNat < 2 ^ 64 := by
      have h1 := Nat.add_le_add_left hMaxLenLe info.dataPtr.toNat
      rw [hDpN] at h1
      omega
    have hb1 : (8 : UInt64) ≤ a - info.lamportsPtr :=
      u64_sub_ge_of_before (by omega) (by rw [hLpN, h8n]; omega)
    have hb2 : (32 : UInt64) ≤ a - info.ownerPtr :=
      u64_sub_ge_of_before (by omega) (by rw [hOpN, h32n]; omega)
    have hb3 : (8 : UInt64) ≤ a - (info.infoPtr + 16) := by
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [u64_sub_toNat_noWrap (by omega)]; omega
    have hb4 : (8 : UInt64) ≤ a - (info.lamportsPtr + 8) :=
      u64_sub_ge_of_before (by omega) (by rw [hLp8N, h8n]; omega)
    have hb5 : maxLen ≤ a - info.dataPtr :=
      u64_sub_ge_of_before (by omega) hMaxLenNW
    have hf1 : decide (a - info.lamportsPtr < 8) = false := decide_eq_false (UInt64.not_lt.mpr hb1)
    have hf2 : decide (a - info.ownerPtr < 32) = false := decide_eq_false (UInt64.not_lt.mpr hb2)
    have hf3 : decide (a - (info.infoPtr + 16) < 8) = false := decide_eq_false (UInt64.not_lt.mpr hb3)
    have hf4 : decide (a - (info.lamportsPtr + 8) < 8) = false := decide_eq_false (UInt64.not_lt.mpr hb4)
    have hf5 : decide (a - info.dataPtr <
        if (!memEq32 origMem info.ownerPtr inv.progKeyPtr) = true then 0
        else
          if memReadU64 proposedMem (info.infoPtr + 16) > info.dataLen then
            if memReadU64 proposedMem (info.infoPtr + 16) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then
              memReadU64 proposedMem (info.infoPtr + 16)
            else info.dataLen + MAX_PERMITTED_DATA_INCREASE
          else info.dataLen) = false := decide_eq_false (UInt64.not_lt.mpr hb5)
    rw [hf1, hf2, hf3, hf4, hf5]
    simp only [Bool.and_false, Bool.or_false]

private theorem ite_svm_ok_iff {c : Prop} [Decidable c] {m1 m2 : SolanaM α}
    {s : SvmState} {a : α} {s' : SvmState} :
    (if c then m1 else m2) s = .ok a s' ↔ (c ∧ m1 s = .ok a s') ∨ (¬ c ∧ m2 s = .ok a s') := by
  by_cases hc : c <;> simp [hc]

private theorem computeCrankStep_fund_frame
    {oldP feedPrice fundBps mktFundCfg curSlot lastSlot remBudget np : UInt64}
    {r : UInt64 × UInt8 × UInt64} {s s' : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        let (fSign, fE6) ← if mktFundCfg != 0 && fundBps > 0 && feedPrice != oldP && remBudget > 0 then do
            let maxFundE6 := ((mktFundCfg >>> 32) &&& 0xFFFF) * 100
            let dt := if curSlot > lastSlot then curSlot - lastSlot else 0
            let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
            let maxFundDelta ←
              if dtCap == 0 then pure 0
              else Math.mulDiv64 oldP (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)
            let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget
            let rawF ← Math.mulDiv64 oldP fundBps BPS_DEN
            let f := if rawF < fundCap then rawF else fundCap
            if f == 0 then pure (0, 0)
            else
              let sign : UInt8 := if oldP > feedPrice then 0 else 1
              pure (sign, f)
          else pure (0, 0)
        return (np, fSign, fE6)) s = .ok r s') :
    StackStep s s' 16 ∧ memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  rw [ite_svm_ok_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · have hCase2 : ∀ (maxFundDelta : UInt64) (s2 : SvmState),
        StackStep s s2 8 → memEqOutside s2.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) →
        (do
          let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget
          let rawF ← Math.mulDiv64 oldP fundBps BPS_DEN
          let f := if rawF < fundCap then rawF else fundCap
          let (fSign, fE6) ← if f == 0 then pure (0, 0)
            else
              let sign : UInt8 := if oldP > feedPrice then 0 else 1
              pure (sign, f)
          return (np, fSign, fE6)) s2 = .ok r s' →
        StackStep s s' 16 ∧ memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
      intro maxFundDelta s2 hSt2 hFr2 h3
      rw [do_bind_ok_iff] at h3; rcases h3 with ⟨rawF, s3, hM3, h3⟩
      have ⟨_, _, _, _, hSt3, hFr3, _, _⟩ :=
        mulDiv64_full_spec oldP fundBps BPS_DEN rawF s2 s3 ⟨by have := hSt2.1; omega, by have := hSt2.2; omega⟩ hM3
      rcases ite_sol_cases h3 with ⟨_, hp⟩ | ⟨_, hp⟩
      · rw [do_bind_pure_ok_iff (PureM.pure _)] at hp; rcases hp with ⟨_, _, hp⟩
        rcases (do_pure_ok_iff ..).mp hp with ⟨_, hs'⟩; subst hs'
        exact ⟨⟨by have := hSt2.1; have := hSt3.1; omega, by have := hSt2.2; have := hSt3.2; omega⟩,
          memEqOutside_trans hFr3 hFr2⟩
      · rw [do_bind_pure_ok_iff (PureM.pure _)] at hp; rcases hp with ⟨_, _, hp⟩
        rcases (do_pure_ok_iff ..).mp hp with ⟨_, hs'⟩; subst hs'
        exact ⟨⟨by have := hSt2.1; have := hSt3.1; omega, by have := hSt2.2; have := hSt3.2; omega⟩,
          memEqOutside_trans hFr3 hFr2⟩
    rcases ite_sol_cases h with ⟨_, h2p⟩ | ⟨_, h2m⟩
    · rw [do_bind_pure_ok_iff (PureM.pure _)] at h2p; rcases h2p with ⟨maxFundDelta, _, h2p⟩
      exact hCase2 maxFundDelta s ⟨Nat.sub_le _ _, Nat.le_refl _⟩ (fun _ _ => rfl) h2p
    · rw [do_bind_ok_iff] at h2m; rcases h2m with ⟨maxFundDelta, s2, h2, h2m⟩
      have ⟨_, _, _, _, hSt2, hFr2, _, _⟩ :=
        mulDiv64_full_spec oldP _ _ maxFundDelta s s2 ⟨by omega, hHi⟩ h2
      exact hCase2 maxFundDelta s2 hSt2 hFr2 h2m
  · rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨_, _, h⟩
    rcases (do_pure_ok_iff ..).mp h with ⟨_, hs'⟩; subst hs'
    exact ⟨⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ => rfl⟩

private theorem computeCrankStep_stack_frame
    {oldP feedPrice rawMaxMove fundBps mktFundCfg curSlot lastSlot : UInt64} {isEmpty : Bool}
    {r : UInt64 × UInt8 × UInt64} {s s' : SvmState}
    (hSp : 24 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : OracleAdapter.computeCrankStep oldP feedPrice rawMaxMove fundBps mktFundCfg curSlot lastSlot isEmpty s = .ok r s') :
    StackStep s s' 24 ∧ memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  unfold OracleAdapter.computeCrankStep at h
  by_cases he : isEmpty = true
  · simp only [he, ↓reduceIte] at h
    rcases (do_pure_ok_iff ..).mp h with ⟨_, hs'⟩; subst hs'
    exact ⟨⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ => rfl⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    rw [do_bind_ok_iff] at h; rcases h with ⟨maxAllowed, s1, h1, h⟩
    have ⟨_, _, _, _, hSt1, hFr1, _, _⟩ :=
      mulDiv64_full_spec oldP _ BPS_DEN maxAllowed s s1 ⟨by omega, hHi⟩ h1
    have ⟨hSt2, hFr2⟩ := computeCrankStep_fund_frame
      (by have := hSt1.1; omega) (by have := hSt1.2; omega) h
    exact ⟨⟨by have := hSt1.1; have := hSt2.1; omega, by have := hSt1.2; have := hSt2.2; omega⟩,
      memEqOutside_trans hFr2 hFr1⟩

private theorem crankBaseConf_frame {rawBaseP baseC maxConfBps : UInt64}
    {jp : Bool → SolanaM Unit} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if rawBaseP > 0 then do
            let maxBaseC ← Math.mulDiv64 rawBaseP maxConfBps BPS_DEN
            if baseC ≤ maxBaseC then do let r ← pure true; jp r
            else do let r ← pure false; jp r
          else do let r ← pure false; jp r) s = .ok () s') :
    ∃ b s1, StackStep s s1 8 ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      jp b s1 = .ok () s' := by
  by_cases hPos : rawBaseP > 0
  · simp only [hPos, ↓reduceIte] at h
    rw [do_bind_ok_iff] at h; rcases h with ⟨maxBaseC, sM, hMd, h⟩
    have ⟨_, _, _, _, hStM, hFrM, _, _⟩ :=
      mulDiv64_full_spec rawBaseP maxConfBps BPS_DEN maxBaseC s sM ⟨hSp, hHi⟩ hMd
    by_cases hBc : baseC ≤ maxBaseC
    · simp only [hBc, ↓reduceIte] at h
      rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨b, hb, h⟩
      have hbT : b = true := ((do_pure_ok_iff ..).mp hb).1; rw [hbT] at h
      exact ⟨true, sM, hStM, hFrM, h⟩
    · simp only [hBc, ↓reduceIte] at h
      rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨b, hb, h⟩
      have hbF : b = false := ((do_pure_ok_iff ..).mp hb).1; rw [hbF] at h
      exact ⟨false, sM, hStM, hFrM, h⟩
  · simp only [hPos, ↓reduceIte] at h
    rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨b, hb, h⟩
    have hbF : b = false := ((do_pure_ok_iff ..).mp hb).1; rw [hbF] at h
    exact ⟨false, s, ⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ => rfl, h⟩

private theorem crankBaseP_frame {adp : AccountView}
    {rawBaseP alphaBps prevEwma newBaseId : UInt64} {baseConfOk isHybrid : Bool}
    {jp : UInt64 → SolanaM Unit} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAdpNW : adp.toNat + 88 + OracleAdapter.AdpOff.size.toNat < 2 ^ 64)
    (h : (if (decide (rawBaseP > 0) && baseConfOk && (!isHybrid || newBaseId != 0)) = true then
            if (decide (alphaBps > 0) || isHybrid) = true then do
              let __do_lift ← adp.isWritable
              SolanaM.require __do_lift Err.invalidAccountData
              let maxDevBps ← loadU64 (AccountView.dataPtr adp) OracleAdapter.AdpOff.ewmaMaxDevBps
              have __do_jp := fun clampedBase =>
                let nextEwma := OracleAdapter.ewmaBlendU64 prevEwma clampedBase alphaBps
                do
                storeU64 (AccountView.dataPtr adp) OracleAdapter.AdpOff.ewmaPrice nextEwma
                let baseP ← pure nextEwma
                jp baseP
              if (decide (maxDevBps > 0) && decide (prevEwma > 0)) = true then do
                  let maxDev ← Math.mulDiv64 prevEwma maxDevBps BPS_DEN
                  if rawBaseP > prevEwma then
                    let d := rawBaseP - prevEwma
                    let cb ← pure (if d > maxDev then prevEwma + maxDev else rawBaseP)
                    __do_jp cb
                  else
                    let d := prevEwma - rawBaseP
                    let cb ← pure (if d > maxDev then if prevEwma > maxDev then prevEwma - maxDev else 1 else rawBaseP)
                    __do_jp cb
                else do
                  let cb ← pure rawBaseP
                  __do_jp cb
            else do
              let baseP ← pure rawBaseP
              jp baseP
          else
            if isHybrid = true then
              have __do_jp := fun _ : Unit => do let baseP ← pure prevEwma; jp baseP
              if (rawBaseP == 0) = true then do
                let r ← SolanaM.require (decide (prevEwma > 0)) OracleAdapter.OErr.feedStale
                __do_jp r
              else do
                let r ← SolanaM.require (decide (prevEwma > 0)) OracleAdapter.OErr.feedWideConf
                __do_jp r
            else do
              let baseP ← SolanaM.fail OracleAdapter.OErr.feedWideConf
              jp baseP) s = .ok () s') :
    ∃ baseP s1, StackStep s s1 8 ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr adp + OracleAdapter.AdpOff.ewmaPrice) 8 x →
        s1.mem x = s.mem x) ∧
      jp baseP s1 = .ok () s' := by
  by_cases hOkC : (decide (rawBaseP > 0) && baseConfOk && (!isHybrid || newBaseId != 0)) = true
  · simp only [hOkC, ↓reduceIte] at h
    by_cases hEw : (decide (alphaBps > 0) || isHybrid) = true
    · simp only [hEw, ↓reduceIte] at h
      rw [do_bind_pure_ok_iff (PureM.isWritable _)] at h; rcases h with ⟨_, _, h⟩
      rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨maxDevBps, _, h⟩
      have ⟨clampedBase, sDev, hStDev, hFrDev, h⟩ : ∃ clampedBase sDev,
          StackStep s sDev 8 ∧
          memEqOutside sDev.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
          (do
            storeU64 (AccountView.dataPtr adp) OracleAdapter.AdpOff.ewmaPrice
              (OracleAdapter.ewmaBlendU64 prevEwma clampedBase alphaBps)
            let baseP ← pure (OracleAdapter.ewmaBlendU64 prevEwma clampedBase alphaBps)
            jp baseP) sDev = .ok () s' := by
        by_cases hDev : (decide (maxDevBps > 0) && decide (prevEwma > 0)) = true
        · simp only [hDev, ↓reduceIte] at h
          rw [do_bind_ok_iff] at h; rcases h with ⟨maxDev, sM, hMd, h⟩
          have ⟨_, _, _, _, hStM, hFrM, _, _⟩ :=
            mulDiv64_full_spec prevEwma maxDevBps BPS_DEN maxDev s sM ⟨hSp, hHi⟩ hMd
          by_cases hGt : rawBaseP > prevEwma
          · simp only [hGt, ↓reduceIte] at h
            rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨cb, hCb, h⟩
            have hCbEq := ((do_pure_ok_iff ..).mp hCb).1; rw [hCbEq] at h
            exact ⟨_, sM, hStM, hFrM, h⟩
          · simp only [hGt, ↓reduceIte] at h
            rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨cb, hCb, h⟩
            have hCbEq := ((do_pure_ok_iff ..).mp hCb).1; rw [hCbEq] at h
            exact ⟨_, sM, hStM, hFrM, h⟩
        · simp only [hDev, Bool.false_eq_true, ↓reduceIte] at h
          rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨cb, hCb, h⟩
          have hCbEq := ((do_pure_ok_iff ..).mp hCb).1; rw [hCbEq] at h
          exact ⟨rawBaseP, s, ⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ => rfl, h⟩
      rw [do_bind_ok_iff] at h; rcases h with ⟨_, sW, hW, h⟩
      rw [storeU64_ok_iff] at hW; subst hW
      rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨bp, hBp, h⟩
      have hBpEq := ((do_pure_ok_iff ..).mp hBp).1; rw [hBpEq] at h
      have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h296 : OracleAdapter.AdpOff.ewmaPrice.toNat = 296 := rfl
      have h312 : OracleAdapter.AdpOff.size.toNat = 312 := rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hDp := u64_add_toNat_noWrap (a := adp) (b := 88) (by omega)
      have hEwNW : (AccountView.dataPtr adp + OracleAdapter.AdpOff.ewmaPrice).toNat + 8 ≤ 2 ^ 64 := by
        change (adp + 88 + OracleAdapter.AdpOff.ewmaPrice).toNat + 8 ≤ 2 ^ 64
        have := u64_add_toNat_noWrap (a := adp + 88) (b := OracleAdapter.AdpOff.ewmaPrice) (by omega)
        omega
      refine ⟨_, _, ⟨by change sDev.stackSp.toNat ≥ s.stackSp.toNat - 8; have := hStDev.1; omega,
          by change sDev.stackSp.toNat ≤ s.stackSp.toNat; have := hStDev.2; omega⟩,
        fun x hx hNotIn => ?_, h⟩
      rw [mem_writeU64_outside_span _ _ x _ hEwNW hNotIn]
      exact hFrDev x (by omega)
    · simp only [hEw, Bool.false_eq_true, ↓reduceIte] at h
      rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨bp, hBp, h⟩
      have hBpEq := ((do_pure_ok_iff ..).mp hBp).1; rw [hBpEq] at h
      exact ⟨rawBaseP, s, ⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ _ => rfl, h⟩
  · simp only [hOkC, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hHy : isHybrid = true
    · simp only [hHy, ↓reduceIte] at h
      by_cases hZ : (rawBaseP == 0) = true
      · simp only [hZ, ↓reduceIte] at h
        rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
        rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨bp, hBp, h⟩
        have hBpEq := ((do_pure_ok_iff ..).mp hBp).1; rw [hBpEq] at h
        exact ⟨prevEwma, s, ⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ _ => rfl, h⟩
      · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h
        rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
        rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨bp, hBp, h⟩
        have hBpEq := ((do_pure_ok_iff ..).mp hBp).1; rw [hBpEq] at h
        exact ⟨prevEwma, s, ⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ _ => rfl, h⟩
    · simp only [hHy, Bool.false_eq_true, ↓reduceIte] at h
      simp only [bind_ok_iff] at h; rcases h with ⟨_, _, hf, _⟩; cases hf

private theorem crankQuoteP_frame
    {n : UInt64} {percProg : AccountView} {adp : AccountView}
    {flags : UInt8} {baseP maxConfBps maxAge curSlot curTs : UInt64}
    {jp : UInt64 → SolanaM Unit} {s s' : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if (flags &&& OracleAdapter.FLAG_HAS_QUOTE != 0) = true then do
            SolanaM.require (decide (n ≥ 6)) Err.notEnoughAccountKeys
            let qFeed ← AccountView.nextCursor percProg
            let __do_lift ← rawLoadU8 qFeed
            SolanaM.require (__do_lift == ABI.nonDupMarker) PErr.aliasedAccounts
            let qType ← loadU8 (AccountView.dataPtr adp) OracleAdapter.AdpOff.quoteFeedType
            let (qP, qC) ← OracleAdapter.parseOracleFeed qFeed
              (AccountView.dataPtr adp + OracleAdapter.AdpOff.quoteFeed)
              (AccountView.dataPtr adp + OracleAdapter.AdpOff.quoteFeedOwner)
              (AccountView.dataPtr adp + OracleAdapter.AdpOff.quoteFeedId)
              qType (flags &&& OracleAdapter.FLAG_PIN_QFID != 0) false maxAge curSlot curTs
            let maxQC ← Math.mulDiv64 qP maxConfBps BPS_DEN
            SolanaM.require (decide (qC ≤ maxQC)) OracleAdapter.OErr.feedWideConf
            let ratioP ← Math.mulDiv64 baseP POS_SCALE qP
            SolanaM.require (decide (ratioP > 0) && decide (ratioP ≤ MAX_PRICE)) PErr.invalidParams
            let fp ← pure ratioP
            jp fp
          else do let fp ← pure baseP; jp fp) s = .ok () s') :
    ∃ feedPrice s1, StackStep s s1 16 ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      jp feedPrice s1 = .ok () s' := by
  by_cases hQ : (flags &&& OracleAdapter.FLAG_HAS_QUOTE != 0) = true
  · simp only [hQ, ↓reduceIte] at h
    rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
    rw [do_bind_pure_ok_iff (PureM.nextCursor _)] at h; rcases h with ⟨qFeed, _, h⟩
    rw [do_bind_pure_ok_iff (PureM.rawLoadU8 _)] at h; rcases h with ⟨_, _, h⟩
    rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
    rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at h; rcases h with ⟨qType, _, h⟩
    rw [do_bind_pure_ok_iff (pureM_parseOracleFeed _ _ _ _ _ _ _ _ _ _)] at h
    rcases h with ⟨⟨qP, qC⟩, _, h⟩
    rw [do_bind_ok_iff] at h; rcases h with ⟨maxQC, s1, hMd1, h⟩
    have ⟨_, _, _, _, hSt1, hFr1, _, _⟩ := mulDiv64_full_spec qP maxConfBps BPS_DEN maxQC s s1 ⟨by omega, hHi⟩ hMd1
    rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
    rw [do_bind_ok_iff] at h; rcases h with ⟨ratioP, s2, hMd2, h⟩
    have ⟨_, _, _, _, hSt2, hFr2, _, _⟩ :=
      mulDiv64_full_spec baseP POS_SCALE qP ratioP s1 s2 ⟨by have := hSt1.1; omega, by have := hSt1.2; omega⟩ hMd2
    rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
    rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨fp, hFp, h⟩
    have hFpEq := ((do_pure_ok_iff ..).mp hFp).1; rw [hFpEq] at h
    exact ⟨ratioP, s2, ⟨by have := hSt1.1; have := hSt2.1; omega, by have := hSt1.2; have := hSt2.2; omega⟩,
      memEqOutside_trans hFr2 hFr1, h⟩
  · simp only [hQ, Bool.false_eq_true, ↓reduceIte] at h
    rw [do_bind_pure_ok_iff (PureM.pure _)] at h; rcases h with ⟨fp, hFp, h⟩
    have hFpEq := ((do_pure_ok_iff ..).mp hFp).1; rw [hFpEq] at h
    exact ⟨baseP, s, ⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ _ => rfl, h⟩

private theorem writeCrankIxData_frame
    {data newP fundE6 : UInt64} {fundSign : UInt8} {s sD : SvmState}
    (hData : data.toNat + 18 ≤ STACK_MEM_HI.toNat)
    (h : (do
        storeU8 data 0 IxOp.updateOracle
        storeU64 data 1 newP
        storeU8 data 9 fundSign
        storeU64 data 10 fundE6) s = .ok () sD) :
    sD.stackSp = s.stackSp ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sD.mem x = s.mem x) := by
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have hd1 := u64_add_toNat_noWrap (a := data) (b := 1) (by omega)
  have hd9 := u64_add_toNat_noWrap (a := data) (b := 9) (by omega)
  have hd10 := u64_add_toNat_noWrap (a := data) (b := 10) (by omega)
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s0, h0, h⟩; rw [storeU8_ok_iff] at h0; subst h0
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, h1s, h⟩; rw [storeU64_ok_iff] at h1s; subst h1s
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h⟩; rw [storeU8_ok_iff] at h2; subst h2
  rw [storeU64_ok_iff] at h; subst h
  refine ⟨rfl, fun x hx => ?_⟩
  rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
      mem_writeU8_ne _ _ x _ (fun heq => by subst heq; omega),
      mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
      mem_writeU8_ne _ _ x _ (fun heq => by subst heq; rw [u64_add_0] at hx; omega)]

private theorem crankSysInvoke_preserves_before
    {buf signersArr : UInt64} {mkt oracAuthPda : AccountView} {sPre s' : SvmState}
    (hBufLo : buf.toNat + 280 ≤ STACK_MEM_HI.toNat)
    (hP1L : sPre.readU64 (buf + 72 + 8) = mkt + ABI.accLamportsOffset)
    (hP1O : sPre.readU64 (buf + 72 + 32) = mkt + ABI.accOwnerOffset)
    (hP1Dp : sPre.readU64 (buf + 72 + 24) = mkt.dataPtr)
    (hP1NW : mkt.toNat + 88 + (sPre.readU64 (buf + 72 + 16)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hP2L : sPre.readU64 (buf + 72 + 56 + 8) = oracAuthPda + ABI.accLamportsOffset)
    (hP2O : sPre.readU64 (buf + 72 + 56 + 32) = oracAuthPda + ABI.accOwnerOffset)
    (hP2Dp : sPre.readU64 (buf + 72 + 56 + 24) = oracAuthPda.dataPtr)
    (hP2NW : oracAuthPda.toNat + 88 + (sPre.readU64 (buf + 72 + 56 + 16)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hSys : sysInvokeSignedC buf (buf + 72) 2 signersArr 1 sPre = .ok 0 s') :
    ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat < mkt.toNat → a.toNat < oracAuthPda.toNat →
      s'.mem a = sPre.mem a := by
  have hHi64 : STACK_MEM_HI.toNat + 280 < 2 ^ 64 := by decide
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hInfos1 : (buf + 72).toNat = buf.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hInfos2 : (buf + 72 + 56).toNat = buf.toNat + 128 := by
    have := u64_add_toNat_noWrap (a := buf + 72) (b := 56) (by omega); omega
  obtain ⟨_, _, _, proposedMem, _, _, _, _, _, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 72) 2 signersArr 1 sPre s' hSys
  intro a haLo haMkt haOrac
  rw [hMemPost a]
  generalize hInv :
    decodeCpiInvocation sPre.mem buf (buf + 72) 2 signersArr 1 sPre.callerProgramId sPre.txDataAllocated = inv
  have hInfosList : inv.infos =
      [ { infoPtr     := buf + 72
          keyPtr      := sPre.readU64 (buf + 72)
          lamportsPtr := sPre.readU64 (buf + 72 + 8)
          dataLen     := sPre.readU64 (buf + 72 + 16)
          dataPtr     := sPre.readU64 (buf + 72 + 24)
          ownerPtr    := sPre.readU64 (buf + 72 + 32)
          isSigner    := sPre.mem (buf + 72 + 48) != 0
          isWritable  := sPre.mem (buf + 72 + 49) != 0 },
        { infoPtr     := buf + 72 + 56
          keyPtr      := sPre.readU64 (buf + 72 + 56)
          lamportsPtr := sPre.readU64 (buf + 72 + 56 + 8)
          dataLen     := sPre.readU64 (buf + 72 + 56 + 16)
          dataPtr     := sPre.readU64 (buf + 72 + 56 + 24)
          ownerPtr    := sPre.readU64 (buf + 72 + 56 + 32)
          isSigner    := sPre.mem (buf + 72 + 56 + 48) != 0
          isWritable  := sPre.mem (buf + 72 + 56 + 49) != 0 } ] := by
    rw [← hInv]; rfl
  have hW0 : cpiAccountWritable sPre.mem proposedMem inv
      { infoPtr     := buf + 72
        keyPtr      := sPre.readU64 (buf + 72)
        lamportsPtr := sPre.readU64 (buf + 72 + 8)
        dataLen     := sPre.readU64 (buf + 72 + 16)
        dataPtr     := sPre.readU64 (buf + 72 + 24)
        ownerPtr    := sPre.readU64 (buf + 72 + 32)
        isSigner    := sPre.mem (buf + 72 + 48) != 0
        isWritable  := sPre.mem (buf + 72 + 49) != 0 } a = false :=
    cpiAccountWritable_false_of_before_acc sPre.mem proposedMem inv _ mkt a
      (by rw [hInfos1]; omega) hP1L hP1O hP1Dp hP1NW haLo haMkt
  have hW1 : cpiAccountWritable sPre.mem proposedMem inv
      { infoPtr     := buf + 72 + 56
        keyPtr      := sPre.readU64 (buf + 72 + 56)
        lamportsPtr := sPre.readU64 (buf + 72 + 56 + 8)
        dataLen     := sPre.readU64 (buf + 72 + 56 + 16)
        dataPtr     := sPre.readU64 (buf + 72 + 56 + 24)
        ownerPtr    := sPre.readU64 (buf + 72 + 56 + 32)
        isSigner    := sPre.mem (buf + 72 + 56 + 48) != 0
        isWritable  := sPre.mem (buf + 72 + 56 + 49) != 0 } a = false :=
    cpiAccountWritable_false_of_before_acc sPre.mem proposedMem inv _ oracAuthPda a
      (by rw [hInfos2]; omega) hP2L hP2O hP2Dp hP2NW haLo haOrac
  have hAddrF : cpiAddrWritable sPre.mem proposedMem inv a = false := by
    unfold cpiAddrWritable; rw [hInfosList]
    simp only [List.any_cons, List.any_nil, hW0, hW1, Bool.or_false]
  change (if cpiAddrWritable sPre.mem proposedMem inv a = true then proposedMem a else sPre.mem a) = sPre.mem a
  rw [hAddrF]; rfl

private theorem writeCpiMetaAndInfo_spec
    {buf : UInt64} {mkt oracAuthPda : AccountView} {sD3 sI2 : SvmState}
    (hBufLo : buf.toNat + 280 ≤ STACK_MEM_HI.toNat)
    (hMktLo : STACK_MEM_HI.toNat ≤ mkt.toNat)
    (hOracLo : STACK_MEM_HI.toNat ≤ oracAuthPda.toNat)
    (hMktNW80 : mkt.toNat + 88 < 2 ^ 64)
    (hOracNW80 : oracAuthPda.toNat + 88 < 2 ^ 64)
    (h : (do
        CPI.writeMeta (buf + 40) mkt 1 0
        CPI.writeMeta (buf + 40 + 16) oracAuthPda 0 1
        CPI.writeAccountInfo (buf + 72) mkt
        CPI.writeAccountInfo (buf + 72 + 56) oracAuthPda) sD3 = .ok () sI2) :
    sI2.stackSp = sD3.stackSp ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sI2.mem x = sD3.mem x) ∧
    sI2.readU64 (buf + 72 + 8) = mkt + ABI.accLamportsOffset ∧
    sI2.readU64 (buf + 72 + 32) = mkt + ABI.accOwnerOffset ∧
    sI2.readU64 (buf + 72 + 24) = mkt.dataPtr ∧
    sI2.readU64 (buf + 72 + 16) = sD3.readU64 (mkt + ABI.accDataLenOffset) ∧
    sI2.readU64 (buf + 72 + 56 + 8) = oracAuthPda + ABI.accLamportsOffset ∧
    sI2.readU64 (buf + 72 + 56 + 32) = oracAuthPda + ABI.accOwnerOffset ∧
    sI2.readU64 (buf + 72 + 56 + 24) = oracAuthPda.dataPtr ∧
    sI2.readU64 (buf + 72 + 56 + 16) = sD3.readU64 (oracAuthPda + ABI.accDataLenOffset) := by
  have hHi64 : STACK_MEM_HI.toNat + 280 < 2 ^ 64 := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl; have h56 : (56 : UInt64).toNat = 56 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hMeta1 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hMeta2 : (buf + 40 + 16).toNat = buf.toNat + 56 := by
    have := u64_add_toNat_noWrap (a := buf + 40) (b := 16) (by omega); omega
  have hInfos1 : (buf + 72).toNat = buf.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hInfos2 : (buf + 72 + 56).toNat = buf.toNat + 128 := by
    have := u64_add_toNat_noWrap (a := buf + 72) (b := 56) (by omega); omega
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sM1, hM1, h⟩
  have ⟨hSpM1, _, _, _, _, _, _, hM1Mem⟩ := writeMeta_ok_spec (buf + 40) mkt 1 0 sD3 sM1 (by omega) hM1
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sM2, hM2, h⟩
  have ⟨hSpM2, _, _, _, _, _, _, hM2Mem⟩ := writeMeta_ok_spec (buf + 40 + 16) oracAuthPda 0 1 sM1 sM2 (by omega) hM2
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sI1, hI1, hI2⟩
  have ⟨hSpI1, _, _, _, _, hI1L, hI1D, hI1Dp, hI1O, _, _, hI1Mem⟩ := writeAccountInfo_ok_spec (buf + 72) mkt sM2 sI1 (by omega) hI1
  have ⟨hSpI2, _, _, _, _, hI2L, hI2D, hI2Dp, hI2O, _, _, hI2Mem⟩ := writeAccountInfo_ok_spec (buf + 72 + 56) oracAuthPda sI1 sI2 (by omega) hI2
  have hNotHi : ∀ p len, p.toNat + len ≤ STACK_MEM_HI.toNat → ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpanNat p len x :=
    fun p len hp x hx hin => by unfold inSpanNat at hin; omega
  have hRead1 : ∀ p : UInt64, (buf + 72).toNat ≤ p.toNat → p.toNat + 8 ≤ (buf + 72).toNat + 51 →
      sI2.readU64 p = sI1.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hI2Mem x (by unfold inSpan at hx; intro hin; unfold inSpanNat at hin; omega)
  have hi1_8  := u64_add_toNat_noWrap (a := buf + 72) (b := 8)  (by omega)
  have hi1_16 := u64_add_toNat_noWrap (a := buf + 72) (b := 16) (by omega)
  have hi1_24 := u64_add_toNat_noWrap (a := buf + 72) (b := 24) (by omega)
  have hi1_32 := u64_add_toNat_noWrap (a := buf + 72) (b := 32) (by omega)
  have hMktLen : sM2.readU64 (mkt + ABI.accDataLenOffset) = sD3.readU64 (mkt + ABI.accDataLenOffset) := by
    have hMN := u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataLenOffset) (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact (hM2Mem x (hNotHi _ _ (by omega) x (by omega))).trans (hM1Mem x (hNotHi _ _ (by omega) x (by omega)))
  have hOracLen : sI1.readU64 (oracAuthPda + ABI.accDataLenOffset) = sD3.readU64 (oracAuthPda + ABI.accDataLenOffset) := by
    have hON := u64_add_toNat_noWrap (a := oracAuthPda) (b := ABI.accDataLenOffset) (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact (hI1Mem x (hNotHi _ _ (by omega) x (by omega))).trans
      ((hM2Mem x (hNotHi _ _ (by omega) x (by omega))).trans (hM1Mem x (hNotHi _ _ (by omega) x (by omega))))
  refine ⟨hSpI2.trans (hSpI1.trans (hSpM2.trans hSpM1)), fun x hx => ?_,
    (hRead1 _ (by omega) (by omega)).trans hI1L,
    (hRead1 _ (by omega) (by omega)).trans hI1O,
    (hRead1 _ (by omega) (by omega)).trans hI1Dp,
    (hRead1 _ (by omega) (by omega)).trans (hI1D.trans hMktLen),
    hI2L, hI2O, hI2Dp, hI2D.trans hOracLen⟩
  exact (hI2Mem x (hNotHi _ _ (by omega) x hx)).trans ((hI1Mem x (hNotHi _ _ (by omega) x hx)).trans
    ((hM2Mem x (hNotHi _ _ (by omega) x hx)).trans (hM1Mem x (hNotHi _ _ (by omega) x hx))))

private theorem crankPostWriteMeta_preserves_before
    {buf : UInt64} {adp mkt oracAuthPda percProg : AccountView} {sI2 s' : SvmState}
    (hBufLo : buf.toNat + 280 ≤ STACK_MEM_HI.toNat)
    (hI2L1 : sI2.readU64 (buf + 72 + 8) = mkt + ABI.accLamportsOffset)
    (hI2O1 : sI2.readU64 (buf + 72 + 32) = mkt + ABI.accOwnerOffset)
    (hI2Dp1 : sI2.readU64 (buf + 72 + 24) = mkt.dataPtr)
    (hI2NW1 : mkt.toNat + 88 + (sI2.readU64 (buf + 72 + 16)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hI2L2 : sI2.readU64 (buf + 72 + 56 + 8) = oracAuthPda + ABI.accLamportsOffset)
    (hI2O2 : sI2.readU64 (buf + 72 + 56 + 32) = oracAuthPda + ABI.accOwnerOffset)
    (hI2Dp2 : sI2.readU64 (buf + 72 + 56 + 24) = oracAuthPda.dataPtr)
    (hI2NW2 : oracAuthPda.toNat + 88 + (sI2.readU64 (buf + 72 + 56 + 16)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (h : (do
        CPI.writeInstruction buf percProg.keyPtr (buf + 40) 2 (buf + 184) 18
        let bump ← loadU8 (AccountView.dataPtr adp) OracleAdapter.AdpOff.pdaBump
        let signersArr ← OracleAdapter.writeOracPdaSeeds (buf + 208) adp.keyPtr bump
        let rc ← sysInvokeSignedC buf (buf + 72) 2 signersArr 1
        SolanaM.require (rc == 0) rc) sI2 = .ok () s') :
    ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat < mkt.toNat → a.toNat < oracAuthPda.toNat →
      s'.mem a = sI2.mem a := by
  have hHi64 : STACK_MEM_HI.toNat + 280 < 2 ^ 64 := by decide
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h208 : (208 : UInt64).toNat = 208 := rfl
  have hInfos1 : (buf + 72).toNat = buf.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hInfos2 : (buf + 72 + 56).toNat = buf.toNat + 128 := by
    have := u64_add_toNat_noWrap (a := buf + 72) (b := 56) (by omega); omega
  have hSbuf : (buf + 208).toNat = buf.toNat + 208 := u64_add_toNat_noWrap (by omega)
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sIx, hIx, h⟩
  have ⟨_, _, _, _, _, _, _, _, _, hIxMem⟩ := writeInstruction_ok_spec buf percProg.keyPtr (buf + 40) 2 (buf + 184) 18 sI2 sIx (by omega) hIx
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at h; rcases h with ⟨bump, _, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨signersArr, sPre, hSeeds, h⟩
  have ⟨_, _, hSeedsMem⟩ := writeOracPdaSeeds_ok_spec (by omega) hSeeds
  rw [do_bind_ok_iff] at h; rcases h with ⟨rc, sPost, hSys, hReq⟩
  rcases (require_ok_iff ..).mp hReq with ⟨hRcB, hs'⟩; subst hs'
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hReadInfos : ∀ p : UInt64, (buf + 72).toNat ≤ p.toNat → p.toNat + 8 ≤ (buf + 72).toNat + 107 →
      sPre.readU64 p = sI2.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      have hx1 : ¬ inSpanNat (buf + 208) 72 x := fun hin => by unfold inSpanNat at hin; omega
      have hx2 : ¬ inSpanNat buf 40 x := fun hin => by unfold inSpanNat at hin; omega
      exact (hSeedsMem x hx1).trans (hIxMem x hx2)
  have hi1_8  := u64_add_toNat_noWrap (a := buf + 72) (b := 8)  (by omega)
  have hi1_16 := u64_add_toNat_noWrap (a := buf + 72) (b := 16) (by omega)
  have hi1_24 := u64_add_toNat_noWrap (a := buf + 72) (b := 24) (by omega)
  have hi1_32 := u64_add_toNat_noWrap (a := buf + 72) (b := 32) (by omega)
  have hi2_8  := u64_add_toNat_noWrap (a := buf + 72 + 56) (b := 8)  (by omega)
  have hi2_16 := u64_add_toNat_noWrap (a := buf + 72 + 56) (b := 16) (by omega)
  have hi2_24 := u64_add_toNat_noWrap (a := buf + 72 + 56) (b := 24) (by omega)
  have hi2_32 := u64_add_toNat_noWrap (a := buf + 72 + 56) (b := 32) (by omega)
  have hP1L : sPre.readU64 (buf + 72 + 8) = mkt + ABI.accLamportsOffset :=
    (hReadInfos _ (by omega) (by omega)).trans hI2L1
  have hP1O : sPre.readU64 (buf + 72 + 32) = mkt + ABI.accOwnerOffset :=
    (hReadInfos _ (by omega) (by omega)).trans hI2O1
  have hP1Dp : sPre.readU64 (buf + 72 + 24) = mkt.dataPtr :=
    (hReadInfos _ (by omega) (by omega)).trans hI2Dp1
  have hP1D : sPre.readU64 (buf + 72 + 16) = sI2.readU64 (buf + 72 + 16) :=
    hReadInfos _ (by omega) (by omega)
  have hP2L : sPre.readU64 (buf + 72 + 56 + 8) = oracAuthPda + ABI.accLamportsOffset :=
    (hReadInfos _ (by omega) (by omega)).trans hI2L2
  have hP2O : sPre.readU64 (buf + 72 + 56 + 32) = oracAuthPda + ABI.accOwnerOffset :=
    (hReadInfos _ (by omega) (by omega)).trans hI2O2
  have hP2Dp : sPre.readU64 (buf + 72 + 56 + 24) = oracAuthPda.dataPtr :=
    (hReadInfos _ (by omega) (by omega)).trans hI2Dp2
  have hP2D : sPre.readU64 (buf + 72 + 56 + 16) = sI2.readU64 (buf + 72 + 56 + 16) :=
    hReadInfos _ (by omega) (by omega)
  have hPostPre := crankSysInvoke_preserves_before hBufLo
    hP1L hP1O hP1Dp (by rw [hP1D]; exact hI2NW1)
    hP2L hP2O hP2Dp (by rw [hP2D]; exact hI2NW2) hSys
  intro a haLo haMkt haOrac
  have hx1 : ¬ inSpanNat (buf + 208) 72 a := fun hin => by unfold inSpanNat at hin; omega
  have hx2 : ¬ inSpanNat buf 40 a := fun hin => by unfold inSpanNat at hin; omega
  exact (hPostPre a haLo haMkt haOrac).trans ((hSeedsMem a hx1).trans (hIxMem a hx2))

private theorem crankCpiTail_preserves_before_mkt
    {adp mkt oracAuthPda percProg : AccountView} {newP fundE6 : UInt64} {fundSign : UInt8}
    {s s' : SvmState}
    (hSp : 280 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMktLo : STACK_MEM_HI.toNat ≤ mkt.toNat)
    (hOracLo : STACK_MEM_HI.toNat ≤ oracAuthPda.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hOracNW : oracAuthPda.toNat + 88 + (s.readU64 (oracAuthPda + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (h : OracleAdapter.invokeOracleUpdate adp mkt oracAuthPda percProg newP fundSign fundE6 s = .ok () s') :
    ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat < mkt.toNat → a.toNat < oracAuthPda.toNat →
      s'.mem a = s.mem a := by
  unfold OracleAdapter.invokeOracleUpdate at h
  rw [do_bind_ok_iff] at h; rcases h with ⟨buf, sB, hB, h⟩
  unfold stackAlloc rawStackAlloc at hB
  injection hB with hBufEq0 hSBEq
  have h280 : ((280 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 280 := by decide
  have hBufEq : buf.toNat = s.stackSp.toNat - 280 := by
    rw [← hBufEq0, h280]; exact u64_sub_toNat_noWrap (by change 280 ≤ s.stackSp.toNat; omega)
  have hSBMem : sB.mem = s.mem := by rw [← hSBEq]
  have hBufLo : buf.toNat + 280 ≤ STACK_MEM_HI.toNat := by omega
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat + 280 < 2 ^ 64 := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h184 : (184 : UInt64).toNat = 184 := rfl
  have hData : (buf + 184).toNat = buf.toNat + 184 := u64_add_toNat_noWrap (by omega)
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sD0, hD0, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sD1, hD1, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sD2, hD2, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sD3, hD3, h⟩
  have hDataSeq : (do
      storeU8 (buf + 184) 0 IxOp.updateOracle
      storeU64 (buf + 184) 1 newP
      storeU8 (buf + 184) 9 fundSign
      storeU64 (buf + 184) 10 fundE6) sB = .ok () sD3 := by
    rw [do_bind_ok_iff]; refine ⟨(), sD0, hD0, ?_⟩
    rw [do_bind_ok_iff]; refine ⟨(), sD1, hD1, ?_⟩
    rw [do_bind_ok_iff]; refine ⟨(), sD2, hD2, hD3⟩
  have ⟨_, hD3Out⟩ := writeCrankIxData_frame (by omega) hDataSeq
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sM1, hM1, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sM2, hM2, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sI1, hI1, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, sI2, hI2, h⟩
  have hMetaInfoSeq : (do
      CPI.writeMeta (buf + 40) mkt 1 0
      CPI.writeMeta (buf + 40 + 16) oracAuthPda 0 1
      CPI.writeAccountInfo (buf + 72) mkt
      CPI.writeAccountInfo (buf + 72 + 56) oracAuthPda) sD3 = .ok () sI2 := by
    rw [do_bind_ok_iff]; refine ⟨(), sM1, hM1, ?_⟩
    rw [do_bind_ok_iff]; refine ⟨(), sM2, hM2, ?_⟩
    rw [do_bind_ok_iff]; refine ⟨(), sI1, hI1, hI2⟩
  have ⟨_, hI2Out, hI2L1, hI2O1, hI2Dp1, hI2D1, hI2L2, hI2O2, hI2Dp2, hI2D2⟩ :=
    writeCpiMetaAndInfo_spec hBufLo hMktLo hOracLo (by omega) (by omega) hMetaInfoSeq
  have hD3MktLen : sD3.readU64 (mkt + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) := by
    have hMN := u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataLenOffset) (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx; exact (hD3Out x (by omega)).trans (congrFun hSBMem x)
  have hD3OracLen : sD3.readU64 (oracAuthPda + ABI.accDataLenOffset) = s.readU64 (oracAuthPda + ABI.accDataLenOffset) := by
    have hON := u64_add_toNat_noWrap (a := oracAuthPda) (b := ABI.accDataLenOffset) (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx; exact (hD3Out x (by omega)).trans (congrFun hSBMem x)
  have hPostI2 := crankPostWriteMeta_preserves_before hBufLo hI2L1 hI2O1 hI2Dp1
    (by rw [hI2D1, hD3MktLen]; exact hMktNW) hI2L2 hI2O2 hI2Dp2 (by rw [hI2D2, hD3OracLen]; exact hOracNW) h
  intro a haLo haMkt haOrac
  exact (hPostI2 a haLo haMkt haOrac).trans ((hI2Out a (by omega)).trans ((hD3Out a (by omega)).trans (congrFun hSBMem a)))

/-- **T5I (`oracleAdapter_crank_preserves_immutable_config`)**:
    Directly on compiled `OracleAdapter.handleCrank` across ALL feed formats (`Custom`,
    `PythV2`, `Chainlink`, `Switchboard`), single-leg or 2-leg ratio, EWMA or pass-through:
    The crank may write `AdpOff.ewmaPrice` and the hybrid publication history. All configuration bytes
    — including `magic`, `pdaBump`, `feedType`, `quoteFeedType`, `flags`, `percProg` (`dex`),
    `market`, `feedAccount`, `maxFeedAge`, `maxConfBps`, `fundingBpsPerStep`, `feedOwner`
    (Pyth Receiver), `feedId`, `quoteFeed`, `quoteFeedOwner`, `quoteFeedId`, `ewmaAlphaBps`,
    and `ewmaMaxDevBps` — is bit-for-bit PRESERVED across the entire crank & CPI! -/
theorem oracleAdapter_crank_preserves_immutable_config {input : Ptr} {s s' : SvmState}
    (hSpLo : 400 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : OracleAdapter.handleCrank input s = .ok () s') :
    ∃ (n : UInt64) (adp mkt feed oracAuthPda percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
      AccountView.nextCursor adp s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok feed s ∧
      AccountView.nextCursor feed s = .ok oracAuthPda s ∧
      AccountView.nextCursor oracAuthPda s = .ok percProg s ∧
      (ACC_MEM_LO.toNat ≤ adp.toNat →
       adp.toNat + OracleAdapter.AdpOff.hybridSize.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 →
       mkt.toNat + MktOff.size.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 →
       feed.toNat + (s.readU64 (feed + ABI.accDataLenOffset)).toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 →
       oracAuthPda.toNat + 88 + (s.readU64 (oracAuthPda + ABI.accDataLenOffset)).toNat +
         MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 →
       let aData := AccountView.dataPtr adp
       (∀ off : UInt64, off.toNat < OracleAdapter.AdpOff.size.toNat →
         (off.toNat < OracleAdapter.AdpOff.ewmaPrice.toNat ∨
          OracleAdapter.AdpOff.ewmaPrice.toNat + 8 ≤ off.toNat) →
         s'.mem (aData + off) = s.mem (aData + off)) ∧
       s'.readU32 (aData + OracleAdapter.AdpOff.magic)             = s.readU32 (aData + OracleAdapter.AdpOff.magic) ∧
       s'.readU8  (aData + OracleAdapter.AdpOff.pdaBump)           = s.readU8  (aData + OracleAdapter.AdpOff.pdaBump) ∧
       s'.readU8  (aData + OracleAdapter.AdpOff.feedType)          = s.readU8  (aData + OracleAdapter.AdpOff.feedType) ∧
       s'.readU8  (aData + OracleAdapter.AdpOff.quoteFeedType)     = s.readU8  (aData + OracleAdapter.AdpOff.quoteFeedType) ∧
       s'.readU8  (aData + OracleAdapter.AdpOff.flags)             = s.readU8  (aData + OracleAdapter.AdpOff.flags) ∧
       readPubkey s' (aData + OracleAdapter.AdpOff.percProg)       = readPubkey s (aData + OracleAdapter.AdpOff.percProg) ∧
       readPubkey s' (aData + OracleAdapter.AdpOff.market)         = readPubkey s (aData + OracleAdapter.AdpOff.market) ∧
       readPubkey s' (aData + OracleAdapter.AdpOff.feedAccount)    = readPubkey s (aData + OracleAdapter.AdpOff.feedAccount) ∧
       s'.readU64 (aData + OracleAdapter.AdpOff.maxFeedAge)        = s.readU64 (aData + OracleAdapter.AdpOff.maxFeedAge) ∧
       s'.readU64 (aData + OracleAdapter.AdpOff.maxConfBps)        = s.readU64 (aData + OracleAdapter.AdpOff.maxConfBps) ∧
       s'.readU64 (aData + OracleAdapter.AdpOff.fundingBpsPerStep) = s.readU64 (aData + OracleAdapter.AdpOff.fundingBpsPerStep) ∧
       readPubkey s' (aData + OracleAdapter.AdpOff.feedOwner)      = readPubkey s (aData + OracleAdapter.AdpOff.feedOwner) ∧
       readPubkey s' (aData + OracleAdapter.AdpOff.feedId)         = readPubkey s (aData + OracleAdapter.AdpOff.feedId) ∧
       readPubkey s' (aData + OracleAdapter.AdpOff.quoteFeed)      = readPubkey s (aData + OracleAdapter.AdpOff.quoteFeed) ∧
       readPubkey s' (aData + OracleAdapter.AdpOff.quoteFeedOwner) = readPubkey s (aData + OracleAdapter.AdpOff.quoteFeedOwner) ∧
       readPubkey s' (aData + OracleAdapter.AdpOff.quoteFeedId)    = readPubkey s (aData + OracleAdapter.AdpOff.quoteFeedId) ∧
       s'.readU64 (aData + OracleAdapter.AdpOff.ewmaAlphaBps)      = s.readU64 (aData + OracleAdapter.AdpOff.ewmaAlphaBps) ∧
       s'.readU64 (aData + OracleAdapter.AdpOff.ewmaMaxDevBps)     = s.readU64 (aData + OracleAdapter.AdpOff.ewmaMaxDevBps)) := by
  unfold OracleAdapter.handleCrank AccountView.dataLen at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h; rcases h with ⟨⟨n, adp, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor adp)] at k; rcases k with ⟨mkt, h2, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor mkt)] at k; rcases k with ⟨feed, h3, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor feed)] at k; rcases k with ⟨oracAuthPda, h4, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor oracAuthPda)] at k; rcases k with ⟨percProg, h5, k⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU8 _)] at k; rcases k with ⟨dupAdp, hDupAdp, k⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU8 _)] at k; rcases k with ⟨dupMkt, hDupMkt, k⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU8 _)] at k; rcases k with ⟨dupFeed, hDupFeed, k⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU8 _)] at k; rcases k with ⟨dupOrac, hDupOrac, k⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU8 _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hDupAll, k⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU64 _)] at k; rcases k with ⟨adpLen, hAdpLen, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hAdpLenB, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨⟨curSlot, curTs⟩, sClk, hClk, k⟩
  have ⟨_, hStClk, hFrClk, _, _, _, _⟩ := getClockSlotAndTs_ok_spec (by omega) hSpHi hClk
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨maxAge, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨maxConfBps, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨feedType, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨flags, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨alphaBps, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨prevEwma, _, k⟩
  rw [do_bind_pure_ok_iff (pureM_parseOracleFeed _ _ _ _ _ _ _ _ _ _)] at k
  rcases k with ⟨⟨rawBaseP, baseC⟩, _, k⟩
  obtain ⟨baseConfOk, sConf, hStConf, hFrConf, k⟩ :=
    crankBaseConf_frame (s := sClk) (by have := hStClk.1; omega) (by have := hStClk.2; omega) k
  refine ⟨n, adp, mkt, feed, oracAuthPda, percProg, ix, progId, h0, h2, h3, h4, h5,
    fun hAdpLo hAdpNW hMktNW hFeedNW hOracNW => ?_⟩
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h312 : OracleAdapter.AdpOff.size.toNat = 312 := rfl
  have h328 : OracleAdapter.AdpOff.hybridSize.toNat = 328 := rfl
  have h464 : MktOff.size.toNat = 464 := by decide
  have hRAdd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hMaxInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h296 : OracleAdapter.AdpOff.ewmaPrice.toNat = 296 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  rw [do_bind_pure_ok_iff (PureM.cond _
    (fun _ => prepareHybridBase_pure _ _ _ _ _ _ _ _)
    (fun _ => PureM.pure _))] at k
  rcases k with ⟨newBaseId, _, k⟩
  obtain ⟨baseP, sBase, hStBase, hMemBase, k⟩ :=
    crankBaseP_frame (s := sConf) (by have := hStClk.1; have := hStConf.1; omega)
      (by have := hStClk.2; have := hStConf.2; omega) (by omega) k
  obtain ⟨feedPrice, sQuote, hStQuote, hFrQuote, k⟩ :=
    crankQuoteP_frame (s := sBase) (by have := hStClk.1; have := hStConf.1; have := hStBase.1; omega)
      (by have := hStClk.2; have := hStConf.2; have := hStBase.2; omega) k
  rw [do_bind_pure_ok_iff (PureM.pubkeyEq _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.rawLoadU64 _)] at k; rcases k with ⟨mktLen, hMktLen, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMktLenB, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU32 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oldP, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨lastSlot, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiL, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiS, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rL, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rS, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rawMaxMove, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨mktFundCfg, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rawFundBps, _, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨⟨newP, fundSign, fundE6⟩, sStep, hStep, k⟩
  have ⟨hStStep, hFrStep⟩ := computeCrankStep_stack_frame
    (by have := hStClk.1; have := hStConf.1; have := hStBase.1; have := hStQuote.1; omega)
    (by have := hStClk.2; have := hStConf.2; have := hStBase.2; have := hStQuote.2; omega) hStep
  have hDupAdpEq := (do_rawReadU8_ok hDupAdp).1
  have hDupMktEq := (do_rawReadU8_ok hDupMkt).1
  have hDupFeedEq := (do_rawReadU8_ok hDupFeed).1
  have hDupOracEq := (do_rawReadU8_ok hDupOrac).1
  simp only [Bool.and_eq_true, beq_iff_eq] at hDupAll
  have hAdpNonDup : s.readU8 adp = ABI.nonDupMarker := by rw [← hDupAdpEq]; exact hDupAll.1.1.1.1
  have hMktNonDup : s.readU8 mkt = ABI.nonDupMarker := by rw [← hDupMktEq]; exact hDupAll.1.1.1.2
  have hFeedNonDup : s.readU8 feed = ABI.nonDupMarker := by rw [← hDupFeedEq]; exact hDupAll.1.1.2
  have hOracNonDup : s.readU8 oracAuthPda = ABI.nonDupMarker := by rw [← hDupOracEq]; exact hDupAll.1.2
  have hAdpSize : OracleAdapter.validAdapterSize (s.readU64 (adp + ABI.accDataLenOffset)) = true := by
    rw [← (do_rawReadU64_ok hAdpLen).1]
    exact hAdpLenB
  have hMktOff : adp.toNat + 10648 ≤ mkt.toNat := by
    unfold AccountView.nextCursor rawLoadU8 at h2
    simp only [Bind.bind, SolanaM.bind, hAdpNonDup, beq_self_eq_true, ↓reduceIte,
      rawLoadU64, Pure.pure, SolanaM.pure] at h2
    injection h2 with hMktEq _
    simp only [OracleAdapter.validAdapterSize, Bool.or_eq_true, beq_iff_eq] at hAdpSize
    rcases hAdpSize with hLen | hLen <;> rw [hLen] at hMktEq
    · have hStr : ((OracleAdapter.AdpOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10648 := by decide
      rw [← hMktEq, u64_add_toNat_noWrap (by omega), hStr]
      exact Nat.le_refl _
    · have hStr : ((OracleAdapter.AdpOff.hybridSize + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10664 := by decide
      rw [← hMktEq, u64_add_toNat_noWrap (by omega), hStr]
      omega
  have hMktLenStep : sQuote.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size := by
    rw [← (do_rawReadU64_ok hMktLen).1]; exact beq_iff_eq.mp hMktLenB
  have hMktLenS : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size := by
    have hMLo : STACK_MEM_HI.toNat ≤ (mkt + ABI.accDataLenOffset).toNat := by
      have := u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataLenOffset) (by omega); omega
    have hMNW : (mkt + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
      have := u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataLenOffset) (by omega); omega
    have hDpAdp : (AccountView.dataPtr adp).toNat = adp.toNat + 88 := by
      change (adp + 88).toNat = adp.toNat + 88; exact u64_add_toNat_noWrap (by omega)
    have hEwAdp : (AccountView.dataPtr adp + OracleAdapter.AdpOff.ewmaPrice).toNat = adp.toNat + 88 + 296 := by
      have := u64_add_toNat_noWrap (a := AccountView.dataPtr adp) (b := OracleAdapter.AdpOff.ewmaPrice) (by omega); omega
    have hNotIn : ∀ x : UInt64, inSpan (mkt + ABI.accDataLenOffset) 8 x →
        ¬ inSpan (AccountView.dataPtr adp + OracleAdapter.AdpOff.ewmaPrice) 8 x := fun x hx1 hx2 => by
      have := u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataLenOffset) (by omega)
      unfold inSpan at hx1 hx2; omega
    have hAccLo : ∀ x : UInt64, inSpan (mkt + ABI.accDataLenOffset) 8 x → ACC_MEM_LO.toNat ≤ x.toNat := fun x hx => by
      have := u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataLenOffset) (by omega)
      unfold inSpan at hx; omega
    have hEq1 : sQuote.readU64 (mkt + ABI.accDataLenOffset) = sBase.readU64 (mkt + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_eq_outside hMNW hFrQuote (fun x hx => by unfold inSpan at hx; omega)
    have hEq2 : sBase.readU64 (mkt + ABI.accDataLenOffset) = sConf.readU64 (mkt + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange hMNW fun x hx => hMemBase x (hAccLo x hx) (hNotIn x hx)
    have hEq3 : sConf.readU64 (mkt + ABI.accDataLenOffset) = sClk.readU64 (mkt + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_eq_outside hMNW hFrConf (fun x hx => by unfold inSpan at hx; omega)
    have hEq4 : sClk.readU64 (mkt + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_eq_outside hMNW hFrClk (fun x hx => by unfold inSpan at hx; omega)
    rw [← hEq4, ← hEq3, ← hEq2, ← hEq1, hMktLenStep]
  have hFeedOff : feed.toNat = mkt.toNat + 10800 := by
    unfold AccountView.nextCursor rawLoadU8 at h3
    simp only [Bind.bind, SolanaM.bind, hMktNonDup, beq_self_eq_true, ↓reduceIte,
      rawLoadU64, Pure.pure, SolanaM.pure, hMktLenS] at h3
    injection h3 with hFeedEq _
    have hStr : ((MktOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10800 := by decide
    rw [← hFeedEq, u64_add_toNat_noWrap (by omega), hStr]
  have hOracGeFeed : feed.toNat ≤ oracAuthPda.toNat := by
    unfold AccountView.nextCursor rawLoadU8 at h4
    simp only [Bind.bind, SolanaM.bind, hFeedNonDup, beq_self_eq_true, ↓reduceIte,
      rawLoadU64, Pure.pure, SolanaM.pure] at h4
    injection h4 with hOracEq _
    have hLenNW : (s.readU64 (feed + ABI.accDataLenOffset)).toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by omega
    have hAddS : (s.readU64 (feed + ABI.accDataLenOffset) + ABI.accStrideRoundAdd).toNat =
        (s.readU64 (feed + ABI.accDataLenOffset)).toNat + ABI.accStrideRoundAdd.toNat :=
      u64_add_toNat_noWrap hLenNW
    have hMaskLe : ((s.readU64 (feed + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat ≤
        (s.readU64 (feed + ABI.accDataLenOffset)).toNat + ABI.accStrideRoundAdd.toNat := by
      rw [UInt64.toNat_and, hAddS]; exact Nat.and_le_left
    rw [← hOracEq, u64_add_toNat_noWrap (by omega)]; omega
  have hDpAdp : (AccountView.dataPtr adp).toNat = adp.toNat + 88 := by
    change (adp + 88).toNat = adp.toNat + 88; exact u64_add_toNat_noWrap (by omega)
  have hEwAdp : (AccountView.dataPtr adp + OracleAdapter.AdpOff.ewmaPrice).toNat = adp.toNat + 88 + 296 := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr adp) (b := OracleAdapter.AdpOff.ewmaPrice) (by omega); omega
  have hStepMemAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr adp + OracleAdapter.AdpOff.ewmaPrice) 8 x →
      sStep.mem x = s.mem x := fun x hx hNotIn =>
    (hFrStep x (by omega)).trans ((hFrQuote x (by omega)).trans
      ((hMemBase x hx hNotIn).trans ((hFrConf x (by omega)).trans (hFrClk x (by omega)))))
  have hMktLenStep2 : sStep.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size := by
    have hMNW : (mkt + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
      have := u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataLenOffset) (by omega); omega
    have hEq := readU64_eq_of_mem_eq_outside hMNW hFrStep (fun x hx => by
      have := u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataLenOffset) (by omega)
      unfold inSpan at hx; omega)
    rw [hEq, hMktLenStep]
  have hOracLenStep : sStep.readU64 (oracAuthPda + ABI.accDataLenOffset) =
      s.readU64 (oracAuthPda + ABI.accDataLenOffset) := by
    have hON := u64_add_toNat_noWrap (a := oracAuthPda) (b := ABI.accDataLenOffset) (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => hStepMemAcc x (by
      unfold inSpan at hx; omega) (fun hx2 => by
      unfold inSpan at hx hx2; omega)
  obtain ⟨_, sCpi, hCpi, hCommit⟩ := (do_bind_ok_iff ..).mp k
  have hTailPres := crankCpiTail_preserves_before_mkt
    (by have := hStClk.1; have := hStConf.1; have := hStBase.1; have := hStQuote.1; have := hStStep.1; omega)
    (by have := hStClk.2; have := hStConf.2; have := hStBase.2; have := hStQuote.2; have := hStStep.2; omega)
    (by omega) (by omega)
    (by rw [hMktLenStep2]; omega)
    (by rw [hOracLenStep]; exact hOracNW)
    hCpi
  have hMemAll : ∀ off : UInt64, off.toNat < OracleAdapter.AdpOff.size.toNat →
      (off.toNat < OracleAdapter.AdpOff.ewmaPrice.toNat ∨
       OracleAdapter.AdpOff.ewmaPrice.toNat + 8 ≤ off.toNat) →
      s'.mem (AccountView.dataPtr adp + off) = s.mem (AccountView.dataPtr adp + off) := by
    intro off hoff hDisj
    have hPt : (AccountView.dataPtr adp + off).toNat = adp.toNat + 88 + off.toNat := by
      have := u64_add_toNat_noWrap (a := AccountView.dataPtr adp) (b := off) (by omega); omega
    have hNotIn : ¬ inSpan (AccountView.dataPtr adp + OracleAdapter.AdpOff.ewmaPrice) 8 (AccountView.dataPtr adp + off) := by
      intro hin; unfold inSpan at hin; omega
    have hCommitFrame := commitBasePublication_preserves_config hCommit (by omega) hoff
    exact hCommitFrame.trans ((hTailPres (AccountView.dataPtr adp + off) (by omega) (by omega) (by omega)).trans
      (hStepMemAcc (AccountView.dataPtr adp + off) (by omega) hNotIn))
  have hSpanEq : ∀ (off : UInt64) (len : Nat), off.toNat + len ≤ OracleAdapter.AdpOff.size.toNat →
      (off.toNat + len ≤ 296 ∨ 304 ≤ off.toNat) →
      ∀ x : UInt64, inSpan (AccountView.dataPtr adp + off) (UInt64.ofNat len) x → s'.mem x = s.mem x := by
    intro off len hf hd x hx
    have hPt : (AccountView.dataPtr adp + off).toNat = adp.toNat + 88 + off.toNat := by
      have := u64_add_toNat_noWrap (a := AccountView.dataPtr adp) (b := off) (by omega); omega
    have hLenN : (UInt64.ofNat len).toNat = len := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold inSpan at hx; rw [hLenN] at hx
    let d : UInt64 := x - AccountView.dataPtr adp
    have hdN : d.toNat = x.toNat - (AccountView.dataPtr adp).toNat :=
      u64_sub_toNat_noWrap (by omega)
    have hxEq : AccountView.dataPtr adp + d = x := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by omega), hdN]; omega
    rw [← hxEq]
    exact hMemAll d (by omega) (by omega)
  have hRd8 : ∀ off : UInt64, off.toNat + 1 ≤ OracleAdapter.AdpOff.size.toNat →
      (off.toNat + 1 ≤ 296 ∨ 304 ≤ off.toNat) →
      s'.readU8 (AccountView.dataPtr adp + off) = s.readU8 (AccountView.dataPtr adp + off) := fun off hf hd =>
    hMemAll off (by omega) (by omega)
  have hRd32 : ∀ off : UInt64, off.toNat + 4 ≤ OracleAdapter.AdpOff.size.toNat →
      (off.toNat + 4 ≤ 296 ∨ 304 ≤ off.toNat) →
      s'.readU32 (AccountView.dataPtr adp + off) = s.readU32 (AccountView.dataPtr adp + off) := fun off hf hd => by
    have hPt : (AccountView.dataPtr adp + off).toNat + 4 ≤ 2 ^ 64 := by
      have := u64_add_toNat_noWrap (a := AccountView.dataPtr adp) (b := off) (by omega); omega
    exact readU32_eq_of_memEqRange hPt (hSpanEq off 4 hf hd)
  have hRd64 : ∀ off : UInt64, off.toNat + 8 ≤ OracleAdapter.AdpOff.size.toNat →
      (off.toNat + 8 ≤ 296 ∨ 304 ≤ off.toNat) →
      s'.readU64 (AccountView.dataPtr adp + off) = s.readU64 (AccountView.dataPtr adp + off) := fun off hf hd => by
    have hPt : (AccountView.dataPtr adp + off).toNat + 8 ≤ 2 ^ 64 := by
      have := u64_add_toNat_noWrap (a := AccountView.dataPtr adp) (b := off) (by omega); omega
    exact readU64_eq_of_memEqRange hPt (hSpanEq off 8 hf hd)
  have hRdPk : ∀ off : UInt64, off.toNat + 32 ≤ OracleAdapter.AdpOff.size.toNat →
      (off.toNat + 32 ≤ 296 ∨ 304 ≤ off.toNat) →
      readPubkey s' (AccountView.dataPtr adp + off) = readPubkey s (AccountView.dataPtr adp + off) := fun off hf hd => by
    have hPt : (AccountView.dataPtr adp + off).toNat + 32 ≤ 2 ^ 64 := by
      have := u64_add_toNat_noWrap (a := AccountView.dataPtr adp) (b := off) (by omega); omega
    exact readPubkey_eq_of_memEqRange hPt (hSpanEq off 32 hf hd)
  exact ⟨hMemAll,
    hRd32 _ (by decide) (by decide),
    hRd8  _ (by decide) (by decide),
    hRd8  _ (by decide) (by decide),
    hRd8  _ (by decide) (by decide),
    hRd8  _ (by decide) (by decide),
    hRdPk _ (by decide) (by decide),
    hRdPk _ (by decide) (by decide),
    hRdPk _ (by decide) (by decide),
    hRd64 _ (by decide) (by decide),
    hRd64 _ (by decide) (by decide),
    hRd64 _ (by decide) (by decide),
    hRdPk _ (by decide) (by decide),
    hRdPk _ (by decide) (by decide),
    hRdPk _ (by decide) (by decide),
    hRdPk _ (by decide) (by decide),
    hRdPk _ (by decide) (by decide),
    hRd64 _ (by decide) (by decide),
    hRd64 _ (by decide) (by decide)⟩

/-! ===========================================================================
    SECTION 3: P3 — COMPILED ORACLE SPEED LIMIT & SURVIVAL-SLOT THEOREMS
    =========================================================================== -/

/-- **P3 PART 1 (`p3_compiled_handleUpdateOracle_speed_limit`)**:
    Directly on compiled v2 `Program.handleUpdateOracle` (`MktOff.size = 360`):
    EVERY succeeding oracle update strictly advances `lastOracleSlot < curSlot`, writes
    `0 < newPrice ≤ MAX_PRICE` and `lastOracleSlot' = curSlot`, and whenever the market has
    any open/dead position (`oiLong > 0 ∨ oiShort > 0 ∨ rawBasisLong > 0 ∨ rawBasisShort > 0`)
    enforces the exact paced speed limit:
      - `natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN`,
      - `dt = 1` consecutive-slot half-step `effMaxMove = maxMoveBps >>> 1` (for `maxMoveBps > 1`)! -/
theorem p3_compiled_handleUpdateOracle_speed_limit {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
        let mData := AccountView.dataPtr mkt
        let oldPrice := s.readU64 (mData + MktOff.markPrice)
        let newPrice := s'.readU64 (mData + MktOff.markPrice)
        let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
        let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
        let effMaxMove := if s.slot == lastSlot + 1 && maxMoveBps > 1 then maxMoveBps >>> 1 else maxMoveBps
        lastSlot.toNat < s.slot.toNat ∧
        0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
        ((0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
          natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat ∧
          natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * maxMoveBps.toNat) / BPS_DEN.toNat ∧
          (s.slot.toNat = lastSlot.toNat + 1 → 1 < maxMoveBps.toNat →
            natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * (maxMoveBps.toNat / 2)) / BPS_DEN.toNat))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, _, _, h0, hSig, _, _, _, hAuth, _, hMkt⟩ :=
    handleUpdateOracle_core_spec hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, h0, hSig, hAuth, fun hmHi hmNW => ?_⟩
  obtain ⟨hSl, hPos, hMax, hMp', hLs', _, hLoaded⟩ := hMkt hmHi hmNW
  dsimp only at hSl hPos hMax hMp' hLs' hLoaded ⊢
  rw [hMp']
  exact ⟨hSl, hPos, hMax, hLs', fun hNE =>
    let ⟨h1, h2, h3, _⟩ := hLoaded hNE
    ⟨h1, h2, h3⟩⟩

/-- **P3 PART 2 (`p3_compiled_oracle_clamp_and_survival_slots`)**:
    1-slot and `k`-slot survival corollaries from IM above MM under
    `p3_compiled_handleUpdateOracle_speed_limit`:
      1. 1-slot mark-to-market loss is bounded by `ceilDiv (notional₀ * effMaxMove) BPS_DEN`,
      2. Starting at or above IM (`mmBps + effMaxMove ≤ imBps`), 1 clamped step ALWAYS stays
         above MM (`(notional₀ * mmBps) / BPS_DEN + loss ≤ equity₀`, and on drops
         `(notional₁ * mmBps) / BPS_DEN + loss ≤ equity₀`),
      3. Across `k` clamped steps (`∀ t, |P(t+1) - P(t)| ≤ P(t) * stepBps / BPS_DEN`), price
         obeys exact upward & downward compounding bounds AND survives above MM whenever
         `mmBps + kMoveBps ≤ imBps`! -/
theorem p3_compiled_oracle_clamp_and_survival_slots
    (effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ : Nat)
    (hClamp : natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN.toNat)
    (hBuf : mmBps + effMaxMove ≤ imBps)
    (hIm : ceilDiv (ceilDiv (effQty * oldPrice) POS_SCALE.toNat * imBps) BPS_DEN.toNat ≤ equity₀) :
    let notional₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    let diff := natAbsDiff newPrice oldPrice
    let loss := ceilDiv (effQty * diff) POS_SCALE.toNat
    loss ≤ ceilDiv (effQty * ((oldPrice * effMaxMove) / BPS_DEN.toNat)) POS_SCALE.toNat ∧
    loss ≤ ceilDiv (notional₀ * effMaxMove) BPS_DEN.toNat ∧
    (notional₀ * mmBps) / BPS_DEN.toNat + loss ≤ equity₀ ∧
    (newPrice ≤ oldPrice →
      (ceilDiv (effQty * newPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat + loss ≤ equity₀) ∧
    (∀ (P : Nat → Nat) (stepBps k kMoveBps : Nat),
      P 0 = oldPrice →
      (∀ t, natAbsDiff (P (t + 1)) (P t) ≤ (P t * stepBps) / BPS_DEN.toNat) →
      P k * BPS_DEN.toNat ^ k ≤ P 0 * (BPS_DEN.toNat + stepBps) ^ k ∧
      P 0 * (BPS_DEN.toNat - stepBps) ^ k ≤ P k * BPS_DEN.toNat ^ k ∧
      (natAbsDiff (P k) (P 0) * BPS_DEN.toNat ≤ P 0 * kMoveBps →
       mmBps + kMoveBps ≤ imBps →
       (notional₀ * mmBps) / BPS_DEN.toNat +
         ceilDiv (effQty * natAbsDiff (P k) (P 0)) POS_SCALE.toNat ≤ equity₀)) := by
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hScalePos : 0 < POS_SCALE.toNat := by decide
  have hLossOfRatio : ∀ {Δ moveBps : Nat},
      Δ * BPS_DEN.toNat ≤ oldPrice * moveBps →
      ceilDiv (effQty * Δ) POS_SCALE.toNat ≤
        ceilDiv (ceilDiv (effQty * oldPrice) POS_SCALE.toNat * moveBps) BPS_DEN.toNat := by
    intro Δ moveBps hRat
    apply ceilDiv_le_of_le_mul hScalePos
    refine Nat.le_of_mul_le_mul_right ?_ hBpsPos
    let not₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    calc effQty * Δ * BPS_DEN.toNat
        = effQty * (Δ * BPS_DEN.toNat) := Nat.mul_assoc _ _ _
      _ ≤ effQty * (oldPrice * moveBps) := Nat.mul_le_mul_left effQty hRat
      _ = (effQty * oldPrice) * moveBps := (Nat.mul_assoc _ _ _).symm
      _ ≤ (not₀ * POS_SCALE.toNat) * moveBps := Nat.mul_le_mul_right _ (ceilDiv_mul_ge _ _ hScalePos)
      _ = (not₀ * moveBps) * POS_SCALE.toNat := Nat.mul_right_comm _ _ _
      _ ≤ (ceilDiv (not₀ * moveBps) BPS_DEN.toNat * BPS_DEN.toNat) * POS_SCALE.toNat :=
            Nat.mul_le_mul_right _ (ceilDiv_mul_ge _ _ hBpsPos)
      _ = ceilDiv (not₀ * moveBps) BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat :=
            Nat.mul_right_comm _ _ _
  have hRat1 : natAbsDiff newPrice oldPrice * BPS_DEN.toNat ≤ oldPrice * effMaxMove :=
    Nat.le_trans (Nat.mul_le_mul_right _ hClamp) (Nat.div_mul_le_self _ _)
  have hL1 := MathSpecs.ceilDiv_mono (d := POS_SCALE.toNat) (Nat.mul_le_mul_left effQty hClamp)
  have hL2 := hLossOfRatio hRat1
  have hSurv1 : (ceilDiv (effQty * oldPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat +
      ceilDiv (effQty * natAbsDiff newPrice oldPrice) POS_SCALE.toNat ≤ equity₀ := by
    let not₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    calc (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (effQty * natAbsDiff newPrice oldPrice) POS_SCALE.toNat
        ≤ (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (not₀ * effMaxMove) BPS_DEN.toNat :=
            Nat.add_le_add_left hL2 _
      _ ≤ ceilDiv (not₀ * mmBps + not₀ * effMaxMove) BPS_DEN.toNat := floor_add_ceilDiv_le hBpsPos
      _ = ceilDiv (not₀ * (mmBps + effMaxMove)) BPS_DEN.toNat := by rw [Nat.mul_add]
      _ ≤ ceilDiv (not₀ * imBps) BPS_DEN.toNat := MathSpecs.ceilDiv_mono (Nat.mul_le_mul_left _ hBuf)
      _ ≤ equity₀ := hIm
  refine ⟨hL1, hL2, hSurv1, fun hDrop =>
    Nat.le_trans
      (Nat.add_le_add_right
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ (MathSpecs.ceilDiv_mono (Nat.mul_le_mul_left _ hDrop)))) _)
      hSurv1,
    fun P stepBps k kMoveBps hP0 hSteps => ?_⟩
  have hUp : ∀ t, P (t + 1) * BPS_DEN.toNat ≤ P t * (BPS_DEN.toNat + stepBps) := fun t => by
    have hMul := Nat.le_trans (Nat.mul_le_mul_right _ (hSteps t))
      (Nat.div_mul_le_self (P t * stepBps) BPS_DEN.toNat)
    have hAdd : P (t + 1) ≤ P t + natAbsDiff (P (t + 1)) (P t) := (natAbsDiff_add_le (P (t + 1)) (P t)).1
    have hM := Nat.mul_le_mul_right BPS_DEN.toNat hAdd
    rw [Nat.add_mul] at hM; rw [Nat.mul_add]; omega
  have hDn : ∀ t, P t * (BPS_DEN.toNat - stepBps) ≤ P (t + 1) * BPS_DEN.toNat := fun t => by
    have hMul := Nat.le_trans (Nat.mul_le_mul_right _ (hSteps t))
      (Nat.div_mul_le_self (P t * stepBps) BPS_DEN.toNat)
    have hAdd : P t ≤ P (t + 1) + natAbsDiff (P (t + 1)) (P t) := (natAbsDiff_add_le (P (t + 1)) (P t)).2
    have hM := Nat.mul_le_mul_right BPS_DEN.toNat hAdd
    rw [Nat.add_mul] at hM; rw [Nat.mul_sub]; omega
  refine ⟨oracle_clamp_up_compound P stepBps hUp k,
          oracle_clamp_down_compound P stepBps hDn k, fun hKMove hKBuf => ?_⟩
  rw [hP0] at hKMove
  have hLK := hLossOfRatio hKMove
  let not₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
  calc (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (effQty * natAbsDiff (P k) (P 0)) POS_SCALE.toNat
      ≤ (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (not₀ * kMoveBps) BPS_DEN.toNat :=
          Nat.add_le_add_left (by rwa [hP0]) _
    _ ≤ ceilDiv (not₀ * mmBps + not₀ * kMoveBps) BPS_DEN.toNat := floor_add_ceilDiv_le hBpsPos
    _ = ceilDiv (not₀ * (mmBps + kMoveBps)) BPS_DEN.toNat := by rw [Nat.mul_add]
    _ ≤ ceilDiv (not₀ * imBps) BPS_DEN.toNat := MathSpecs.ceilDiv_mono (Nat.mul_le_mul_left _ hKBuf)
    _ ≤ equity₀ := hIm

/-! ===========================================================================
    SECTION 4: EXACT DIRECTIONAL `k`-ACCUMULATOR & EXTERNAL FUNDING SAFETY SPEC
    =========================================================================== -/

/-- Exact winning-side `k`-accumulator step (`⌊adl * (d * K_SCALE) / ADL_ONE⌋`), matching
    `let deltaK ← checkedMul64 delta K_SCALE; Math.mulDiv64 adl deltaK ADL_ONE` in `Program.applySidePay`. -/
def oracleWinDelta (adl d : Nat) : Nat :=
  mulDivNat adl (d * K_SCALE.toNat) ADL_ONE.toNat

/-- Exact losing-side `k`-accumulator step (`if r = 0 then d * K_SCALE else ⌈oi * (d * K_SCALE) / r⌉`), matching
    `let deltaK ← checkedMul64 delta K_SCALE; if r == 0 then pure deltaK else Math.mulDiv64Ceil oi deltaK r` in `Program.applySidePay`. -/
def oracleLoseDelta (oi r d : Nat) : Nat :=
  if r = 0 then d * K_SCALE.toNat else ceilDiv (oi * (d * K_SCALE.toNat)) r

theorem oracleWinDelta_zero (adl : Nat) : oracleWinDelta adl 0 = 0 := by
  unfold oracleWinDelta mulDivNat; simp

theorem oracleLoseDelta_zero (oi r : Nat) : oracleLoseDelta oi r 0 = 0 := by
  unfold oracleLoseDelta ceilDiv MathSpecs.ceilDiv
  split
  · simp
  · next hr =>
    have hrPos : 0 < r := Nat.pos_of_ne_zero hr
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)

theorem oracleLoseDelta_pos {oi r d : Nat} (hd : 0 < d) (hSide : r = 0 ∨ 0 < oi) :
    1 ≤ oracleLoseDelta oi r d := by
  unfold oracleLoseDelta ceilDiv MathSpecs.ceilDiv
  have hkPos : 0 < K_SCALE.toNat := by decide
  have hdkPos : 0 < d * K_SCALE.toNat := Nat.mul_pos hd hkPos
  split
  · omega
  · next hr =>
    have hrPos : 0 < r := Nat.pos_of_ne_zero hr
    have hoiPos : 0 < oi := by rcases hSide with h0 | hp; exact absurd h0 hr; exact hp
    have hProdPos : 1 ≤ oi * (d * K_SCALE.toNat) := Nat.mul_pos hoiPos hdkPos
    exact (Nat.le_div_iff_mul_le hrPos).mpr (by omega)

theorem oracleWinDelta_pos {adl d : Nat} (hGe : ADL_ONE.toNat ≤ adl * (d * K_SCALE.toNat)) :
    1 ≤ oracleWinDelta adl d := by
  unfold oracleWinDelta mulDivNat
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  exact (Nat.le_div_iff_mul_le hOnePos).mpr (by omega)

/-- Exact compiled specification of `Program.applySidePay mData winLong delta`:
    1. Stack budget `StackStep s s' 16` (at most 8 B for `mulDiv64` + 8 B for `mulDiv64Ceil`),
    2. Exact write footprint: stack (`< STACK_MEM_HI`) ∪ `mData + kLong` (8 B) ∪ `mData + kShort` (8 B),
    3. Exact non-wrapping `Nat` accumulator equations for `kLong'` and `kShort'` via
       `oracleWinDelta` and `oracleLoseDelta` (valid for all `delta`, including `delta = 0`). -/
theorem applySidePay_ok_spec (mData : Ptr) (winLong : Bool) (delta : UInt64)
    (s s' : SvmState)
    (hmHi : STACK_MEM_HI.toNat ≤ mData.toNat)
    (hmNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hSp : StackRoom s 16)
    (h : Program.applySidePay mData winLong delta s = .ok () s') :
    let adlL := s.readU64 (mData + MktOff.adlLong)
    let adlS := s.readU64 (mData + MktOff.adlShort)
    let oiL  := s.readU64 (mData + MktOff.oiLong)
    let oiS  := s.readU64 (mData + MktOff.oiShort)
    let rL   := s.readU64 (mData + MktOff.rawBasisLong)
    let rS   := s.readU64 (mData + MktOff.rawBasisShort)
    let kL   := s.readU64 (mData + MktOff.kLong)
    let kS   := s.readU64 (mData + MktOff.kShort)
    let kL'  := s'.readU64 (mData + MktOff.kLong)
    let kS'  := s'.readU64 (mData + MktOff.kShort)
    StackStep s s' 16 ∧
    memEqOutside s'.mem s.mem
      (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        inSpan (mData + MktOff.kLong) 8 x ∨ inSpan (mData + MktOff.kShort) 8 x) ∧
    kL'.toNat + (if winLong then 0 else oracleLoseDelta oiL.toNat rL.toNat delta.toNat) =
      kL.toNat + (if winLong then oracleWinDelta adlL.toNat delta.toNat else 0) ∧
    kS'.toNat + (if winLong then oracleLoseDelta oiS.toNat rS.toNat delta.toNat else 0) =
      kS.toNat + (if winLong then 0 else oracleWinDelta adlS.toNat delta.toNat) := by
  dsimp only
  unfold Program.applySidePay at h
  by_cases h0 : (delta == 0) = true
  · simp only [h0, ↓reduceIte] at h
    rcases (do_pure_ok_iff ..).mp h with ⟨_, hs'⟩; subst s'
    have hd0 : delta.toNat = 0 := by rw [beq_iff_eq.mp h0]; rfl
    refine ⟨StackStep.refl s 16, memEqOutside_refl s.mem _, ?_, ?_⟩
    · rw [hd0, oracleWinDelta_zero, oracleLoseDelta_zero]
    · rw [hd0, oracleWinDelta_zero, oracleLoseDelta_zero]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    let winKOff   := if winLong then MktOff.kLong   else MktOff.kShort
    let loseKOff  := if winLong then MktOff.kShort  else MktOff.kLong
    let winAdlOff := if winLong then MktOff.adlLong else MktOff.adlShort
    let loseOiOff := if winLong then MktOff.oiShort else MktOff.oiLong
    let loseROff  := if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨adlW, hAdlW, h⟩
    have hAdlWEq := (do_readU64_ok hAdlW).1; subst hAdlWEq
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨oiL, hOiL, h⟩
    have hOiLEq := (do_readU64_ok hOiL).1; subst hOiLEq
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at h; rcases h with ⟨rL, hRL, h⟩
    have hRLEq := (do_readU64_ok hRL).1; subst hRLEq
    rw [do_bind_ok_iff] at h; rcases h with ⟨deltaK, s0, hMulK, h⟩
    rcases (checkedMul64_ok_iff delta K_SCALE deltaK s s0).mp hMulK with ⟨_, rfl, hDkK, hs0⟩
    rw [hs0] at h
    rw [do_bind_ok_iff] at h; rcases h with ⟨dkW, s1, h1, h⟩
    have ⟨_, hDkW, _, _, hSt1, hFr1, _, _⟩ :=
      mulDiv64_full_spec _ (delta * K_SCALE) ADL_ONE dkW s s1 (hSp.mono (by omega)) h1
    rw [do_bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h⟩
    rcases (prog_addU64At_ok_iff mData winKOff dkW s1 s2).mp h2 with ⟨hAddLt, hs2⟩
    rcases do_if_val_ok h with ⟨dkL, s3, h3, h4⟩
    have hSp2 : StackRoom s2 8 := by
      have hSp1 := hSt1.room_after (need := 8) hSp
      rw [hs2]; exact ⟨hSp1.1, hSp1.2⟩
    have ⟨hDkL, hSt3, hFr3⟩ :
        dkL.toNat = oracleLoseDelta (s.readU64 (mData + loseOiOff)).toNat
          (s.readU64 (mData + loseROff)).toNat delta.toNat ∧
        StackStep s2 s3 8 ∧
        memEqOutside s3.mem s2.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
      by_cases hr0 : (s.readU64 (mData + (if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong)) == 0) = true
      · simp only [hr0, ↓reduceIte] at h3
        rcases (do_pure_ok_iff ..).mp h3 with ⟨rfl, hs3⟩; subst s3
        have hrN0 : (s.readU64 (mData + loseROff)).toNat = 0 := by rw [beq_iff_eq.mp hr0]; rfl
        exact ⟨by unfold oracleLoseDelta; simp [hrN0, hDkK], StackStep.refl s2 8, memEqOutside_refl s2.mem _⟩
      · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at h3
        have hrNe0 : (s.readU64 (mData + loseROff)).toNat ≠ 0 :=
          fun hc => hr0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp hc))
        have ⟨_, hEq, _, _, _, hStL, hFrL, _, _⟩ := mulDiv64Ceil_full_spec _ (delta * K_SCALE) _ dkL s2 s3 hSp2 h3
        exact ⟨by unfold oracleLoseDelta ceilDiv MathSpecs.ceilMulDiv at *; simp only [hrNe0, ↓reduceIte]; rw [hEq, hDkK], hStL, hFrL⟩
    rcases (prog_subU64At_ok_iff mData loseKOff dkL s3 s').mp h4 with ⟨hSubLe, hs'⟩
    have hWinFit : winKOff.toNat + 8 ≤ MktOff.size.toNat := by cases winLong <;> decide
    have hLoseFit : loseKOff.toNat + 8 ≤ MktOff.size.toNat := by cases winLong <;> decide
    have hDisjWL : ({ off := winKOff, size := 8 } : FieldSpan).disjoint { off := loseKOff, size := 8 } = true := by
      cases winLong <;> decide
    have hDisjLW : ({ off := loseKOff, size := 8 } : FieldSpan).disjoint { off := winKOff, size := 8 } = true := by
      cases winLong <;> decide
    have hWinNW : (mData + winKOff).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hLoseNW : (mData + loseKOff).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hStack : StackStep s s' 16 := by
      have h12 : StackStep s s2 8 := by rw [hs2]; exact ⟨hSt1.1, hSt1.2⟩
      have h2' : StackStep s2 s' 8 := by rw [hs']; exact ⟨hSt3.1, hSt3.2⟩
      exact h12.trans h2'
    have hFoot : memEqOutside s'.mem s.mem
        (fun x => x.toNat < STACK_MEM_HI.toNat ∨
          inSpan (mData + MktOff.kLong) 8 x ∨ inSpan (mData + MktOff.kShort) 8 x) := by
      intro x hx
      have hxStk : ¬ x.toNat < STACK_MEM_HI.toNat := fun hc => hx (Or.inl hc)
      have hxWin : ¬ inSpan (mData + winKOff) 8 x := fun hc => hx (Or.inr (by
        cases winLong
        · exact Or.inr hc
        · exact Or.inl hc))
      have hxLose : ¬ inSpan (mData + loseKOff) 8 x := fun hc => hx (Or.inr (by
        cases winLong
        · exact Or.inl hc
        · exact Or.inr hc))
      rw [hs', mem_writeU64_outside_span s3 (mData + loseKOff) x _ hLoseNW hxLose,
          hFr3 x hxStk, hs2, mem_writeU64_outside_span s1 (mData + winKOff) x _ hWinNW hxWin,
          hFr1 x hxStk]
    have hWinEq : s'.readU64 (mData + winKOff) = s.readU64 (mData + winKOff) + dkW := by
      rw [hs', readU64_writeU64_field_disj s3 mData winKOff loseKOff _ hDisjWL (by omega) (by omega),
          readU64_of_stack_frame hmHi hmNW hFr3 hWinFit,
          hs2, SvmState.readU64_writeU64_same, readU64_of_stack_frame hmHi hmNW hFr1 hWinFit]
    have hLoseEq : s'.readU64 (mData + loseKOff) = s.readU64 (mData + loseKOff) - dkL := by
      rw [hs', SvmState.readU64_writeU64_same, readU64_of_stack_frame hmHi hmNW hFr3 hLoseFit,
          hs2, readU64_writeU64_field_disj s1 mData loseKOff winKOff _ hDisjLW (by omega) (by omega),
          readU64_of_stack_frame hmHi hmNW hFr1 hLoseFit]
    have hAddLtS : (s.readU64 (mData + winKOff)).toNat + dkW.toNat < 2 ^ 64 := by
      rwa [readU64_of_stack_frame hmHi hmNW hFr1 hWinFit] at hAddLt
    have hSubLeS : dkL.toNat ≤ (s.readU64 (mData + loseKOff)).toNat := by
      rwa [readU64_of_stack_frame hmHi hmNW hFr3 hLoseFit, hs2,
           readU64_writeU64_field_disj s1 mData loseKOff winKOff _ hDisjLW (by omega) (by omega),
           readU64_of_stack_frame hmHi hmNW hFr1 hLoseFit] at hSubLe
    have hWinNat : (s'.readU64 (mData + winKOff)).toNat =
        (s.readU64 (mData + winKOff)).toNat +
          oracleWinDelta (s.readU64 (mData + winAdlOff)).toNat delta.toNat := by
      rw [hWinEq, u64_add_toNat_noWrap hAddLtS, hDkW, hDkK]; rfl
    have hLoseNat : (s'.readU64 (mData + loseKOff)).toNat +
        oracleLoseDelta (s.readU64 (mData + loseOiOff)).toNat
          (s.readU64 (mData + loseROff)).toNat delta.toNat =
        (s.readU64 (mData + loseKOff)).toNat := by
      rw [hLoseEq, u64_sub_toNat_noWrap hSubLeS, ← hDkL]; omega
    refine ⟨hStack, hFoot, ?_, ?_⟩
    · cases winLong <;> simp only [winKOff, loseKOff, winAdlOff, loseOiOff, loseROff, ↓reduceIte, Nat.add_zero] at hWinNat hLoseNat ⊢
      · exact hLoseNat
      · exact hWinNat
    · cases winLong <;> simp only [winKOff, loseKOff, winAdlOff, loseOiOff, loseROff, ↓reduceIte, Nat.add_zero] at hWinNat hLoseNat ⊢
      · exact hWinNat
      · exact hLoseNat

private theorem readU64_eq_of_applySidePay_frame {mData off : UInt64} {s s' : SvmState}
    (hmHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hmNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFr : memEqOutside s'.mem s.mem
      (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        inSpan (mData + MktOff.kLong) 8 x ∨ inSpan (mData + MktOff.kShort) 8 x))
    (hFit : off.toNat + 8 ≤ MktOff.size.toNat)
    (hDisjL : off.toNat + 8 ≤ MktOff.kLong.toNat ∨ MktOff.kLong.toNat + 8 ≤ off.toNat)
    (hDisjS : off.toNat + 8 ≤ MktOff.kShort.toNat ∨ MktOff.kShort.toNat + 8 ≤ off.toNat) :
    s'.readU64 (mData + off) = s.readU64 (mData + off) := by
  have hKLFit : MktOff.kLong.toNat + 8 ≤ MktOff.size.toNat := by decide
  have hKSFit : MktOff.kShort.toNat + 8 ≤ MktOff.size.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
  have hKL := u64_add_toNat_noWrap (a := mData) (b := MktOff.kLong) (by omega)
  have hKS := u64_add_toNat_noWrap (a := mData) (b := MktOff.kShort) (by omega)
  exact readU64_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by
    unfold inSpan at hx ⊢
    intro hc; rcases hc with hStk | hL | hS <;> omega)

/-- **Gap-1 Master Theorem (`op4_updateOracle_exact_k_direction_and_funding`)**:
    Directly on compiled v2 `Percolator.Program.handleUpdateOracle` (`Op 4`) on any non-empty
    market (`oiLong > 0 ∨ oiShort > 0 ∨ rawBasisLong > 0 ∨ rawBasisShort > 0`):
      1. **Exact directional `k`-accumulator settlement (closes sign-bug gap!):**
         - Proves exact post-state `kLong'` and `kShort'` separating price move `diff` and
           funding `effFundE6` in both `Nat` (zero overflow, zero underflow!) and signed `Int`:
             `kL' + pLossL + fLossL = kL + pGainL + fGainL`,
             `kS' + pLossS + fLossS = kS + pGainS + fGainS`.
         - When `effFundE6 = 0` and `newPrice ≥ oldPrice`:
             `kL' = kL + ⌊adlL * (newPrice - oldPrice) / ADL_ONE⌋ ≥ kL` AND
             `kS' + oracleLoseDelta oiS rS (newPrice - oldPrice) = kS` (`kS' ≤ kS`) —
             longs gain, shorts lose!
         - When `effFundE6 = 0` and `newPrice ≤ oldPrice`:
             `kL' + oracleLoseDelta oiL rL (oldPrice - newPrice) = kL` (`kL' ≤ kL`) AND
             `kS' = kS + ⌊adlS * (oldPrice - newPrice) / ADL_ONE⌋ ≥ kS` —
             shorts gain, longs lose!
         - When `effFundE6 > 0` and `newPrice = oldPrice`:
             `effFundSign = 0` ⇒ longs pay shorts (`kL' ≤ kL ∧ kS' ≥ kS`);
             `effFundSign ≠ 0` ⇒ shorts pay longs (`kS' ≤ kS ∧ kL' ≥ kL`).
      2. **External-funding budget & birth-frozen cap linkage (`fundingCfg ≠ 0`):**
         - Combined clamp `diff + effFundE6 ≤ maxAllowed` ALWAYS holds.
         - Whenever `fundingCfg ≠ 0`:
           - `effFundSign = s.readU8 (ix.ptr + 9) ≤ 1` and `effFundE6 = s.readU64 (ix.ptr + 10)`,
           - `effFundE6 ≤ maxAllowed - diff` AND `diff + effFundE6 ≤ maxAllowed`,
           - `effFundE6` is strictly bounded by the `dtCap`-scaled birth-frozen
             `maxFund8hBps` cap `⌊oldPrice * (maxFundBps * 100 * dtCap) / (POS_SCALE * SLOTS_PER_8H)⌋`
             (`= ⌊oldPrice * maxFundBps * dtCap / (BPS_DEN * SLOTS_PER_8H)⌋`),
             where `dtCap = min (curSlot - lastSlot) (SLOTS_PER_8H * 10)`.
      3. **Zero-funding enforcement when `fundingCfg = 0`:**
         - External caller-supplied `fundSign = 0 ∧ fundE6 = 0` is strictly enforced,
         - `effFundSign = 0` AND `effFundE6 = 0` unconditionally,
         - `diff ≤ maxAllowed` and `kLong'`/`kShort'` move STRICTLY by the pure clamped price delta
           (`kL' + pLossL = kL + pGainL` and `kS' + pLossS = kS + pGainS`) with ZERO funding injection! -/
theorem op4_updateOracle_exact_k_direction_and_funding {input : Ptr} {s s' : SvmState}
    (hSpLo : 104 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (newPrice : UInt64) (effFundSign : UInt8) (effFundE6 : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let oiL := s.readU64 (mData + MktOff.oiLong)
       let oiS := s.readU64 (mData + MktOff.oiShort)
       let rL  := s.readU64 (mData + MktOff.rawBasisLong)
       let rS  := s.readU64 (mData + MktOff.rawBasisShort)
       (0 < oiL.toNat ∨ 0 < oiS.toNat ∨ 0 < rL.toNat ∨ 0 < rS.toNat) →
       let oldPrice := s.readU64 (mData + MktOff.markPrice)
       let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
       let rawMaxMove := s.readU64 (mData + MktOff.maxMoveBps)
       let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
       let maxAllowed := mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat
       let diff := natAbsDiff newPrice.toNat oldPrice.toNat
       let adlL := s.readU64 (mData + MktOff.adlLong)
       let adlS := s.readU64 (mData + MktOff.adlShort)
       let kL   := s.readU64 (mData + MktOff.kLong)
       let kS   := s.readU64 (mData + MktOff.kShort)
       let kL'  := s'.readU64 (mData + MktOff.kLong)
       let kS'  := s'.readU64 (mData + MktOff.kShort)
       let fundingCfg := s.readU64 (mData + MktOff.fundingCfg)
       let extFundE6  := s.readU64 (ix.ptr + 10)
       let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
       let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
       let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
       let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
       let fGainL := if 0 < effFundE6.toNat ∧ effFundSign ≠ 0 then oracleWinDelta adlL.toNat effFundE6.toNat else 0
       let fLossL := if 0 < effFundE6.toNat ∧ effFundSign = 0 then oracleLoseDelta oiL.toNat rL.toNat effFundE6.toNat else 0
       let fGainS := if 0 < effFundE6.toNat ∧ effFundSign = 0 then oracleWinDelta adlS.toNat effFundE6.toNat else 0
       let fLossS := if 0 < effFundE6.toNat ∧ effFundSign ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat effFundE6.toNat else 0
       -- (1) Post-state price, slot, and combined clamp
       newPrice = s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
       s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
       diff + effFundE6.toNat ≤ maxAllowed ∧
       -- (2) Exact separated `kLong'` & `kShort'` equations (Nat + signed Int, zero wrap)
       kL'.toNat + pLossL + fLossL = kL.toNat + pGainL + fGainL ∧
       kS'.toNat + pLossS + fLossS = kS.toNat + pGainS + fGainS ∧
       (kL'.toNat : Int) - (kL.toNat : Int) = (pGainL : Int) - (pLossL : Int) + (fGainL : Int) - (fLossL : Int) ∧
       (kS'.toNat : Int) - (kS.toNat : Int) = (pGainS : Int) - (pLossS : Int) + (fGainS : Int) - (fLossS : Int) ∧
       -- (3) Explicit pure-price directional sign theorems (`effFundE6 = 0`)
       (effFundE6 = 0 → oldPrice.toNat ≤ newPrice.toNat →
         kL.toNat ≤ kL'.toNat ∧
         kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat (newPrice.toNat - oldPrice.toNat) ∧
         kS'.toNat ≤ kS.toNat ∧
         kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat (newPrice.toNat - oldPrice.toNat) = kS.toNat) ∧
       (effFundE6 = 0 → newPrice.toNat ≤ oldPrice.toNat →
         kL'.toNat ≤ kL.toNat ∧
         kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat (oldPrice.toNat - newPrice.toNat) = kL.toNat ∧
         kS.toNat ≤ kS'.toNat ∧
         kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat (oldPrice.toNat - newPrice.toNat)) ∧
       -- (4) Explicit pure-funding directional sign theorems (`effFundE6 > 0`, `newPrice = oldPrice`)
       (0 < effFundE6.toNat → newPrice = oldPrice →
         (effFundSign = 0 →
           kL'.toNat ≤ kL.toNat ∧
           kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat effFundE6.toNat = kL.toNat ∧
           kS.toNat ≤ kS'.toNat ∧
           kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat effFundE6.toNat) ∧
         (effFundSign ≠ 0 →
           kS'.toNat ≤ kS.toNat ∧
           kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat effFundE6.toNat = kS.toNat ∧
           kL.toNat ≤ kL'.toNat ∧
           kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat effFundE6.toNat)) ∧
       -- (5) External-funding budget & birth-frozen cap linkage when `fundingCfg ≠ 0`
       (fundingCfg ≠ 0 →
         let maxFundBps := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
         let dtCap      := min (s.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10)
         effFundSign = s.readU8 (ix.ptr + 9) ∧
         effFundE6 = extFundE6 ∧
         effFundSign.toNat ≤ 1 ∧
         effFundE6.toNat ≤ maxAllowed - diff ∧
         diff + effFundE6.toNat ≤ maxAllowed ∧
         effFundE6.toNat ≤ mulDivNat oldPrice.toNat (maxFundBps * 100 * dtCap)
           (POS_SCALE.toNat * SLOTS_PER_8H.toNat) ∧
         effFundE6.toNat ≤ (oldPrice.toNat * maxFundBps * dtCap) /
           (BPS_DEN.toNat * SLOTS_PER_8H.toNat)) ∧
        -- (6) Zero-funding enforcement when `fundingCfg = 0`
        (fundingCfg = 0 →
          extFundE6 = 0 ∧
          effFundSign = 0 ∧
          effFundE6 = 0 ∧
          diff ≤ maxAllowed ∧
          kL'.toNat + pLossL = kL.toNat + pGainL ∧
          kS'.toNat + pLossS = kS.toNat + pGainS)) := by
  unfold Program.handleUpdateOracle at h
  rw [do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts)] at h
  rcases h with ⟨⟨mkt, oracleAuth, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_requireSigner _)] at k; rcases k with ⟨_, h2, k⟩
  have hSig := ((prog_requireSigner_ok_iff ..).mp h2).1
  rw [do_bind_pure_ok_iff (pureM_prog_requireWritable _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_checkOwnedMagic _ _ _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _)] at k; rcases k with ⟨_, h7, k⟩
  have hAuthEq := ((prog_requireKeyEq_ok_iff ..).mp h7).1
  rw [do_bind_ok_iff] at k; rcases k with ⟨curSl, a1, ha1, k⟩
  have ⟨hSlotEq, _, hSpA1, hClkFrame, _⟩ :=
    do_getSlot_ok (by omega) hSpHi ((prog_getClockSlot_ok_iff_leanSVM curSl s a1).mp ha1)
  subst hSlotEq
  have hSpA1Nat : a1.stackSp.toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hSpA1]; exact u64_sub_toNat_noWrap (by omega)
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨lastSlot, ha2, k⟩; have hLsEq := (do_readU64_ok ha2).1
  rw [do_require_bind_ok] at k; rcases k with ⟨hGtB, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨newPrice, ha4, k⟩; have hNpEq := (do_readU64_ok ha4).1
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨fundSign, ha5, k⟩; have hFsEq := (do_readU8_ok ha5).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨fundE6, ha6, k⟩; have hFe6Eq := (do_readU64_ok ha6).1
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oldPrice, ha8, k⟩; have hOpEq := (do_readU64_ok ha8).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiL, ha9, k⟩; have hOiLEq := (do_readU64_ok ha9).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiS, ha10, k⟩; have hOiSEq := (do_readU64_ok ha10).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rL, ha11, k⟩; have hRLEq := (do_readU64_ok ha11).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rS, ha12, k⟩; have hRSEq := (do_readU64_ok ha12).1
  let mData := AccountView.dataPtr mkt
  let diffU := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
  have hDiffEq : diffU.toNat = natAbsDiff newPrice.toNat oldPrice.toNat := by
    dsimp only [diffU]; unfold natAbsDiff MathSpecs.natAbsDiff
    by_cases hge : newPrice ≥ oldPrice
    · have hgeN : newPrice.toNat ≥ oldPrice.toNat := UInt64.le_iff_toNat_le.mp hge
      simp only [hge, hgeN, ↓reduceIte]; exact u64_sub_toNat_noWrap hgeN
    · have hltN : ¬ newPrice.toNat ≥ oldPrice.toNat := fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
      simp only [hge, hltN, ↓reduceIte]; exact u64_sub_toNat_noWrap (by omega)
  by_cases hEmp : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
  · refine ⟨mkt, oracleAuth, ix, progId, newPrice, 0, 0, h0, hSig, hAuthEq,
      fun hmHi hmNW _ _ hNonEmp => ?_⟩
    have hmHi' : STACK_MEM_HI.toNat ≤ mData.toNat := hmHi
    have hmNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hmNW
    have hReadOutside : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        a1.readU64 (mData + off) = s.readU64 (mData + off) := fun off hfit => by
      have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
      exact readU64_eq_of_mem_eq_outside (by omega) hClkFrame (fun x hx => by unfold inSpan at hx; omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
    rcases hEmp with ⟨⟨⟨hE1, hE2⟩, hE3⟩, hE4⟩
    have h0L : (s.readU64 (mData + MktOff.oiLong)).toNat = 0 := by
      rw [← hReadOutside _ (by decide), ← hOiLEq, hE1]; rfl
    have h0S : (s.readU64 (mData + MktOff.oiShort)).toNat = 0 := by
      rw [← hReadOutside _ (by decide), ← hOiSEq, hE2]; rfl
    have h0RL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 := by
      rw [← hReadOutside _ (by decide), ← hRLEq, hE3]; rfl
    have h0RS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0 := by
      rw [← hReadOutside _ (by decide), ← hRSEq, hE4]; rfl
    dsimp only [mData] at h0L h0S h0RL h0RS
    rcases hNonEmp with h | h | h | h <;> omega
  · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at k
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rawMaxMove, ht1, k⟩
    have hMmEq := (do_readU64_ok ht1).1
    let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
    rw [do_bind_ok_iff] at k; rcases k with ⟨maxAllowedU, aM, haM, k⟩
    have hRoomA1 : StackRoom a1 64 := ⟨by omega, by omega⟩
    have ⟨_, hMaEq, _, _, hStM, hMemM, _, _⟩ :=
      mulDiv64_full_spec oldPrice effMaxMove BPS_DEN maxAllowedU a1 aM (hRoomA1.mono (by omega)) haM
    have hRoomAM : StackRoom aM 56 := hStM.room_after (need := 56) hRoomA1
    have hFrameAM : memEqOutside aM.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
      memEqOutside_trans hMemM hClkFrame
    rw [do_require_bind_ok] at k; rcases k with ⟨hDiffLeMaB, k⟩
    have hDiffLeMa : diffU.toNat ≤ maxAllowedU.toNat :=
      UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDiffLeMaB)
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨fundingCfg, ht2, k⟩
    have hFcEq := (do_readU64_ok ht2).1
    -- Shared linear tail specification through final `storeU64` (via `applySidePay_ok_spec`)
    let tailAfter (efs : UInt8) (efe : UInt64) : SolanaM Unit := do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then do
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      if newPrice > oldPrice then
        Program.applySidePay mData true diffU
      else if oldPrice > newPrice then
        Program.applySidePay mData false diffU
      if efe > 0 then
        Program.applySidePay mData (efs != 0) efe
      storeU64 mData MktOff.markPrice newPrice
      storeU64 mData MktOff.lastOracleSlot s.slot
    have hTailExact : ∀ (sR : SvmState) (efs : UInt8) (efe : UInt64),
        STACK_MEM_HI.toNat ≤ mData.toNat →
        mData.toNat + MktOff.size.toNat < 2 ^ 64 →
        StackRoom sR 40 →
        sR.readU64 (mData + MktOff.oiLong) = oiL →
        sR.readU64 (mData + MktOff.oiShort) = oiS →
        sR.readU64 (mData + MktOff.rawBasisLong) = rL →
        sR.readU64 (mData + MktOff.rawBasisShort) = rS →
        tailAfter efs efe sR = .ok () s' →
        let adlL := sR.readU64 (mData + MktOff.adlLong)
        let adlS := sR.readU64 (mData + MktOff.adlShort)
        let kL   := sR.readU64 (mData + MktOff.kLong)
        let kS   := sR.readU64 (mData + MktOff.kShort)
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
        let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
        let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
        let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
        let fGainL := if 0 < efe.toNat ∧ efs ≠ 0 then oracleWinDelta adlL.toNat efe.toNat else 0
        let fLossL := if 0 < efe.toNat ∧ efs = 0 then oracleLoseDelta oiL.toNat rL.toNat efe.toNat else 0
        let fGainS := if 0 < efe.toNat ∧ efs = 0 then oracleWinDelta adlS.toNat efe.toNat else 0
        let fLossS := if 0 < efe.toNat ∧ efs ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat efe.toNat else 0
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
        (s'.readU64 (mData + MktOff.kLong)).toNat + pLossL + fLossL = kL.toNat + pGainL + fGainL ∧
        (s'.readU64 (mData + MktOff.kShort)).toNat + pLossS + fLossS = kS.toNat + pGainS + fGainS := by
      intro sR efs efe hmHi hmNW hSpR hOiLR hOiSR hRLR hRSR hT
      have hFit : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          mData.toNat + off.toNat + 8 ≤ 2 ^ 64 := fun off hfit => by omega
      -- Step 1: optional notional cap check (`sR → sB`)
      dsimp only [tailAfter] at hT
      have ⟨sB, hSpB, hEqB, hT⟩ : ∃ sB, StackRoom sB 32 ∧
          (∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
            sB.readU64 (mData + off) = sR.readU64 (mData + off)) ∧
          (do if newPrice > oldPrice then Program.applySidePay mData true diffU
              else if oldPrice > newPrice then Program.applySidePay mData false diffU
              if efe > 0 then Program.applySidePay mData (efs != 0) efe
              storeU64 mData MktOff.markPrice newPrice
              storeU64 mData MktOff.lastOracleSlot s.slot) sB = .ok () s' := by
        by_cases hMo : (if oiL > oiS then oiL else oiS) > 0
        · simp only [hMo, ↓reduceIte] at hT
          rw [do_bind_ok_iff] at hT; rcases hT with ⟨curNot, sB, h1, hT⟩
          have ⟨_, _, _, _, _, hSt1, hFr1, _, _⟩ :=
            mulDiv64Ceil_full_spec _ newPrice POS_SCALE curNot sR sB (hSpR.mono (by omega)) h1
          rw [do_require_bind_ok] at hT; rcases hT with ⟨_, hT⟩
          exact ⟨sB, hSt1.room_after (need := 32) hSpR,
            fun _ hf => readU64_of_stack_frame hmHi hmNW hFr1 hf, hT⟩
        · simp only [hMo, ↓reduceIte] at hT
          exact ⟨sR, hSpR.mono (by omega), fun _ _ => rfl, hT⟩
      -- Step 2: price-move `applySidePay` (`sB → s1`)
      rcases do_if2_unit_ok hT with ⟨s1, hPriceStep, hT⟩
      have ⟨hSp1, hEq1, hKL1, hKS1⟩ : StackRoom s1 16 ∧
          (∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
            (off.toNat + 8 ≤ MktOff.kLong.toNat ∨ MktOff.kLong.toNat + 8 ≤ off.toNat) →
            (off.toNat + 8 ≤ MktOff.kShort.toNat ∨ MktOff.kShort.toNat + 8 ≤ off.toNat) →
            s1.readU64 (mData + off) = sB.readU64 (mData + off)) ∧
          (s1.readU64 (mData + MktOff.kLong)).toNat +
            (if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) =
            (sR.readU64 (mData + MktOff.kLong)).toNat +
              (if oldPrice.toNat < newPrice.toNat then oracleWinDelta (sR.readU64 (mData + MktOff.adlLong)).toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) ∧
          (s1.readU64 (mData + MktOff.kShort)).toNat +
            (if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) =
            (sR.readU64 (mData + MktOff.kShort)).toNat +
              (if newPrice.toNat < oldPrice.toNat then oracleWinDelta (sR.readU64 (mData + MktOff.adlShort)).toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) := by
        rcases hPriceStep with ⟨hUp, hPay⟩ | ⟨hNotUp, hDn, hPay⟩ | ⟨hNotUp, hNotDn, rfl⟩
        · have hUpN : oldPrice.toNat < newPrice.toNat := UInt64.lt_iff_toNat_lt.mp hUp
          have hNotDnN : ¬ newPrice.toNat < oldPrice.toNat := by omega
          obtain ⟨hSt1, hFr1, hL, hS⟩ :=
            applySidePay_ok_spec mData true diffU sB s1 hmHi hmNW (hSpB.mono (by omega)) hPay
          simp only [↓reduceIte, Nat.add_zero] at hL hS
          rw [hEqB MktOff.kLong (by decide), hEqB MktOff.adlLong (by decide), hDiffEq] at hL
          rw [hEqB MktOff.kShort (by decide), hEqB MktOff.oiShort (by decide),
              hEqB MktOff.rawBasisShort (by decide), hOiSR, hRSR, hDiffEq] at hS
          simp only [hUpN, hNotDnN, ↓reduceIte, Nat.add_zero]
          exact ⟨hSt1.room_after (need := 16) hSpB,
            fun _ hf dl ds => readU64_eq_of_applySidePay_frame hmHi hmNW hFr1 hf dl ds, hL, hS⟩
        · have hDnN : newPrice.toNat < oldPrice.toNat := UInt64.lt_iff_toNat_lt.mp hDn
          have hNotUpN : ¬ oldPrice.toNat < newPrice.toNat := by omega
          obtain ⟨hSt1, hFr1, hL, hS⟩ :=
            applySidePay_ok_spec mData false diffU sB s1 hmHi hmNW (hSpB.mono (by omega)) hPay
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hL hS
          rw [hEqB MktOff.kLong (by decide), hEqB MktOff.oiLong (by decide),
              hEqB MktOff.rawBasisLong (by decide), hOiLR, hRLR, hDiffEq] at hL
          rw [hEqB MktOff.kShort (by decide), hEqB MktOff.adlShort (by decide), hDiffEq] at hS
          simp only [hNotUpN, hDnN, ↓reduceIte, Nat.add_zero]
          exact ⟨hSt1.room_after (need := 16) hSpB,
            fun _ hf dl ds => readU64_eq_of_applySidePay_frame hmHi hmNW hFr1 hf dl ds, hL, hS⟩
        · have hNotUpN : ¬ oldPrice.toNat < newPrice.toNat := fun hlt => hNotUp (UInt64.lt_iff_toNat_lt.mpr hlt)
          have hNotDnN : ¬ newPrice.toNat < oldPrice.toNat := fun hlt => hNotDn (UInt64.lt_iff_toNat_lt.mpr hlt)
          simp only [hNotUpN, hNotDnN, ↓reduceIte, Nat.add_zero]
          exact ⟨hSpB.mono (by omega), fun _ _ _ _ => trivial,
            by rw [hEqB MktOff.kLong (by decide)],
            by rw [hEqB MktOff.kShort (by decide)]⟩
      -- Step 3: funding `applySidePay` (`s1 → s2`)
      rcases do_if_unit_ok hT with ⟨s2, hFundStep, hFin⟩
      have ⟨hKL2, hKS2⟩ :
          (s2.readU64 (mData + MktOff.kLong)).toNat +
            (if 0 < efe.toNat ∧ efs = 0 then oracleLoseDelta oiL.toNat rL.toNat efe.toNat else 0) =
            (s1.readU64 (mData + MktOff.kLong)).toNat +
              (if 0 < efe.toNat ∧ efs ≠ 0 then oracleWinDelta (sR.readU64 (mData + MktOff.adlLong)).toNat efe.toNat else 0) ∧
          (s2.readU64 (mData + MktOff.kShort)).toNat +
            (if 0 < efe.toNat ∧ efs ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat efe.toNat else 0) =
            (s1.readU64 (mData + MktOff.kShort)).toNat +
              (if 0 < efe.toNat ∧ efs = 0 then oracleWinDelta (sR.readU64 (mData + MktOff.adlShort)).toNat efe.toNat else 0) := by
        rcases hFundStep with ⟨he, hPay⟩ | ⟨hne, rfl⟩
        · have hePos : 0 < efe.toNat := UInt64.lt_iff_toNat_lt.mp he
          obtain ⟨_, _, hL, hS⟩ :=
            applySidePay_ok_spec mData (efs != 0) efe s1 s2 hmHi hmNW hSp1 hPay
          rw [(hEq1 MktOff.adlLong (by decide) (by decide) (by decide)).trans (hEqB MktOff.adlLong (by decide)),
              (hEq1 MktOff.oiLong (by decide) (by decide) (by decide)).trans ((hEqB MktOff.oiLong (by decide)).trans hOiLR),
              (hEq1 MktOff.rawBasisLong (by decide) (by decide) (by decide)).trans ((hEqB MktOff.rawBasisLong (by decide)).trans hRLR)] at hL
          rw [(hEq1 MktOff.adlShort (by decide) (by decide) (by decide)).trans (hEqB MktOff.adlShort (by decide)),
              (hEq1 MktOff.oiShort (by decide) (by decide) (by decide)).trans ((hEqB MktOff.oiShort (by decide)).trans hOiSR),
              (hEq1 MktOff.rawBasisShort (by decide) (by decide) (by decide)).trans ((hEqB MktOff.rawBasisShort (by decide)).trans hRSR)] at hS
          by_cases hfs : efs = 0
          · have hb : (efs != 0) = false := bne_eq_false_iff_eq.mpr hfs
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hL hS
            have hA : (0 < efe.toNat ∧ efs ≠ 0) = False := eq_false fun hc => hc.2 hfs
            have hB : (0 < efe.toNat ∧ efs = 0) = True := eq_true ⟨hePos, hfs⟩
            simp only [hA, hB, ↓reduceIte, Nat.add_zero]
            exact ⟨hL, hS⟩
          · have hb : (efs != 0) = true := bne_iff_ne.mpr hfs
            simp only [hb, ↓reduceIte, Nat.add_zero] at hL hS
            have hA : (0 < efe.toNat ∧ efs ≠ 0) = True := eq_true ⟨hePos, hfs⟩
            have hB : (0 < efe.toNat ∧ efs = 0) = False := eq_false fun hc => hfs hc.2
            simp only [hA, hB, ↓reduceIte, Nat.add_zero]
            exact ⟨hL, hS⟩
        · have he0 : ¬ (0 < efe.toNat) := fun hlt => hne (UInt64.lt_iff_toNat_lt.mpr hlt)
          simp only [he0, false_and, ↓reduceIte, Nat.add_zero]
          exact ⟨trivial, trivial⟩
      -- Step 4: final `markPrice`, `lastOracleSlot` (`s2 → s'`)
      simp only [do_bind_ok_iff, storeU64_ok_iff] at hFin
      rcases hFin with ⟨_, sG, hsG, hs'⟩
      have hKeepFin : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := off, size := 8 } : FieldSpan).disjoint { off := MktOff.lastOracleSlot, size := 8 } = true →
          ({ off := off, size := 8 } : FieldSpan).disjoint { off := MktOff.markPrice, size := 8 } = true →
          s'.readU64 (mData + off) = s2.readU64 (mData + off) := fun off hf d1 d2 => by
        rw [hs', readU64_writeU64_field_disj sG mData off MktOff.lastOracleSlot s.slot d1 (hFit _ hf) (hFit _ (by decide)),
            hsG, readU64_writeU64_field_disj s2 mData off MktOff.markPrice newPrice d2 (hFit _ hf) (hFit _ (by decide))]
      dsimp only
      refine ⟨by rw [hs', readU64_writeU64_field_disj sG mData MktOff.markPrice MktOff.lastOracleSlot s.slot
                      (by decide) (hFit _ (by decide)) (hFit _ (by decide)), hsG, SvmState.readU64_writeU64_same],
              by rw [hs', SvmState.readU64_writeU64_same], ?_, ?_⟩
      · rw [hKeepFin MktOff.kLong (by decide) (by decide) (by decide)]; omega
      · rw [hKeepFin MktOff.kShort (by decide) (by decide) (by decide)]; omega
    -- Helper to derive the directional corollaries from the exact Nat equations
    have hDirOfEq : ∀ (kL kS kL' kS' adlL adlS : UInt64) (efs : UInt8) (efe : UInt64),
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
        let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
        let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
        let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
        let fGainL := if 0 < efe.toNat ∧ efs ≠ 0 then oracleWinDelta adlL.toNat efe.toNat else 0
        let fLossL := if 0 < efe.toNat ∧ efs = 0 then oracleLoseDelta oiL.toNat rL.toNat efe.toNat else 0
        let fGainS := if 0 < efe.toNat ∧ efs = 0 then oracleWinDelta adlS.toNat efe.toNat else 0
        let fLossS := if 0 < efe.toNat ∧ efs ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat efe.toNat else 0
        kL'.toNat + pLossL + fLossL = kL.toNat + pGainL + fGainL →
        kS'.toNat + pLossS + fLossS = kS.toNat + pGainS + fGainS →
        ((kL'.toNat : Int) - (kL.toNat : Int) = (pGainL : Int) - (pLossL : Int) + (fGainL : Int) - (fLossL : Int)) ∧
        ((kS'.toNat : Int) - (kS.toNat : Int) = (pGainS : Int) - (pLossS : Int) + (fGainS : Int) - (fLossS : Int)) ∧
        (efe = 0 → oldPrice.toNat ≤ newPrice.toNat →
          kL.toNat ≤ kL'.toNat ∧
          kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat (newPrice.toNat - oldPrice.toNat) ∧
          kS'.toNat ≤ kS.toNat ∧
          kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat (newPrice.toNat - oldPrice.toNat) = kS.toNat) ∧
        (efe = 0 → newPrice.toNat ≤ oldPrice.toNat →
          kL'.toNat ≤ kL.toNat ∧
          kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat (oldPrice.toNat - newPrice.toNat) = kL.toNat ∧
          kS.toNat ≤ kS'.toNat ∧
          kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat (oldPrice.toNat - newPrice.toNat)) ∧
        (0 < efe.toNat → newPrice = oldPrice →
          (efs = 0 →
            kL'.toNat ≤ kL.toNat ∧
            kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat efe.toNat = kL.toNat ∧
            kS.toNat ≤ kS'.toNat ∧
            kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat efe.toNat) ∧
          (efs ≠ 0 →
            kS'.toNat ≤ kS.toNat ∧
            kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat efe.toNat = kS.toNat ∧
            kL.toNat ≤ kL'.toNat ∧
            kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat efe.toNat)) := by
      intro kL kS kL' kS' adlL adlS efs efe
      dsimp only
      intro hEqL hEqS
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro he0 hUp
        have heN0 : ¬ (0 < efe.toNat) := by rw [he0]; decide
        have hNotDn : ¬ newPrice.toNat < oldPrice.toNat := by omega
        simp only [heN0, false_and, hNotDn, ↓reduceIte, Nat.add_zero] at hEqL hEqS
        have hDiffUp : natAbsDiff newPrice.toNat oldPrice.toNat = newPrice.toNat - oldPrice.toNat := by
          unfold natAbsDiff MathSpecs.natAbsDiff; simp [hUp]
        by_cases hSt : oldPrice.toNat < newPrice.toNat
        · simp only [hSt, ↓reduceIte, hDiffUp] at hEqL hEqS
          exact ⟨by omega, hEqL, by omega, hEqS⟩
        · have hEqP : newPrice.toNat - oldPrice.toNat = 0 := by omega
          simp only [hSt, ↓reduceIte, Nat.add_zero] at hEqL hEqS
          rw [hEqP, oracleWinDelta_zero, oracleLoseDelta_zero]
          exact ⟨by omega, by omega, by omega, by omega⟩
      · intro he0 hDn
        have heN0 : ¬ (0 < efe.toNat) := by rw [he0]; decide
        have hNotUp : ¬ oldPrice.toNat < newPrice.toNat := by omega
        simp only [heN0, false_and, hNotUp, ↓reduceIte, Nat.add_zero] at hEqL hEqS
        have hDiffDn : natAbsDiff newPrice.toNat oldPrice.toNat = oldPrice.toNat - newPrice.toNat := by
          unfold natAbsDiff MathSpecs.natAbsDiff
          by_cases hge : newPrice.toNat ≥ oldPrice.toNat
          · simp only [hge, ↓reduceIte]; omega
          · simp only [hge, ↓reduceIte]
        by_cases hSt : newPrice.toNat < oldPrice.toNat
        · simp only [hSt, ↓reduceIte, hDiffDn] at hEqL hEqS
          exact ⟨by omega, hEqL, by omega, hEqS⟩
        · have hEqP : oldPrice.toNat - newPrice.toNat = 0 := by omega
          simp only [hSt, ↓reduceIte, Nat.add_zero] at hEqL hEqS
          rw [hEqP, oracleWinDelta_zero, oracleLoseDelta_zero]
          exact ⟨by omega, by omega, by omega, by omega⟩
      · intro hePos hEqP
        have hNu : ¬ oldPrice.toNat < newPrice.toNat := by rw [hEqP]; omega
        have hNd : ¬ newPrice.toNat < oldPrice.toNat := by rw [hEqP]; omega
        simp only [hNu, hNd, ↓reduceIte, Nat.add_zero] at hEqL hEqS
        refine ⟨fun hfs0 => ?_, fun hfsNe => ?_⟩
        · have hA : (0 < efe.toNat ∧ efs ≠ 0) = False := eq_false fun hc => hc.2 hfs0
          have hB : (0 < efe.toNat ∧ efs = 0) = True := eq_true ⟨hePos, hfs0⟩
          simp only [hA, hB, ↓reduceIte, Nat.add_zero] at hEqL hEqS
          exact ⟨by omega, hEqL, by omega, hEqS⟩
        · have hA : (0 < efe.toNat ∧ efs ≠ 0) = True := eq_true ⟨hePos, hfsNe⟩
          have hB : (0 < efe.toNat ∧ efs = 0) = False := eq_false fun hc => hfsNe hc.2
          simp only [hA, hB, ↓reduceIte, Nat.add_zero] at hEqL hEqS
          exact ⟨by omega, hEqS, by omega, hEqL⟩
    -- Shared initial-state field readbacks for both `fundingCfg` branches
    have hInitReads :
        STACK_MEM_HI.toNat ≤ mData.toNat → mData.toNat + MktOff.size.toNat < 2 ^ 64 →
        STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
        newPrice   = s.readU64 (ix.ptr + 1) ∧
        fundSign   = s.readU8  (ix.ptr + 9) ∧
        fundE6     = s.readU64 (ix.ptr + 10) ∧
        lastSlot   = s.readU64 (mData + MktOff.lastOracleSlot) ∧
        oldPrice   = s.readU64 (mData + MktOff.markPrice) ∧
        oiL        = s.readU64 (mData + MktOff.oiLong) ∧
        oiS        = s.readU64 (mData + MktOff.oiShort) ∧
        rL         = s.readU64 (mData + MktOff.rawBasisLong) ∧
        rS         = s.readU64 (mData + MktOff.rawBasisShort) ∧
        rawMaxMove = s.readU64 (mData + MktOff.maxMoveBps) ∧
        fundingCfg = s.readU64 (mData + MktOff.fundingCfg) := fun hmHi hmNW hixHi hixNW =>
      ⟨hNpEq.trans (readU64_of_stack_frame (size := 18) hixHi hixNW hClkFrame (by decide)),
       hFsEq.trans (readU8_of_stack_frame  (size := 18) hixHi hixNW hClkFrame (by decide)),
       hFe6Eq.trans (readU64_of_stack_frame (size := 18) hixHi hixNW hClkFrame (by decide)),
       hLsEq.trans (readU64_of_stack_frame hmHi hmNW hClkFrame (by decide)),
       hOpEq.trans (readU64_of_stack_frame hmHi hmNW hClkFrame (by decide)),
       hOiLEq.trans (readU64_of_stack_frame hmHi hmNW hClkFrame (by decide)),
       hOiSEq.trans (readU64_of_stack_frame hmHi hmNW hClkFrame (by decide)),
       hRLEq.trans (readU64_of_stack_frame hmHi hmNW hClkFrame (by decide)),
       hRSEq.trans (readU64_of_stack_frame hmHi hmNW hClkFrame (by decide)),
       hMmEq.trans (readU64_of_stack_frame hmHi hmNW hClkFrame (by decide)),
       hFcEq.trans (readU64_of_stack_frame hmHi hmNW hFrameAM (by decide))⟩
    -- Now branch on `fundingCfg == 0`
    by_cases hFc0 : (fundingCfg == 0) = true
    · simp only [hFc0, ↓reduceIte] at k
      rw [do_require_bind_ok] at k; rcases k with ⟨hExtZ, k⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hExtZ
      rcases hExtZ with ⟨hFs0, hFe0⟩
      have k0 := k
      rw [hFs0, hFe0] at k0
      refine ⟨mkt, oracleAuth, ix, progId, newPrice, 0, 0, h0, hSig, hAuthEq,
        fun hmHi hmNW hixHi hixNW _ => ?_⟩
      obtain ⟨hNpS, _, hFe6S, hLsS, hOpS, hOiLS, hOiSS, hRLS, hRSS, hMmS, hFcS⟩ :=
        hInitReads hmHi hmNW hixHi hixNW
      have hTail := hTailExact aM 0 0 hmHi hmNW (hRoomAM.mono (by omega))
        ((readU64_of_stack_frame hmHi hmNW hFrameAM (by decide)).trans hOiLS.symm)
        ((readU64_of_stack_frame hmHi hmNW hFrameAM (by decide)).trans hOiSS.symm)
        ((readU64_of_stack_frame hmHi hmNW hFrameAM (by decide)).trans hRLS.symm)
        ((readU64_of_stack_frame hmHi hmNW hFrameAM (by decide)).trans hRSS.symm) k0
      dsimp only at hTail
      rw [readU64_of_stack_frame (off := MktOff.adlLong) hmHi hmNW hFrameAM (by decide),
          readU64_of_stack_frame (off := MktOff.adlShort) hmHi hmNW hFrameAM (by decide),
          readU64_of_stack_frame (off := MktOff.kLong) hmHi hmNW hFrameAM (by decide),
          readU64_of_stack_frame (off := MktOff.kShort) hmHi hmNW hFrameAM (by decide)] at hTail
      obtain ⟨hMp', hLs', hEqL, hEqS⟩ := hTail
      have hMaNat : maxAllowedU.toNat = mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := hMaEq
      have hDiffBound : natAbsDiff newPrice.toNat oldPrice.toNat ≤
          mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := by
        rw [← hDiffEq, ← hMaNat]; exact hDiffLeMa
      have hComb : natAbsDiff newPrice.toNat oldPrice.toNat + (0 : UInt64).toNat ≤
          mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := by
        simpa using hDiffBound
      have hDir := hDirOfEq
        (s.readU64 (mData + MktOff.kLong)) (s.readU64 (mData + MktOff.kShort))
        (s'.readU64 (mData + MktOff.kLong)) (s'.readU64 (mData + MktOff.kShort))
        (s.readU64 (mData + MktOff.adlLong)) (s.readU64 (mData + MktOff.adlShort))
        0 0 hEqL hEqS
      have hEqLPure : (s'.readU64 (mData + MktOff.kLong)).toNat +
          (if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) =
          (s.readU64 (mData + MktOff.kLong)).toNat +
          (if oldPrice.toNat < newPrice.toNat then oracleWinDelta (s.readU64 (mData + MktOff.adlLong)).toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) := by
        simpa using hEqL
      have hEqSPure : (s'.readU64 (mData + MktOff.kShort)).toNat +
          (if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) =
          (s.readU64 (mData + MktOff.kShort)).toNat +
          (if newPrice.toNat < oldPrice.toNat then oracleWinDelta (s.readU64 (mData + MktOff.adlShort)).toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) := by
        simpa using hEqS
      dsimp only
      rw [← hOiLS, ← hOiSS, ← hRLS, ← hRSS, ← hOpS, ← hLsS, ← hMmS, ← hFcS, ← hFe6S]
      exact ⟨hNpS, hMp', hLs', hComb, hEqL, hEqS, hDir.1, hDir.2.1,
        hDir.2.2.1, hDir.2.2.2.1, hDir.2.2.2.2,
        fun hFcNe => absurd (beq_iff_eq.mp hFc0) hFcNe,
        fun _ => ⟨hFe0, rfl, rfl, hDiffBound, hEqLPure, hEqSPure⟩⟩
    · simp only [hFc0, Bool.false_eq_true, ↓reduceIte] at k
      let maxFundE6U := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
      let remBudget := maxAllowedU - diffU
      let dt := s.slot - lastSlot
      let dtCapU := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
      rcases do_if_val_ok k with ⟨maxFundDeltaU, sFD, hFD, k⟩
      rw [do_require_bind_ok] at k; rcases k with ⟨hFundReq, k⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFundReq
      have hFsLe1 : fundSign.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp hFundReq.1
      have hFeLeCap : fundE6.toNat ≤
          (if maxFundDeltaU < remBudget then maxFundDeltaU else remBudget).toNat :=
        UInt64.le_iff_toNat_le.mp hFundReq.2
      have hFeLeRem : fundE6.toNat ≤ remBudget.toNat := by
        by_cases hlt : maxFundDeltaU < remBudget
        · simp only [hlt, ↓reduceIte] at hFeLeCap
          exact Nat.le_trans hFeLeCap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))
        · simp only [hlt, ↓reduceIte] at hFeLeCap; exact hFeLeCap
      have hFeLeFD : fundE6.toNat ≤ maxFundDeltaU.toNat := by
        by_cases hlt : maxFundDeltaU < remBudget
        · simp only [hlt, ↓reduceIte] at hFeLeCap; exact hFeLeCap
        · simp only [hlt, ↓reduceIte] at hFeLeCap
          have hle : remBudget.toNat ≤ maxFundDeltaU.toNat :=
            Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
          exact Nat.le_trans hFeLeCap hle
      have hSlotLtNat : lastSlot.toNat < s.slot.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtB)
      have hDtCapNat : dtCapU.toNat = min (s.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10) := by
        dsimp only [dtCapU, dt]
        have hDtEq : (s.slot - lastSlot).toNat = s.slot.toNat - lastSlot.toNat :=
          u64_sub_toNat_noWrap (Nat.le_of_lt hSlotLtNat)
        have hTen : (SLOTS_PER_8H * 10 : UInt64).toNat = SLOTS_PER_8H.toNat * 10 := by decide
        by_cases hlt : s.slot - lastSlot < SLOTS_PER_8H * 10
        · simp only [hlt, ↓reduceIte]
          have hltN : (s.slot - lastSlot).toNat < (SLOTS_PER_8H * 10 : UInt64).toNat :=
            UInt64.lt_iff_toNat_lt.mp hlt
          rw [hDtEq]; rw [hDtEq, hTen] at hltN; exact (Nat.min_eq_left (Nat.le_of_lt hltN)).symm
        · simp only [hlt, ↓reduceIte]
          have hgeN : (SLOTS_PER_8H * 10 : UInt64).toNat ≤ (s.slot - lastSlot).toNat :=
            Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
          rw [hTen]; rw [hDtEq, hTen] at hgeN; exact (Nat.min_eq_right hgeN).symm
      have hMfLe65 : ((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := u64_and_ffff_toNat_le _
      have h100N : (100 : UInt64).toNat = 100 := rfl
      have hMfE6Nat : maxFundE6U.toNat = ((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 := by
        dsimp only [maxFundE6U]
        rw [u64_mul_toNat_noWrap (by rw [h100N]; omega), h100N]
      have ⟨hStFD, hFrFD, hFDLe⟩ : StackStep aM sFD 8 ∧
          memEqOutside sFD.mem aM.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
          maxFundDeltaU.toNat ≤
            mulDivNat oldPrice.toNat (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dtCapU.toNat)
              (POS_SCALE.toNat * SLOTS_PER_8H.toNat) := by
        rcases ite_sol_cases hFD with ⟨_, hFD⟩ | ⟨_, hFD⟩
        · rcases (do_pure_ok_iff ..).mp hFD with ⟨rfl, hsFD⟩; subst sFD
          exact ⟨StackStep.refl aM 8, memEqOutside_refl aM.mem _, Nat.zero_le _⟩
        · have ⟨_, hFDEq, _, _, hStF, hFrF, _, _⟩ :=
            mulDiv64_full_spec oldPrice (maxFundE6U * dtCapU) (POS_SCALE * SLOTS_PER_8H)
              maxFundDeltaU aM sFD (hRoomAM.mono (by omega)) hFD
          have hDtCapLe : dtCapU.toNat ≤ SLOTS_PER_8H.toNat * 10 := by
            rw [hDtCapNat]; exact Nat.min_le_right _ _
          have hSl8hN : SLOTS_PER_8H.toNat = 72000 := rfl
          have hMulNW : maxFundE6U.toNat * dtCapU.toNat < 2 ^ 64 := by
            have := Nat.mul_le_mul (show maxFundE6U.toNat ≤ 65535 * 100 by omega) hDtCapLe
            omega
          have hDenEq : (POS_SCALE * SLOTS_PER_8H).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := by decide
          rw [hFDEq, MathSpecs.floorMulDiv_eq_mulDivNat, hDenEq,
              u64_mul_toNat_noWrap hMulNW, hMfE6Nat]
          exact ⟨hStF, hFrF, Nat.le_refl _⟩
      have hRoomFD : StackRoom sFD 40 := hStFD.room_after (need := 40) (hRoomAM.mono (by omega))
      have hFrameFD : memEqOutside sFD.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
        memEqOutside_trans hFrFD hFrameAM
      refine ⟨mkt, oracleAuth, ix, progId, newPrice, fundSign, fundE6, h0, hSig, hAuthEq,
        fun hmHi hmNW hixHi hixNW _ => ?_⟩
      obtain ⟨hNpS, hFsS, hFe6S, hLsS, hOpS, hOiLS, hOiSS, hRLS, hRSS, hMmS, hFcS⟩ :=
        hInitReads hmHi hmNW hixHi hixNW
      have hTail := hTailExact sFD fundSign fundE6 hmHi hmNW hRoomFD
        ((readU64_of_stack_frame hmHi hmNW hFrameFD (by decide)).trans hOiLS.symm)
        ((readU64_of_stack_frame hmHi hmNW hFrameFD (by decide)).trans hOiSS.symm)
        ((readU64_of_stack_frame hmHi hmNW hFrameFD (by decide)).trans hRLS.symm)
        ((readU64_of_stack_frame hmHi hmNW hFrameFD (by decide)).trans hRSS.symm) k
      dsimp only at hTail
      rw [readU64_of_stack_frame (off := MktOff.adlLong) hmHi hmNW hFrameFD (by decide),
          readU64_of_stack_frame (off := MktOff.adlShort) hmHi hmNW hFrameFD (by decide),
          readU64_of_stack_frame (off := MktOff.kLong) hmHi hmNW hFrameFD (by decide),
          readU64_of_stack_frame (off := MktOff.kShort) hmHi hmNW hFrameFD (by decide)] at hTail
      obtain ⟨hMp', hLs', hEqL, hEqS⟩ := hTail
      have hRemEq : remBudget.toNat = maxAllowedU.toNat - diffU.toNat :=
        u64_sub_toNat_noWrap hDiffLeMa
      have hMaNat : maxAllowedU.toNat = mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := hMaEq
      have hComb : natAbsDiff newPrice.toNat oldPrice.toNat + fundE6.toNat ≤
          mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := by
        rw [← hDiffEq, ← hMaNat]; omega
      have hFeCap1 : fundE6.toNat ≤ mulDivNat oldPrice.toNat
          (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dtCapU.toNat)
          (POS_SCALE.toNat * SLOTS_PER_8H.toNat) := Nat.le_trans hFeLeFD hFDLe
      have hFeCap2 : fundE6.toNat ≤
          (oldPrice.toNat * ((fundingCfg >>> 32) &&& 0xFFFF).toNat * dtCapU.toNat) /
          (BPS_DEN.toNat * SLOTS_PER_8H.toNat) := by
        have hDivEq : mulDivNat oldPrice.toNat (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dtCapU.toNat)
            (POS_SCALE.toNat * SLOTS_PER_8H.toNat) =
            (oldPrice.toNat * ((fundingCfg >>> 32) &&& 0xFFFF).toNat * dtCapU.toNat) /
            (BPS_DEN.toNat * SLOTS_PER_8H.toNat) := by
          unfold mulDivNat
          have hNum : oldPrice.toNat * (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dtCapU.toNat) =
              (oldPrice.toNat * ((fundingCfg >>> 32) &&& 0xFFFF).toNat * dtCapU.toNat) * 100 := by
            rw [Nat.mul_right_comm ((fundingCfg >>> 32) &&& 0xFFFF).toNat 100 dtCapU.toNat,
                ← Nat.mul_assoc, ← Nat.mul_assoc]
          have hDen : POS_SCALE.toNat * SLOTS_PER_8H.toNat =
              (BPS_DEN.toNat * SLOTS_PER_8H.toNat) * 100 := by decide
          rw [hNum, hDen, Nat.mul_div_mul_right _ _ (by omega)]
        rwa [hDivEq] at hFeCap1
      have hDir := hDirOfEq
        (s.readU64 (mData + MktOff.kLong)) (s.readU64 (mData + MktOff.kShort))
        (s'.readU64 (mData + MktOff.kLong)) (s'.readU64 (mData + MktOff.kShort))
        (s.readU64 (mData + MktOff.adlLong)) (s.readU64 (mData + MktOff.adlShort))
        fundSign fundE6 hEqL hEqS
      dsimp only
      rw [← hOiLS, ← hOiSS, ← hRLS, ← hRSS, ← hOpS, ← hLsS, ← hMmS, ← hFcS]
      refine ⟨hNpS, hMp', hLs', hComb, hEqL, hEqS, hDir.1, hDir.2.1,
        hDir.2.2.1, hDir.2.2.2.1, hDir.2.2.2.2, fun _ => ?_, fun h0 => ?_⟩
      · rw [← hDtCapNat]
        refine ⟨hFsS, hFe6S, hFsLe1, ?_, hComb, hFeCap1, hFeCap2⟩
        rw [← hDiffEq, ← hMaNat]; omega
      · exact absurd (beq_iff_eq.mpr h0) hFc0

/-- **Gap-1 Corollary (`op4_updateOracle_price_sign_pure`)**:
    Clean pure-sign corollary on compiled `Program.handleUpdateOracle`:
    On any non-empty market, whenever `effFundE6 = 0`:
      - **Price up (`oldPrice ≤ newPrice`) favors longs**:
        `kL ≤ kL' ∧ kS' ≤ kS` (exact `kL' = kL + ⌊adlL * (Δp * K_SCALE) / ADL_ONE⌋`,
        `kS' + oracleLoseDelta oiS rS Δp = kS`, and strict `kS' < kS` whenever `oldPrice < newPrice` and `rS = 0 ∨ 0 < oiS`),
      - **Price down (`newPrice ≤ oldPrice`) favors shorts**:
        `kS ≤ kS' ∧ kL' ≤ kL` (exact `kS' = kS + ⌊adlS * (Δp * K_SCALE) / ADL_ONE⌋`,
        `kL' + oracleLoseDelta oiL rL Δp = kL`, and strict `kL' < kL` whenever `newPrice < oldPrice` and `rL = 0 ∨ 0 < oiL`)! -/
theorem op4_updateOracle_price_sign_pure {input : Ptr} {s s' : SvmState}
    (hSpLo : 104 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let oiL := s.readU64 (mData + MktOff.oiLong)
       let oiS := s.readU64 (mData + MktOff.oiShort)
       let rL  := s.readU64 (mData + MktOff.rawBasisLong)
       let rS  := s.readU64 (mData + MktOff.rawBasisShort)
       (0 < oiL.toNat ∨ 0 < oiS.toNat ∨ 0 < rL.toNat ∨ 0 < rS.toNat) →
       let oldPrice := s.readU64 (mData + MktOff.markPrice)
       let newPrice := s'.readU64 (mData + MktOff.markPrice)
       let adlL     := s.readU64 (mData + MktOff.adlLong)
       let adlS     := s.readU64 (mData + MktOff.adlShort)
       let kL       := s.readU64 (mData + MktOff.kLong)
       let kS       := s.readU64 (mData + MktOff.kShort)
       let kL'      := s'.readU64 (mData + MktOff.kLong)
       let kS'      := s'.readU64 (mData + MktOff.kShort)
       (s.readU64 (ix.ptr + 10) = 0 →
         (oldPrice.toNat ≤ newPrice.toNat →
           kL.toNat ≤ kL'.toNat ∧ kS'.toNat ≤ kS.toNat ∧
           kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat (newPrice.toNat - oldPrice.toNat) ∧
           kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat (newPrice.toNat - oldPrice.toNat) = kS.toNat ∧
           (oldPrice.toNat < newPrice.toNat → (rS.toNat = 0 ∨ 0 < oiS.toNat) → kS'.toNat < kS.toNat)) ∧
         (newPrice.toNat ≤ oldPrice.toNat →
           kS.toNat ≤ kS'.toNat ∧ kL'.toNat ≤ kL.toNat ∧
           kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat (oldPrice.toNat - newPrice.toNat) ∧
           kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat (oldPrice.toNat - newPrice.toNat) = kL.toNat ∧
           (newPrice.toNat < oldPrice.toNat → (rL.toNat = 0 ∨ 0 < oiL.toNat) → kL'.toNat < kL.toNat)))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, _, efe, h0, _, _, hMain⟩ :=
    op4_updateOracle_exact_k_direction_and_funding hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, h0,
    fun hmHi hmNW hixHi hixNW hNE => ?_⟩
  have hM := hMain hmHi hmNW hixHi hixNW hNE
  dsimp only at hM ⊢
  obtain ⟨_, hMp', _, _, _, _, _, _, hUp, hDn, _, hNZ, hZ⟩ := hM
  rw [hMp']
  refine fun hExt0 => ?_
  have he0 : efe = 0 := by
    by_cases hFc : s.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) = 0
    · exact (hZ hFc).2.2.1
    · exact (hNZ hFc).2.1.trans hExt0
  refine ⟨fun hGe => ?_, fun hLe => ?_⟩
  · obtain ⟨hKLGe, hKLEq, hKSLe, hKSEq⟩ := hUp he0 hGe
    refine ⟨hKLGe, hKSLe, hKLEq, hKSEq, fun hLt hSide => ?_⟩
    have hPos := oracleLoseDelta_pos
      (oi := (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat)
      (r := (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
      (d := newPrice.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat)
      (by omega) hSide
    omega
  · obtain ⟨hKLLe, hKLEq, hKSGe, hKSEq⟩ := hDn he0 hLe
    refine ⟨hKSGe, hKLLe, hKSEq, hKLEq, fun hLt hSide => ?_⟩
    have hPos := oracleLoseDelta_pos
      (oi := (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat)
      (r := (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
      (d := (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat - newPrice.toNat)
      (by omega) hSide
    omega

/-- **S9 Corollary (`op4_updateOracle_fundingCfg0_zero_funding`)**:
    Directly on compiled v2 `Program.handleUpdateOracle` (`Op 4`) on any non-empty market
    with `fundingCfg = 0`:
      1. External funding injection is unconditionally rejected (`s.readU64 (ix.ptr + 10) = 0`),
      2. Effective funding is strictly zero (`effFundSign = 0 ∧ effFundE6 = 0`),
      3. Price movement is strictly clamped (`diff ≤ maxAllowed = ⌊oldPrice * effMaxMove / BPS_DEN⌋`),
      4. `kLong'` and `kShort'` move STRICTLY by the pure clamped price delta with ZERO funding injection:
         - Exact Nat equations: `kL' + pLossL = kL + pGainL` and `kS' + pLossS = kS + pGainS`,
         - Price up (`oldPrice ≤ newPrice`): longs gain `⌊adlL * (Δp * K_SCALE) / ADL_ONE⌋`, shorts lose
           `oracleLoseDelta oiS rS Δp` (strictly `kS' < kS` when `oldPrice < newPrice` and `rS = 0 ∨ 0 < oiS`),
         - Price down (`newPrice ≤ oldPrice`): shorts gain `⌊adlS * (Δp * K_SCALE) / ADL_ONE⌋`, longs lose
           `oracleLoseDelta oiL rL Δp` (strictly `kL' < kL` when `newPrice < oldPrice` and `rL = 0 ∨ 0 < oiL`),
         - Price unchanged (`newPrice = oldPrice`): `kL' = kL ∧ kS' = kS` (ZERO accumulator drift!). -/
theorem op4_updateOracle_fundingCfg0_zero_funding {input : Ptr} {s s' : SvmState}
    (hSpLo : 104 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (effFundSign : UInt8) (effFundE6 : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let oiL := s.readU64 (mData + MktOff.oiLong)
       let oiS := s.readU64 (mData + MktOff.oiShort)
       let rL  := s.readU64 (mData + MktOff.rawBasisLong)
       let rS  := s.readU64 (mData + MktOff.rawBasisShort)
       (0 < oiL.toNat ∨ 0 < oiS.toNat ∨ 0 < rL.toNat ∨ 0 < rS.toNat) →
       s.readU64 (mData + MktOff.fundingCfg) = 0 →
       let oldPrice   := s.readU64 (mData + MktOff.markPrice)
       let newPrice   := s'.readU64 (mData + MktOff.markPrice)
       let lastSlot   := s.readU64 (mData + MktOff.lastOracleSlot)
       let rawMaxMove := s.readU64 (mData + MktOff.maxMoveBps)
       let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
       let maxAllowed := mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat
       let diff       := natAbsDiff newPrice.toNat oldPrice.toNat
       let adlL       := s.readU64 (mData + MktOff.adlLong)
       let adlS       := s.readU64 (mData + MktOff.adlShort)
       let kL         := s.readU64 (mData + MktOff.kLong)
       let kS         := s.readU64 (mData + MktOff.kShort)
       let kL'        := s'.readU64 (mData + MktOff.kLong)
       let kS'        := s'.readU64 (mData + MktOff.kShort)
       let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
       let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
       let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
       let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
       s.readU64 (ix.ptr + 10) = 0 ∧
       effFundSign = 0 ∧
       effFundE6 = 0 ∧
       diff ≤ maxAllowed ∧
       kL'.toNat + pLossL = kL.toNat + pGainL ∧
       kS'.toNat + pLossS = kS.toNat + pGainS ∧
       (oldPrice.toNat ≤ newPrice.toNat →
         kL.toNat ≤ kL'.toNat ∧ kS'.toNat ≤ kS.toNat ∧
         kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat (newPrice.toNat - oldPrice.toNat) ∧
         kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat (newPrice.toNat - oldPrice.toNat) = kS.toNat ∧
         (oldPrice.toNat < newPrice.toNat → (rS.toNat = 0 ∨ 0 < oiS.toNat) → kS'.toNat < kS.toNat)) ∧
       (newPrice.toNat ≤ oldPrice.toNat →
         kS.toNat ≤ kS'.toNat ∧ kL'.toNat ≤ kL.toNat ∧
         kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat (oldPrice.toNat - newPrice.toNat) ∧
         kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat (oldPrice.toNat - newPrice.toNat) = kL.toNat ∧
         (newPrice.toNat < oldPrice.toNat → (rL.toNat = 0 ∨ 0 < oiL.toNat) → kL'.toNat < kL.toNat)) ∧
       (newPrice = oldPrice → kL' = kL ∧ kS' = kS)) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, efs, efe, h0, _, _, hMain⟩ :=
    op4_updateOracle_exact_k_direction_and_funding hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, efs, efe, h0,
    fun hmHi hmNW hixHi hixNW hNE hFc0 => ?_⟩
  have hM := hMain hmHi hmNW hixHi hixNW hNE
  dsimp only at hM ⊢
  obtain ⟨_, hMp', _, _, _, _, _, _, hUp, hDn, _, _, hS9⟩ := hM
  obtain ⟨hExt0, hEfs0, hEfe0, hDiffLe, hEqL, hEqS⟩ := hS9 hFc0
  rw [hMp']
  refine ⟨hExt0, hEfs0, hEfe0, hDiffLe, hEqL, hEqS, fun hGe => ?_, fun hLe => ?_, fun hEqP => ?_⟩
  · obtain ⟨hKLGe, hKLEq, hKSLe, hKSEq⟩ := hUp hEfe0 hGe
    refine ⟨hKLGe, hKSLe, hKLEq, hKSEq, fun hLt hSide => ?_⟩
    have hPos := oracleLoseDelta_pos
      (oi := (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat)
      (r := (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
      (d := newPrice.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat)
      (by omega) hSide
    omega
  · obtain ⟨hKLLe, hKLEq, hKSGe, hKSEq⟩ := hDn hEfe0 hLe
    refine ⟨hKSGe, hKLLe, hKSEq, hKLEq, fun hLt hSide => ?_⟩
    have hPos := oracleLoseDelta_pos
      (oi := (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat)
      (r := (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
      (d := (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat - newPrice.toNat)
      (by omega) hSide
    omega
  · have hGe : (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat ≤ newPrice.toNat := by
      rw [hEqP]; exact Nat.le_refl _
    obtain ⟨_, hKLEq, _, hKSEq⟩ := hUp hEfe0 hGe
    rw [hEqP, Nat.sub_self, oracleWinDelta_zero, Nat.add_zero] at hKLEq
    rw [hEqP, Nat.sub_self, oracleLoseDelta_zero, Nat.add_zero] at hKSEq
    exact ⟨UInt64.toNat_inj.mp hKLEq, UInt64.toNat_inj.mp hKSEq⟩

/-! ===========================================================================
    SECTION 5: EXTERNAL-FUNDING SAFETY PROPERTIES (`Op 4` PURE KERNEL)
    =========================================================================== -/

/-- Empty-market fast-snap (`oiL = 0 ∧ oiS = 0 ∧ rL = 0 ∧ rS = 0`):
    every succeeding `Program.handleUpdateOracle` enforces `fundSign = 0 ∧ fundE6 = 0`. -/
theorem op4_updateOracle_empty_zero_funding {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       ((s.readU64 (mData + MktOff.oiLong)).toNat = 0 ∧
        (s.readU64 (mData + MktOff.oiShort)).toNat = 0 ∧
        (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 ∧
        (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0) →
       s.readU8 (ix.ptr + 9) = 0 ∧ s.readU64 (ix.ptr + 10) = 0) := by
  obtain ⟨mkt, oracleAuth, ix, progId, _, fundSign, fundE6, h0, _, _, _, _, _, hIx, hMkt⟩ :=
    handleUpdateOracle_core_spec hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, h0, fun hmHi hmNW hixHi hixNW hEmp => ?_⟩
  obtain ⟨_, hFs, hFe⟩ := hIx hixHi hixNW
  obtain ⟨_, _, _, _, _, hEmpZ, _⟩ := hMkt hmHi hmNW
  rw [← hFs, ← hFe]
  exact hEmpZ hEmp

/-- Non-empty market with `fundingCfg = 0`:
    every succeeding `Program.handleUpdateOracle` enforces
    `fundSign = 0 ∧ fundE6 = 0 ∧ diff ≤ maxAllowed`. -/
theorem op4_updateOracle_nonempty_cfg0_zero_funding {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       (0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
        0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
        0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
        0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
       s.readU64 (mData + MktOff.fundingCfg) = 0 →
       let oldPrice   := s.readU64 (mData + MktOff.markPrice)
       let newPrice   := s'.readU64 (mData + MktOff.markPrice)
       let lastSlot   := s.readU64 (mData + MktOff.lastOracleSlot)
       let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
       let effMaxMove := if s.slot == lastSlot + 1 && maxMoveBps > 1 then maxMoveBps >>> 1 else maxMoveBps
       let maxAllowed := (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat
       let diff       := natAbsDiff newPrice.toNat oldPrice.toNat
       s.readU8 (ix.ptr + 9) = 0 ∧ s.readU64 (ix.ptr + 10) = 0 ∧ diff ≤ maxAllowed) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, fundSign, fundE6, h0, _, _, _, _, _, hIx, hMkt⟩ :=
    handleUpdateOracle_core_spec hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, h0, fun hmHi hmNW hixHi hixNW hNE hCfg0 => ?_⟩
  obtain ⟨_, hFs, hFe⟩ := hIx hixHi hixNW
  obtain ⟨_, _, _, hMp', _, _, hLoaded⟩ := hMkt hmHi hmNW
  obtain ⟨hDiff, _, _, h0Out, _⟩ := hLoaded hNE
  rw [hMp', ← hFs, ← hFe]
  exact ⟨(h0Out hCfg0).1, (h0Out hCfg0).2, hDiff⟩

/-- Non-empty market with `fundingCfg ≠ 0`:
    every succeeding `Program.handleUpdateOracle` enforces the external-funding
    direction check (`fundSign ≤ 1`), combined price + funding budget
    (`diff + fundE6 ≤ maxAllowed`), and birth-frozen `maxFund8hBps` rate cap
    (`fundE6 ≤ maxFundDelta` over `dtCap = min (curSlot - lastSlot) (SLOTS_PER_8H * 10)`). -/
theorem op4_updateOracle_nonempty_cfg_nz_budget {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       (0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
        0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
        0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
        0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
       s.readU64 (mData + MktOff.fundingCfg) ≠ 0 →
       let fCfg         := s.readU64 (mData + MktOff.fundingCfg)
       let oldPrice     := s.readU64 (mData + MktOff.markPrice)
       let newPrice     := s'.readU64 (mData + MktOff.markPrice)
       let lastSlot     := s.readU64 (mData + MktOff.lastOracleSlot)
       let maxMoveBps   := s.readU64 (mData + MktOff.maxMoveBps)
       let effMaxMove   := if s.slot == lastSlot + 1 && maxMoveBps > 1 then maxMoveBps >>> 1 else maxMoveBps
       let maxAllowed   := (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat
       let diff         := natAbsDiff newPrice.toNat oldPrice.toNat
       let maxFundBps   := ((fCfg >>> 32) &&& 0xFFFF).toNat
       let dtCap        := min (s.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10)
       let maxFundDelta := mulDivNat oldPrice.toNat (maxFundBps * 100 * dtCap)
                             (POS_SCALE.toNat * SLOTS_PER_8H.toNat)
       let fundSign     := s.readU8 (ix.ptr + 9)
       let fundE6       := s.readU64 (ix.ptr + 10)
       fundSign.toNat ≤ 1 ∧
       diff + fundE6.toNat ≤ maxAllowed ∧
       fundE6.toNat ≤ maxFundDelta ∧
       fundE6.toNat ≤ (oldPrice.toNat * maxFundBps * dtCap) / (BPS_DEN.toNat * SLOTS_PER_8H.toNat)) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, fundSign, fundE6, h0, _, _, _, _, _, hIx, hMkt⟩ :=
    handleUpdateOracle_core_spec hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, h0, fun hmHi hmNW hixHi hixNW hNE hCfgNz => ?_⟩
  obtain ⟨_, hFs, hFe⟩ := hIx hixHi hixNW
  obtain ⟨_, _, _, hMp', _, _, hLoaded⟩ := hMkt hmHi hmNW
  obtain ⟨_, _, _, _, hNzOut⟩ := hLoaded hNE
  obtain ⟨hSign, hComb, hCap⟩ := hNzOut hCfgNz
  rw [hMp', ← hFs, ← hFe]
  refine ⟨hSign, hComb, hCap, ?_⟩
  have hDivEq : mulDivNat (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat
      (((s.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 32) &&& 0xFFFF).toNat * 100 *
        min (s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat)
          (SLOTS_PER_8H.toNat * 10))
      (POS_SCALE.toNat * SLOTS_PER_8H.toNat) =
      ((s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat *
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 32) &&& 0xFFFF).toNat *
        min (s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat)
          (SLOTS_PER_8H.toNat * 10)) /
      (BPS_DEN.toNat * SLOTS_PER_8H.toNat) := by
    unfold mulDivNat
    have hNum : (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat *
        (((s.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 32) &&& 0xFFFF).toNat * 100 *
          min (s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat)
            (SLOTS_PER_8H.toNat * 10)) =
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat *
          ((s.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 32) &&& 0xFFFF).toNat *
          min (s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat)
            (SLOTS_PER_8H.toNat * 10)) * 100 := by
      rw [Nat.mul_right_comm
            ((s.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) >>> 32) &&& 0xFFFF).toNat 100 _,
          ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hDen : POS_SCALE.toNat * SLOTS_PER_8H.toNat =
        (BPS_DEN.toNat * SLOTS_PER_8H.toNat) * 100 := by decide
    rw [hNum, hDen, Nat.mul_div_mul_right _ _ (by omega)]
  rwa [hDivEq] at hCap

end Percolator.Verify.T5
