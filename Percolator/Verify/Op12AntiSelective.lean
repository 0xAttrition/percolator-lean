/-
  Percolator.Verify.Op12AntiSelective — Anti-Selective-Liquidation Verification (`Op 12`)
  Directly verifies compiled `Program.checkAllLegsFreshLoop` and `Program.handleLiquidate`:
    1. `checkAllLegsFreshLoop_ok_all_active_legs_fresh`
    2. `op12_anti_selective_liquidation_all_legs_fresh`
    3. `op12_rejects_stale_active_sibling_leg`
  Pure Lean 4 kernel `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.SvmProofKit
import Percolator.Verify.ProofA.Shared

namespace Percolator.Verify.Op12AntiSelective

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs Percolator.Verify.SvmProofKit

/-- Exact freshness predicate checked by `Program.verifyLegFreshAgainstMkt` at `curSlot`. -/
def LegFreshAgainstMktSvm (s : SvmState) (pflData lp mkt progId curSlot : UInt64) (requireLocked : Bool) : Prop :=
  readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
  s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
  let mData := AccountView.dataPtr mkt; let side := s.readU8 (lp + LegOff.side)
  let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort); let entryK := s.readU64 (lp + LegOff.entryK)
  if s.readU8 (lp + LegOff.bankruptMark) = 0 ∨ requireLocked = true then
    s.readU8 (lp + LegOff.bankruptMark) = 0 ∧ entryK = kSide ∧
    (s.readU64 (mData + MktOff.lastOracleSlot) ≠ curSlot ∨ s.readU8 (lp + LegOff.postOracle) = 1) ∧
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let effRaw := floorMulDiv rawB.toNat (s.readU64 (mData + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ADL_ONE.toNat
    let minMm := (s.readU64 (mData + MktOff.minMm)).toNat
    let expMm0 := marginWithFloorNat effRaw (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.mmBps)).toNat minMm
    (s.readU64 (lp + LegOff.cachedMm)).toNat = if 0 < rawB.toNat ∧ expMm0 < minMm then minMm else expMm0
  else kSide.toNat < entryK.toNat ∧
    (s.readU64 (lp + LegOff.posPnl)).toNat + (s.readU64 (pflData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat <
      mulDivCeilSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat

/-- Pure `ChainAcct`-level normal-mode freshness condition for leg `j < 8` against market `mkt`. -/
def LegFreshNormalChain (pfl mkt : ChainAcct) (j : Nat) (curSlot : UInt64) : Prop :=
  acctLegLastRefreshSlot pfl j = curSlot ∧ acctLegBankruptMark pfl j = 0 ∧
  let side := acctLegSide pfl j; let kSide := if side == SIDE_LONG then acctMktKLong mkt else acctMktKShort mkt
  acctLegEntryK pfl j = kSide ∧ (acctMktLastOracleSlot mkt ≠ curSlot ∨ acctLegPostOracle pfl j = 1) ∧
  let rawB := (acctLegRawBasis pfl j).toNat; let adlSide := if side == SIDE_LONG then acctMktAdlLong mkt else acctMktAdlShort mkt
  let minMm := (acctMktMinMm mkt).toNat
  let expMm0 := marginWithFloorNat (floorMulDiv rawB adlSide.toNat ADL_ONE.toNat) (acctMktMarkPrice mkt).toNat (acctMktMmBps mkt).toNat minMm
  (acctLegCachedMm pfl j).toNat = if 0 < rawB ∧ expMm0 < minMm then minMm else expMm0

private theorem bind_pure_sol_ok {α β : Type} {x : α} {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pure x >>= f) s = .ok r s') : f x s = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨y, s1, hp, hf⟩; rw [pure_ok_iff] at hp; rw [← hp.1, ← hp.2]; exact hf

private theorem readU64_ge_sp {s s' : SvmState} {p : UInt64} (hpNW : p.toNat + 8 ≤ 2 ^ 64) (hpLo : s.stackSp.toNat ≤ p.toNat)
    (hGe : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) : s'.readU64 p = s.readU64 p :=
  ProofA.Shared.readU64_eq_of_mem_agree hpNW fun x hx => hGe x (by unfold inSpanNat at hx; omega)

private theorem mulDiv64CeilSat_mem_ge_sp (a b denom r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (h : Program.mulDiv64CeilSat a b denom s = .ok r s') :
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold Program.mulDiv64CeilSat at h; by_cases hHi : Program.mulHi64 a b ≥ denom
  · simp only [hHi, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, rfl⟩; exact fun _ _ => rfl
  · simp only [hHi, ↓reduceIte, bind_ok_iff] at h; rcases h with ⟨q, s1, hMd, hRest⟩
    have hs1 : s' = s1 := by
      by_cases hq : (q == 0xFFFFFFFFFFFFFFFF) = true
      · simp only [hq, ↓reduceIte, pure_ok_iff] at hRest; exact hRest.2
      · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hRest; split at hRest <;> split at hRest <;> exact ((pure_ok_iff ..).mp hRest).2
    subst hs1; exact fun x hx => (Math.mulDiv64_ok_spec a b denom q s s' (by have hLo := hSp.1; omega) hMd).2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))

private theorem verifyLegFreshAgainstMkt_ok_spec (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hf : PflPtrValid pflData) (hLp : SpanValid lp PflOff.legStride) (hSp : StackRoom s 24)
    (hok : Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 ∧ (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    LegFreshAgainstMktSvm s pflData lp mkt progId curSlot requireLocked := by
  have ⟨hAcc, hStep⟩ := verifyLegFreshAgainstMkt_spec pflData lp mkt progId curSlot requireLocked s s' hSp hok
  unfold Program.verifyLegFreshAgainstMkt at hok
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) hok with ⟨_, hOwnReq, hok⟩
  have hOwn := ((prog_requireKeyEq_ok_iff _ _ _ s s).mp hOwnReq).1
  rw [bind_ok_iff] at hok; rcases hok with ⟨dl, sDL, hDL, hok⟩
  unfold AccountView.dataLen at hDL; rw [rawLoadU64_ok_iff] at hDL; rcases hDL with ⟨rfl, hsDL⟩; subst sDL
  have ⟨hLenB, hok⟩ := bind_require_ok hok; have hok := bind_loadU32_ok hok; have ⟨hMagB, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  by_cases hNorm : (s.readU8 (lp + LegOff.bankruptMark) == 0 || requireLocked) = true
  · simp only [hNorm, ↓reduceIte] at hok
    have ⟨hBkB, hok⟩ := bind_require_ok hok; have ⟨hEntB, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have ⟨hOrB, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨effRaw, s1, hMul, hok⟩
    have ⟨_, hEffNat, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE effRaw s s1 (hSp.mono (by omega)) hMul
    rw [bind_ok_iff] at hok; rcases hok with ⟨expMm0, s2, hMm, hok⟩
    have hSp1 := hSt1.room_after (need := 16) hSp; have ⟨hMmNat, hAcc2, _⟩ := computeMarginWithFloor_spec effRaw _ _ _ expMm0 s1 s2 hSp1 hMm
    have hok := bind_loadU64_ok hok; rw [require_ok_iff] at hok; rcases hok with ⟨hCmB, hs'⟩; subst s'
    have hGe1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx =>
      (Math.mulDiv64_ok_spec _ _ ADL_ONE effRaw s s1 (by have := hSp.1; omega) hMul).2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))
    have hGe2 : ∀ x : UInt64, s1.stackSp.toNat ≤ x.toNat → s2.mem x = s1.mem x := by
      unfold Program.computeMarginWithFloor Program.computeMarginReq at hMm; by_cases h0 : effRaw = 0
      · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hMm; rw [hMm.2]; exact fun _ _ => rfl
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hMm
        rcases hMm with ⟨_, s2', ⟨m1, s0, hM1, hM2⟩, _, rfl⟩
        have h8n : (8 : UInt64).toNat = 8 := rfl; have hSp1Lo := hSp1.1
        have hLe : 8 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ s1.stackSp.toNat := by
          rcases (Math.mulDiv64Ceil_ok_spec _ _ _ _ s1 s0 (by omega) hM1).2.2.1 with hEq | hSub
          · rw [hEq]; exact ⟨by omega, Nat.le_refl _⟩
          · rw [hSub, u64_sub_toNat_noWrap (by omega), h8n]; exact ⟨by omega, Nat.sub_le _ _⟩
        exact fun x hx => ((Math.mulDiv64Ceil_ok_spec _ _ _ _ s0 s2 hLe.1 hM2).2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hLe.2 hx)))).trans
          ((Math.mulDiv64Ceil_ok_spec _ _ _ _ s1 s0 (by omega) hM1).2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)))
    have hAcc12 : AccMemUnchanged s s2 := memEqOutside_trans hAcc2 hAcc1
    have hRdCm := hLp.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc12.to_memStackOr (fun _ _ h => h) (off := LegOff.cachedMm)
    have hCond : s.readU8 (lp + LegOff.bankruptMark) = 0 ∨ requireLocked = true := (Bool.or_eq_true _ _ |>.mp hNorm).imp beq_iff_eq.mp id
    refine ⟨hAcc, hStep, fun x hx => (hGe2 x (Nat.le_trans hSt1.2 hx)).trans (hGe1 x hx), hOwn, beq_iff_eq.mp hLenB, beq_iff_eq.mp hMagB, ?_⟩
    rw [ite_eq_left hCond]; refine ⟨beq_iff_eq.mp hBkB, beq_iff_eq.mp hEntB, (Bool.or_eq_true _ _ |>.mp hOrB).imp bne_iff_ne.mp beq_iff_eq.mp, ?_⟩
    dsimp only; rw [← hRdCm, beq_iff_eq.mp hCmB]
    by_cases hR : s.readU64 (lp + LegOff.rawBasis) > 0 <;> by_cases hL : expMm0 < s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)
    · have hRn := UInt64.lt_iff_toNat_lt.mp hR; have hLn := UInt64.lt_iff_toNat_lt.mp hL; rw [hMmNat, hEffNat] at hLn
      simp only [hR, hL]; exact (ite_eq_left ⟨hRn, hLn⟩).symm
    · have hLn : ¬ expMm0.toNat < (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat := fun h => hL (UInt64.lt_iff_toNat_lt.mpr h)
      rw [hMmNat, hEffNat] at hLn; simp only [hR, hL, ↓reduceIte, hLn, and_false]; exact hMmNat.trans (by rw [hEffNat])
    · have hRn : ¬ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := fun h => hR (UInt64.lt_iff_toNat_lt.mpr h)
      simp only [hR, hL, ↓reduceIte, hRn, false_and]; exact hMmNat.trans (by rw [hEffNat])
    · have hRn : ¬ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := fun h => hR (UInt64.lt_iff_toNat_lt.mpr h)
      simp only [hR, hL, ↓reduceIte, hRn, false_and]; exact hMmNat.trans (by rw [hEffNat])
  · simp only [hNorm, Bool.false_eq_true, ↓reduceIte] at hok; have ⟨hGtB, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨loss, s1, hCeil, hok⟩
    have ⟨hLossNat, hAcc1, _⟩ := mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) loss s s1 (hSp.mono (by omega)) (by decide) hCeil
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨av1, hAv1, hok⟩
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨avTot, hAvTot, hok⟩
    rw [require_ok_iff] at hok; rcases hok with ⟨hLtB, hs'⟩; subst s'
    have hGe1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x :=
      mulDiv64CeilSat_mem_ge_sp _ _ (POS_SCALE * K_SCALE) loss s s1 (hSp.mono (by omega)) hCeil
    have hGtK := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtB); have hLtLoss := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
    have hAv1N := (checkedAdd64_ok_iff _ _ _ _ _).mp hAv1; have hAvTotN := (checkedAdd64_ok_iff _ _ _ _ _).mp hAvTot
    have hRdPp := hLp.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h) (off := LegOff.posPnl)
    have hRdCap := hf.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h) (off := PflOff.capital)
    have hRdLk := hLp.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h) (off := LegOff.lockedMm)
    have hNotCond : ¬ (s.readU8 (lp + LegOff.bankruptMark) = 0 ∨ requireLocked = true) := by rintro (h | h) <;> apply hNorm <;> simp [h]
    refine ⟨hAcc, hStep, hGe1, hOwn, beq_iff_eq.mp hLenB, beq_iff_eq.mp hMagB, ?_⟩
    rw [ite_eq_right hNotCond, ← u64_sub_toNat_noWrap (Nat.le_of_lt hGtK), ← hLossNat]; simp only [hRdPp, hRdCap, hRdLk] at hAv1N hAvTotN; exact ⟨hGtK, by omega⟩

private theorem findMktInArrLoop_ok_key (mktArr lpKey i count m : UInt64) (s s' : SvmState)
    (h : Program.findMktInArrLoop mktArr lpKey i count s = .ok m s') (hm : m ≠ 0) :
    s' = s ∧ ∃ k : Nat, i.toNat ≤ k ∧ k < count.toNat ∧ m = s.readU64 (mktArr + UInt64.ofNat k * 8) ∧ readPubkey s (AccountView.keyPtr m) = readPubkey s lpKey := by
  unfold Program.findMktInArrLoop at h; by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at h; rcases bind_pureM_ok (PureM.pubkeyEq _ _) (bind_loadU64_ok h) with ⟨eqB, hEq, h⟩
    cases eqB
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, k, hk1, hk2, hmk, hpk⟩ := findMktInArrLoop_ok_key mktArr lpKey (i + 1) count m s s' h hm
      have hLtN := UInt64.lt_iff_toNat_lt.mp hlt; have hCt := count.toNat_lt; have h1n : (1 : UInt64).toNat = 1 := rfl
      have hAdd : (i + 1).toNat = i.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1n]
      exact ⟨rfl, k, by omega, hk2, hmk, hpk⟩
    · simp only [↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, i.toNat, Nat.le_refl _, UInt64.lt_iff_toNat_lt.mp hlt, by rw [UInt64.ofNat_toNat], of_decide_eq_true ((pubkeyEq_ok_iff _ _ _ _ _).mp hEq).1.symm⟩
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at h; exact absurd h.1 hm
termination_by (count.toNat - i.toNat)
decreasing_by
  have hLtN := UInt64.lt_iff_toNat_lt.mp hlt; have hCt := count.toNat_lt; have h1n : (1 : UInt64).toNat = 1 := rfl
  rw [u64_add_toNat_noWrap (by omega), h1n]; omega

private theorem findMktInTrailLoop_ok_key (cur lpKey rem m : UInt64) (s s' : SvmState)
    (h : Program.findMktInTrailLoop cur lpKey rem s = .ok m s') (hm : m ≠ 0) :
    s' = s ∧ readPubkey s (AccountView.keyPtr m) = readPubkey s lpKey := by
  unfold Program.findMktInTrailLoop at h; by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at h; rw [bind_ok_iff] at h; rcases h with ⟨tag, s1, hTag, h⟩
    rw [rawLoadU8_ok_iff] at hTag; rcases hTag with ⟨_, hs1⟩; subst s1
    by_cases hnd : (tag == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at h; rcases bind_pureM_ok (PureM.pubkeyEq _ _) h with ⟨eqB, hEq, h⟩; cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨nxt, _, h⟩; exact findMktInTrailLoop_ok_key nxt lpKey (rem - 1) m s s' h hm
      · simp only [↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, of_decide_eq_true ((pubkeyEq_ok_iff _ _ _ _ _).mp hEq).1.symm⟩
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨nxt, _, h⟩; exact findMktInTrailLoop_ok_key nxt lpKey (rem - 1) m s s' h hm
  · simp only [hpos, ↓reduceDIte, pure_ok_iff] at h; exact absurd h.1 hm
termination_by rem.toNat
decreasing_by
  all_goals
    have hposN := UInt64.lt_iff_toNat_lt.mp hpos; change (rem - 1).toNat < rem.toNat
    have h1n : (1 : UInt64).toNat = 1 := rfl; rw [u64_sub_toNat_noWrap (by omega), h1n]; exact Nat.sub_lt hposN (by decide)

/-- **Compiled `Program.checkAllLegsFreshLoop` Freshness Export (`checkAllLegsFreshLoop_ok_all_active_legs_fresh`)**:
    Whenever `Program.checkAllLegsFreshLoop` succeeds on `[idx, MAX_LEGS)`, every active open leg
    `j ∈ [idx, MAX_LEGS)` has `lastRefreshSlot = curSlot`, satisfies the bankrupt/locked-MM guard
    when `requireLocked = true`, and (when `freshCtx ≠ 0`) passes `LegFreshAgainstMktSvm`. -/
theorem checkAllLegsFreshLoop_ok_all_active_legs_fresh
    (pflData freshCtx curSlot idx : UInt64) (requireLocked : Bool) (s s' : SvmState)
    (hf : PflPtrValid pflData) (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (hCtx : freshCtx = 0 ∨ (s.stackSp.toNat ≤ freshCtx.toNat ∧ freshCtx.toNat + 40 ≤ 2 ^ 64))
    (hok : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' ((MAX_LEGS - idx).toNat * 24) ∧
    (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    ∀ j : Nat, idx.toNat ≤ j → j < MAX_LEGS.toNat →
      let lp := Program.legPtrAt pflData (UInt64.ofNat j)
      s.readU8 (lp + LegOff.active) ≠ 0 → s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      (requireLocked = true → s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
        (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat) ∧
      (freshCtx ≠ 0 → ∃ (sAt : SvmState) (mFound : Ptr),
        AccMemUnchanged s sAt ∧ (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sAt.mem x = s.mem x) ∧
        mFound ≠ 0 ∧ readPubkey sAt (AccountView.keyPtr mFound) = readPubkey s (lp + LegOff.market) ∧
        ((0 < (s.readU64 (freshCtx + 16)).toNat ∧ ∃ k : Nat, k < (s.readU64 (freshCtx + 16)).toNat ∧
            mFound = sAt.readU64 (s.readU64 (freshCtx + 8) + UInt64.ofNat k * 8)) ∨
          (0 < (s.readU64 (freshCtx + 32)).toNat ∧
            Program.findMktInTrailLoop (s.readU64 (freshCtx + 24)) (lp + LegOff.market) (s.readU64 (freshCtx + 32)) sAt = .ok mFound sAt)) ∧
        LegFreshAgainstMktSvm sAt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked) := by
  unfold Program.checkAllLegsFreshLoop at hok; by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; have := UInt64.le_iff_toNat_le.mp hge
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s _, fun _ _ => rfl, fun _ _ _ => by exfalso; omega⟩
  · simp only [hge, ↓reduceDIte] at hok; have hmax : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
    have hltN : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by rw [hmax]; exact h))
    have hSub : (MAX_LEGS - idx).toNat = 8 - idx.toNat := by rw [u64_sub_toNat_noWrap (by omega), hmax]
    have hAdd : (idx + 1).toNat = idx.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1]
    have hSubNxt : (MAX_LEGS - (idx + 1)).toNat = 8 - (idx.toNat + 1) := by rw [u64_sub_toNat_noWrap (by omega), hmax, hAdd]
    have hLpV := legPtrAt_spanValid hf hltN; have hok := bind_loadU8_ok hok
    have hStep : ∃ s1, AccMemUnchanged s s1 ∧ StackStep s s1 24 ∧ (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x) ∧
        (s.readU8 (Program.legPtrAt pflData idx + LegOff.active) ≠ 0 → s.readU8 (Program.legPtrAt pflData idx + LegOff.side) ≠ SIDE_FLAT →
         s.readU64 (Program.legPtrAt pflData idx + LegOff.lastRefreshSlot) = curSlot ∧
         (requireLocked = true → s.readU8 (Program.legPtrAt pflData idx + LegOff.bankruptMark) = 0 ∧
           (s.readU64 (Program.legPtrAt pflData idx + LegOff.cachedMm)).toNat ≤ (s.readU64 (Program.legPtrAt pflData idx + LegOff.lockedMm)).toNat) ∧
         (freshCtx ≠ 0 → ∃ mFound : Ptr, mFound ≠ 0 ∧ readPubkey s (AccountView.keyPtr mFound) = readPubkey s (Program.legPtrAt pflData idx + LegOff.market) ∧
           ((0 < (s.readU64 (freshCtx + 16)).toNat ∧ ∃ k : Nat, k < (s.readU64 (freshCtx + 16)).toNat ∧
               mFound = s.readU64 (s.readU64 (freshCtx + 8) + UInt64.ofNat k * 8)) ∨
             (0 < (s.readU64 (freshCtx + 32)).toNat ∧
               Program.findMktInTrailLoop (s.readU64 (freshCtx + 24)) (Program.legPtrAt pflData idx + LegOff.market) (s.readU64 (freshCtx + 32)) s = .ok mFound s)) ∧
           LegFreshAgainstMktSvm s pflData (Program.legPtrAt pflData idx) mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked)) ∧
        Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) requireLocked s1 = .ok () s' := by
      by_cases hAct : (s.readU8 (Program.legPtrAt pflData idx + LegOff.active) != 0) = true
      · simp only [hAct, ↓reduceIte] at hok; have hok := bind_loadU8_ok hok
        by_cases hSide : (s.readU8 (Program.legPtrAt pflData idx + LegOff.side) != SIDE_FLAT) = true
        · simp only [hSide, ↓reduceIte] at hok; have ⟨hRSlotB, hok⟩ := bind_require_ok (bind_loadU64_ok hok)
          have hLock : (requireLocked = true → s.readU8 (Program.legPtrAt pflData idx + LegOff.bankruptMark) = 0 ∧
              (s.readU64 (Program.legPtrAt pflData idx + LegOff.cachedMm)).toNat ≤ (s.readU64 (Program.legPtrAt pflData idx + LegOff.lockedMm)).toNat) ∧
              (do if (freshCtx != 0) = true then Program.verifyLegMktFresh pflData (Program.legPtrAt pflData idx) freshCtx curSlot requireLocked else pure ()
                  Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) requireLocked) s = .ok () s' := by
            cases requireLocked
            · simp only [Bool.false_eq_true, ↓reduceIte] at hok; exact ⟨fun h => absurd h (by decide), hok⟩
            · simp only [↓reduceIte] at hok
              have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
              have ⟨hReqB, hTail⟩ := bind_require_ok hok
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hReqB; exact ⟨fun _ => ⟨hReqB.1, UInt64.le_iff_toNat_le.mp hReqB.2⟩, hTail⟩
          rcases hLock with ⟨hLk, hAfter⟩; by_cases hFC : (freshCtx != 0) = true
          · simp only [hFC, ↓reduceIte] at hAfter; rw [bind_ok_iff] at hAfter; rcases hAfter with ⟨_, s1, hVer, hRec⟩
            have hVerU := hVer; unfold Program.verifyLegMktFresh at hVerU
            have hVerU := bind_loadU64_ok hVerU; have hVerU := bind_loadU64_ok hVerU; have hVerU := bind_loadU64_ok hVerU; have hVerU := bind_loadU64_ok hVerU; have hVerU := bind_loadU64_ok hVerU
            rcases do_if_val_jp_ok hVerU with ⟨m1, sA, hM1, hVerU⟩
            have hsA : sA = s := by
              by_cases hna : s.readU64 (freshCtx + 16) > 0
              · simp only [hna, ↓reduceIte] at hM1; exact findMktInArrLoop_pure _ _ _ _ s m1 sA hM1
              · simp only [hna, ↓reduceIte, pure_ok_iff] at hM1; exact hM1.2
            subst sA; dsimp only at hVerU
            have hTail : ∃ mFound, (do SolanaM.require (mFound != 0) PErr.stalePortfolioLeg; Program.verifyLegFreshAgainstMkt pflData (Program.legPtrAt pflData idx) mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked) s = .ok () s1 ∧
                (mFound ≠ 0 → readPubkey s (AccountView.keyPtr mFound) = readPubkey s (Program.legPtrAt pflData idx + LegOff.market) ∧
                  ((0 < (s.readU64 (freshCtx + 16)).toNat ∧ ∃ k : Nat, k < (s.readU64 (freshCtx + 16)).toNat ∧ mFound = s.readU64 (s.readU64 (freshCtx + 8) + UInt64.ofNat k * 8)) ∨
                    (0 < (s.readU64 (freshCtx + 32)).toNat ∧ Program.findMktInTrailLoop (s.readU64 (freshCtx + 24)) (Program.legPtrAt pflData idx + LegOff.market) (s.readU64 (freshCtx + 32)) s = .ok mFound s))) := by
              by_cases hm1 : (m1 != 0) = true
              · simp only [hm1, ↓reduceIte] at hVerU; rw [bind_ok_iff] at hVerU; rcases hVerU with ⟨_, _, hP, hT⟩; rw [pure_ok_iff] at hP; rw [hP.1, hP.2] at hT
                have hM1Pos : s.readU64 (freshCtx + 16) > 0 := by
                  by_cases hc : s.readU64 (freshCtx + 16) > 0; exact hc
                  simp only [hc, ↓reduceIte, pure_ok_iff] at hM1; rw [hM1.1] at hm1; exact absurd hm1 (by decide)
                simp only [hM1Pos, ↓reduceIte] at hM1; exact ⟨m1, hT, fun hnz => by obtain ⟨_, k, _, hk2, hmk, hpk⟩ := findMktInArrLoop_ok_key _ _ _ _ _ _ _ hM1 hnz; exact ⟨hpk, Or.inl ⟨UInt64.lt_iff_toNat_lt.mp hM1Pos, k, hk2, hmk⟩⟩⟩
              · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hVerU; by_cases htc : s.readU64 (freshCtx + 32) > 0
                · simp only [htc, ↓reduceIte] at hVerU; rw [bind_ok_iff] at hVerU; rcases hVerU with ⟨mF, sB, hTr, hT⟩
                  have hsB := findMktInTrailLoop_pure _ _ _ s mF sB hTr; subst sB
                  exact ⟨mF, hT, fun hnz => ⟨(findMktInTrailLoop_ok_key _ _ _ _ _ _ hTr hnz).2, Or.inr ⟨UInt64.lt_iff_toNat_lt.mp htc, hTr⟩⟩⟩
                · simp only [htc, ↓reduceIte] at hVerU; rw [bind_ok_iff] at hVerU; rcases hVerU with ⟨_, _, hP, hT⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, hsF⟩; subst hsF; exact ⟨0, hT, fun h => absurd rfl h⟩
            rcases hTail with ⟨mFound, hT, hKeyFn⟩; have ⟨hNZB, hV⟩ := bind_require_ok hT; have ⟨hKE, hSrc⟩ := hKeyFn (bne_iff_ne.mp hNZB)
            have ⟨hA1, hS1, hGe1, hFresh1⟩ := verifyLegFreshAgainstMkt_ok_spec pflData _ mFound _ curSlot requireLocked s s1 hf hLpV (hSp.mono (by omega)) hV
            exact ⟨s1, hA1, hS1, hGe1, fun _ _ => ⟨beq_iff_eq.mp hRSlotB, hLk, fun _ => ⟨mFound, bne_iff_ne.mp hNZB, hKE, hSrc, hFresh1⟩⟩, hRec⟩
          · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at hAfter
            exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, fun _ _ => rfl, fun _ _ => ⟨beq_iff_eq.mp hRSlotB, hLk, fun h => absurd (bne_iff_ne.mpr h) hFC⟩, hAfter⟩
        · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at hok; exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, fun _ _ => rfl, fun _ hS => absurd (bne_iff_ne.mpr hS) hSide, hok⟩
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hok; exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, fun _ _ => rfl, fun hA => absurd (bne_iff_ne.mpr hA) hAct, hok⟩
    rcases hStep with ⟨s1, hA1, hS1, hGe1, hCur, hRec⟩
    have ⟨hA2, hS2, hGe2, hIH⟩ := checkAllLegsFreshLoop_ok_all_active_legs_fresh pflData freshCtx curSlot (idx + 1) requireLocked s1 s' hf
      (hS1.room_after (need := (MAX_LEGS - (idx + 1)).toNat * 24) (hSp.mono (by omega))) (hCtx.imp id fun h => ⟨Nat.le_trans hS1.2 h.1, h.2⟩) hRec
    refine ⟨hA1.trans hA2, stackStep_mono (hS1.trans hS2) (by omega), fun x hx => (hGe2 x (Nat.le_trans hS1.2 hx)).trans (hGe1 x hx), fun j hj1 hj2 => ?_⟩
    by_cases hjEq : j = idx.toNat
    · subst hjEq; rw [UInt64.ofNat_toNat]; intro lp hAct hSide; rcases hCur hAct hSide with ⟨hRS, hLk, hFr⟩
      exact ⟨hRS, hLk, fun hfc => let ⟨mFound, hnz, hkey, hsrc, hfr⟩ := hFr hfc; ⟨s, mFound, AccMemUnchanged.refl s, fun _ _ => rfl, hnz, hkey, hsrc, hfr⟩⟩
    · have hLpJ := legPtrAt_spanValid hf (ofNat_lt8 hj2)
      have hRd8 := fun o ho => hLpJ.memEqOutside_readU8 (R := fun _ => False) ho hA1.to_memStackOr (fun h => h) (off := o)
      have hRd64 := fun o ho => hLpJ.memEqOutside_readU64 (R := fun _ => False) ho hA1.to_memStackOr (fun _ _ h => h) (off := o)
      have hKeyEq := hLpJ.memEqOutside_readPubkey (R := fun _ => False) (by decide) hA1.to_memStackOr (fun _ _ h => h) (off := LegOff.market)
      intro lp hAct hSide
      rcases hIH j (by omega) hj2 (by rw [hRd8 LegOff.active (by decide)]; exact hAct) (by rw [hRd8 LegOff.side (by decide)]; exact hSide) with ⟨hRS, hLk, hFr⟩
      rw [hRd64 LegOff.lastRefreshSlot (by decide)] at hRS; refine ⟨hRS, fun hrl => ?_, fun hfc => ?_⟩
      · rcases hLk hrl with ⟨hBk, hMm⟩; rw [hRd8 LegOff.bankruptMark (by decide)] at hBk; rw [hRd64 LegOff.cachedMm (by decide), hRd64 LegOff.lockedMm (by decide)] at hMm; exact ⟨hBk, hMm⟩
      · rcases hFr hfc with ⟨sAt, mFound, hAAt, hGeAt, hnz, hkey, hsrc, hfr⟩; have hCtxLe := hCtx.elim (fun h => absurd h hfc) id
        have hRdFC : ∀ o : UInt64, o.toNat + 8 ≤ 40 → s1.readU64 (freshCtx + o) = s.readU64 (freshCtx + o) := fun o ho =>
          ProofA.Shared.readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
            hGe1 x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
        rw [hRdFC 0 (by decide)] at hfr; rw [hRdFC 16 (by decide), hRdFC 8 (by decide), hRdFC 32 (by decide), hRdFC 24 (by decide)] at hsrc; rw [hKeyEq] at hkey
        exact ⟨sAt, mFound, hA1.trans hAAt, fun x hx => (hGeAt x (Nat.le_trans hS1.2 hx)).trans (hGe1 x hx), hnz, hkey, hsrc, hfr⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by exact ProofA.Shared.findLegLoop_dec idx hge

private abbrev SlotHdrAgree (s s0 : SvmState) (specs : List SerializedAccSpec) : Prop :=
  ∀ k, (hk : k < specs.length) → ∀ x : UInt64, (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat →
    x.toNat < (accPtr ACC_MEM_LO specs k).toNat + (if (specs[k]'hk).isDup then 1 else 88) → s.mem x = s0.mem x

private theorem nextCursor_of_hdrAgree {s0 s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hHdr : SlotHdrAgree s s0 specs)
    {k : Nat} (hk : k < specs.length) : AccountView.nextCursor (accPtr ACC_MEM_LO specs k) s = .ok (accPtr ACC_MEM_LO specs (k + 1)) s := by
  have hN0 := hv.nextCursor_at hk; rw [nextCursor_ok_iff] at hN0 ⊢; refine ⟨rfl, ?_⟩
  have hTag : s.readU8 (accPtr ACC_MEM_LO specs k) = s0.readU8 (accPtr ACC_MEM_LO specs k) := hHdr k hk _ (Nat.le_refl _) (by split <;> omega)
  rw [hN0.2, hTag]; by_cases hND : (s0.readU8 (accPtr ACC_MEM_LO specs k) == ABI.nonDupMarker) = true
  · simp only [hND, ↓reduceIte]; have hnd := nonDup_of_marker_on_validInput hv hk (beq_iff_eq.mp hND); have hDlB := validSlot_nonDup_bounds hv hk hnd
    have hDlAdd : (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs k).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [ProofA.Shared.readU64_eq_of_mem_agree (by rw [hDlAdd]; omega) fun x hx =>
      hHdr k hk x (by unfold inSpanNat at hx; rw [hDlAdd] at hx; omega) (by simp only [hnd, Bool.false_eq_true, ↓reduceIte]; unfold inSpanNat at hx; rw [hDlAdd] at hx; omega)]
  · simp only [hND, Bool.false_eq_true, ↓reduceIte]

private theorem findMktInTrailLoop_txAcc_spec {s0 s s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen lpKey m : UInt64} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hHdr : SlotHdrAgree s s0 specs)
    (hLen : specs.length ≤ MAX_TX_ACCOUNTS) (k : Nat) (hk : k ≤ specs.length)
    (hTr : Program.findMktInTrailLoop (accPtr ACC_MEM_LO specs k) lpKey (UInt64.ofNat (specs.length - k)) s = .ok m s') (hm : m ≠ 0) :
    ∃ (mIdx : Nat) (hmIdx : mIdx < specs.length), k ≤ mIdx ∧ (specs[mIdx]'hmIdx).isDup = false ∧ m = accPtr ACC_MEM_LO specs mIdx := by
  have hAux : ∀ (n k : Nat), k ≤ specs.length → specs.length - k = n → ∀ st',
      Program.findMktInTrailLoop (accPtr ACC_MEM_LO specs k) lpKey (UInt64.ofNat n) s = .ok m st' →
      ∃ (mIdx : Nat) (hmIdx : mIdx < specs.length), k ≤ mIdx ∧ (specs[mIdx]'hmIdx).isDup = false ∧ m = accPtr ACC_MEM_LO specs mIdx := by
    intro n; induction n with
    | zero => intro k _ _ st' h; unfold Program.findMktInTrailLoop at h; simp only [show ¬ ((UInt64.ofNat 0 : UInt64) > 0) by decide, ↓reduceDIte, pure_ok_iff] at h; exact absurd h.1 hm
    | succ n' ih =>
      intro k hk hSub st' h; have hkLt : k < specs.length := by omega
      have hMax : MAX_TX_ACCOUNTS = 255 := rfl
      have hGt0 : (UInt64.ofNat (n' + 1) : UInt64) > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Nat.succ_pos _)
      unfold Program.findMktInTrailLoop at h; simp only [hGt0, ↓reduceDIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨tag, s1, hTag, h⟩; rw [rawLoadU8_ok_iff] at hTag; rcases hTag with ⟨rfl, hs1⟩; subst s1
      have hStep := nextCursor_of_hdrAgree hv hHdr hkLt
      have hSub1 : UInt64.ofNat (n' + 1) - 1 = UInt64.ofNat n' := UInt64.toNat_inj.mp (by
        have h1 : (1 : UInt64).toNat = 1 := rfl; rw [u64_sub_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h1]; exact Nat.succ_pos _), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h1]; rfl)
      have hTag0 := hHdr k hkLt _ (Nat.le_refl _) (by split <;> omega)
      by_cases hnd : (s.readU8 (accPtr ACC_MEM_LO specs k) == ABI.nonDupMarker) = true
      · simp only [hnd, ↓reduceIte] at h; have hndSpec := nonDup_of_marker_on_validInput hv hkLt (hTag0.symm.trans (beq_iff_eq.mp hnd))
        rcases bind_pureM_ok (PureM.pubkeyEq _ _) h with ⟨eqB, _, h⟩; cases eqB
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨nxt, hNxt, h⟩
          rw [hStep] at hNxt; cases hNxt; rw [hSub1] at h; obtain ⟨mIdx, hmIdx, _, hndM, rfl⟩ := ih (k + 1) hkLt (by omega) st' h; exact ⟨mIdx, hmIdx, by omega, hndM, rfl⟩
        · simp only [↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact ⟨k, hkLt, Nat.le_refl _, hndSpec, rfl⟩
      · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨nxt, hNxt, h⟩
        rw [hStep] at hNxt; cases hNxt; rw [hSub1] at h; obtain ⟨mIdx, hmIdx, _, hndM, rfl⟩ := ih (k + 1) hkLt (by omega) st' h; exact ⟨mIdx, hmIdx, by omega, hndM, rfl⟩
  exact hAux (specs.length - k) k hk rfl s' hTr

private theorem legFreshAgainstMktSvm_accMem_transfer {s1 s2 : SvmState} {pflData lp mkt progId curSlot : UInt64}
    {requireLocked : Bool} (hf : PflPtrValid pflData) (hLp : SpanValid lp PflOff.legStride)
    (hmLo : ACC_MEM_LO.toNat ≤ mkt.toNat) (hmNW : mkt.toNat + 88 + MktOff.size.toNat < 2 ^ 64)
    (hpLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hpNW : progId.toNat + 32 < 2 ^ 64) (hAcc : AccMemUnchanged s1 s2)
    (hFr : LegFreshAgainstMktSvm s1 pflData lp mkt progId curSlot requireLocked) :
    LegFreshAgainstMktSvm s2 pflData lp mkt progId curSlot requireLocked := by
  have hSep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMktSz : MktOff.size.toNat = 464 := rfl; have h40n : ABI.accOwnerOffset.toNat = 40 := rfl; have h80n : ABI.accDataLenOffset.toNat = 80 := rfl
  have hmV : MktPtrValid (AccountView.dataPtr mkt) := ⟨by rw [dataPtr_toNat_of_lt (by omega)]; omega, by rw [dataPtr_toNat_of_lt (by omega)]; omega⟩
  have hA := hAcc.to_memStackOr (R := fun _ => False)
  have hM8 := fun o ho => hmV.memEqOutside_readU64 (off := o) ho hA (fun _ _ h => h)
  have hL8 := fun o ho => hLp.memEqOutside_readU8 (off := o) ho hA (fun h => h)
  have hL64 := fun o ho => hLp.memEqOutside_readU64 (off := o) ho hA (fun _ _ h => h)
  have hOwNW : (AccountView.ownerPtr mkt).toNat = mkt.toNat + 40 := by dsimp [AccountView.ownerPtr]; rw [u64_add_toNat_noWrap (by omega), h40n]
  have hOwn := ProofA.Shared.readPubkey_eq_of_mem_agree (by rw [hOwNW]; omega) fun x hx => hAcc x (by unfold inSpanNat at hx; rw [hOwNW] at hx; omega)
  have hPid := ProofA.Shared.readPubkey_eq_of_mem_agree (p := progId) (by omega) fun x hx => hAcc x (by unfold inSpanNat at hx; omega)
  have hDL := ProofA.Shared.readU64_eq_of_mem_agree (p := mkt + ABI.accDataLenOffset) (by rw [u64_add_toNat_noWrap (by omega), h80n]; omega)
    fun x hx => hAcc x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega), h80n] at hx; omega)
  have hMag := ProofA.Shared.readU32_eq_of_mem_agree (hmV.off_noWrap (off := MktOff.magic) (w := 4) (by decide) (by decide)).2.1
    fun x hx => hAcc x (by have h := hmV.inSpan_sub (off := MktOff.magic) (w := 4) (by decide) ⟨hx.1, hx.2⟩; unfold inSpan at h; have := hmV.1; omega)
  rcases hFr with ⟨h1, h2, h3, h4⟩; refine ⟨by rwa [hOwn, hPid], by rwa [hDL], by rwa [hMag], ?_⟩
  have hMK : ∀ c : Bool, s2.readU64 (AccountView.dataPtr mkt + if c = true then MktOff.kLong else MktOff.kShort) = s1.readU64 (AccountView.dataPtr mkt + if c = true then MktOff.kLong else MktOff.kShort) := fun c => by cases c <;> exact hM8 _ (by decide)
  have hMA : ∀ c : Bool, s2.readU64 (AccountView.dataPtr mkt + if c = true then MktOff.adlLong else MktOff.adlShort) = s1.readU64 (AccountView.dataPtr mkt + if c = true then MktOff.adlLong else MktOff.adlShort) := fun c => by cases c <;> exact hM8 _ (by decide)
  dsimp only at h4 ⊢; rw [hL8 LegOff.side (by decide), hL64 LegOff.entryK (by decide), hL8 LegOff.bankruptMark (by decide), hMK _]
  split at h4 <;> rename_i hCond
  · rw [ite_eq_left hCond, hM8 MktOff.lastOracleSlot (by decide), hL8 LegOff.postOracle (by decide), hL64 LegOff.rawBasis (by decide),
      hMA _, hM8 MktOff.markPrice (by decide), hM8 MktOff.mmBps (by decide), hM8 MktOff.minMm (by decide), hL64 LegOff.cachedMm (by decide)]; exact h4
  · rw [ite_eq_right hCond, hL64 LegOff.rawBasis (by decide), hL64 LegOff.posPnl (by decide),
      hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) hA (fun _ _ h => h), hL64 LegOff.lockedMm (by decide)]; exact h4

private theorem chain_leg_reads_of_mem {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {iPfl : Nat} (hiP : iPfl < metas.length)
    (hndP : ((txAccSpecs c metas signers)[iPfl]'(by rw [txAccSpecs_length]; exact hiP)).isDup = false)
    {vAcct : ChainAcct} (hv1 : c.accts (metas[iPfl]'hiP).key = some vAcct) (hvSz : vAcct.data.size = PflOff.size.toNat)
    {s : SvmState} {j : Nat} (hj : j < MAX_LEGS.toNat) (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)))
    (hAgr : ∀ x, inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)) (UInt64.ofNat j)) PflOff.legStride x → s.mem x = (serializeTx c metas signers ix progId).mem x) :
    let lp := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)) (UInt64.ofNat j)
    (∀ o : UInt64, o.toNat < PflOff.legStride.toNat → s.readU8 (lp + o) = byteArrayRead vAcct.data (legOffNat j + o.toNat)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → s.readU64 (lp + o) = byteArrayReadU64 vAcct.data (legOffNat j + o.toNat)) ∧
    (∀ o : UInt64, o.toNat + 32 ≤ PflOff.legStride.toNat → readPubkey s (lp + o) = byteArrayReadPubkey vAcct.data (legOffNat j + o.toNat)) := by
  have hOrP : c.acctOrEmpty (metas[iPfl]'hiP).key = vAcct := by unfold Chain.acctOrEmpty; rw [hv1]
  have hLpV := legPtrAt_spanValid hfV (ofNat_lt8 hj); have hMax8 : MAX_LEGS.toNat = 8 := rfl
  have hMul : j * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
  have hStr : PflOff.legStride.toNat = 104 := rfl; have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hPflSz : PflOff.size.toNat = 976 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  refine ⟨fun o ho => ?_, fun o ho => ?_, fun o ho => ?_⟩
  · change s.mem _ = _; rw [hAgr _ (hLpV.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [(hLpV.off_noWrap (w := 1) (by omega) (by decide)).1, h1n]; omega⟩), txSlot_legOff_eq hfV (hj := hj) ho]
    have hR := serializeTx_slot_readU8 c metas signers ix progId hB hiP hndP (off := legOffNat j + o.toNat) (by rw [hOrP, hvSz]; unfold legOffNat; rw [hHdr, hStr, hPflSz]; omega); rwa [hOrP] at hR
  · rw [ProofA.Shared.readU64_eq_of_mem_agree (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx => hAgr x (hLpV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩), txSlot_legOff_eq hfV (hj := hj) (by omega)]
    have hR := serializeTx_slot_readU64 c metas signers ix progId hB hiP hndP (off := legOffNat j + o.toNat) (by rw [hOrP, hvSz]; unfold legOffNat; rw [hHdr, hStr, hPflSz]; omega); rwa [hOrP] at hR
  · rw [ProofA.Shared.readPubkey_eq_of_mem_agree (hLpV.off_noWrap (off := o) (w := 32) ho (by decide)).2.1 fun x hx => hAgr x (hLpV.inSpan_sub (w := 32) ho ⟨hx.1, by rw [h32n]; exact hx.2⟩), txSlot_legOff_eq hfV (hj := hj) (by omega)]
    have hR := serializeTx_slot_readPubkey c metas signers ix progId hB hiP hndP (off := legOffNat j + o.toNat) (by rw [hOrP, hvSz]; unfold legOffNat; rw [hHdr, hStr, hPflSz]; omega); rwa [hOrP] at hR

private theorem legFreshNormalChain_of_svm {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hB : AgaveTxBounds c metas signers ix} {iPfl iM : Nat} (hiP : iPfl < metas.length) (hiM : iM < metas.length)
    (hndP : ((txAccSpecs c metas signers)[iPfl]'(by rw [txAccSpecs_length]; exact hiP)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[iM]'(by rw [txAccSpecs_length]; exact hiM)).isDup = false)
    {vAcct1 mAcct : ChainAcct} (hv1 : c.accts (metas[iPfl]'hiP).key = some vAcct1) (hm1 : c.accts (metas[iM]'hiM).key = some mAcct)
    (hvLive : isLivePflAcct df.percProgId vAcct1) (hmLive : isLiveMktAcct df.percProgId mAcct) {sSet : SvmState} {j : Nat} (hj : j < MAX_LEGS.toNat)
    (hLegAgr : ∀ x, inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)) (UInt64.ofNat j)) PflOff.legStride x → sSet.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMktAgr : ∀ (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat → (o = MktOff.kLong ∨ o = MktOff.kShort ∨ o = MktOff.lastOracleSlot ∨ o = MktOff.adlLong ∨ o = MktOff.adlShort ∨ o = MktOff.markPrice ∨ o = MktOff.mmBps ∨ o = MktOff.minMm) →
      ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iM) + o) 8 x → sSet.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iM))) {progId curSlot : UInt64}
    (hRS : sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)) (UInt64.ofNat j) + LegOff.lastRefreshSlot) = curSlot)
    (hBk0 : acctLegBankruptMark vAcct1 j = 0)
    (hFr : LegFreshAgainstMktSvm sSet (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl))
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)) (UInt64.ofNat j)) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iM) progId curSlot false) :
    LegFreshNormalChain vAcct1 mAcct j curSlot := by
  have ⟨hLeg8, hLeg64, _⟩ := chain_leg_reads_of_mem hB hiP hndP hv1 hvLive.2.1 hj hfV hLegAgr
  have hMkt64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → (o = MktOff.kLong ∨ o = MktOff.kShort ∨ o = MktOff.lastOracleSlot ∨ o = MktOff.adlLong ∨ o = MktOff.adlShort ∨ o = MktOff.markPrice ∨ o = MktOff.mmBps ∨ o = MktOff.minMm) →
      sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iM) + o) = byteArrayReadU64 mAcct.data o.toNat := fun o ho hfCase => by
    rw [ProofA.Shared.readU64_eq_of_mem_agree (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 (hMktAgr o ho hfCase)]; exact ProofA.Shared.slot_rdU64 hB hiM hndM hm1 o (by rw [hmLive.2.1]; exact ho)
  have hBkS : sSet.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)) (UInt64.ofNat j) + LegOff.bankruptMark) = 0 := by rw [hLeg8 LegOff.bankruptMark (by decide)]; exact hBk0
  rcases hFr with ⟨_, _, _, hBody⟩; rw [ite_eq_left (Or.inl hBkS)] at hBody; rcases hBody with ⟨_, hEnt, hOrac, hMm⟩
  refine ⟨by rw [← hRS]; exact (hLeg64 LegOff.lastRefreshSlot (by decide)).symm, hBk0, ?_, ?_, ?_⟩
  · unfold acctLegEntryK acctLegSide acctMktKLong acctMktKShort; rw [← hLeg64 LegOff.entryK (by decide), ← hLeg8 LegOff.side (by decide)]
    by_cases hSide : sSet.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)) (UInt64.ofNat j) + LegOff.side) == SIDE_LONG
    · simp only [hSide, ↓reduceIte] at hEnt ⊢; rw [hEnt]; exact hMkt64 MktOff.kLong (by decide) (Or.inl rfl)
    · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at hEnt ⊢; rw [hEnt]; exact hMkt64 MktOff.kShort (by decide) (Or.inr (Or.inl rfl))
  · unfold acctMktLastOracleSlot acctLegPostOracle; rw [← hMkt64 MktOff.lastOracleSlot (by decide) (Or.inr (Or.inr (Or.inl rfl))), ← hLeg8 LegOff.postOracle (by decide)]; exact hOrac
  · unfold acctLegCachedMm acctLegRawBasis acctLegSide acctMktAdlLong acctMktAdlShort acctMktMarkPrice acctMktMmBps acctMktMinMm
    rw [← hLeg64 LegOff.cachedMm (by decide), ← hLeg64 LegOff.rawBasis (by decide), ← hLeg8 LegOff.side (by decide),
      ← hMkt64 MktOff.minMm (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))),
      ← hMkt64 MktOff.markPrice (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      ← hMkt64 MktOff.mmBps (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]
    by_cases hSide : sSet.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iPfl)) (UInt64.ofNat j) + LegOff.side) == SIDE_LONG
    · simp only [hSide, ↓reduceIte] at hMm ⊢; rw [← hMkt64 MktOff.adlLong (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hMm
    · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at hMm ⊢; rw [← hMkt64 MktOff.adlShort (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact hMm

private theorem settleRefresh_op12_frames {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length}
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    {dAcct1 mAcct1 vAcct1 : ChainAcct} (hd1 : c.accts (metas[0]'h0).key = some dAcct1) (hm1 : c.accts (metas[1]'h1).key = some mAcct1) (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hdSz : dAcct1.data.size = DexOff.size.toNat) (hmSz : mAcct1.data.size = MktOff.size.toNat) (hvSz : vAcct1.data.size = PflOff.size.toNat)
    {s0 sClk sSet : SvmState} (hS0Mem : s0.mem = (serializeTx c metas signers ix df.percProgId).mem) (hAccClk : AccMemUnchanged s0 sClk)
    {slotIdxU sf curSlot : UInt64} {ab : Bool} (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (hSpClk : StackRoom sClk 56)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hSet : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU curSlot ab sClk = .ok sf sSet) :
    let specs := txAccSpecs c metas signers
    SlotHdrAgree sSet s0 specs ∧ readPubkey sSet (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId ∧
    (∀ (mIdx : Nat) (hmIdx : mIdx < metas.length), (specs[mIdx]'(by rw [txAccSpecs_length]; exact hmIdx)).isDup = false →
      (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size = MktOff.size.toNat → sSet.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx) + 0) = s0.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx) + 0)) ∧
    (∀ (mIdx : Nat) (hmIdx : mIdx < metas.length), (specs[mIdx]'(by rw [txAccSpecs_length]; exact hmIdx)).isDup = false →
      (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size = MktOff.size.toNat → ∀ (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat →
      (o = MktOff.kLong ∨ o = MktOff.kShort ∨ o = MktOff.lastOracleSlot ∨ o = MktOff.adlLong ∨ o = MktOff.adlShort ∨ o = MktOff.markPrice ∨ o = MktOff.mmBps ∨ o = MktOff.minMm) →
      ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx) + o) 8 x → sSet.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
    (∀ (j : Nat), j < MAX_LEGS.toNat → UInt64.ofNat j ≠ slotIdxU →
      ∀ x, inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) (UInt64.ofNat j)) PflOff.legStride x → sSet.mem x = (serializeTx c metas signers ix df.percProgId).mem x) := by
  intro specs; have hLen : specs.length = metas.length := txAccSpecs_length c metas signers
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO specs (UInt64.ofNat ix.size) := validSerializedInput_of_mem_eq hS0Mem (serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB)
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = vAcct1 := by unfold Chain.acctOrEmpty; rw [hv1]
  have hFrame := (kernel_settleAndRefreshLeg_spec _ _ _ slotIdxU curSlot sf ab sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF hSpClk hSet).1
  have ⟨hOut, _, hMagM1, _, _, _⟩ := ProofA.Shared.settleRefresh_preserves_outside_data4 hdV hmV hfV hSlotLt hDM hDF hMF hSpClk hSet
  have hSep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hInRange : ∀ (i : Nat) (hi : i < metas.length) (hndI : (specs[i]'(hLen ▸ hi)).isDup = false) {sz x : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size → inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) sz x →
      (accPtr ACC_MEM_LO specs i).toNat + 88 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs i).toNat + (specs[i]'(hLen ▸ hi)).stride.toNat ∧
      x.toNat < (afterAccsPtr ACC_MEM_LO specs).toNat := fun i hi hndI sz x hSzI hin => by
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndI; have ⟨_, _, hmNWI⟩ := validSlot_nonDup_bounds hv0 (hLen ▸ hi) hndI
    have hDPi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs i) (by omega); have hPk := hv0.accPtr_toNat (Nat.le_of_lt (hLen ▸ hi))
    have hAft := hv0.accPtr_toNat (Nat.le_refl specs.length); have hSucc := accOffsetNat_succ (hLen ▸ hi); have hMono := accOffsetNat_mono (Nat.succ_le_of_lt (hLen ▸ hi)) (Nat.le_refl specs.length)
    have hSi := hv0.slotsValid i (hLen ▸ hi); unfold ValidAccSlot at hSi; simp only [hndI, Bool.false_eq_true, ↓reduceIte] at hSi
    have hSB := accStride_bounds (specs[i]'(hLen ▸ hi)).dataLen hSi.2.2.2.2.2.2.2.2
    have hE : (specs[i]'(hLen ▸ hi)).stride = ((specs[i]'(hLen ▸ hi)).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by unfold SerializedAccSpec.stride; simp [hndI]
    have hDi : (specs[i]'(hLen ▸ hi)).dataLen.toNat = (c.acctOrEmpty (metas[i]'hi).key).data.size := by
      have hFi := txAccSpecs_nonDup_fields c metas signers hi hndI; have hSz64 : UInt64.size = 2 ^ 64 := rfl; rw [hFi.2.2.2.2.2.2, UInt64.toNat_ofNat_of_lt' (by have hI2 := hIi.2.1; omega)]
    have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; unfold inSpan at hin; unfold totalAccsBytes at hAft
    change (accPtr ACC_MEM_LO specs i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i at hPk
    change (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length at hAft
    change accOffsetNat specs (i + 1) = accOffsetNat specs i + (specs[i]'(hLen ▸ hi)).stride.toNat at hSucc
    change accOffsetNat specs (i + 1) ≤ accOffsetNat specs specs.length at hMono
    change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + (specs[i]'(hLen ▸ hi)).dataLen.toNat + 10240 < 2 ^ 64 at hmNWI
    change (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)).toNat = (accPtr ACC_MEM_LO specs i).toNat + 88 at hDPi
    have hStrI : 88 + sz.toNat ≤ (specs[i]'(hLen ▸ hi)).stride.toNat := by rw [hE]; omega
    rw [hDPi, hPk] at hin; rw [hE] at hSucc; omega
  have hSlotDisjData : ∀ (k i : Nat) (hk : k < metas.length) (hi : i < metas.length) (hndI : (specs[i]'(hLen ▸ hi)).isDup = false) {sz x : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size → (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO specs k).toNat + (if (specs[k]'(hLen ▸ hk)).isDup then 1 else 88) → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) sz x := fun k i hk hi hndI sz x hSzI hxLo hxHi hin => by
    have ⟨hR1, hR2, _⟩ := hInRange i hi hndI hSzI hin; by_cases hEq : k = i
    · subst hEq; simp only [hndI, Bool.false_eq_true, ↓reduceIte] at hxHi; omega
    · have hDisjS := hv0.slots_disjoint (hLen ▸ hk) (hLen ▸ hi) hEq; have hSk := hv0.slotsValid k (hLen ▸ hk); unfold ValidAccSlot at hSk
      have hStrK : (if (specs[k]'(hLen ▸ hk)).isDup then 1 else 88) ≤ (specs[k]'(hLen ▸ hk)).stride.toNat := by
        cases hd : (specs[k]'(hLen ▸ hk)).isDup <;> simp only [hd, ↓reduceIte, Bool.false_eq_true] at hSk ⊢
        · have hBk := accStride_bounds (specs[k]'(hLen ▸ hk)).dataLen hSk.2.2.2.2.2.2.2.2; unfold SerializedAccSpec.stride; simp only [hd, Bool.false_eq_true, ↓reduceIte]; omega
        · unfold SerializedAccSpec.stride; simp [hd]
      unfold spansDisjoint at hDisjS; omega
  have hHdr : SlotHdrAgree sSet s0 specs := fun k hk x hxLo hxHi => by
    have hxAcc : ACC_MEM_LO.toNat ≤ x.toNat := by have hPk := hv0.accPtr_toNat (Nat.le_of_lt hk); have hAb := hv0.aboveAccLo; omega
    exact (hOut x hxAcc (hSlotDisjData k 0 (hLen ▸ hk) h0 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hxLo hxHi)
      (hSlotDisjData k 1 (hLen ▸ hk) h1 hnd1 (by rw [hOr1, hmSz]; exact Nat.le_refl _) hxLo hxHi)
      (hSlotDisjData k 2 (hLen ▸ hk) h2 hnd2 (by rw [hOr2, hvSz]; exact Nat.le_refl _) hxLo hxHi)).trans (hAccClk x (fun h => Nat.not_le_of_gt h (Nat.le_trans hSep hxAcc)))
  have hPid : readPubkey sSet (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId := by
    have hNw := hv0.noWrap; have hAb := hv0.aboveAccLo; have hB2 := hB.2.2
    have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs := hv0.accPtr_toNat (Nat.le_refl specs.length)
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ix.size + 32 < 2 ^ 64 at hB2
    have hSz64 : UInt64.size = 2 ^ 64 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have h0n : 0 ≤ ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 := Nat.zero_le _; omega)
    have hI8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 := by rw [u64_add_toNat_noWrap (by rw [hAft, h8n]; omega), h8n]
    have hP : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ix.size := by rw [u64_add_toNat_noWrap (by rw [hI8, hIxN, hAft]; omega), hI8, hIxN]
    refine (ProofA.Shared.readPubkey_eq_of_mem_agree (by rw [hP, hAft]; omega) fun x hx => ?_).trans (serializeTx_progId_eq c metas signers ix df.percProgId hB)
    have hxA : (afterAccsPtr ACC_MEM_LO specs).toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [hP] at hx; omega
    have hxAcc : ACC_MEM_LO.toNat ≤ x.toNat := by omega
    exact ((hOut x hxAcc (fun hin => by have hR := (hInRange 0 h0 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hin).2.2; omega)
      (fun hin => by have hR := (hInRange 1 h1 hnd1 (by rw [hOr1, hmSz]; exact Nat.le_refl _) hin).2.2; omega)
      (fun hin => by have hR := (hInRange 2 h2 hnd2 (by rw [hOr2, hvSz]; exact Nat.le_refl _) hin).2.2; omega)).trans
      (hAccClk x (fun h => Nat.not_le_of_gt h (Nat.le_trans hSep hxAcc)))).trans (congrFun hS0Mem x)
  have hNotOtherMkt : ∀ (mIdx : Nat) (hmIdx : mIdx < metas.length), (specs[mIdx]'(hLen ▸ hmIdx)).isDup = false →
      (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size = MktOff.size.toNat → mIdx ≠ 1 → ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx)) MktOff.size x →
      sSet.mem x = s0.mem x := fun mIdx hmIdx hndM hSzM hNe1 x hx => by
    have ⟨hmLoM, _, _⟩ := validSlot_nonDup_bounds hv0 (hLen ▸ hmIdx) hndM
    have hxAcc : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs mIdx) (by omega); omega
    have hm0 : mIdx ≠ 0 := by rintro rfl; rw [hOr0, hdSz] at hSzM; exact absurd hSzM (by decide)
    have hm2 : mIdx ≠ 2 := by rintro rfl; rw [hOr2, hvSz] at hSzM; exact absurd hSzM (by decide)
    exact (hOut x hxAcc
      (not_inSpan_of_spansDisjoint (ProofA.Shared.slot_dataPtr_disjoint (progId := df.percProgId) hB h0 hmIdx (Ne.symm hm0) hnd0 hndM (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hSzM]; exact Nat.le_refl _)) hx)
      (not_inSpan_of_spansDisjoint (ProofA.Shared.slot_dataPtr_disjoint (progId := df.percProgId) hB h1 hmIdx (Ne.symm hNe1) hnd1 hndM (by rw [hOr1, hmSz]; exact Nat.le_refl _) (by rw [hSzM]; exact Nat.le_refl _)) hx)
      (not_inSpan_of_spansDisjoint (ProofA.Shared.slot_dataPtr_disjoint (progId := df.percProgId) hB h2 hmIdx (Ne.symm hm2) hnd2 hndM (by rw [hOr2, hvSz]; exact Nat.le_refl _) (by rw [hSzM]; exact Nat.le_refl _)) hx)).trans
      (hAccClk x (fun h => Nat.not_le_of_gt h (Nat.le_trans hSep hxAcc)))
  have hMag : ∀ (mIdx : Nat) (hmIdx : mIdx < metas.length) (hndM : (specs[mIdx]'(hLen ▸ hmIdx)).isDup = false)
      (hSzM : (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size = MktOff.size.toNat), sSet.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx) + 0) = s0.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx) + 0) := fun mIdx hmIdx hndM hSzM => by
    have hMktSz : MktOff.size.toNat = 464 := rfl; rw [u64_add_0]
    by_cases hm1' : mIdx = 1
    · subst hm1'; exact hMagM1.trans (ProofA.Shared.readU32_eq_of_mem_agree (by have := hmV.2; omega) fun x hx => hAccClk x (by unfold inSpanNat at hx; have := hmV.1; omega))
    · have ⟨_, _, hmNWM⟩ := validSlot_nonDup_bounds hv0 (hLen ▸ hmIdx) hndM; have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs mIdx) (by omega)
      exact ProofA.Shared.readU32_eq_of_mem_agree (by rw [hDP]; omega) fun x hx => hNotOtherMkt mIdx hmIdx hndM hSzM hm1' x (by unfold inSpan inSpanNat at *; exact ⟨hx.1, by omega⟩)
  have hBody : ∀ (mIdx : Nat) (hmIdx : mIdx < metas.length) (hndM : (specs[mIdx]'(hLen ▸ hmIdx)).isDup = false)
      (hSzM : (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size = MktOff.size.toNat) (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat →
      (o = MktOff.kLong ∨ o = MktOff.kShort ∨ o = MktOff.lastOracleSlot ∨ o = MktOff.adlLong ∨ o = MktOff.adlShort ∨ o = MktOff.markPrice ∨ o = MktOff.mmBps ∨ o = MktOff.minMm) →
      ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx) + o) 8 x → sSet.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro mIdx hmIdx hndM hSzM o ho hfCase x hx
    have hIiM := serializeTx_slot_info c metas signers ix df.percProgId hB hmIdx hndM; have ⟨_, _, _⟩ := validSlot_nonDup_bounds hv0 (hLen ▸ hmIdx) hndM; have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs mIdx) (by omega)
    have hmVM : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx)) :=
      ⟨by rw [hDP]; omega, by have hB1 := hIiM.2.1; rw [hSzM] at hB1; rw [hDP]; have : MktOff.size.toNat = 464 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega⟩
    have hInO := hmVM.inSpan_sub (off := o) (w := 8) ho ⟨hx.1, by rw [show (8 : UInt64).toNat = 8 from rfl]; exact hx.2⟩
    by_cases hm1' : mIdx = 1
    · subst hm1'; have hxLo : ¬ x.toNat < STACK_MEM_HI.toNat := by unfold inSpan at hInO; have := hmV.1; omega
      rw [← hS0Mem]; refine (hFrame x fun h => h.elim hxLo fun hr => ?_).trans (hAccClk x hxLo)
      have hFD : ∀ (off w : UInt64), ((w = 8 ∧ (off = MktOff.insurance ∨ off = MktOff.insFronted ∨ off = MktOff.cumFronted ∨ off = MktOff.cumRepaid ∨
          off = MktOff.realizedPool ∨ off = MktOff.totalPosPnl ∨ off = MktOff.buffer ∨ off = MktOff.cumBadDebtPaid)) ∨ (off = MktOff.status ∧ w = 1)) → FieldSpan.disjoint ⟨o, 8⟩ ⟨off, w⟩ = true := by
        intro off w hw; rcases hfCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hw with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hD := fun (off w : UInt64) (ho' : off.toNat + w.toNat ≤ DexOff.size.toNat) (hin : inSpan (_ + off) w x) => not_inSpan_of_spansDisjoint hDM hInO (hdV.inSpan_sub ho' hin)
      have hF := fun (off w : UInt64) (ho' : off.toNat + w.toNat ≤ PflOff.size.toNat) (hin : inSpan (_ + off) w x) => not_inSpan_of_spansDisjoint hMF (hfV.inSpan_sub ho' hin) hInO
      have hM := fun (off w : UInt64) (ho' : off.toNat + w.toNat ≤ MktOff.size.toNat) (hd : FieldSpan.disjoint ⟨o, 8⟩ ⟨off, w⟩ = true) (hin : inSpan (_ + off) w x) => spanValid_field_disj hmV ho ho' hd ⟨hx.1, by rw [show (8 : UInt64).toNat = 8 from rfl]; exact hx.2⟩ hin
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | (h | h | h | h | h)
      · exact hD _ _ (by decide) h
      · exact hM _ 8 (by decide) (hFD _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)) h
      · exact hM _ 8 (by decide) (hFD _ _ (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)) h
      · exact hM _ 8 (by decide) (hFD _ _ (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) h
      · exact hM _ 8 (by decide) (hFD _ _ (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)) h
      · exact hD _ _ (by decide) h
      · exact hD _ _ (by decide) h
      · exact hM _ 8 (by decide) (hFD _ _ (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)) h
      · exact hM _ 8 (by decide) (hFD _ _ (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)) h
      · exact hD _ _ (by decide) h
      · exact hM _ 8 (by decide) (hFD _ _ (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩)) h
      · exact hM _ 8 (by decide) (hFD _ _ (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩)) h
      · exact hM _ 1 (by decide) (hFD _ _ (Or.inr ⟨rfl, rfl⟩)) h
      · exact hF _ _ (by decide) h
      · exact hF _ _ (by decide) h
      · exact hF _ _ (by decide) h
      · exact hF _ _ (by decide) h
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hfV hSlotLt h) hInO
    · rw [← hS0Mem]; exact hNotOtherMkt mIdx hmIdx hndM hSzM hm1' x hInO
  have hSib : ∀ (j : Nat) (hj : j < MAX_LEGS.toNat), UInt64.ofNat j ≠ slotIdxU → ∀ x, inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) (UInt64.ofNat j)) PflOff.legStride x → sSet.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun j hj hNeU x hx => by
    have hjU := ofNat_lt8 hj; have hInP := legPtrAt_inSpan_pfl hfV hjU hx; have hxLo : ¬ x.toNat < STACK_MEM_HI.toNat := by unfold inSpan at hInP; have := hfV.1; omega
    rw [← hS0Mem]; refine (hFrame x fun h => h.elim hxLo fun hr => ?_).trans (hAccClk x hxLo)
    have hD := fun (off w : UInt64) (ho' : off.toNat + w.toNat ≤ DexOff.size.toNat) hin => not_inSpan_of_spansDisjoint hDF hInP (hdV.inSpan_sub ho' hin)
    have hM := fun (off w : UInt64) (ho' : off.toNat + w.toNat ≤ MktOff.size.toNat) hin => not_inSpan_of_spansDisjoint hMF hInP (hmV.inSpan_sub ho' hin)
    have hHdrP := fun (off w : UInt64) (ho' : off.toNat + w.toNat ≤ PflOff.headerSize.toNat) hin => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hjU) hx ((pfl_hdrValid hfV).inSpan_sub ho' hin)
    rcases hr with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | (h | h | h | h | h)
    · exact hD _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hD _ _ (by decide) h
    · exact hD _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hD _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hM _ _ (by decide) h
    · exact hHdrP _ _ (by decide) h
    · exact hHdrP _ _ (by decide) h
    · exact hHdrP _ _ (by decide) h
    · exact hHdrP _ _ (by decide) h
    · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_other hfV hSlotLt hjU (Ne.symm hNeU)) hx h
  exact ⟨hHdr, hPid, hMag, hBody, hSib⟩

private theorem slotHdrAgree_of_accMemUnchanged {s0 sA sB : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hHdr : SlotHdrAgree sA s0 specs) (hAcc : AccMemUnchanged sA sB) : SlotHdrAgree sB s0 specs := fun k hk x hxLo hxHi => by
  have hSep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hkLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat := by have := hv.accPtr_toNat (Nat.le_of_lt hk); have := hv.aboveAccLo; omega
  exact (hAcc x (Nat.not_lt_of_ge (Nat.le_trans hSep (Nat.le_trans hkLo hxLo)))).trans (hHdr k hk x hxLo hxHi)

private theorem write64_slot_pres_other {s s' : SvmState} {p o off v : UInt64} (hpNW : p.toNat + 48 ≤ 2 ^ 64)
    (h1 : o.toNat + 8 ≤ 48) (h2 : off.toNat + 8 ≤ 48) (hNe : o ≠ off)
    (h8 : o.toNat = 0 ∨ o.toNat = 8 ∨ o.toNat = 16 ∨ o.toNat = 24 ∨ o.toNat = 32 ∨ o.toNat = 40) (h8' : off.toNat = 0 ∨ off.toNat = 8 ∨ off.toNat = 16 ∨ off.toNat = 24 ∨ off.toNat = 32 ∨ off.toNat = 40)
    (hFr : ∀ x : UInt64, ¬ inSpanNat (p + o) 8 x → s'.mem x = s.mem x) (hEq : s.readU64 (p + off) = v) : s'.readU64 (p + off) = v := by
  have hAdd1 : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega); have hAdd2 : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  rw [← hEq]; refine ProofA.Shared.readU64_eq_of_mem_agree (by rw [hAdd2]; omega) fun x hx => hFr x fun hin => ?_
  unfold inSpanNat at hx hin; rw [hAdd1] at hin; rw [hAdd2] at hx; have hNeN : o.toNat ≠ off.toNat := fun h => hNe (UInt64.toNat_inj.mp h); omega

private theorem freshCtx_setup_step {sSet sA0 sA sFC0 s1 s2 s3 s4 sFC : SvmState} {mktArr fc progId mkt trailStart trailCnt : UInt64}
    (hSpSet : StackRoom sSet 3500) (hAl0 : stackAlloc 8 sSet = .ok mktArr sA0) (hStMkt : storeU64 mktArr 0 mkt sA0 = .ok () sA)
    (hAlFC : stackAlloc 40 sA = .ok fc sFC0) (hSt0 : storeU64 fc 0 progId sFC0 = .ok () s1) (hSt8 : storeU64 fc 8 mktArr s1 = .ok () s2)
    (hSt16 : storeU64 fc 16 1 s2 = .ok () s3) (hSt24 : storeU64 fc 24 trailStart s3 = .ok () s4) (hSt32 : storeU64 fc 32 trailCnt s4 = .ok () sFC) :
    mktArr = sSet.stackSp - 8 ∧ AccMemUnchanged sSet sA ∧ fc = sSet.stackSp - 48 ∧ AccMemUnchanged sSet sFC ∧ sFC.stackSp = fc ∧
    sFC.readU64 (fc + 0) = progId ∧ sFC.readU64 (fc + 8) = sSet.stackSp - 8 ∧ sFC.readU64 (fc + 16) = 1 ∧
    sFC.readU64 (fc + 24) = trailStart ∧ sFC.readU64 (fc + 32) = trailCnt ∧ sFC.readU64 (sSet.stackSp - 8 + UInt64.ofNat 0 * 8) = mkt := by
  rw [stackAlloc_ok_iff, show ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 by decide] at hAl0; rcases hAl0 with ⟨rfl, rfl⟩
  have h8n : (8 : UInt64).toNat = 8 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl; have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo8 : (8 : UInt64).toNat ≤ sSet.stackSp.toNat := by have hLo := hSpSet.1; omega
  have hSubA : (sSet.stackSp - 8).toNat = sSet.stackSp.toNat - 8 := u64_sub_toNat_noWrap hLo8
  have ⟨hSA_sp, _, _, hRdMkt, hFrMkt'⟩ := storeU64_step (by rw [u64_add_0, hSubA]; have hHi := hSpSet.2; omega) hStMkt
  have hAccA : AccMemUnchanged sSet sA := fun x hx => hFrMkt' x (by rw [u64_add_0, hSubA]; have hHi := hSpSet.2; have hx' : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx; omega)
  have hSpA : StackRoom sA 3400 := ⟨by rw [hSA_sp, hSubA]; have hLo := hSpSet.1; omega, by rw [hSA_sp, hSubA]; exact Nat.le_trans (Nat.sub_le _ _) hSpSet.2⟩
  rw [stackAlloc_ok_iff, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hAlFC; rcases hAlFC with ⟨rfl, rfl⟩
  have hSubFC : (sA.stackSp - 40).toNat = sA.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by have hLoA := hSpA.1; omega)
  have hFcEq48 : sA.stackSp - 40 = sSet.stackSp - 48 := UInt64.toNat_inj.mp (by rw [hSubFC, hSA_sp, hSubA, u64_sub_toNat_noWrap (by have hLo := hSpSet.1; omega), h48n]; omega)
  have hNWo : ∀ o : UInt64, o.toNat + 8 ≤ 48 → (sA.stackSp - 40 + o).toNat + 8 ≤ STACK_MEM_HI.toNat := fun o ho => by
    have hLoA := hSpA.1; have hHi := hSpSet.2; have hLo := hSpSet.1; rw [u64_add_toNat_noWrap (by rw [hSubFC, hSA_sp, hSubA]; omega), hSubFC, hSA_sp, hSubA]; omega
  have hNWo64 : ∀ o : UInt64, o.toNat + 8 ≤ 48 → (sA.stackSp - 40 + o).toNat + 8 ≤ 2 ^ 64 := fun o ho => Nat.le_trans (hNWo o ho) (Nat.le_of_lt hHiLt)
  have ⟨hS1_sp, _, _, hRd0, hFr0'⟩ := storeU64_step (hNWo64 0 (by decide)) hSt0; have ⟨hS2_sp, _, _, hRd8, hFr8'⟩ := storeU64_step (hNWo64 8 (by decide)) hSt8
  have ⟨hS3_sp, _, _, hRd16, hFr16'⟩ := storeU64_step (hNWo64 16 (by decide)) hSt16; have ⟨hS4_sp, _, _, hRd24, hFr24'⟩ := storeU64_step (hNWo64 24 (by decide)) hSt24
  have ⟨hSFC_sp, _, _, hRd32, hFr32'⟩ := storeU64_step (hNWo64 32 (by decide)) hSt32
  have hFr : ∀ {sa sb : SvmState} {o : UInt64}, (∀ x : UInt64, x.toNat < (sA.stackSp - 40 + o).toNat ∨ (sA.stackSp - 40 + o).toNat + 8 ≤ x.toNat → sb.mem x = sa.mem x) →
      ∀ x, ¬ inSpanNat (sA.stackSp - 40 + o) 8 x → sb.mem x = sa.mem x := fun hF x hx => hF x (by unfold inSpanNat at hx; omega)
  have hFr0 := hFr hFr0'; have hFr8 := hFr hFr8'; have hFr16 := hFr hFr16'; have hFr24 := hFr hFr24'; have hFr32 := hFr hFr32'
  have hAccFC : AccMemUnchanged sSet sFC := fun x hx => by
    have hx' : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx
    have hOutO (o : UInt64) (ho : o.toNat + 8 ≤ 48) (hin : inSpanNat (sA.stackSp - 40 + o) 8 x) : False := by unfold inSpanNat at hin; have hNw := hNWo o ho; omega
    exact ((hFr32 x (hOutO 32 (by decide))).trans ((hFr24 x (hOutO 24 (by decide))).trans ((hFr16 x (hOutO 16 (by decide))).trans ((hFr8 x (hOutO 8 (by decide))).trans (hFr0 x (hOutO 0 (by decide))))))).trans (hAccA x hx)
  have hFcEq40 : sSet.stackSp - 8 + 0 = (sA.stackSp - 40) + 40 := UInt64.toNat_inj.mp (by
    have hHiA := hSpA.2; have hLo := hSpSet.1; have hLoA := hSpA.1
    rw [u64_add_0, hSubA, u64_add_toNat_noWrap (by rw [hSubFC, h40n]; omega), hSubFC, hSA_sp, hSubA]; omega)
  have hpNW48 : (sA.stackSp - 40).toNat + 48 ≤ 2 ^ 64 := by
    rw [hSubFC, hSA_sp, hSubA]; have hLo := hSpSet.1; have hHi := hSpSet.2; omega
  have hW := fun {sa sb : SvmState} {o off v : UInt64} h1 h2 hNe h8 h8' hFr hEq => write64_slot_pres_other (s := sa) (s' := sb) (p := sA.stackSp - 40) (o := o) (off := off) (v := v) hpNW48 h1 h2 hNe h8 h8' hFr hEq
  refine ⟨rfl, hAccA, hFcEq48, hAccFC, by dsimp only at hSFC_sp hS1_sp; rw [hSFC_sp, hS4_sp, hS3_sp, hS2_sp, hS1_sp],
    hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr32 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr24 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr16 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr8 hRd0))),
    hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr32 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr24 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr16 hRd8)),
    hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr32 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr24 hRd16),
    hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr32 hRd24, hRd32, ?_⟩
  change sFC.readU64 (sSet.stackSp - 8 + 0) = mkt; rw [hFcEq40]
  exact hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr32 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr24
    (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr16 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr8 (hW (by decide) (by decide) (by decide) (by decide) (by decide) hFr0 (by rw [← hFcEq40]; exact hRdMkt)))))

private theorem op12_freshLoop_step_spec {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {h1 : 1 < metas.length} (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    {s0 sSet sFC sFrEnd : SvmState} {mode : UInt8} {curSlot fc trailStart trailCnt : UInt64} (hS0Def : s0 = serializeTxWithCpi c metas signers ix df.percProgId hCpi)
    (hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size)) (hSpSet : StackRoom sSet 3500)
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))) (hHdr : SlotHdrAgree sSet s0 (txAccSpecs c metas signers))
    (hPid : readPubkey sSet (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId)
    (hMag : ∀ (mIdx : Nat) (hmIdx : mIdx < metas.length), ((txAccSpecs c metas signers)[mIdx]'(by rw [txAccSpecs_length]; exact hmIdx)).isDup = false →
      (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size = MktOff.size.toNat → sSet.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) mIdx) + 0) = s0.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) mIdx) + 0))
    (hFcEq : fc = sSet.stackSp - 48) (hAccFC : AccMemUnchanged sSet sFC) (hSpFCeq : sFC.stackSp = fc)
    (hFc0 : sFC.readU64 (fc + 0) = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
    (hFc8 : sFC.readU64 (fc + 8) = sSet.stackSp - 8) (hFc16 : sFC.readU64 (fc + 16) = 1) (hFc24 : sFC.readU64 (fc + 24) = trailStart)
    (hFc32 : sFC.readU64 (fc + 32) = trailCnt) (hMkt0 : sFC.readU64 (sSet.stackSp - 8 + UInt64.ofNat 0 * 8) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    (hTrInfo : 0 < trailCnt.toNat → ((if mode = 1 then 9 else 7) ≤ metas.length) ∧ trailStart = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (if mode = 1 then 9 else 7) ∧ trailCnt.toNat = metas.length - (if mode = 1 then 9 else 7))
    (hLoop : Program.checkAllLegsFreshLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) fc curSlot 0 false sFC = .ok () sFrEnd) :
    let specs := txAccSpecs c metas signers; let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2); let progId := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
    ∀ j : Nat, j < MAX_LEGS.toNat → let lp := Program.legPtrAt fData (UInt64.ofNat j)
      sSet.readU8 (lp + LegOff.active) ≠ 0 → sSet.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → sSet.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      ∃ (mIdx : Nat) (hmIdx : mIdx < metas.length) (mAcctJ : ChainAcct), (specs[mIdx]'(by rw [txAccSpecs_length]; exact hmIdx)).isDup = false ∧
        c.accts (metas[mIdx]'hmIdx).key = some mAcctJ ∧ isLiveMktAcct df.percProgId mAcctJ ∧ (mIdx = 1 ∨ (if mode = 1 then 9 else 7) ≤ mIdx) ∧
        readPubkey sSet (lp + LegOff.market) = (metas[mIdx]'hmIdx).key ∧ LegFreshAgainstMktSvm sSet fData lp (accPtr ACC_MEM_LO specs mIdx) progId curSlot false := by
  let specs := txAccSpecs c metas signers; let progId := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
  have hLen := txAccSpecs_length c metas signers; have hB2 := hB.2.2; change ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ix.size + 32 < 2 ^ 64 at hB2
  have hSz64 : UInt64.size = 2 ^ 64 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl; have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have h0n : 0 ≤ ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 := Nat.zero_le _; omega)
  have hSubFC : fc.toNat = sSet.stackSp.toNat - 48 := by rw [hFcEq, u64_sub_toNat_noWrap (by have hLo := hSpSet.1; omega), h48n]
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := rfl
  have hSpFC : StackRoom sFC ((MAX_LEGS - 0).toNat * 24) := ⟨by rw [hSpFCeq, hSubFC, h192]; have hLo := hSpSet.1; omega, by rw [hSpFCeq, hSubFC]; exact Nat.le_trans (Nat.sub_le _ _) hSpSet.2⟩
  have hFCNz : fc ≠ 0 := fun h0' => by have := congrArg UInt64.toNat h0'; rw [hSubFC] at this; have hLo := hSpSet.1; have h0n : (0 : UInt64).toNat = 0 := rfl; omega
  have hFCCtx : fc = 0 ∨ (sFC.stackSp.toNat ≤ fc.toNat ∧ fc.toNat + 40 ≤ 2 ^ 64) :=
    Or.inr ⟨by rw [hSpFCeq]; exact Nat.le_refl _, by have hHi := hSpSet.2; omega⟩
  have ⟨_, _, _, hLoopAll⟩ := checkAllLegsFreshLoop_ok_all_active_legs_fresh _ fc curSlot 0 false sFC sFrEnd hfV hSpFC hFCCtx hLoop
  intro specs' fData' progId' j hj lp hActS hSideS
  have hjU := ofNat_lt8 hj; have hLpJ := legPtrAt_spanValid hfV hjU
  have hFC8 := fun o ho => hLpJ.memEqOutside_readU8 (R := fun _ => False) ho hAccFC.to_memStackOr (fun h => h) (off := o)
  have hFC64 := fun o ho => hLpJ.memEqOutside_readU64 (R := fun _ => False) ho hAccFC.to_memStackOr (fun _ _ h => h) (off := o)
  have hFCKey := hLpJ.memEqOutside_readPubkey (R := fun _ => False) (by decide) hAccFC.to_memStackOr (fun _ _ h => h) (off := LegOff.market)
  obtain ⟨hRS, _, hFrFC⟩ := hLoopAll j (by have h0n : (0 : UInt64).toNat = 0 := rfl; omega) hj (by rwa [hFC8 LegOff.active (by decide)]) (by rwa [hFC8 LegOff.side (by decide)])
  rw [hFC64 LegOff.lastRefreshSlot (by decide)] at hRS
  obtain ⟨sAt, mFound, hAAt, hGeAt, hNZ, hKeyEq, hSrc, hFrAt⟩ := hFrFC hFCNz
  have hAccSetAt : AccMemUnchanged sSet sAt := hAccFC.trans hAAt; have hAccAtSet : AccMemUnchanged sAt sSet := fun x hx => (hAccSetAt x hx).symm
  have ⟨mIdx, hmIdx, hndM, hPosCond, hFoundEq⟩ : ∃ (mIdx : Nat) (hmIdx : mIdx < metas.length),
      (specs[mIdx]'(hLen ▸ hmIdx)).isDup = false ∧ (mIdx = 1 ∨ (if mode = 1 then 9 else 7) ≤ mIdx) ∧ mFound = accPtr ACC_MEM_LO specs mIdx := by
    rcases hSrc with ⟨hPos, k, hkLt, hMk⟩ | ⟨hPos, hTr⟩
    · rw [hFc16] at hPos hkLt; have h1n : (1 : UInt64).toNat = 1 := rfl; have hk0 : k = 0 := by omega
      subst hk0; rw [hFc8] at hMk; have hSub8 : (sSet.stackSp - 8).toNat = sSet.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by have hLo := hSpSet.1; omega)
      have hAdd0' : (sSet.stackSp - 8 + UInt64.ofNat 0 * 8).toNat = (sSet.stackSp - 8).toNat := by rw [show UInt64.ofNat 0 * 8 = (0 : UInt64) by decide, u64_add_0]
      have hMkSFC : sAt.readU64 (sSet.stackSp - 8 + UInt64.ofNat 0 * 8) = sFC.readU64 (sSet.stackSp - 8 + UInt64.ofNat 0 * 8) :=
        ProofA.Shared.readU64_eq_of_mem_agree (by rw [hAdd0', hSub8]; have hHi := hSpSet.2; omega)
          fun x hx => hGeAt x (by unfold inSpanNat at hx; rw [hAdd0', hSub8] at hx; rw [hSpFCeq, hSubFC]; have hLo := hSpSet.1; omega)
      rw [hMkSFC, hMkt0] at hMk; exact ⟨1, h1, hnd1, Or.inl rfl, hMk⟩
    · rw [hFc32] at hPos; rw [hFc32, hFc24] at hTr; have hStart := hTrInfo hPos
      have hTrAt : Program.findMktInTrailLoop (accPtr ACC_MEM_LO specs (if mode = 1 then 9 else 7)) (lp + LegOff.market) (UInt64.ofNat (specs.length - (if mode = 1 then 9 else 7))) sAt = .ok mFound sAt := by
        rw [← hStart.2.1, show specs.length - (if mode = 1 then 9 else 7) = trailCnt.toNat by rw [hLen, hStart.2.2], UInt64.ofNat_toNat]; exact hTr
      obtain ⟨mIdx, hmIdx, hkGe, hndM, hEqF⟩ := findMktInTrailLoop_txAcc_spec hv0 (slotHdrAgree_of_accMemUnchanged hv0 hHdr hAccSetAt) (by rw [hLen]; exact hB.1) (if mode = 1 then 9 else 7) (by rw [hLen]; exact hStart.1) hTrAt hNZ
      exact ⟨mIdx, hLen ▸ hmIdx, hndM, Or.inr hkGe, hEqF⟩
  subst hFoundEq; rw [hFc0] at hFrAt
  have ⟨hmLo0, _, hmNW0⟩ := validSlot_nonDup_bounds hv0 (hLen ▸ hmIdx) hndM; have hSep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs mIdx).toNat := hmLo0
  have hMNW : (accPtr ACC_MEM_LO specs mIdx).toNat + 88 + (specs[mIdx]'(hLen ▸ hmIdx)).dataLen.toNat + 10240 < 2 ^ 64 := hmNW0
  have h80n : ABI.accDataLenOffset.toNat = 80 := rfl; have h40n : ABI.accOwnerOffset.toNat = 40 := rfl; have h8k : ABI.accKeyOffset.toNat = 8 := rfl
  have hFrAtCopy := hFrAt; rcases hFrAtCopy with ⟨_, hDlAt, _, _⟩
  have hHdrM : ∀ x : UInt64, (accPtr ACC_MEM_LO specs mIdx).toNat ≤ x.toNat → x.toNat < (accPtr ACC_MEM_LO specs mIdx).toNat + 88 → sSet.mem x = s0.mem x :=
    fun x hx1 hx2 => hHdr mIdx (hLen ▸ hmIdx) x hx1 (by rw [ite_eq_right (by rw [hndM]; decide)]; exact hx2)
  have hDl0 : s0.readU64 (accPtr ACC_MEM_LO specs mIdx + ABI.accDataLenOffset) = MktOff.size := by
    have hDlAdd : (accPtr ACC_MEM_LO specs mIdx + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs mIdx).toNat + 80 := u64_add_toNat_noWrap (by rw [h80n]; omega)
    exact (ProofA.Shared.readU64_eq_of_mem_agree (by rw [hDlAdd]; omega) fun x hx =>
      (hAccSetAt x (by unfold inSpanNat at hx; rw [hDlAdd] at hx; omega)).trans (hHdrM x (by unfold inSpanNat at hx; rw [hDlAdd] at hx; omega) (by unfold inSpanNat at hx; rw [hDlAdd] at hx; omega))).symm.trans hDlAt
  have hIM := serializeTx_slot_info c metas signers ix df.percProgId hB hmIdx hndM
  have hS0Mem : s0.mem = (serializeTx c metas signers ix df.percProgId).mem := by rw [hS0Def]; rfl
  have hSzM : (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size = MktOff.size.toNat := by
    have hMod : (UInt64.ofNat (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size).toNat = (c.acctOrEmpty (metas[mIdx]'hmIdx).key).data.size :=
      by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[mIdx]'hmIdx) (List.getElem_mem hmIdx)))]
    have hR := hDl0; have hR64 : s0.readU64 (accPtr ACC_MEM_LO specs mIdx + ABI.accDataLenOffset) = (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO specs mIdx + ABI.accDataLenOffset) := by simp only [SvmState.readU64, SvmState.readU32, hS0Mem]
    rw [hR64, hIM.2.2.2.2.2.2.1] at hR; rw [← hMod]; exact congrArg UInt64.toNat hR
  have hDlLenEq : (specs[mIdx]'(hLen ▸ hmIdx)).dataLen.toNat = MktOff.size.toNat := by
    have hFi := txAccSpecs_nonDup_fields c metas signers hmIdx hndM; have hI2 := hIM.2.1; rw [hFi.2.2.2.2.2.2, UInt64.toNat_ofNat_of_lt' (by omega), hSzM]
  have hPBounds := hv0.noWrap; have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs := hv0.accPtr_toNat (Nat.le_refl specs.length)
  have hI8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 := by rw [u64_add_toNat_noWrap (by rw [hAft, h8n]; omega), h8n]
  have hPTo : progId.toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ix.size := by dsimp [progId]; rw [u64_add_toNat_noWrap (by rw [hI8, hIxU, hAft]; omega), hI8, hIxU]
  have hFrSet := legFreshAgainstMktSvm_accMem_transfer hfV hLpJ hmLo0 (by rw [← hDlLenEq]; omega) (by rw [hPTo, hAft]; omega) (by rw [hPTo, hAft]; omega) hAccAtSet hFrAt
  rcases hFrSet with ⟨hOwnS, hDlS, hMagS, hBodyS⟩
  have hOwn0 : accOwner s0 (accPtr ACC_MEM_LO specs mIdx) = df.percProgId := by
    rw [← hPid]; unfold accOwner
    have hOwAdd : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs mIdx)).toNat = (accPtr ACC_MEM_LO specs mIdx).toNat + 40 := by unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by rw [h40n]; omega), h40n]
    rw [← ProofA.Shared.readPubkey_eq_of_mem_agree (by rw [hOwAdd]; omega) (fun x hx => hHdrM x (by unfold inSpanNat at hx; rw [hOwAdd] at hx; omega) (by unfold inSpanNat at hx; rw [hOwAdd] at hx; omega)), hOwnS]
  have hMag0 : s0.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx) + 0) = MAGIC_MARKET := by
    rw [← hMag mIdx hmIdx hndM hSzM]; rw [show MktOff.magic = (0 : UInt64) from rfl] at hMagS; exact hMagS
  rw [hS0Def] at hOwn0 hDl0 hMag0
  obtain ⟨mAcctJ, hmJ, hOwnJ, hSzJ, hMagJ⟩ := liveKind_of_slot_check (hCpi := hCpi) hB hmIdx hndM (exactLen := MktOff.size) (by decide) hOwn0 hDl0 hMag0
  have hKpAdd : (AccountView.keyPtr (accPtr ACC_MEM_LO specs mIdx)).toNat = (accPtr ACC_MEM_LO specs mIdx).toNat + 8 := by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by rw [h8k]; omega), h8k]
  have hKpNW : (AccountView.keyPtr (accPtr ACC_MEM_LO specs mIdx)).toNat + 32 ≤ 2 ^ 64 := by rw [hKpAdd]; omega
  have hKeyAtSet : readPubkey sSet (AccountView.keyPtr (accPtr ACC_MEM_LO specs mIdx)) = (metas[mIdx]'hmIdx).key := by
    have hKe0 := ProofA.Shared.readPubkey_eq_of_mem_agree hKpNW fun x hx => hHdrM x (by unfold inSpanNat at hx; rw [hKpAdd] at hx; omega) (by unfold inSpanNat at hx; rw [hKpAdd] at hx; omega)
    have hRPk : readPubkey s0 (AccountView.keyPtr (accPtr ACC_MEM_LO specs mIdx)) = readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO specs mIdx)) := by simp only [readPubkey, SvmState.readU64, SvmState.readU32, hS0Mem]
    exact hKe0.trans (hRPk.trans hIM.2.2.2.1)
  have hK1 := ProofA.Shared.readPubkey_eq_of_mem_agree hKpNW fun x hx => hAccSetAt x (by unfold inSpanNat at hx; rw [hKpAdd] at hx; omega)
  have hK2 := ProofA.Shared.readPubkey_eq_of_mem_agree hKpNW fun x hx => hAccFC x (by unfold inSpanNat at hx; rw [hKpAdd] at hx; omega)
  have hKeq0 : readPubkey sSet (lp + LegOff.market) = (metas[mIdx]'hmIdx).key := by rw [← hKeyAtSet, ← hK2, show readPubkey sFC (AccountView.keyPtr (accPtr ACC_MEM_LO specs mIdx)) = readPubkey sFC (lp + LegOff.market) by rw [← hKeyEq, hK1, ← hK2], hFCKey]
  exact ⟨hRS, mIdx, hmIdx, mAcctJ, hndM, hmJ, ⟨hOwnJ, hSzJ, hMagJ⟩, hPosCond, hKeq0, ⟨hOwnS, hDlS, hMagS, hBodyS⟩⟩

/-- **Compiled `Op 12` (`Program.handleLiquidate`) Anti-Selective-Liquidation Theorem (`op12_anti_selective_liquidation_all_legs_fresh`)**:
    Whenever `Program.handleLiquidate` succeeds (`= .ok () sPost`):
    1. Every active open leg `j < 8` in the settled pre-liquidation state `sSet` has `lastRefreshSlot = c.slot` and satisfies `LegFreshAgainstMktSvm` against its live `Market`.
    2. Every active open sibling leg `j ≠ slotIdx` in the pre-transaction portfolio `vAcct1` already had `acctLegLastRefreshSlot vAcct1 j = c.slot` and full live market freshness. -/
theorem op12_anti_selective_liquidation_all_legs_fresh (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    7 ≤ metas.length ∧ ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      let specs := txAccSpecs c metas signers; let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1); let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
      let progId := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size; let mode : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
      ∃ (dAcct1 mAcct1 vAcct1 : ChainAcct) (slotIdx : Nat) (sClk sSet : SvmState) (shortfall : UInt64),
        (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false ∧ (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false ∧
        (specs[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false ∧ c.accts (metas[0]'h0).key = some dAcct1 ∧
        c.accts (metas[1]'h1).key = some mAcct1 ∧ c.accts (metas[2]'h2).key = some vAcct1 ∧
        isLiveDexAcct df.percProgId dAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 ∧ isLivePflAcct df.percProgId vAcct1 ∧
        slotIdx < MAX_LEGS.toNat ∧ acctLegActive vAcct1 slotIdx ≠ 0 ∧ acctLegMarket vAcct1 slotIdx = (metas[1]'h1).key ∧
        acctLegMarketId vAcct1 slotIdx = acctMktMarketId mAcct1 ∧ acctLegSide vAcct1 slotIdx ≠ SIDE_FLAT ∧
        Program.settleAndRefreshLeg dData mData fData (UInt64.ofNat slotIdx) c.slot (mode == 0) sClk = .ok shortfall sSet ∧
        (∀ j : Nat, j < MAX_LEGS.toNat → let lp := Program.legPtrAt fData (UInt64.ofNat j)
          sSet.readU8 (lp + LegOff.active) ≠ 0 → sSet.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
          sSet.readU64 (lp + LegOff.lastRefreshSlot) = c.slot ∧ ∃ (mIdx : Nat) (hmIdx : mIdx < metas.length) (mAcctJ : ChainAcct),
            (specs[mIdx]'(by rw [txAccSpecs_length]; exact hmIdx)).isDup = false ∧ c.accts (metas[mIdx]'hmIdx).key = some mAcctJ ∧
            isLiveMktAcct df.percProgId mAcctJ ∧ (mIdx = 1 ∨ (if mode = 1 then 9 else 7) ≤ mIdx) ∧
            readPubkey sSet (lp + LegOff.market) = (metas[mIdx]'hmIdx).key ∧ LegFreshAgainstMktSvm sSet fData lp (accPtr ACC_MEM_LO specs mIdx) progId c.slot false) ∧
        (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → acctLegActive vAcct1 j ≠ 0 → acctLegSide vAcct1 j ≠ SIDE_FLAT →
          acctLegLastRefreshSlot vAcct1 j = c.slot ∧ ∃ (mIdx : Nat) (hmIdx : mIdx < metas.length) (mAcctJ : ChainAcct),
            (specs[mIdx]'(by rw [txAccSpecs_length]; exact hmIdx)).isDup = false ∧ c.accts (metas[mIdx]'hmIdx).key = some mAcctJ ∧
            isLiveMktAcct df.percProgId mAcctJ ∧ (mIdx = 1 ∨ (if mode = 1 then 9 else 7) ≤ mIdx) ∧
            acctLegMarket vAcct1 j = (metas[mIdx]'hmIdx).key ∧ (acctLegBankruptMark vAcct1 j = 0 → LegFreshNormalChain vAcct1 mAcctJ j c.slot) ∧
            LegFreshAgainstMktSvm sSet fData (Program.legPtrAt fData (UInt64.ofNat j)) (accPtr ACC_MEM_LO specs mIdx) progId c.slot false) := by
  obtain ⟨s0, hS0Def⟩ : ∃ s0, s0 = serializeTxWithCpi c metas signers ix df.percProgId hCpi := ⟨_, rfl⟩
  let specs := txAccSpecs c metas signers
  have hS0Mem : s0.mem = (serializeTx c metas signers ix df.percProgId).mem := by rw [hS0Def]; rfl
  have hS0Slot : s0.slot = c.slot := by rw [hS0Def]; rfl
  have hLen := txAccSpecs_length c metas signers; have hStSp : s0.stackSp = STACK_MEM_HI := by rw [hS0Def]; exact (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hSp0 : StackRoom s0 4096 := ⟨by rw [hStSp]; decide, by rw [hStSp]; exact Nat.le_refl _⟩
  have hCall0 : Program.handleLiquidate ACC_MEM_LO s0 = .ok () sPost := by rw [hS0Def]; exact hCall
  unfold Program.handleLiquidate at hCall0; rw [bind_ok_iff] at hCall0; rcases hCall0 with ⟨⟨n, dex, ixS, progId⟩, sP, hP0, h⟩
  have hsP : sP = s0 := (parseIxOnly_ok_elim ACC_MEM_LO s0 sP _ hP0).1; subst sP; have ⟨hN7B, h⟩ := bind_require_ok h
  rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨mkt, hN1, h⟩; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨pfl, hN2, h⟩
  rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨liqTok, hN3, h⟩; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨mint, hN4, h⟩
  rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨vaultPda, hN5, h⟩; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨tokProg, hN6, h⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) h with ⟨_, hNd0, h⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) h with ⟨_, hNd1, h⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) h with ⟨_, hNd2, h⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) h with ⟨_, _, h⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) h with ⟨_, _, h⟩
  have hM0 := ((prog_requireNonDup_ok_iff _ _ _).mp hNd0).1; have hM1 := ((prog_requireNonDup_ok_iff _ _ _).mp hNd1).1; have hM2 := ((prog_requireNonDup_ok_iff _ _ _).mp hNd2).1
  rw [bind_ok_iff] at h; rcases h with ⟨mode, sM, hM, h⟩
  have ⟨hModeEq, hsM⟩ : (mode = if ixS.len > 1 then s0.readU8 (ixS.ptr + 1) else 0) ∧ sM = s0 := by
    unfold Program.loadOptU8 at hM; by_cases hgt : ixS.len > 1
    · simp only [hgt, ↓reduceIte] at hM ⊢; rw [loadU8_ok_iff] at hM; exact ⟨hM.1, hM.2⟩
    · simp only [hgt, ↓reduceIte, pure_ok_iff] at hM ⊢; exact hM
  subst sM; have ⟨hMdLe, h⟩ := bind_require_ok h
  have hMode01 : mode = 0 ∨ mode = 1 := by
    have hLe := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hMdLe); rw [show (1 : UInt8).toNat = 1 from rfl] at hLe
    exact (Nat.le_one_iff_eq_zero_or_eq_one.mp hLe).imp UInt8.toNat_inj.mp UInt8.toNat_inj.mp
  rw [bind_ok_iff] at h; rcases h with ⟨reqQty, sQ, hQ, h⟩
  have hsQ : sQ = s0 := by unfold Program.loadOptU64 at hQ; split at hQ; exact ((loadU64_ok_iff ..).mp hQ).2; exact ((pure_ok_iff ..).mp hQ).2
  subst sQ; rcases bind_pureM_ok (pureM_prog_requireWritable _) h with ⟨_, _, h⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) h with ⟨_, hChk0, h⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) h with ⟨_, hChk1, h⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) h with ⟨_, hChk2, h⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, _, h⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, sDv, hDv, h⟩; have hsDv : sDv = s0 := ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ s0 sDv).mp hDv).2.2.2.2.2.2; subst sDv
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) h with ⟨_, _, h⟩; have ⟨_, h⟩ := bind_require_ok (bind_loadU8_ok h)
  rw [bind_ok_iff] at h; rcases h with ⟨curSlot, sClk, hClk, h⟩
  have hLo40n := hSp0.1; have h40n : (40 : UInt64).toNat = 40 := rfl; have h0n : (0 : UInt64).toNat = 0 := rfl
  have hLo40 : (40 : UInt64).toNat ≤ s0.stackSp.toNat := by omega
  have h40Ne : s0.stackSp - 40 ≠ 0 := fun h0 => by have h0t := congrArg UInt64.toNat h0; rw [u64_sub_toNat_noWrap hLo40] at h0t; omega
  have ⟨hCurSlot, _, _⟩ := prog_getClockSlot_ok_spec curSlot s0 sClk hLo40 h40Ne hClk
  rcases getClockSlot_step curSlot s0 sClk (hSp0.mono (by omega)) hClk with ⟨_, hAccClk, hStepClk⟩
  have hChkOrPure : PureM (Program.checkOracleFresh (AccountView.dataPtr mkt) curSlot) := by unfold Program.checkOracleFresh; exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
  rcases bind_pureM_ok hChkOrPure h with ⟨_, _, h⟩; rcases bind_pureM_ok (findLegLoop_pure _ _ _) (bind_loadU64_ok h) with ⟨slotIdxU, hFind, h⟩
  have ⟨hSlotLtB, h⟩ := bind_require_ok h; have hSlotLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, hLegMkt, h⟩; have hLegMktEq := ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMkt).1
  have ⟨hOpenB, h⟩ := bind_require_ok (bind_loadU64_ok (bind_loadU8_ok h)); simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hOpenB
  rw [bind_ok_iff] at h; rcases h with ⟨shortfall, sSet, hSet, h⟩
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨mktArr, sA0, hAl0, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, sA, hStMkt, h⟩
  have hTrailElim : ∀ (k0 : Ptr × UInt64 → SolanaM Unit),
      ((do
        let p ← if mode == 1 then do
            SolanaM.require (n >= 9) Err.notEnoughAccountKeys
            let lpTmp ← AccountView.nextCursor tokProg
            let loTmp ← AccountView.nextCursor lpTmp
            let tc := if n > 9 then n - 9 else 0
            let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
            pure (ts, tc)
          else do
            let tc := if n > 7 then n - 7 else 0
            let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure (0 : UInt64)
            pure (ts, tc)
        k0 p) : SolanaM Unit) sA = .ok () sPost →
      ∃ trailStart trailCnt,
        (mode = 1 → 9 ≤ n.toNat ∧ ∃ lpTmp loTmp, AccountView.nextCursor tokProg sA = .ok lpTmp sA ∧ AccountView.nextCursor lpTmp sA = .ok loTmp sA ∧
          trailCnt = (if n > 9 then n - 9 else 0) ∧ (trailCnt > 0 → AccountView.nextCursor loTmp sA = .ok trailStart sA)) ∧
        (mode = 0 → trailCnt = (if n > 7 then n - 7 else 0) ∧ (trailCnt > 0 → AccountView.nextCursor tokProg sA = .ok trailStart sA)) ∧
        k0 (trailStart, trailCnt) sA = .ok () sPost := fun k0 h0 => by
    dsimp only at h0; by_cases hm1b : mode = 1
    · rw [ite_eq_left (beq_iff_eq.mpr hm1b)] at h0; have ⟨hN9B, h0⟩ := bind_require_ok h0
      have h9 : 9 ≤ n.toNat := by have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN9B); rw [show (9 : UInt64).toNat = 9 from rfl] at this; exact this
      rcases bind_pureM_ok (PureM.nextCursor _) h0 with ⟨lpTmp, hN7', h0⟩; rcases bind_pureM_ok (PureM.nextCursor _) h0 with ⟨loTmp, hN8', h0⟩
      by_cases hTc : (if n > 9 then n - 9 else 0) > 0
      · rw [ite_eq_left hTc] at h0; rcases bind_pureM_ok (PureM.nextCursor _) h0 with ⟨ts, hN9', h0⟩
        exact ⟨ts, _, (fun _ => ⟨h9, lpTmp, loTmp, hN7', hN8', rfl, fun _ => hN9'⟩), (fun hm0 => absurd (hm0 ▸ hm1b) (by decide)), bind_pure_sol_ok h0⟩
      · rw [ite_eq_right hTc] at h0; exact ⟨0, _, (fun _ => ⟨h9, lpTmp, loTmp, hN7', hN8', rfl, fun hGt => absurd hGt hTc⟩), (fun hm0 => absurd (hm0 ▸ hm1b) (by decide)), bind_pure_sol_ok (bind_pure_sol_ok h0)⟩
    · rw [ite_eq_right (mt beq_iff_eq.mp hm1b)] at h0
      by_cases hTc : (if n > 7 then n - 7 else 0) > 0
      · rw [ite_eq_left hTc] at h0; rcases bind_pureM_ok (PureM.nextCursor _) h0 with ⟨ts, hN7', h0⟩
        exact ⟨ts, _, (fun hm1 => absurd hm1 hm1b), (fun _ => ⟨rfl, fun _ => hN7'⟩), bind_pure_sol_ok h0⟩
      · rw [ite_eq_right hTc] at h0; exact ⟨0, _, (fun hm1 => absurd hm1 hm1b), (fun _ => ⟨rfl, fun hGt => absurd hGt hTc⟩), bind_pure_sol_ok (bind_pure_sol_ok h0)⟩
  rcases hTrailElim _ h with ⟨trailStart, trailCnt, hTr1, hTr0, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨fc, sFC0, hAlFC, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hSt0, h⟩; rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hSt8, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hSt16, h⟩; rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hSt24, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, sFC, hSt32, h⟩; rw [bind_ok_iff] at h; rcases h with ⟨_, sFrEnd, hLoop, _⟩
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO specs (UInt64.ofNat ix.size) := validSerializedInput_of_mem_eq hS0Mem (serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB)
  have hR8 : ∀ p, s0.readU8 p = (serializeTx c metas signers ix df.percProgId).readU8 p := fun p => by unfold SvmState.readU8; rw [hS0Mem]
  have hR32 : ∀ p, s0.readU32 p = (serializeTx c metas signers ix df.percProgId).readU32 p := fun p => by simp only [SvmState.readU32, hS0Mem]
  have hR64 : ∀ p, s0.readU64 p = (serializeTx c metas signers ix df.percProgId).readU64 p := fun p => by simp only [SvmState.readU64, SvmState.readU32, hS0Mem]
  have hRPk : ∀ p, readPubkey s0 p = readPubkey (serializeTx c metas signers ix df.percProgId) p := fun p => by simp only [readPubkey, SvmState.readU64, SvmState.readU32, hS0Mem]
  rw [hv0.parseIxOnly_valid] at hP0; rcases Prod.mk.inj (SvmStep.ok.inj hP0).1 with ⟨rfl, rfl, rfl, rfl⟩
  have hLen7 : 7 ≤ metas.length := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN7B); rw [show (7 : UInt64).toNat = 7 from rfl, UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; rw [hLen]; have := hB.1; omega), hLen] at this; exact this
  refine ⟨hLen7, fun h0 h1 h2 => ?_⟩
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  rw [hv0.nextCursor_at (k := 0) (by rw [hLen]; exact h0)] at hN1; cases hN1; rw [hv0.nextCursor_at (k := 1) (by rw [hLen]; exact h1)] at hN2; cases hN2
  rw [hv0.nextCursor_at (k := 2) (by rw [hLen]; exact h2)] at hN3; cases hN3; rw [hv0.nextCursor_at (k := 3) (by rw [hLen]; exact h3)] at hN4; cases hN4
  rw [hv0.nextCursor_at (k := 4) (by rw [hLen]; exact h4)] at hN5; cases hN5; rw [hv0.nextCursor_at (k := 5) (by rw [hLen]; exact h5)] at hN6; cases hN6
  have hnd0 := nonDup_of_marker_on_validInput hv0 (hLen ▸ h0) hM0; have hnd1 := nonDup_of_marker_on_validInput hv0 (hLen ▸ h1) hM1; have hnd2 := nonDup_of_marker_on_validInput hv0 (hLen ▸ h2) hM2
  have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; have hB2 := hB.2.2; change ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ix.size + 32 < 2 ^ 64 at hB2; have h0n : 0 ≤ ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 := Nat.zero_le _; omega)
  have hModeP_eq : mode = (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) := by
    rw [hModeEq]; by_cases h2le : 2 ≤ ix.size
    · have ht : UInt64.ofNat ix.size > 1 := UInt64.lt_iff_toNat_lt.mpr (by rw [hIxU]; have : (1 : UInt64).toNat = 1 := rfl; omega)
      simp only [h2le, ht, ↓reduceIte]; exact (hR8 _).trans (ProofA.Shared.serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega))
    · have hf : ¬ UInt64.ofNat ix.size > 1 := fun h => h2le (by have := UInt64.lt_iff_toNat_lt.mp h; rw [hIxU] at this; have : (1 : UInt64).toNat = 1 := rfl; omega)
      simp only [h2le, hf, ↓reduceIte]
  rw [hModeP_eq] at hMode01 hSet hTr1 hTr0; let mode' : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
  have hCurSlotC : curSlot = c.slot := hCurSlot.trans hS0Slot; rw [hCurSlotC] at hSet hLoop
  have mkChk := fun (i : Nat) (hi : i < metas.length) (hndI : (specs[i]'(hLen ▸ hi)).isDup = false) (sz : UInt64) (mag : UInt32)
      (hChk : Program.checkOwnedMagic (accPtr ACC_MEM_LO specs i) (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) sz mag s0 = .ok () s0) =>
    have hC := (prog_checkOwnedMagic_ok_iff (accPtr ACC_MEM_LO specs i) (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) sz mag s0 s0).mp hChk
    (prog_checkOwnedMagic_ok_iff (accPtr ACC_MEM_LO specs i) (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) sz mag _ _).mpr ⟨by unfold accOwner; rw [← hRPk, ← hRPk]; exact hC.1, by rw [← hR64]; exact hC.2.1, by rw [← hR32]; exact hC.2.2.1, rfl⟩
  obtain ⟨dAcct1, hd1, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) (mkChk 0 h0 hnd0 DexOff.size MAGIC_DEX hChk0)
  obtain ⟨mAcct1, hm1, hmOwn, hmSz, hmMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) (mkChk 1 h1 hnd1 MktOff.size MAGIC_MARKET hChk1)
  obtain ⟨vAcct1, hv1, hvOwn, hvSz, hvMag, hvSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h2 hnd2 (by decide) (mkChk 2 h2 hnd2 PflOff.size MAGIC_PORTFOLIO hChk2)
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := ⟨hmSpan.1, hmSpan.2⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) := ⟨hvSpan.1, hvSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = vAcct1 := by unfold Chain.acctOrEmpty; rw [hv1]
  have hDM := ProofA.Shared.slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr1, hmSz]; exact Nat.le_refl _)
  have hDF := ProofA.Shared.slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr2, hvSz]; exact Nat.le_refl _)
  have hMF := ProofA.Shared.slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1, hmSz]; exact Nat.le_refl _) (by rw [hOr2, hvSz]; exact Nat.le_refl _)
  have hSpClk : StackRoom sClk 3900 := hStepClk.room_after (need := 3900) (hSp0.mono (by omega)); have hSep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hClkAgree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => (hAccClk x (fun hlt => Nat.not_le_of_gt hlt hx)).trans (congrFun hS0Mem x)
  have hClkLegAgr : ∀ x, inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) (UInt64.ofNat slotIdxU.toNat)) PflOff.legStride x → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx =>
    hClkAgree x (by have hIn := legPtrAt_inSpan_pfl hfV (ofNat_lt8 hSlotLt) hx; unfold inSpan at hIn; have := hfV.1; omega)
  have ⟨hClk8, hClk64, hClkPk⟩ := chain_leg_reads_of_mem hB h2 hnd2 hv1 hvSz hSlotLt hfV hClkLegAgr
  have ⟨_, hFoundAct, hMidEq⟩ := ProofA.Shared.findLegLoop_found_active (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) _ 0 hFind hSlotLt
  have hLegAct : acctLegActive vAcct1 slotIdxU.toNat ≠ 0 := by have hR := hClk8 LegOff.active (by decide); rw [UInt64.ofNat_toNat] at hR; unfold acctLegActive; rw [← hR]; exact hFoundAct
  have hLegMktKey : acctLegMarket vAcct1 slotIdxU.toNat = (metas[1]'h1).key := by
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have h1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1
    have h1Len : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
    have h8k : ABI.accKeyOffset.toNat = 8 := rfl; have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hKpTo : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 8 := by unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by rw [h8k]; omega), h8k]
    have hKp1 := ProofA.Shared.readPubkey_eq_of_mem_agree (p := AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) (by rw [hKpTo]; omega) fun x hx => hClkAgree x (by unfold inSpanNat at hx; rw [hKpTo] at hx; omega)
    have hR := hClkPk LegOff.market (by decide); rw [UInt64.ofNat_toNat] at hR; unfold acctLegMarket; rw [← hR, ← hLegMktEq, hKp1, hI1.2.2.2.1]
  have hLegMid : acctLegMarketId vAcct1 slotIdxU.toNat = acctMktMarketId mAcct1 := by
    have hMidU := ProofA.Shared.readU64_eq_of_mem_agree (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hClkAgree x (by have hIn := hmV.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) ⟨hx.1, by rw [show (8 : UInt64).toNat = 8 from rfl]; exact hx.2⟩; unfold inSpan at hIn; have := hmV.1; omega)
    have hR := hClk64 LegOff.marketId (by decide); rw [UInt64.ofNat_toNat] at hR; have hRM := ProofA.Shared.slot_rdU64 (progId := df.percProgId) hB h1 hnd1 hm1 MktOff.marketId (by rw [hmSz]; decide)
    unfold acctLegMarketId acctMktMarketId; rw [← hR, hMidEq, hMidU, hRM]
  have hLegSide : acctLegSide vAcct1 slotIdxU.toNat ≠ SIDE_FLAT := by have hR := hClk8 LegOff.side (by decide); rw [UInt64.ofNat_toNat] at hR; unfold acctLegSide; rw [← hR]; exact hOpenB.1
  have hSetSpec := kernel_settleAndRefreshLeg_spec _ _ _ slotIdxU c.slot shortfall (mode' == 0) sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpClk.mono (by decide)) hSet
  have hSpSet : StackRoom sSet 3500 := hSetSpec.2.1.room_after (need := 3500) (hSpClk.mono (by decide)); clear hSetSpec
  have ⟨hHdr, hPid, hMag, hBody, hSib⟩ := settleRefresh_op12_frames hB hnd0 hnd1 hnd2 hd1 hm1 hv1 hdSz hmSz hvSz hS0Mem hAccClk hSlotLt (hSpClk.mono (by decide)) hdV hmV hfV hDM hDF hMF hSet
  obtain ⟨rfl, hAccA, hFcEq48, hAccFC, hSFC_sp, hFc0, hFc8, hFc16, hFc24, hFc32, hMkt0⟩ := freshCtx_setup_step hSpSet hAl0 hStMkt hAlFC hSt0 hSt8 hSt16 hSt24 hSt32
  have hStepS : ∀ i < specs.length, AccountView.nextCursor (accPtr ACC_MEM_LO specs i) sA = .ok (accPtr ACC_MEM_LO specs (i + 1)) sA :=
    fun i hi => nextCursor_of_hdrAgree hv0 (slotHdrAgree_of_accMemUnchanged hv0 hHdr hAccA) hi
  have hTrInfo : 0 < trailCnt.toNat → ((if mode' = 1 then 9 else 7) ≤ metas.length) ∧ trailStart = accPtr ACC_MEM_LO specs (if mode' = 1 then 9 else 7) ∧ trailCnt.toNat = metas.length - (if mode' = 1 then 9 else 7) := fun hPos => by
    have hMLtU : (UInt64.ofNat specs.length).toNat = specs.length := UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; rw [hLen]; have := hB.1; omega)
    have hTcGt0 : trailCnt > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [show (0 : UInt64).toNat = 0 from rfl]; exact hPos)
    rcases hMode01 with hm0 | hm1
    · have ⟨hTc, hTs⟩ := hTr0 hm0; rw [ite_eq_right (by dsimp only [mode']; rw [hm0]; decide)]
      have hGtU : UInt64.ofNat specs.length > 7 := Classical.byContradiction fun hNot => by rw [hTc, ite_eq_right hNot] at hTcGt0; exact absurd hTcGt0 (by decide)
      have h7N := UInt64.lt_iff_toNat_lt.mp hGtU; rw [hMLtU, show (7 : UInt64).toNat = 7 from rfl, hLen] at h7N
      rw [hTc, ite_eq_left hGtU, u64_sub_toNat_noWrap (by rw [hMLtU, show (7 : UInt64).toNat = 7 from rfl, hLen]; omega), hMLtU, hLen, show (7 : UInt64).toNat = 7 from rfl]
      have hN7 := hTs hTcGt0; rw [hStepS 6 (by rw [hLen]; omega)] at hN7; cases hN7; exact ⟨by omega, rfl, rfl⟩
    · have ⟨h9, lpTmp, loTmp, hL7, hL8, hTc, hTs⟩ := hTr1 hm1; rw [ite_eq_left (by exact hm1)]; rw [hMLtU, hLen] at h9
      rw [hStepS 6 (by rw [hLen]; omega)] at hL7; cases hL7; rw [hStepS 7 (by rw [hLen]; omega)] at hL8; cases hL8
      have hGtU : UInt64.ofNat specs.length > 9 := Classical.byContradiction fun hNot => by rw [hTc, ite_eq_right hNot] at hTcGt0; exact absurd hTcGt0 (by decide)
      have h9N := UInt64.lt_iff_toNat_lt.mp hGtU; rw [hMLtU, show (9 : UInt64).toNat = 9 from rfl, hLen] at h9N
      rw [hTc, ite_eq_left hGtU, u64_sub_toNat_noWrap (by rw [hMLtU, show (9 : UInt64).toNat = 9 from rfl, hLen]; omega), hMLtU, hLen, show (9 : UInt64).toNat = 9 from rfl]
      have hN9 := hTs hTcGt0; rw [hStepS 8 (by rw [hLen]; omega)] at hN9; cases hN9; exact ⟨h9, rfl, rfl⟩
  have hAllSSet := op12_freshLoop_step_spec hB (h1 := h1) hnd1 hS0Def hv0 hSpSet hfV hHdr hPid hMag hFcEq48 hAccFC hSFC_sp hFc0 hFc8 hFc16 hFc24 hFc32 hMkt0 hTrInfo hLoop
  refine ⟨dAcct1, mAcct1, vAcct1, slotIdxU.toNat, sClk, sSet, shortfall, hnd0, hnd1, hnd2, hd1, hm1, hv1, ⟨hdOwn, hdSz, hdMag⟩, ⟨hmOwn, hmSz, hmMag⟩, ⟨hvOwn, hvSz, hvMag⟩,
    hSlotLt, hLegAct, hLegMktKey, hLegMid, hLegSide, by rw [UInt64.ofNat_toNat]; exact hSet, hAllSSet, fun j hj hNeU hActV hSideV => ?_⟩
  have hNeU' : UInt64.ofNat j ≠ slotIdxU := fun h => hNeU (by have := congrArg UInt64.toNat h; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)] at this; exact this)
  have hSibJ := hSib j hj hNeU'; have ⟨hLeg8, hLeg64, hLegPk⟩ := chain_leg_reads_of_mem hB h2 hnd2 hv1 hvSz hj hfV hSibJ
  obtain ⟨hRS, mIdx, hmIdx, mAcctJ, hndM, hmJ, hmLiveJ, hPosCond, hMktKeyS, hFrSet⟩ := hAllSSet j hj (by rw [hLeg8 LegOff.active (by decide)]; exact hActV) (by rw [hLeg8 LegOff.side (by decide)]; exact hSideV)
  have hRSV : acctLegLastRefreshSlot vAcct1 j = c.slot := by unfold acctLegLastRefreshSlot; rw [← hLeg64 LegOff.lastRefreshSlot (by decide)]; exact hRS
  have hMktKeyV : acctLegMarket vAcct1 j = (metas[mIdx]'hmIdx).key := by unfold acctLegMarket; rw [← hLegPk LegOff.market (by decide)]; exact hMktKeyS
  have ⟨hmLo, _, hmNW⟩ := validSlot_nonDup_bounds hv0 (hLen ▸ hmIdx) hndM; have hInfoJ := serializeTx_slot_info c metas signers ix df.percProgId hB hmIdx hndM
  have hOrJ : c.acctOrEmpty (metas[mIdx]'hmIdx).key = mAcctJ := by unfold Chain.acctOrEmpty; rw [hmJ]
  have hDLJ : (specs[mIdx]'(hLen ▸ hmIdx)).dataLen.toNat = MktOff.size.toNat := by
    rw [(txAccSpecs_nonDup_fields c metas signers hmIdx hndM).2.2.2.2.2.2, UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; have := hInfoJ.2.1; omega), hOrJ, hmLiveJ.2.1]
  have hmVJ : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs mIdx)) := by
    have : MktOff.size.toNat = 464 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨by rw [dataPtr_toNat_of_lt (by omega)]; omega, by rw [dataPtr_toNat_of_lt (by omega)]; omega⟩
  exact ⟨hRSV, mIdx, hmIdx, mAcctJ, hndM, hmJ, hmLiveJ, hPosCond, hMktKeyV,
    fun hBk0 => legFreshNormalChain_of_svm (hB := hB) h2 hmIdx hnd2 hndM hv1 hmJ ⟨hvOwn, hvSz, hvMag⟩ hmLiveJ hj hSibJ
      (fun o ho hfCase x hx => hBody mIdx hmIdx hndM (by unfold Chain.acctOrEmpty; rw [hmJ]; exact hmLiveJ.2.1) o ho hfCase x hx) hfV hmVJ hRS hBk0 hFrSet, hFrSet⟩

/-- **Explicit Contrapositive (`op12_rejects_stale_active_sibling_leg`)**:
    If the victim portfolio `vAcct1` (`metas[2]`) holds ANY active open sibling leg `j < 8`
    against another market (`acctLegMarket vAcct1 j ≠ (metas[1]'h1).key`) whose `lastRefreshSlot`
    differs from `c.slot`, then `Program.handleLiquidate` CANNOT succeed (`≠ .ok () sPost` / `.err`). -/
theorem op12_rejects_stale_active_sibling_leg (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (vAcct1 : ChainAcct) (hv1 : c.accts (metas[2]'h2).key = some vAcct1) (j : Nat) (hj : j < MAX_LEGS.toNat)
    (hAct : acctLegActive vAcct1 j ≠ 0) (hSide : acctLegSide vAcct1 j ≠ SIDE_FLAT)
    (hSibMkt : acctLegMarket vAcct1 j ≠ (metas[1]'h1).key) (hStale : acctLegLastRefreshSlot vAcct1 j ≠ c.slot) :
    (∀ sPost, Program.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) ≠ .ok () sPost) ∧
    ∃ code sErr, Program.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .err code sErr := by
  have hNoOk : ∀ sPost, Program.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) ≠ .ok () sPost := fun sPost hCall => by
    have ⟨_, hAll⟩ := op12_anti_selective_liquidation_all_legs_fresh df c metas signers ix hCpi sPost hB hCall
    obtain ⟨_, _, vAcct', _, _, _, _, _, _, _, _, _, hv', _, _, _, _, _, hMktSlot, _, _, _, _, hSib⟩ := hAll (by omega) h1 h2
    rw [hv1] at hv'; cases hv'; exact hStale (hSib j hj (fun hEq => hSibMkt (by rw [hEq]; exact hMktSlot)) hAct hSide).1
  refine ⟨hNoOk, ?_⟩; cases hRes : Program.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) with
  | ok u sErr => cases u; exact absurd hRes (hNoOk sErr)
  | err code sErr => exact ⟨code, sErr, rfl⟩

end Percolator.Verify.Op12AntiSelective
