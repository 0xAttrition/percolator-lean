/-
  Percolator.Verify.TypedLiqMode1

  The non-SPL remainder of `Op 12 handleLiquidate`, proved on the compiled kernels (`SvmState` level, exact
  `MemStackOr` footprints), on top of `TypedLiqPhases`:

  * `settleAndRefreshLeg_stack`, `checkAllLegsFreshLoop_stack`, `requirePortfolioIm_stack`: the stack accounting
    (`56` / `24 · (8 - idx)` / `192` bytes, stack-only memory writes) that the earlier phases lacked.
    The freshness loop is handled with the stack-guarded verifier lemma (copied from the private
    `TypedTradeAndLiqSpecs.verifyLegMktFresh_spec`), so the unguarded `VerifyStable` binder is *not* used.
  * `liq_prefix_state` / `liq_prefix_settle_fresh_preserves` (item 1): re-peel of `handleLiquidate` with state
    tracking: `s ⟶ sIn` (stack-only, `40` bytes), the victim settle (`LiqKeeps` + `56` bytes), the market-pointer
    array / `freshCtx` allocation and the freshness loop (`Stk sSettle sFresh 240`), explicit
    `StackStep s sFresh 336` (so `StackRoom sFresh 64` and the `449 ≤ stackSp` of the fee CPI follow from the
    entry stack), and the bundle discharge (`liq_bundle_frames`: slots `0..6`, nonDup, writable, owner / size,
    `PFrame`, `accKey mint = quoteMint`, `accKey vault = vaultPda`).
  * `liq_mode1_phase_preserves` (item 2): the real mode-1 takeover of `liqTail`
    (`findOrAllocLegSlot → settleAndRefreshLeg(taker) → creditLegRaw → requirePortfolioIm → debitLegRaw/freeLegIfEmpty`;
    there is no `tradeCore` / `syncLegMargins` call in this arm beyond those inside the kernels).
  * `liqTail_preserves` (item 3): the combination with Phase 3 (`liq_mode0_phase_preserves`).

  Also exported: `pflFoot_inDirty` (the `PflFoot` footprint of the three victim-side accounts lies in
  `b.inDirtyDataSlots [0,1,2]`, hence misses the vault slot) and `liq_fee_sp_bounds` (`449 ≤ sD.stackSp`).

  `VerifyStable` (the unguarded `verifyLegMktFresh` stack-only contract) is *bypassed*, not discharged: the
  freshness loop is framed with the stack-guarded lemma `checkAllLegsFreshLoop_stack` instead.

  Premises that survive (named, not hidden):
  * `liqTail_preserves` / `liq_mode1_phase_preserves`: `hTk` — the taker portfolio's `PFrame`, disjointness from the
    victim and from the market key, `PflMmExactRead` and `InactiveLegsClean` at `sFee` are supplied by the caller
    (the taker slot is bound by `nextCursor` inside `liqTail`, not by the bundle of the first seven accounts).
    `hTk` is guard-carrying (`TakerGuards`: the non-duplicate / signer / writable / key-distinct / owned-magic /
    `.dex` / `.owner` checks of the arm) so that the frame can be derived from the bundle's slots 7/8 rather than
    assumed; that derivation is NOT done here. Also `hSp : StackRoom sFee 328` (the stack pointer after the vault-signed fee CPI is not bounded here: it needs the
    SPL/CPI stack effect from `lean-svm`).
  * the mode-1 footprint `MemStackOr` is stated under `LiqInv d m p sFee →` (same shape as `LiqKeeps`).
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedTradeAndLiqSpecs

namespace Percolator.Verify.TypedLiqMode1

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition (MktGlobalInv DexBucketsConserved mktAuthKeys)

theorem StackStep.mono' {s s' : SvmState} {k1 k2 : Nat} (h : StackStep s s' k1) (hle : k1 ≤ k2) :
    StackStep s s' k2 := ⟨by have := h.1; omega, h.2⟩

set_option hygiene false in
/-- Peel one `>>=` whose first step is a pure getter `L` (state unchanged). -/
local macro "gets " L:ident " as " v:ident : tactic =>
  `(tactic| (obtain ⟨$v, _, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
             obtain ⟨-, hs1⟩ := ($L _ _ _ _).mp hk1
             have hs1' := hs1.symm
             subst hs1'))

/-! ### 1. Stack accounting of `settleAndRefreshLeg` -/

theorem tailK_stack {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) {s1 s' : SvmState} (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') : StackStep s1 s' (8 + 40) := by
  unfold tailK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hst := hRW _ _ _ _ (hSp.mono (by omega)) hk
  obtain ⟨_, s3, hk3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e3 : s3.stackSp = s2.stackSp := storeU64_sp hk3
  have hR : StackRoom s3 40 := by
    have := StackStep.room_after (need := 40) (k := 8) hSp hst
    exact ⟨by have := this.1; rw [e3]; exact this, by have := this.2; rw [e3]; exact this⟩
  obtain ⟨_, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have h4 : StackStep s3 s4 40 := syncLegMargins_stack pf hi curSlot s3 s4 hR hk4
  obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact hst.trans (StackStep.of_eq e3 h4)

theorem finK_stack {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) {s1 s' : SvmState} (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') : StackStep s1 s' (8 + 40) := by
  unfold finK at h
  obtain ⟨v, s2, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e : s2.stackSp = s1.stackSp := storeU64_sp hk
  exact StackStep.of_eq e (tailK_stack pf hi curSlot pp r0 r
    (by unfold StackRoom at *; rw [e]; exact hSp) hRW h)

/-- **`settleAndRefreshLeg` lowers the stack pointer by at most `56` bytes** (`8` for the `mulDiv64*`
    callee, `8` for `realizeWinnerPnl`, `40` for `syncLegMargins`). -/
theorem settleAndRefreshLeg_stack {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') : StackStep s s' (8 + (8 + 40)) := by
  have f := pf.leg hi
  unfold settleAndRefreshLeg at h
  dsimp only at h
  gets Leg.get_side_ok_iff as side
  gets Leg.get_rawBasis_ok_iff as rawB
  gets Leg.get_posPnl_ok_iff as posPnl
  have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
  by_cases hc : (side != SIDE_FLAT && decide (rawB > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨kS, s1, hkK, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkK
    have hs1' := hs1.symm; subst hs1'
    gets Leg.get_entryK_ok_iff as eK
    by_cases hg : kS > eK
    · simp only [hg, ↓reduceIte] at h
      obtain ⟨rg, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec hdPos (hSp.mono (by omega)) hk1
      obtain ⟨pn, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      have hspB := (creditSatGain_spec f _ _ _ _ _ rfl rfl rfl rfl hk2).2.1
      have h' : finK d m p slotIdx curSlot kS pn 0 _ = .ok rr s' := h
      have hst : StackStep s _ 8 := StackStep.of_sp hstep.1 hspB
      exact hst.trans (finK_stack pf hi curSlot kS pn 0 rr (StackStep.room_after hSp hst) hRW h')
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : eK > kS
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
        obtain ⟨x, sB, hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        have hspB := hSF _ _ _ _ _ hk2
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 hspB
        by_cases hs : x.snd > 0
        · simp only [hs, ↓reduceIte] at h
          gets Market.get_status_ok_iff as st0
          gets Market.get_buffer_ok_iff as bf0
          by_cases hw : (st0 == STATUS_ACTIVE && bf0 == 0) = true
          · simp only [hw, ↓reduceIte] at h
            obtain ⟨_, sC, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
            have hst2 : StackStep s sC 8 := StackStep.of_sp hst (storeU8_sp hk)
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            exact hst2.trans (finK_stack pf hi curSlot kS x.fst x.snd rr (StackStep.room_after hSp hst2) hRW h')
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
            have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
            exact hst.trans (finK_stack pf hi curSlot kS x.fst x.snd rr (StackStep.room_after hSp hst) hRW h')
        · simp only [hs, ↓reduceIte] at h
          have h' : finK d m p slotIdx curSlot kS x.fst x.snd _ = .ok rr s' := h
          exact hst.trans (finK_stack pf hi curSlot kS x.fst x.snd rr (StackStep.room_after hSp hst) hRW h')
      · simp only [hl, ↓reduceIte] at h
        have h' : finK d m p slotIdx curSlot kS _ 0 _ = .ok rr s' := h
        exact StackStep.mono' (finK_stack pf hi curSlot kS _ 0 rr (hSp.mono (by omega)) hRW h') (by omega)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have h' : tailK d m p slotIdx curSlot _ 0 _ = .ok rr s' := h
    exact StackStep.mono' (tailK_stack pf hi curSlot _ 0 rr (hSp.mono (by omega)) hRW h') (by omega)

/-! ### 2. Stack accounting of the freshness loop (`checkAllLegsFreshLoop`, `requirePortfolioIm`) -/

private theorem verifyLegFreshAgainstMkt_stack (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    KernelSpecs.AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold verifyLegFreshAgainstMkt at hok
  rcases LeanSVM.Verify.bind_pureM_ok (PureM.requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.dataLen _) hok with ⟨_, _, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU32_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  by_cases hNorm : (s.readU8 (lp + Leg.bankruptMarkOff) == 0 || requireLocked) = true
  · simp only [hNorm, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨effRaw, s1, hEff, hok⟩
    have ⟨hAcc1, hSt1⟩ : KernelSpecs.AccMemUnchanged s s1 ∧ StackStep s s1 8 := by
      unfold sideEffQty effQtyCeil at hEff
      have hEff := bind_loadU64_ok hEff
      have hEff := bind_loadU64_ok hEff
      by_cases hr : (s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) == 0) = true
      · simp only [hr, ↓reduceIte] at hEff
        obtain ⟨_, hs1⟩ := (pure_ok_iff _ _ _ _).mp hEff
        subst s1
        exact ⟨fun _ _ => rfl, StackStep.refl s 8⟩
      · simp only [hr] at hEff
        by_cases hge : s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) ≥
            s.readU64 (AccountView.dataPtr mkt + if (s.readU8 (lp + Leg.sideOff) == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff)
        · simp only [hge, ↓reduceIte] at hEff
          obtain ⟨_, hs1⟩ := (pure_ok_iff _ _ _ _).mp hEff
          subst s1
          exact ⟨fun _ _ => rfl, StackStep.refl s 8⟩
        · simp only [hge, ↓reduceIte] at hEff
          have ⟨_, _, _, _, _, hSt1, hAcc1, _, _⟩ :=
            MathSpecs.mulDiv64Ceil_full_spec _ _ _ effRaw s s1 (hSp.mono (by omega)) hEff
          exact ⟨hAcc1, hSt1⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨expMm, s2, hMm, hok⟩
    change Program.computeMarginWithFloor _ _ _ _ _ = _ at hMm
    have ⟨_, hAcc2, hSt2⟩ := KernelSpecs.computeMarginWithFloor_spec effRaw _ _ _ expMm s1 s2 (hSt1.room_after (need := 16) hSp) hMm
    have hok := bind_loadU64_ok hok
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_trans hAcc2 hAcc1, hSt1.trans hSt2⟩
  · simp only [hNorm, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨loss, s1, hCeil, hok⟩
    change Program.mulDiv64CeilSat _ _ _ _ = _ at hCeil
    have ⟨_, hAcc1, hSt1⟩ := KernelSpecs.mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) loss s s1 (hSp.mono (by omega)) (by decide) hCeil
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨hAcc1, KernelSpecs.stackStep_mono hSt1 (by omega)⟩

private theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' hok
  unfold findMktInArrLoop at hok
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
    cases eqB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok
      exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r s' hok
    · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by (count.toNat - i.toNat)
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hltN : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

private theorem findMktInTrailLoop_pure (cur lpKey rem : UInt64) :
    PureM (findMktInTrailLoop cur lpKey rem) := by
  intro s r s' hok
  unfold findMktInTrailLoop at hok
  by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨tag, s1, hTag, hok⟩
    rw [rawLoadU8_ok_iff] at hTag; rcases hTag with ⟨_, hs1⟩; subst s1
    by_cases hnd : (tag == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
      cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok
        rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
        exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' hok
      · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
      exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' hok
  · simp only [hpos, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by rem.toNat
decreasing_by
  all_goals
    have hposN : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
    have h1 : (1 : UInt64).toNat = 1 := rfl
    change (rem - 1).toNat < rem.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

private theorem verifyLegMktFresh_stack (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    KernelSpecs.AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold verifyLegMktFresh at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases KernelSpecs.do_if_val_jp_ok hok with ⟨m1, s1, hM1, hok⟩
  have hs1 : s1 = s := by
    by_cases hna : s.readU64 (freshCtx + 16) > 0
    · simp only [hna, ↓reduceIte] at hM1; exact findMktInArrLoop_pure _ _ _ _ s m1 s1 hM1
    · simp only [hna, ↓reduceIte, pure_ok_iff] at hM1; exact hM1.2
  subst s1
  dsimp only at hok
  have hTail : ∃ mFound,
      (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked) s = .ok () s' := by
    by_cases hm1 : (m1 != 0) = true
    · simp only [hm1, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hP, hT⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mF, hT⟩
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases htc : s.readU64 (freshCtx + 32) > 0
      · simp only [htc, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hTr, hT⟩
        have hs2 : s2 = s := findMktInTrailLoop_pure _ _ _ s mF s2 hTr; subst s2; exact ⟨mF, hT⟩
      · simp only [htc, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hP, hT⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mF, hT⟩
  rcases hTail with ⟨mFound, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  exact verifyLegFreshAgainstMkt_stack pflData lp mFound _ curSlot requireLocked s s' hSp hok


local macro "peel " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "skipStep " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

local macro "readByte " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU8_ok $h)

local macro "readWord " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU64_ok $h)

private theorem ifRun {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) :
    (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa only [ite_eq_left hp] using h⟩
  · exact Or.inr ⟨hp, by simpa only [ite_eq_right hp] using h⟩

private theorem nextIdx {i : UInt64} (hi : i.toNat < 8) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- **Freshness loop frame**: from `idx`, `checkAllLegsFreshLoop` writes only stack memory and lowers the stack
    pointer by at most `(8 - idx) * 24` bytes (`24` per leg visit). -/
theorem checkAllLegsFreshLoop_stack (pflData freshCtx curSlot idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * 24))
    (h : checkAllLegsFreshLoop pflData freshCtx curSlot idx rl s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' ((8 - idx.toNat) * 24) := by
  by_cases hge : idx ≥ MAX_LEGS
  · rw [checkAllLegsFreshLoop, dite_eq_left hge] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨MemStackOr.refl _ _, StackStep.refl _ _⟩
  · have hi : idx.toNat < 8 := Nat.lt_of_not_ge fun hh => hge (UInt64.le_iff_toNat_le.mpr hh)
    rw [checkAllLegsFreshLoop, dite_eq_right hge] at h
    have hN : (8 - idx.toNat) * 24 = 24 + (8 - (idx + 1).toNat) * 24 := by rw [nextIdx hi]; omega
    have visit : ∀ s1, MemStackOr s s1 (fun _ => False) → StackStep s s1 24 →
        checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) rl s1 = .ok () s' →
        MemStackOr s s' (fun _ => False) ∧ StackStep s s' ((8 - idx.toNat) * 24) := by
      intro s1 hm hst hrec
      have hR : StackRoom s1 ((8 - (idx + 1).toNat) * 24) :=
        StackStep.room_after (need := (8 - (idx + 1).toNat) * 24) (k := 24) (hSp.mono (by omega)) hst
      obtain ⟨hm2, hs2⟩ := checkAllLegsFreshLoop_stack pflData freshCtx curSlot (idx + 1) rl hR hrec
      refine ⟨MemStackOr.trans_same hm hm2, ?_⟩
      have := hst.trans hs2
      rw [hN]; exact this
    have live : ∀ {mid : SvmState},
        verifyLegMktFresh pflData (legPtrAt pflData idx) freshCtx curSlot rl s = .ok () mid →
        MemStackOr s mid (fun _ => False) ∧ StackStep s mid 24 := fun hv => by
      obtain ⟨hMem, hStk⟩ := verifyLegMktFresh_stack _ _ _ _ _ _ _ (hSp.mono (by omega)) hv
      exact ⟨MemStackOr.of_stack_writes _ hMem, hStk⟩
    have noW : ∀ (hr : checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) rl s = .ok () s'),
        MemStackOr s s' (fun _ => False) ∧ StackStep s s' ((8 - idx.toNat) * 24) :=
      fun hr => visit s (MemStackOr.refl _ _) (StackStep.refl _ _) hr
    readByte h
    rcases ifRun h with ⟨ha, h⟩ | ⟨ha, h⟩
    · readByte h
      rcases ifRun h with ⟨hs, h⟩ | ⟨hs, h⟩
      · readWord h
        passCheck h with hSlot
        rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
        · readByte h
          readWord h
          readWord h
          passCheck h with hLock
          rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          · peel h with ignored after hVerify
            obtain ⟨a, b⟩ := live hVerify
            exact visit after a b h
          · exact noW h
        · rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          · peel h with ignored after hVerify
            obtain ⟨a, b⟩ := live hVerify
            exact visit after a b h
          · exact noW h
      · exact noW h
    · exact noW h
termination_by 8 - idx.toNat
decreasing_by rw [nextIdx hi]; omega

/-- `requirePortfolioIm` = the freshness loop (`requireLocked = true`) plus three loads and a `require`. -/
theorem requirePortfolioIm_stack (pfl fc cur : UInt64) {s s' : SvmState} (hSp : StackRoom s 192)
    (h : requirePortfolioIm pfl fc cur s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' 192 := by
  unfold requirePortfolioIm at h
  obtain ⟨_, s1, hl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hm, hs⟩ := checkAllLegsFreshLoop_stack pfl fc cur 0 true (by simpa using hSp) hl
  have e : s' = s1 := PureM.eq_state (by
    repeat first
      | apply PureM.bind (PureM.loadU64 _ _) <;> intro _
      | apply PureM.bind (PureM.checkedAdd64 _ _) <;> intro _
      | apply PureM.require) h
  subst e
  exact ⟨hm, by simpa using hs⟩

/-! ### 3. Stack-only primitive steps (`stackAlloc`, stack stores, `getClockSlot`) -/

/-- A `u64` store that stays below `STACK_MEM_HI` only changes stack memory (and keeps `stackSp`). -/
theorem storeU64_stk {ptr off v : UInt64} {s s' : SvmState}
    (hHi : (ptr + off).toNat + 8 ≤ STACK_MEM_HI.toNat) (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (h : storeU64 ptr off v s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ s'.stackSp = s.stackSp := by
  refine ⟨?_, storeU64_sp h⟩
  have hw := WritesWithin.storeU64 ptr off v hNW s () s' h
  exact memEqOutside_weaken hw (fun x hx => Or.inl (by
    have : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hx; omega))

/-- `stackAlloc n` with `k = align8 n` bytes of room: the new pointer sits `k` bytes below the old `stackSp`,
    memory is untouched. -/
theorem stackAlloc_stk {n p : UInt64} {k : Nat} {s s' : SvmState}
    (hk : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = k) (hSp : StackRoom s k)
    (h : stackAlloc n s = .ok p s') :
    p.toNat + k = s.stackSp.toNat ∧ s'.stackSp = p ∧ s'.mem = s.mem ∧ StackStep s s' k ∧
    StackRoom s' 0 := by
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h
  have hSub : (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat = s.stackSp.toNat - k := by
    rw [← hk]; exact u64_sub_toNat_noWrap (by rw [hk]; exact hSp.1)
  have hpk : p.toNat = s.stackSp.toNat - k := by rw [hp]; exact hSub
  refine ⟨by have := hSp.1; omega, rfl, rfl, ⟨by simp only; omega, by simp only; omega⟩, ⟨Nat.zero_le _, by simp only; have := hSp.2; omega⟩⟩

/-- The `Core` `getClockSlot` is the `LeanSVM` one. -/
theorem kernClock_iff (r : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok r s' ↔ LeanSVM.getClockSlot s = .ok r s' := by
  unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero]

theorem getClockSlot_stk {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' 40 ∧ r = s.slot := by
  have h' := (kernClock_iff _ _ _).mp h
  obtain ⟨hr, -, hsp, hm, -⟩ := DoStep.do_getSlot_ok (by have := hSp.1; omega) hSp.2 h'
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : s'.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hsp, u64_sub_toNat_noWrap (by rw [h40]; have := hSp.1; omega), h40]
  exact ⟨MemStackOr.of_stack_writes _ hm, ⟨by omega, by omega⟩, hr⟩

/-! ### 4. Purity of the handler prefix -/

/-- Literal copy of the (private) `checkDexMarketPortfolio` of `Core.TradeAndLiqOps`. -/
def checkDMP (dex mkt pfl : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable dex
  requireWritable mkt
  requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

set_option hygiene false in
/-- Close a `PureM` goal built from the read-only primitives. -/
local macro "pureAuto" : tactic =>
  `(tactic| repeat first
      | (with_reducible refine PureM.bind ?_ (fun _ => ?_))
      | (with_reducible apply PureM.ite <;> intro _)
      | (with_reducible exact PureM.loadU8 _ _) | (with_reducible exact PureM.loadU16 _ _)
      | (with_reducible exact PureM.loadU32 _ _) | (with_reducible exact PureM.loadU64 _ _)
      | (with_reducible exact PureM.rawLoadU8 _) | (with_reducible exact PureM.rawLoadU32 _)
      | (with_reducible exact PureM.rawLoadU64 _)
      | (with_reducible exact PureM.require _ _) | (with_reducible exact PureM.requireKeyEq _ _ _)
      | (with_reducible exact PureM.requireKeyNe _ _ _)
      | (with_reducible exact PureM.requireNonDup _ _) | (with_reducible exact PureM.requireWritable _ _)
      | (with_reducible exact PureM.requireSigner _ _)
      | (with_reducible exact PureM.pubkeyEq _ _) | (with_reducible exact PureM.dataLen _)
      | (with_reducible exact PureM.readDataU32 _ _)
      | (with_reducible exact PureM.checkedAdd64 _ _) | (with_reducible exact PureM.checkTokenProg _)
      | (with_reducible exact PureM.nextCursor _)
      | (with_reducible exact PureM.fail _) | (with_reducible exact PureM.pure _)
      | exact PureM.loadU8 _ _ | exact PureM.loadU16 _ _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _
      | exact PureM.requireNonDup _ _ | exact PureM.requireSigner _ _ | exact PureM.requireWritable _ _)

theorem checkDMP_pure (dex mkt pfl : AccountView) (progId : Ptr) : PureM (checkDMP dex mkt pfl progId) := by
  unfold checkDMP checkOwnedMagic checkOwned checkMagic
  pureAuto

theorem requireDexM_pure (m k : Ptr) (e : UInt64) : PureM (Market.require_dex m k e) := by
  unfold Market.require_dex; pureAuto

theorem requireDexP_pure (m k : Ptr) (e : UInt64) : PureM (PortfolioHeader.require_dex m k e) := by
  unfold PortfolioHeader.require_dex; pureAuto

theorem checkTokProg_pure (tokProg : AccountView) : PureM (Percolator.Core.Kernels.checkTokenProg tokProg) := by
  unfold Percolator.Core.Kernels.checkTokenProg; pureAuto

theorem vaultMint_pure (d : Ptr) (mint vault tokProg : AccountView) :
    PureM (checkDexVaultAndMint d mint vault tokProg) := by
  unfold checkDexVaultAndMint
  refine PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (checkTokProg_pure _) fun _ => ?_
  pureAuto

theorem oracleFresh_pure (m : Ptr) (c : UInt64) : PureM (checkOracleFresh m c) := by
  unfold checkOracleFresh; pureAuto

theorem legRequireMarket_pure (lp k : Ptr) (e : UInt64) : PureM (Leg.require_market lp k e) := by
  unfold Leg.require_market; pureAuto

theorem loadOptU8_pure (a b c : UInt64) : PureM (loadOptU8 a b c) := by
  unfold loadOptU8; pureAuto

theorem loadOptU64_pure (a b c : UInt64) : PureM (loadOptU64 a b c) := by
  unfold loadOptU64; pureAuto

theorem liqUnpack_pure (input : Ptr) : PureM (LiquidateBaseAccs.unpack input) := by
  unfold LiquidateBaseAccs.unpack
  refine PureM.bind (PureM.parseStrict7 _ _) fun x => ?_
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, ixS, pid⟩
  exact PureM.pure _

theorem findLegLoop_pureM (p mid idx : UInt64) : PureM (findLegLoop p mid idx) :=
  fun s r s' h => (findLegLoop_pure p mid _ idx r s s' rfl h).1

/-! ### 5. Stack-only relation and invariant-keeping combinators -/

/-- `s ⟶ s'` writes only stack memory and lowers `stackSp` by at most `k` bytes. -/
def Stk (s s' : SvmState) (k : Nat) : Prop := MemStackOr s s' (fun _ => False) ∧ StackStep s s' k

theorem Stk.refl (s : SvmState) (k : Nat) : Stk s s k := ⟨MemStackOr.refl _ _, StackStep.refl _ _⟩

theorem Stk.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat} (h1 : Stk s1 s2 k1) (h2 : Stk s2 s3 k2) :
    Stk s1 s3 (k1 + k2) := ⟨MemStackOr.trans_same h1.1 h2.1, h1.2.trans h2.2⟩

theorem Stk.mono {s s' : SvmState} {k1 k2 : Nat} (h : Stk s s' k1) (hle : k1 ≤ k2) : Stk s s' k2 :=
  ⟨h.1, StackStep.mono' h.2 hle⟩

theorem Stk.of_store {ptr off v : UInt64} {s s' : SvmState}
    (hHi : (ptr + off).toNat + 8 ≤ STACK_MEM_HI.toNat) (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (h : storeU64 ptr off v s = .ok () s') : Stk s s' 0 := by
  obtain ⟨hm, hsp⟩ := storeU64_stk hHi hNW h
  exact ⟨hm, ⟨by rw [hsp]; exact Nat.le_refl _, by rw [hsp]; exact Nat.le_refl _⟩⟩

theorem Stk.of_pure {s s' : SvmState} (h : s' = s) (k : Nat) : Stk s s' k := by subst h; exact Stk.refl _ _

/-- A stack-only step keeps the `LiqKeeps` invariant. -/
theorem LiqKeeps.of_stk {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {k : Nat} (h : Stk s s' k) :
    LiqKeeps d m p s s' := by
  rintro ⟨hI, hC, hP⟩
  have hD : Dex.read s' d = Dex.read s d := Dex.read_eq_of_memStackOr pf.vd h.1 (fun _ _ hh => hh)
  have hM : Market.read s' m = Market.read s m := Market.read_eq_of_memStackOr pf.vm h.1 (fun _ _ hh => hh)
  exact ⟨⟨by rw [hM]; exact hI, by rw [hD]; exact hC, pflMm_frame pf h.1 (fun _ _ hh => hh) hP⟩,
    by rw [hM], MemStackOr.weaken (fun _ hh => hh.elim) h.1⟩

/-- `settleAndRefreshLeg` keeps the `LiqKeeps` invariant (and uses at most `56` bytes of stack). -/
theorem settle_keeps {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s (40 + 8 + 8))
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    LiqKeeps d m p s s' ∧ StackStep s s' (8 + (8 + 40)) := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx ab
  refine ⟨?_, settleAndRefreshLeg_stack pf hi curSlot ab hSp hSF hRW h⟩
  rintro ⟨hI, hC, hP⟩
  obtain ⟨D', M', H', L', c, hk, hlk⟩ := settleAndRefreshLeg_preserves_inv pf hi curSlot ab s s' rr rfl rfl rfl rfl
    hSp hSF hRW hI hC h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w⟩
  · rw [c.rm]; exact hk.1
  · rw [c.rd]; exact hk.2.2.2.2.2
  · unfold PflMmExactRead legSumRead
    rw [c.rh]; exact hlk hP
  · rw [c.rm]; exact hk.2.1

/-- `stackAlloc` as a stack-only step. -/
theorem Stk.of_alloc {n p : UInt64} {k : Nat} {s s' : SvmState}
    (hk : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = k) (hSp : StackRoom s k) (h : stackAlloc n s = .ok p s') :
    Stk s s' k ∧ p.toNat + k = s.stackSp.toNat ∧ s'.stackSp = p := by
  obtain ⟨hp, hsp, hmem, hst, -⟩ := stackAlloc_stk hk hSp h
  exact ⟨⟨fun x _ => by rw [hmem], hst⟩, hp, hsp⟩

/-- A `u64` store inside a freshly allocated stack frame of `k` bytes. -/
theorem Stk.of_frameStore {c off v : UInt64} {k : Nat} {s s' : SvmState} (hoff : off.toNat + 8 ≤ k)
    (hc : c.toNat + k ≤ STACK_MEM_HI.toNat) (h : storeU64 c off v s = .ok () s') : Stk s s' 0 := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have e : (c + off).toNat = c.toNat + off.toNat := u64_add_toNat_noWrap (by
    have : off.toNat + 8 ≤ k := hoff
    have := off.toNat_lt
    omega)
  exact Stk.of_store (by rw [e]; omega) (by rw [e]; omega) h

/-! ### 6. Tracked peel of `handleLiquidate`: prefix → settle → freshness loop → fee/tail split -/

set_option hygiene false in
/-- Peel one `>>=` whose first step is pure (state unchanged). -/
local macro "pskip " h:ident : tactic =>
  `(tactic| (obtain ⟨_, _, hk, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state (by pureAuto) hk).symm
             subst e))

set_option hygiene false in
/-- Peel a pure `>>=` and keep its value and equation. -/
local macro "ppeel " h:ident " with " v:ident hk:ident " by " pu:term : tactic =>
  `(tactic| (obtain ⟨$v, _, $hk, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state $pu $hk).symm
             subst e))

/-- Everything `liq_prefix_state` establishes about the run of `handleLiquidate` up to the mode dispatch. -/
def LiqPrefix (input : Ptr) (s sPost : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
    (sIn sSettle sFresh : SvmState) : Prop :=
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
      Input.numAccounts input s = .ok n s ∧
      checkDMP dex mkt victim pid s = .ok () s ∧
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
      checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s ∧
      requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s ∧
      mode ≤ 1 ∧ slotIdx.toNat < 8 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ curSlot = s.slot ∧
      Stk s sIn 40 ∧
      findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle ∧
      Stk sSettle sFresh (48 + 192) ∧ StackStep s sFresh 336 ∧
      LiqKeeps (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) s sFresh ∧
      ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK sFresh sFeeIn 56 ∧
        Percolator.Verify.TypedLiqMeta.MPq s sFeeIn ∧
        liqFee.toNat ≤ (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
          (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat ∧
        (mode = 1 ∨ 0 < shortfall.toNat) ∧
        liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
          (legPtrAt (AccountView.dataPtr victim) slotIdx)
          (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
          (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm liqFee
          tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
        liqTail dex mkt victim tokProg pid n shortfall mode side
          (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
            (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
          curSlot mid freshCtx slotIdx sFee = .ok () sPost

theorem liq_prefix_state {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      LiqPrefix input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sFresh := by
  unfold handleLiquidate at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  have eP : s = parsed := (PureM.eq_state (liqUnpack_pure input) hParse).symm
  subst eP
  dsimp only at h
  ppeel h with n hn by (PureM.numAccounts input)
  ppeel h with mode hmode by (loadOptU8_pure _ _ _)
  passCheck h with hMode
  ppeel h with reqQty hq by (loadOptU64_pure _ _ _)
  obtain ⟨_, _, hDMP, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hDMP' : checkDMP dex mkt victim pid s = .ok () _ := hDMP
  have e1 := (PureM.eq_state (checkDMP_pure _ _ _ _) hDMP').symm
  subst e1
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP'
  ppeel h with u1 hMD by (requireDexM_pure _ _ _)
  ppeel h with u2 hPD by (requireDexP_pure _ _ _)
  ppeel h with u3 hVM by (vaultMint_pure _ _ _ _)
  ppeel h with u4 hKN by (PureM.requireKeyNe _ _ _)
  readByte h
  passCheck h with hActive
  peel h with curSlot sIn hClock
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have mClk := Percolator.Verify.TypedLiqMeta.MPq.of_pres Percolator.Verify.TypedLiqMeta.mp_clock hClock
  have hIn : Stk s sIn 40 := ⟨cm, cs⟩
  have hSpIn : StackRoom sIn 2008 := StackStep.room_after (need := 2008) (k := 40) hSp cs
  ppeel h with u5 hOr by (oracleFresh_pure _ _)
  ppeel h with mid hMid by (by pureAuto)
  ppeel h with slotIdx hLoc by (findLegLoop_pureM _ _ _)
  passCheck h with hIndex
  ppeel h with u6 hLM by (legRequireMarket_pure _ _ _)
  ppeel h with side hSide by (by pureAuto)
  ppeel h with rawB hRaw by (by pureAuto)
  passCheck h with hOpen
  have hi : slotIdx.toNat < 8 := by
    have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
    have h8 : MAX_LEGS.toNat = 8 := rfl
    omega
  peel h with shortfall sSettle hSettle
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have mSet := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_settle _ _ _ _ _ _) hSettle
  have hSpS : StackRoom sSettle 1952 := StackStep.room_after (need := 1952) (k := 56) hSpIn hStS
  peel h with freeCap s1 hCap
  obtain ⟨hFreeCap, hs1⟩ := (PortfolioHeader.get_capital_ok_iff _ _ _ _).mp hCap
  have hs1' := hs1.symm; subst hs1'
  peel h with legLock s2 hLock
  obtain ⟨hLegLock, hs2⟩ := (Leg.get_lockedMm_ok_iff _ _ _ _).mp hLock
  have hs2' := hs2.symm; subst hs2'
  peel h with legMm s3 hMm
  obtain ⟨-, hs3⟩ := (Leg.get_cachedMm_ok_iff _ _ _ _).mp hMm
  have hs3' := hs3.symm; subst hs3'
  peel h with posPnl s4 hPnl
  obtain ⟨-, hs4⟩ := (Leg.get_posPnl_ok_iff _ _ _ _).mp hPnl
  have hs4' := hs4.symm; subst hs4'
  subst hFreeCap hLegLock
  -- market pointer array: `stackAlloc 8` + one store
  peel h with mktArr sA hA
  obtain ⟨hAl1, hp1, hsp1⟩ := Stk.of_alloc (n := 8) (k := 8) (by decide) (hSpS.mono (by omega)) hA
  have mA := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.stackAlloc _) hA
  peel h with u7 sB hB
  have hSt2 : Stk sA sB 0 := Stk.of_frameStore (k := 8) (by decide) (by have := hSpS.2; omega) hB
  have mB := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.st64 _ _ _) hB
  have hStArr : Stk sSettle sB 8 := (Stk.trans hAl1 hSt2).mono (by omega)
  have hSpB : StackRoom sB 1944 := StackStep.room_after (need := 1944) (k := 8) hSpS hStArr.2
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;>
    (first
     | (passCheck h with hCount
        pskip h
        pskip h)
     | skip) <;>
    (rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;> try pskip h)
  all_goals
    ppeel h with trail hTrail by (by pureAuto)
    rcases trail with ⟨trailStart, trailCount⟩
    dsimp only at h
    peel h with context sC hCtx
    obtain ⟨hAl2, hp2, hsp2⟩ := Stk.of_alloc (n := 40) (k := 40) (by decide) (hSpB.mono (by omega)) hCtx
    have mC := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.stackAlloc _) hCtx
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    have hc40 : context.toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSpB.2; omega
    peel h with u8 sD0 hD0
    have z0 := Stk.of_frameStore (k := 40) (by decide) hc40 hD0
    have md0 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.st64 _ _ _) hD0
    peel h with u9 sD1 hD1
    have z1 := Stk.of_frameStore (k := 40) (by decide) hc40 hD1
    have md1 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.st64 _ _ _) hD1
    peel h with u10 sD2 hD2
    have z2 := Stk.of_frameStore (k := 40) (by decide) hc40 hD2
    have md2 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.st64 _ _ _) hD2
    peel h with u11 sD3 hD3
    have z3 := Stk.of_frameStore (k := 40) (by decide) hc40 hD3
    have md3 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.st64 _ _ _) hD3
    peel h with u12 sD4 hD4
    have z4 := Stk.of_frameStore (k := 40) (by decide) hc40 hD4
    have md4 := Percolator.Verify.TypedLiqMeta.MPq.of_pres (SvmMetaPres.st64 _ _ _) hD4
    have hSetup : Stk sB sD4 40 :=
      (((((hAl2.trans z0).trans z1).trans z2).trans z3).trans z4).mono (by omega)
    have hSpD : StackRoom sD4 1904 := StackStep.room_after (need := 1904) (k := 40) hSpB hSetup.2
    peel h with u13 sFresh hFresh
    obtain ⟨hlm, hls⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (by simpa using hSpD.mono (by omega)) hFresh
    have mF := Percolator.Verify.TypedLiqMeta.MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_cafl _ _ _ _ _ 0 rfl) hFresh
    have hMPs : Percolator.Verify.TypedLiqMeta.MPq s sFresh :=
      Percolator.Verify.TypedLiqMeta.MPq.trans
        (Percolator.Verify.TypedLiqMeta.MPq.trans
          (Percolator.Verify.TypedLiqMeta.MPq.trans
            (Percolator.Verify.TypedLiqMeta.MPq.trans mClk mSet) (mA.trans mB))
          (mC.trans (md0.trans (md1.trans (md2.trans (md3.trans md4))))))
        mF
    have hLoop : Stk sD4 sFresh 192 := ⟨hlm, by simpa using hls⟩
    have hFr : Stk sSettle sFresh (48 + 192) :=
      ((hStArr.trans hSetup).trans hLoop).mono (by omega)
    have hStAll : StackStep s sFresh 336 := StackStep.mono' (hIn.2.trans (hStS.trans hFr.2)) (by omega)
    have hSpF : StackRoom sFresh 64 := StackStep.room_after (need := 64) (k := 336) (hSp.mono (by omega)) hStAll
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, context, sIn, sSettle, sFresh, ?_⟩
    unfold LiqPrefix
    refine ⟨hParse, hn, hDMP', hMD, hPD, hVM, hKN,
      of_decide_eq_true hMode, hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, hIn, hLoc, hSettle, hFr, hStAll,
      (LiqKeeps.of_stk pf hIn).trans (hKS.trans (LiqKeeps.of_stk pf hFr)), ?_⟩
    obtain ⟨lf, sFeeIn, sFee, hst, hmp, hrest⟩ :=
      liqPostFresh_split dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid context slotIdx) hSpF h
    exact ⟨lf, sFeeIn, sFee, hst, hMPs.trans hmp, hrest⟩

/-! ### BEGIN MODE1 -/

/-! #### Stack-pointer preservation of `findOrAllocLegSlot` / `freeLegIfEmpty` -/

theorem psp_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : PreservesStackSp m)
    (hf : ∀ a, PreservesStackSp (f a)) : PreservesStackSp (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact (hf a s1 b s' h2).trans (hm s a s1 hk)

theorem psp_store64 (q o v : UInt64) : PreservesStackSp (storeU64 q o v) :=
  fun _ _ _ h => storeU64_sp h

theorem psp_store8 (q o : UInt64) (v : UInt8) : PreservesStackSp (storeU8 q o v) :=
  fun _ _ _ h => storeU8_sp h

theorem psp_rawStore64 (q v : UInt64) : PreservesStackSp (rawStoreU64 q v) := by
  intro s a s' h
  obtain ⟨-, rfl⟩ := (rawStoreU64_ok_iff _ _ _ _ _).mp h
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

theorem psp_pure {α : Type} (m : SolanaM α) (hp : PureM m) : PreservesStackSp m :=
  preservesStackSp_of_pureM hp

theorem psp_pubkeyCopy (dst src : Ptr) : PreservesStackSp (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine psp_bind (psp_pure _ (PureM.rawLoadU64 _)) fun _ => psp_bind (psp_rawStore64 _ _) fun _ =>
    psp_bind (psp_pure _ (PureM.rawLoadU64 _)) fun _ => psp_bind (psp_rawStore64 _ _) fun _ =>
    psp_bind (psp_pure _ (PureM.rawLoadU64 _)) fun _ => psp_bind (psp_rawStore64 _ _) fun _ =>
    psp_bind (psp_pure _ (PureM.rawLoadU64 _)) fun _ => psp_rawStore64 _ _

theorem findOrAllocLegSlot_sp (p k mid : UInt64) : PreservesStackSp (findOrAllocLegSlot p k mid) := by
  intro s r s' h
  unfold findOrAllocLegSlot at h
  obtain ⟨ex, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e1 := (findLegLoop_pure p mid _ 0 ex s s1 rfl hk).1
  subst e1
  split at h2
  · obtain ⟨_, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    obtain ⟨-, rfl⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hk2
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h3
    rfl
  · obtain ⟨emp, s2, hk2, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    have e2 := (findEmptySlotLoop_pure p _ 0 emp s1 s2 rfl hk2).1
    subst e2
    obtain ⟨_, s3, hk3, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
    obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hk3
    have key : PreservesStackSp (do
        Leg.set_active (legPtrAt p emp) 1
        Leg.set_side (legPtrAt p emp) SIDE_FLAT
        Leg.set_marketId (legPtrAt p emp) mid
        LeanSVM.pubkeyCopy (legPtrAt p emp + Leg.marketOff) k
        Leg.set_rawBasis (legPtrAt p emp) 0
        Leg.set_entryK (legPtrAt p emp) K_ZERO
        Leg.set_posPnl (legPtrAt p emp) 0
        Leg.set_cachedMm (legPtrAt p emp) 0
        Leg.set_cachedIm (legPtrAt p emp) 0
        Leg.set_lastRefreshSlot (legPtrAt p emp) 0
        Leg.set_lockedMm (legPtrAt p emp) 0
        pure emp : SolanaM UInt64) := by
      refine psp_bind (psp_store8 _ _ _) fun _ => psp_bind (psp_store8 _ _ _) fun _ =>
        psp_bind (psp_store64 _ _ _) fun _ => psp_bind (psp_pubkeyCopy _ _) fun _ =>
        psp_bind (psp_store64 _ _ _) fun _ => psp_bind (psp_store64 _ _ _) fun _ =>
        psp_bind (psp_store64 _ _ _) fun _ => psp_bind (psp_store64 _ _ _) fun _ =>
        psp_bind (psp_store64 _ _ _) fun _ => psp_bind (psp_store64 _ _ _) fun _ =>
        psp_bind (psp_store64 _ _ _) fun _ => psp_pure _ (PureM.pure _)
    exact key _ _ _ h4

theorem zeroWordsLoop_sp (base : UInt64) : ∀ (k : Nat) (off n : UInt64), n.toNat = k →
    PreservesStackSp (zeroWordsLoop base off n) := by
  intro k
  induction k with
  | zero =>
    intro off n hn s a s' h
    have : n = 0 := UInt64.toNat_inj.mp hn
    subst this
    rw [zeroWordsLoop] at h
    simp only [beq_self_eq_true, ↓reduceDIte] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    rfl
  | succ k ih =>
    intro off n hn s a s' h
    have hne : ¬ (n == 0) = true := fun hh => by
      have := beq_iff_eq.mp hh; subst this; simp at hn
    rw [zeroWordsLoop] at h
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at h
    obtain ⟨_, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs := storeU64_sp hk
    have hSub : (n - 1).toNat = k := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    exact (ih (off + 8) (n - 1) hSub s1 a s' h2).trans hs

theorem freeLegIfEmpty_sp (p i : UInt64) : PreservesStackSp (freeLegIfEmpty p i) := by
  intro s r s' h
  unfold freeLegIfEmpty at h
  readByte h
  by_cases ha : (s.readU8 (legPtrAt p i + Leg.activeOff) != 0) = true
  · simp only [ha, ↓reduceIte] at h
    readByte h
    readWord h
    readWord h
    readWord h
    split at h
    · exact zeroWordsLoop_sp _ _ _ _ rfl _ _ _ h
    · obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      rfl
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    rfl

/-! #### Taker frame and the two-portfolio invariant -/

/-- Frame facts about the takeover portfolio `q` (data pointer of the cursor-derived `liqPfl`). -/
structure TakerFrame (d m p q mktKeyPtr : Ptr) (s : SvmState) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64
  mm : PflMmExactRead s q
  clean : InactiveLegsClean s q

/-- The state predicates carried across the takeover: market/dex plus both portfolios. -/
def Inv2 (d m p q : Ptr) (s : SvmState) : Prop :=
  MktGlobalInv (Market.read s m) ∧ DexBucketsConserved (Dex.read s d) ∧ PflMmExactRead s p ∧ PflMmExactRead s q

def Keep2 (d m p q : Ptr) (s s' : SvmState) : Prop :=
  Inv2 d m p q s → Inv2 d m p q s' ∧ mktAuthKeys (Market.read s' m) = mktAuthKeys (Market.read s m) ∧
    MemStackOr s s' (fun x => PflFoot d m p x ∨ PflFoot d m q x)

theorem Keep2.refl (d m p q : Ptr) (s : SvmState) : Keep2 d m p q s s :=
  fun h => ⟨h, rfl, MemStackOr.refl _ _⟩

theorem Keep2.trans {d m p q : Ptr} {s1 s2 s3 : SvmState} (h1 : Keep2 d m p q s1 s2) (h2 : Keep2 d m p q s2 s3) :
    Keep2 d m p q s1 s3 := fun h => by
  obtain ⟨i2, k2, w2⟩ := h1 h
  obtain ⟨i3, k3, w3⟩ := h2 i2
  exact ⟨i3, k3.trans k2, MemStackOr.trans_same w2 w3⟩

/-- A step writing only `PflFoot d m q` and keeping the market/dex invariants, transporting `q`'s lock sum. -/
theorem Keep2.of_q {d m p q : Ptr} (pf : PFrame d m p)
    (hpq : spansDisjoint p PflOff.size q PflOff.size) {s s' : SvmState}
    (hW : MemStackOr s s' (PflFoot d m q))
    (hM : MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m))
    (hA : mktAuthKeys (Market.read s' m) = mktAuthKeys (Market.read s m))
    (hD : DexBucketsConserved (Dex.read s d) → DexBucketsConserved (Dex.read s' d))
    (hQ : PflMmExactRead s q → PflMmExactRead s' q) : Keep2 d m p q s s' := by
  intro ⟨a, b, c, e⟩
  exact ⟨⟨hM a, hD b, pflMm_frame pf hW (pflFoot_disj pf hpq) c, hQ e⟩, hA, MemStackOr.weaken (fun x hx => Or.inr hx) hW⟩

/-- A step writing only `PflFoot d m p` (the victim) as a `LiqKeeps` step is a `Keep2` step. -/
theorem Keep2.of_p {d m p q : Ptr} (tf : PFrame d m q)
    (hpq : spansDisjoint p PflOff.size q PflOff.size) {s s' : SvmState} (k : LiqKeeps d m p s s') :
    Keep2 d m p q s s' := by
  intro ⟨a, b, c, e⟩
  obtain ⟨⟨i1, i2, i3⟩, k1, w⟩ := k ⟨a, b, c⟩
  exact ⟨⟨i1, i2, i3, pflMm_frame tf w (pflFoot_disj tf (spansDisjoint_symm hpq)) e⟩, k1,
    MemStackOr.weaken (fun x hx => Or.inl hx) w⟩

/-- A stack-only step is a `Keep2` step. -/
theorem Keep2.of_stack {d m p q : Ptr} (pf : PFrame d m p) (tf : PFrame d m q) {s s' : SvmState}
    (hs : MemStackOr s s' (fun _ => False)) : Keep2 d m p q s s' := by
  intro ⟨a, b, c, e⟩
  have hMk : Market.read s' m = Market.read s m := Market.read_eq_of_memStackOr pf.vm hs (fun _ _ h => h)
  have hDx : Dex.read s' d = Dex.read s d := Dex.read_eq_of_memStackOr pf.vd hs (fun _ _ h => h)
  exact ⟨⟨by rw [hMk]; exact a, by rw [hDx]; exact b, pflMm_frame pf hs (fun _ _ h => h) c,
    pflMm_frame tf hs (fun _ _ h => h) e⟩, by rw [hMk], MemStackOr.weaken (fun x hx => hx.elim) hs⟩

/-- Literal copy of the mode-1 arm of `liqTail` after the `oiSide` read. -/
def mode1Rest (dex mkt pfl lq : AccountView) (side : UInt8) (rawClose curSlot mid freshCtx slotIdx : UInt64)
    (oiSide : UInt64) : SolanaM Unit := do
  SolanaM.require (oiSide > 0) PErr.adlHaircutActive
  let liqSlot ← findOrAllocLegSlot (AccountView.dataPtr lq) (AccountView.keyPtr mkt) mid
  let liqLp := legPtrAt (AccountView.dataPtr lq) liqSlot
  let liqSide ← Leg.get_side liqLp
  SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
  let _ ← settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr lq)
    liqSlot curSlot false
  creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr lq) liqSlot side rawClose curSlot
  requirePortfolioIm (AccountView.dataPtr lq) freshCtx curSlot
  debitFreeK (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx rawClose curSlot

/-- The taker settle (`ab = false`) is a `Keep2` step with stack cost `≤ 56`. -/
theorem keep2_settle {d m p q : Ptr} (pf : PFrame d m p) (tf : PFrame d m q)
    (hpq : spansDisjoint p PflOff.size q PflOff.size) {slot : UInt64} (hi : slot.toNat < 8)
    (curSlot : UInt64) {s s' : SvmState} {sh : UInt64} (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m q slot curSlot false s = .ok sh s') :
    Keep2 d m p q s s' ∧ StackStep s s' 56 := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m q slot false
  refine ⟨fun ⟨a, b, c, e⟩ => ?_, settleAndRefreshLeg_stack tf hi curSlot false hSp hSF hRW h⟩
  obtain ⟨D', M', H', L', c', hk, hlk⟩ := settleAndRefreshLeg_preserves_inv tf hi curSlot false s s' sh
    rfl rfl rfl rfl hSp hSF hRW a b h
  obtain ⟨hI', hAk, -, -, -, hC'⟩ := hk
  have hW : MemStackOr s s' (PflFoot d m q) := MemStackOr.weaken (fun x hx => wall_pflFoot tf hi hx) c'.w
  refine ⟨⟨by rw [c'.rm]; exact hI', by rw [c'.rd]; exact hC', pflMm_frame pf hW (pflFoot_disj pf hpq) c, ?_⟩,
    by rw [c'.rm]; exact hAk, MemStackOr.weaken (fun x hx => Or.inr hx) hW⟩
  have := hlk e
  unfold PflMmExactRead
  rw [c'.rh]; exact this

theorem mode1Rest_keeps {d m p q : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl lq : AccountView) (side : UInt8) (rawClose curSlot mid freshCtx oiSide : UInt64)
    {sA sPost : SvmState} (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m)
    (hp : AccountView.dataPtr pfl = p) (hq : AccountView.dataPtr lq = q)
    (hSp : StackRoom sA (56 + 40 + 192 + 40))
    (tf : TakerFrame d m p q (AccountView.keyPtr mkt) sA)
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oiSide sA = .ok () sPost) :
    Keep2 d m p q sA sPost ∧ StackStep sA sPost (56 + 40 + 192 + 40) := by
  subst hd hm hp hq
  unfold mode1Rest at h
  passCheck h with hOi
  peel h with liqSlot s4 hfind
  obtain ⟨hs8, hExact, hDx, hMk, hW4⟩ := findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW sA s4 hfind
  have hsp4 : s4.stackSp = sA.stackSp := findOrAllocLegSlot_sp _ _ _ _ _ _ hfind
  have k4 : Keep2 _ _ _ _ sA s4 :=
    Keep2.of_q pf tf.disj hW4 (fun x => by rw [hMk]; exact x) (by rw [hMk])
      (fun x => by rw [hDx]; exact x) (fun x => (hExact x tf.clean).1)
  have hR4 : StackRoom s4 (56 + 40 + 192 + 40) := by
    unfold StackRoom at *; rw [hsp4]; exact hSp
  gets Leg.get_side_ok_iff as liqSide
  passCheck h with hSide
  peel h with sh s6 hset
  obtain ⟨k6, st6⟩ := keep2_settle pf tf.pf tf.disj hs8 curSlot (hR4.mono (by omega)) hset
  have hR6 : StackRoom s6 (40 + 192 + 40) := StackStep.room_after (need := 40 + 192 + 40) (k := 56)
    (by simpa using hR4) st6
  peel h with u7 s7 hcr
  have hc7 := creditLegRaw_preserves_inv tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have st7 : StackStep s6 s7 40 := creditLegRaw_stack tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have k7 : Keep2 _ _ _ _ s6 s7 :=
    Keep2.of_q pf tf.disj hc7.2.2.2 (hc7.mkt.1) hc7.mkt.2 hc7.dex hc7.1
  have hR7 : StackRoom s7 (192 + 40) := StackStep.room_after (need := 192 + 40) (k := 40) hR6 st7
  peel h with u8 s8 hIm
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have k8 : Keep2 _ _ _ _ s7 s8 := Keep2.of_stack pf tf.pf hm8
  have hR8 : StackRoom s8 40 := StackStep.room_after (need := 40) (k := 192) hR7 st8
  have h9 : (do debitLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx rawClose curSlot
                freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx : SolanaM Unit) s8 = .ok () sPost := h
  obtain ⟨u9, s9, hdb, hfr⟩ := (bind_ok_iff _ _ _ _ _).mp h9
  have st9 : StackStep s8 s9 40 := debitLegRaw_stack pf hi s8 s9 hR8 hdb
  have hsp10 : sPost.stackSp = s9.stackSp := freeLegIfEmpty_sp _ _ _ _ _ hfr
  have k9 : Keep2 _ _ _ _ s8 sPost := Keep2.of_p tf.pf tf.disj (debitFree_keeps pf hi rawClose curSlot hR8 h9)
  refine ⟨((((k4.trans k6).trans k7).trans k8).trans k9), ?_⟩
  have s9' : StackStep s8 sPost 40 := by
    have := st9; unfold StackStep at *; rw [hsp10]; exact this
  have e4 : StackStep sA s4 0 := by unfold StackStep; rw [hsp4]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  have := ((((e4.trans st6).trans st7).trans st8).trans s9')
  exact StackStep.mono' this (by omega)

/-- Conclusion shape of the mode-1 phase. -/
def Mode1Concl (d m p : Ptr) (tokProg : AccountView) (sFee sPost : SvmState) : Prop :=
  ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
    (LiqInv d m p sFee → LiqInv d m p sPost ∧ PflMmExactRead sPost (AccountView.dataPtr lq) ∧
      mktAuthKeys (Market.read sPost m) = mktAuthKeys (Market.read sFee m) ∧
      MemStackOr sFee sPost (fun x => PflFoot d m p x ∨ PflFoot d m (AccountView.dataPtr lq) x)) ∧
    StackStep sFee sPost (56 + 40 + 192 + 40)

set_option hygiene false in
local macro "purity" : tactic =>
  `(tactic| first
    | with_reducible apply PureM.requireNonDup
    | with_reducible apply PureM.requireSigner
    | with_reducible apply PureM.requireWritable
    | with_reducible apply PureM.requireKeyNe
    | with_reducible apply PureM.requireKeyEq
    | (unfold checkOwnedMagic checkOwned checkMagic
       simp only [bind_assoc]
       repeat first
         | apply PureM.bind (PureM.requireKeyEq _ _ _) <;> intro _
         | apply PureM.bind (PureM.dataLen _) <;> intro _
         | apply PureM.bind (PureM.readDataU32 _ _) <;> intro _
         | apply PureM.bind (PureM.require _ _) <;> intro _
         | apply PureM.require)
    | apply PureM.requireKeyEq)

set_option hygiene false in
/-- Like `pstep`, but keeps the (now state-preserving) guard equation under the name `g`. -/
local macro "pstepN " h:ident " as " g:ident : tactic =>
  `(tactic| (obtain ⟨_, _sx, $g, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state (by purity) $g).symm
             subst e))

set_option hygiene false in
local macro "pstep " h:ident : tactic =>
  `(tactic| (obtain ⟨_, _sx, hk, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state (by purity) hk).symm
             subst e))

/-- The eight taker-side guards of the mode-1 arm of `liqTail` (each holds at `s` and leaves it unchanged):
    taker portfolio / owner are non-duplicate accounts, owner signs, portfolio is writable, differs from the victim
    portfolio, is program-owned with magic `MAGIC_PORTFOLIO` and exact `PflOff.size` length, and points at `dex`
    and at the owner. These are exactly the facts the caller needs to build `TakerFrame` for the cursor result. -/
def TakerGuards (dex pfl lq lo : AccountView) (progId : Ptr) (s : SvmState) : Prop :=
  requireNonDup lq PErr.aliasedAccounts s = .ok () s ∧
  requireNonDup lo PErr.aliasedAccounts s = .ok () s ∧
  requireSigner lo Err.missingRequiredSignature s = .ok () s ∧
  requireWritable lq Err.invalidAccountData s = .ok () s ∧
  requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr lq) PErr.aliasedAccounts s = .ok () s ∧
  checkOwnedMagic lq progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s ∧
  PortfolioHeader.require_dex (AccountView.dataPtr lq) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  PortfolioHeader.require_owner (AccountView.dataPtr lq) (AccountView.keyPtr lo) PErr.ownerMismatch s = .ok () s

/-- The guards of the mode-1 arm of `liqTail`, extracted from a successful run: `n ≥ 9`, the two cursor steps and the
eight `TakerGuards` checks at `sFee`. -/
theorem liqTail_mode1_guards (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) {sFee sPost : SvmState}
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    n ≥ 9 ∧ ∃ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      AccountView.nextCursor lq sFee = .ok lo sFee ∧ TakerGuards dex pfl lq lo progId sFee := by
  unfold liqTail at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  passCheck h with hSf
  passCheck h with hN
  obtain ⟨lq, s1, hlq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e1 := (PureM.eq_state (PureM.nextCursor _) hlq).symm
  subst e1
  obtain ⟨lo, s2, hlo, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e2 := (PureM.eq_state (PureM.nextCursor _) hlo).symm
  subst e2
  pstepN h as g1
  pstepN h as g2
  pstepN h as g3
  pstepN h as g4
  pstepN h as g5
  pstepN h as g6
  pstepN h as g7
  pstepN h as g8
  exact ⟨of_decide_eq_true hN, lq, lo, hlq, hlo, g1, g2, g3, g4, g5, g6, g7, g8⟩

theorem liq_mode1_phase_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 192 + 40))
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrame d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt) sFee)
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    Mode1Concl d m p tokProg sFee sPost := by
  unfold liqTail at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  passCheck h with hSf
  passCheck h with hN
  obtain ⟨lq, s1, hlq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e1 := (PureM.eq_state (PureM.nextCursor _) hlq).symm
  subst e1
  obtain ⟨lo, s2, hlo, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e2 := (PureM.eq_state (PureM.nextCursor _) hlo).symm
  subst e2
  refine ⟨lq, hlq, ?_⟩
  pstepN h as g1
  pstepN h as g2
  pstepN h as g3
  pstepN h as g4
  pstepN h as g5
  pstepN h as g6
  pstepN h as g7
  pstepN h as g8
  have tf := hTk lq lo hlq hlo ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩
  have fin : ∀ oi : UInt64, mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost →
      (LiqInv d m p sFee → LiqInv d m p sPost ∧ PflMmExactRead sPost (AccountView.dataPtr lq) ∧
        mktAuthKeys (Market.read sPost m) = mktAuthKeys (Market.read sFee m) ∧
        MemStackOr sFee sPost (fun x => PflFoot d m p x ∨ PflFoot d m (AccountView.dataPtr lq) x)) ∧
      StackStep sFee sPost (56 + 40 + 192 + 40) := by
    intro oi hr
    obtain ⟨k, st⟩ := mode1Rest_keeps pf hi dex mkt pfl lq side rawClose curSlot mid freshCtx oi hd hm hp rfl hSp
      (by subst hd hm hp; exact tf) hr
    refine ⟨fun ⟨a, b, c⟩ => ?_, st⟩
    obtain ⟨⟨i1, i2, i3, i4⟩, ka, w⟩ := k ⟨a, b, c, (by subst hd hm hp; exact tf.mm)⟩
    exact ⟨⟨i1, i2, i3⟩, i4, ka, w⟩
  by_cases hl : (side == SIDE_LONG) = true
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨oi, s3, hoi, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have e3 := (PureM.eq_state (PureM.loadU64 _ _) hoi).symm
    subst e3
    exact fin oi h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨oi, s3, hoi, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have e3 := (PureM.eq_state (PureM.loadU64 _ _) hoi).symm
    subst e3
    exact fin oi h

/-! ### END MODE1 -/

/-! ### 7. Bundle-level frames of the three victim-side accounts -/

section Bundle

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- `LeanSVM.Verify.checkOwnedMagic` reads only memory and returns the start state. -/
private theorem lm_checkOwnedMagic_ok_iff (acc : AccountView) (progId exactLen : UInt64)
    (magic : UInt32) (err : UInt64) (s s' : SvmState) :
    checkOwnedMagic acc progId exactLen magic err s = .ok () s' ↔
      readPubkey s (AccountView.ownerPtr acc) = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
      s.readU32 (AccountView.dataPtr acc) = magic ∧ s' = s := by
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32
  constructor
  · intro h
    rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, s1, hOwned, h⟩
    rw [bind_ok_iff] at hOwned; rcases hOwned with ⟨⟨⟩, s0, hOwn, hLenChk⟩
    rcases (requireKeyEq_ok_iff ..).mp hOwn with ⟨hO, rfl⟩
    rw [bind_ok_iff] at hLenChk; rcases hLenChk with ⟨dlen, s2, hLen, hEq⟩
    rcases (rawLoadU64_ok_iff ..).mp hLen with ⟨rfl, rfl⟩
    rcases (require_ok_iff ..).mp hEq with ⟨hE, rfl⟩
    rw [bind_ok_iff] at h; rcases h with ⟨m, s3, hM, h⟩
    rcases (rawLoadU32_ok_iff ..).mp hM with ⟨rfl, rfl⟩
    rcases (require_ok_iff ..).mp h with ⟨hMag, rfl⟩
    exact ⟨hO, of_decide_eq_true (beq_iff_eq.mp hE), of_decide_eq_true (beq_iff_eq.mp hMag), rfl⟩
  · rintro ⟨hO, hE, hMag, rfl⟩
    rw [bind_ok_iff]
    refine ⟨(), s', ?_, ?_⟩
    · rw [bind_ok_iff]
      refine ⟨(), s', (requireKeyEq_ok_iff ..).mpr ⟨hO, rfl⟩, ?_⟩
      rw [bind_ok_iff]
      exact ⟨s'.readU64 (acc + ABI.accDataLenOffset), s', (rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩,
        (require_ok_iff ..).mpr ⟨beq_iff_eq.mpr hE, rfl⟩⟩
    · rw [bind_ok_iff]
      exact ⟨s'.readU32 (acc + (ABI.accDataOffset + 0)), s', (rawLoadU32_ok_iff ..).mpr ⟨rfl, rfl⟩,
        (require_ok_iff ..).mpr ⟨beq_iff_eq.mpr hMag, rfl⟩⟩


private theorem ownedMagic_cpi {k : Nat} {b : TxSlotBundle c metas signers ix progId k} {hCpi : VerifyCpiHandler}
    {i : Fin k} {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState}
    (nd : b.nonDup i = true) (hsz : 4 ≤ sz.toNat)
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err (b.sPreCpi hCpi) = .ok () s) :
    s = b.sPreCpi hCpi ∧ ∃ a, c.accts (b.key i) = some a ∧ a.owner = progId ∧ a.data.size = sz.toNat ∧
      byteArrayReadU32 a.data 0 = magic ∧ SpanValid (b.dataPtr i.val) sz := by
  rcases (lm_checkOwnedMagic_ok_iff ..).mp h with ⟨hO, hE, hM, rfl⟩
  rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey] at hO
  rw [b.sPreCpi_readU64] at hE
  rw [b.sPreCpi_readU32] at hM
  have hpre : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err b.sPre = .ok () b.sPre :=
    (lm_checkOwnedMagic_ok_iff ..).mpr ⟨hO, hE, hM, rfl⟩
  obtain ⟨_, a, ha, ho, hs, hm, hv⟩ := b.lift_checkOwnedMagic nd hsz hpre
  exact ⟨rfl, a, ha, ho, hs, hm, hv⟩

private theorem writable_cpi {k : Nat} {b : TxSlotBundle c metas signers ix progId k} {hCpi : VerifyCpiHandler}
    {i : Fin k} {err : UInt64} {s : SvmState} (nd : b.nonDup i = true)
    (h : requireWritable (b.slotPtr i.val) err (b.sPreCpi hCpi) = .ok () s) :
    metaIsWritable metas (b.key i) = true ∧ s = b.sPreCpi hCpi := by
  rcases (requireWritable_ok_iff ..).mp h with ⟨hne, rfl⟩
  have hpre : checkWritable (b.slotPtr i.val) err b.sPre = .ok () b.sPre := by
    unfold checkWritable
    exact (requireWritable_ok_iff ..).mpr ⟨hne, rfl⟩
  exact ⟨(b.lift_checkWritable nd hpre).1, rfl⟩

/-- **Bundle frames of `handleLiquidate`'s base accounts.**  Whenever `LiquidateBaseAccs.unpack` and the
    `checkDexMarketPortfolio` guard succeed on `serializeTxWithCpi`, the seven unpacked accounts are the
    non-duplicate slots `0..6` of a `TxSlotBundle`, the progam-id pointer is the bundle's, the first three
    slots (`dex`, `mkt`, victim) are writable program-owned accounts with exactly `Dex`/`Market`/portfolio
    size, and their data regions form a `PFrame` (valid and pairwise disjoint). -/
theorem liq_bundle_frames (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (hUnp : LiquidateBaseAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi))
    (hDMP : checkDMP dex mkt victim pid (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok () (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 7, (∀ i, b.nonDup i = true) ∧
      dex = b.slotPtr 0 ∧ mkt = b.slotPtr 1 ∧ victim = b.slotPtr 2 ∧ liqTok = b.slotPtr 3 ∧
      mint = b.slotPtr 4 ∧ vault = b.slotPtr 5 ∧ tokProg = b.slotPtr 6 ∧ pid = b.progIdPtr ∧
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) ∧
      metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true ∧
      metaIsWritable metas (b.key 2) = true ∧
      (∃ a, c.accts (b.key 0) = some a ∧ a.owner = progId ∧ a.data.size = Dex.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_DEX) ∧
      (∃ a, c.accts (b.key 1) = some a ∧ a.owner = progId ∧ a.data.size = Market.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_MARKET) ∧
      (∃ a, c.accts (b.key 2) = some a ∧ a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO) := by
  unfold LiquidateBaseAccs.unpack at hUnp
  obtain ⟨x, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hUnp
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, ixS, pid'⟩
  obtain ⟨hTup, -⟩ := (pure_ok_iff _ _ _ _).mp h2
  simp only [Prod.mk.injEq] at hTup
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hTup
  have hv := validSerializedInput_of_mem_eq (s1 := serializeTx c metas signers ix progId)
    (s2 := serializeTxWithCpi c metas signers ix progId hCpi) rfl
    (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5, m6⟩ :=
    hv.parseStrict7_ok hk
  have hLm : 7 ≤ metas.length := by
    have := hL; rw [txAccSpecs_length] at this; exact this
  let b : TxSlotBundle c metas signers ix progId 7 := mkStrictBundle hB hLm (fun i =>
    match i with
    | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2 | ⟨3, _⟩ => m3 | ⟨4, _⟩ => m4 | ⟨5, _⟩ => m5
    | ⟨6, _⟩ => m6 | ⟨n + 7, hn⟩ => absurd hn (by omega))
  have hnd : ∀ i, b.nonDup i = true := fun _ => rfl
  unfold checkDMP at hDMP
  obtain ⟨_, sa, hw0, h⟩ := (bind_ok_iff _ _ _ _ _).mp hDMP
  obtain ⟨W0, e0⟩ := writable_cpi (b := b) (hCpi := hCpi) (i := 0) (hnd 0) hw0
  subst e0
  obtain ⟨_, sb, hw1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨W1, e1⟩ := writable_cpi (b := b) (hCpi := hCpi) (i := 1) (hnd 1) hw1
  subst e1
  obtain ⟨_, sc, hw2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨W2, e2⟩ := writable_cpi (b := b) (hCpi := hCpi) (i := 2) (hnd 2) hw2
  subst e2
  obtain ⟨_, sd, ho0, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨e3, aD, hGD, hOD, hSD, hMgD, dspan⟩ := ownedMagic_cpi (b := b) (hCpi := hCpi) (i := 0) (hnd 0) (by decide) ho0
  subst e3
  obtain ⟨_, se, ho1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨e4, aM, hGM, hOM, hSM, hMgM, mspan⟩ := ownedMagic_cpi (b := b) (hCpi := hCpi) (i := 1) (hnd 1) (by decide) ho1
  subst e4
  obtain ⟨e5, aF, hGF, hOF, hSF, hMgF, fspan⟩ := ownedMagic_cpi (b := b) (hCpi := hCpi) (i := 2) (hnd 2) (by decide) h
  have acct : ∀ (i : Fin 7) (a : ChainAcct), c.accts (b.key i) = some a → b.acct i = a := fun i a ha => by
    unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [ha]
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by rw [acct 0 aD hGD, hSD]; exact Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by rw [acct 1 aM hGM, hSM]; exact Nat.le_refl _
  have fs : PflOff.size.toNat ≤ (b.acct 2).data.size := by rw [acct 2 aF hGF, hSF]; exact Nat.le_refl _
  exact ⟨b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨dspan, mspan, fspan,
      b.lift_disj_data (i := 0) (j := 1) (by decide) (hnd 0) (hnd 1) ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) (hnd 0) (hnd 2) ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) (hnd 1) (hnd 2) ms fs⟩,
    W0, W1, W2, ⟨aD, hGD, hOD, hSD, hMgD⟩, ⟨aM, hGM, hOM, hSM, hMgM⟩, ⟨aF, hGF, hOF, hSF, hMgF⟩⟩

theorem keyPtr_read_cpi {k : Nat} (b : TxSlotBundle c metas signers ix progId k) (hCpi : VerifyCpiHandler)
    {i : Fin k} (hnd : b.nonDup i = true) :
    readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.keyPtr (b.slotPtr i.val)) =
      b.key i :=
  (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr hnd)

/-- The vault / mint guard decoded: the mint and vault keys are the `Dex`'s `quoteMint` / `vaultPda`. -/
theorem checkVault_keys {d : Ptr} {mint vault tok : AccountView} {s s' : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () s') :
    accKey s mint = (Dex.read s d).quoteMint ∧ accKey s vault = (Dex.read s d).vaultPda ∧ s' = s := by
  have e : s' = s := PureM.eq_state (vaultMint_pure d mint vault tok) h
  subst e
  unfold checkDexVaultAndMint AccountView.requireNonDup at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h0, h⟩
  rw [bind_ok_iff] at h0; rcases h0 with ⟨_, _, hL, hR⟩
  rcases (rawLoadU8_ok_iff ..).mp hL with ⟨rfl, rfl⟩
  rcases (require_ok_iff ..).mp hR with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, s1, hT, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, _, hM, h⟩
  rcases (requireKeyEq_ok_iff ..).mp hM with ⟨hm, rfl⟩
  rcases (requireKeyEq_ok_iff ..).mp h with ⟨hv, rfl⟩
  refine ⟨?_, ?_, rfl⟩
  · unfold Dex.ptr_quoteMint at hm
    simpa only [accKey, Dex.read] using hm
  · unfold Dex.ptr_vaultPda at hv
    simpa only [accKey, Dex.read] using hv

/-- **`liq_prefix_settle_fresh_preserves`** (bundle level).  A successful `handleLiquidate` on
    `serializeTxWithCpi` decomposes through the prefix, victim settle and freshness loop with:
    * the seven base accounts are the non-duplicate slots `0..6` of a `TxSlotBundle`, the first three are writable,
      program-owned and exactly `Dex`/`Market`/portfolio sized, and form a `PFrame`;
    * the mint / vault guard identifies `accKey mint = Dex.quoteMint` and `accKey vault = Dex.vaultPda`;
    * `LiqPrefix`: prefix reads only touch stack (`Stk s sIn 40`), the settle call, `Stk sSettle sFresh 240`, the
      explicit total `StackStep s sFresh 336`, `LiqKeeps` (`MktGlobalInv`, `DexBucketsConserved`, authority keys,
      `PflMmExactRead` and the `PflFoot` write footprint), and the fee/tail split with `liqTail … sFee = .ok () sPost`. -/
theorem liq_prefix_settle_fresh_preserves (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {sPost : SvmState}
    (h : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas signers ix progId 7) (slice : LeanSVM.ByteSlice)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      (∀ i, b.nonDup i = true) ∧
      PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true ∧
      metaIsWritable metas (b.key 2) = true ∧
      (∃ a, c.accts (b.key 0) = some a ∧ a.owner = progId ∧ a.data.size = Dex.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_DEX) ∧
      (∃ a, c.accts (b.key 1) = some a ∧ a.owner = progId ∧ a.data.size = Market.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_MARKET) ∧
      (∃ a, c.accts (b.key 2) = some a ∧ a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO) ∧
      (Market.read (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 1)).dex = b.key 0 ∧
      (PortfolioHeader.read (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 2)).dex = b.key 0 ∧
      b.key 3 ≠ b.key 5 ∧
      accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 4) =
        (Dex.read (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 0)).quoteMint ∧
      accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 5) =
        (Dex.read (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 0)).vaultPda ∧
      LiqPrefix ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) sPost
        (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        slice b.progIdPtr mode side n reqQty rawB slotIdx curSlot mid shortfall freshCtx sIn sSettle sFresh := by
  have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
    curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hPre⟩ :=
    liq_prefix_state hSp (fun dex mkt victim liqTok mint vault tokProg slice pid hU hD =>
      (liq_bundle_frames hB hCpi hU hD).choose_spec.2.2.2.2.2.2.2.2.2.1) h
  have hP := hPre
  unfold LiqPrefix at hP
  obtain ⟨hU, -, hD, hMD, hPD, hVM, hKN, -⟩ := hP
  obtain ⟨b, hnd, e0, e1, e2, e3, e4, e5, e6, e7, pf, W0, W1, W2, o0, o1, o2⟩ := liq_bundle_frames hB hCpi hU hD
  subst e0 e1 e2 e3 e4 e5 e6 e7
  obtain ⟨hm, hv, -⟩ := checkVault_keys hVM
  have k0 : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := keyPtr_read_cpi b hCpi (i := 0) (hnd 0)
  have dM := ((Market.require_dex_ok_iff ..).mp hMD).1
  have dP := ((PortfolioHeader.require_dex_ok_iff ..).mp hPD).1
  have kN := ((requireKeyNe_ok_iff ..).mp hKN).1
  have k3 : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.keyPtr (b.slotPtr 3)) = b.key 3 := keyPtr_read_cpi b hCpi (i := 3) (hnd 3)
  have k5 : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.keyPtr (b.slotPtr 5)) = b.key 5 := keyPtr_read_cpi b hCpi (i := 5) (hnd 5)
  exact ⟨b, slice, mode, side, n, reqQty, rawB, slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh,
    hnd, pf, W0, W1, W2, o0, o1, o2, dM.trans k0, dP.trans k0, fun e => kN (by rw [k3, k5]; exact e), hm, hv, hPre⟩

/-- **Footprint → dirty slots.**  Everything the liquidation phases may write in the victim-side accounts
    (`PflFoot` of `Dex`, `Market`, victim portfolio) lies in the data regions of bundle slots `0, 1, 2`; in
    particular it is disjoint from the data region of slot `5` (the vault) — the shape consumed by
    `commitTx_untouched_of_memStackOr`. -/
theorem pflFoot_inDirty (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct 0).data.size) (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : PflOff.size.toNat ≤ (b.acct 2).data.size) {x : Ptr}
    (hx : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : b.inDirtyDataSlots [0, 1, 2] x := by
  rcases hx with h | h | h
  · have h2 : inSpan (b.dataPtr (0 : Fin 7).val) Dex.size x := inFieldSpans_inSpan pf.vd (by decide) h
    exact ⟨0, by decide, hnd 0, by unfold inSpan at h2; unfold inSpanNat; have := ds; omega⟩
  · have h2 : inSpan (b.dataPtr (1 : Fin 7).val) Market.size x := inFieldSpans_inSpan pf.vm (by decide) h
    exact ⟨1, by decide, hnd 1, by unfold inSpan at h2; unfold inSpanNat; have := ms; omega⟩
  · have h2 : inSpan (b.dataPtr (2 : Fin 7).val) PflOff.size x := h
    exact ⟨2, by decide, hnd 2, by unfold inSpan at h2; unfold inSpanNat; have := fs; omega⟩

/-- **Stack room at the fee CPI.**  After prefix / settle / freshness loop (`336` bytes) and the pre-fee reads
    (`56` bytes), a `449 + 336 + 56` byte entry budget leaves the `449` bytes the vault-signed SPL transfer
    needs (`VaultXfer.hSpLo`), and `stackSp` stays below `STACK_MEM_HI`. -/
theorem liq_fee_sp_bounds {s sFresh sFeeIn sD : SvmState} (hSp : StackRoom s (336 + 56 + 449))
    (h1 : StackStep s sFresh 336) (h2 : StepOK sFresh sFeeIn 56) (h3 : sD.stackSp = sFeeIn.stackSp) :
    449 ≤ sD.stackSp.toNat ∧ sD.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
  have a := hSp.1; have b := hSp.2; have c1 := h1.1; have c2 := h1.2; have d1 := h2.1.1; have d2 := h2.1.2
  rw [h3]; constructor <;> omega

end Bundle

/-! ### 8. The combined post-fee tail -/

/-- Conclusion of the mode dispatch: mode `1` is the takeover (`Mode1Concl`, both portfolios), any other mode is
    the ADL / wind-down phase (`LiqKeeps` of the victim). -/
def TailConcl (d m p : Ptr) (tokProg : AccountView) (mode : UInt8) (sFee sPost : SvmState) : Prop :=
  (mode = 1 → Mode1Concl d m p tokProg sFee sPost) ∧ (mode ≠ 1 → LiqKeeps d m p sFee sPost)

/-- **`liqTail_preserves`**: the whole post-fee mode dispatch of `handleLiquidate` (Phase 3 `mode0Phase` for
    `mode ≠ 1`, the takeover `mode1` otherwise) preserves `MktGlobalInv`, `DexBucketsConserved`, the market
    authority keys and `PflMmExactRead` of the victim (and of the taker when `mode = 1`), writing only inside the
    `PflFoot` footprint of the victim (and of the taker). -/
theorem liqTail_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 192 + 40))
    (hTk : mode = 1 → ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrame d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt) sFee)
    (h : liqTail dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    TailConcl d m p tokProg mode sFee sPost := by
  by_cases hmode : mode = 1
  · subst hmode
    exact ⟨fun _ => liq_mode1_phase_preserves pf hi dex mkt pfl tokProg progId n shortfall side rawClose curSlot
      mid freshCtx hd hm hp hSp (hTk rfl) h, fun hne => absurd rfl hne⟩
  · refine ⟨fun he => absurd he hmode, fun _ => ?_⟩
    rw [liqTail_mode0 dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx hmode,
      hm, hp] at h
    exact liq_mode0_phase_preserves pf hi side rawClose curSlot (hSp.mono (by omega)) h

end Percolator.Verify.TypedLiqMode1
