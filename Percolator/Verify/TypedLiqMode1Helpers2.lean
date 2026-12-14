import Percolator.Verify.TypedOpenSettleEquity
import Percolator.Verify.TypedCoreExactRules

namespace Percolator.Verify.TypedLiqMode1Helpers2
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleHelpers

/-- Allocation preserves portfolio equity and all sibling legs, initializes fresh slots to zero
rawBasis/posPnl/lockedMm/SIDE_FLAT, and binds `leg.market = mktKey` on both branches. -/
theorem findOrAllocLegSlot_equity {d m p key mid i : Ptr} (pf : PFrame d m p)
    {s t : SvmState} (h : findOrAllocLegSlot p key mid s = .ok i t) :
    i.toNat < 8 ∧ (Leg.read t (legPtrAt p i)).active ≠ 0 ∧
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
    memEqOutside t.mem s.mem (inSpan p PflOff.size) ∧
    t.stackSp = s.stackSp ∧ t.slot = s.slot ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    ((t = s ∧ readPubkey s (legPtrAt p i + Leg.marketOff) = readPubkey s key) ∨
      ((Leg.read s (legPtrAt p i)).active = 0 ∧
       (Leg.read t (legPtrAt p i)).side = SIDE_FLAT ∧
       (Leg.read t (legPtrAt p i)).rawBasis = 0 ∧
       (Leg.read t (legPtrAt p i)).posPnl = 0 ∧
       (Leg.read t (legPtrAt p i)).lockedMm = 0)) := by
  have alloc := allocation_effect pf h
  refine ⟨alloc.bound, alloc.active, alloc.header, alloc.dex, alloc.market, alloc.memory,
    alloc.stack, alloc.slot, alloc.others, ?_⟩
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, _⟩ := findLegLoop_spec _ _ _ _ _ _ scan
  subst scanned
  split at rest
  · svm_peel_body rest
    subst i t
    exact Or.inl ⟨rfl, by assumption⟩
  · obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨_, _, unused⟩ := findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    subst scanned
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have vl := (pf.leg hi).vl
    svm_symexec tail
    subst i
    have hF : (Leg.read t (legPtrAt p empty)).side = SIDE_FLAT ∧
        (Leg.read t (legPtrAt p empty)).rawBasis = 0 ∧
        (Leg.read t (legPtrAt p empty)).posPnl = 0 ∧
        (Leg.read t (legPtrAt p empty)).lockedMm = 0 := by svm_pres_close
    exact Or.inr ⟨unused hi, hF⟩

/-- `liqFeeBlock` deducts exact `liqFee` from `capital + totalLockedMm` and `capital + lockedMm`,
preserves all `posPnl` and sibling legs, and preserves `Market.read`. -/
theorem liqFeeBlock_equity {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cap lock fee : UInt64} {t1 t2 t3 t4 t5 : Ptr} {s t : SvmState}
    (hCap : (PortfolioHeader.read s p).capital = cap)
    (hLock : (Leg.read s (legPtrAt p i)).lockedMm = lock)
    (hLe : fee.toNat ≤ cap.toNat + lock.toNat)
    (hRun : liqFeeBlock d p (legPtrAt p i) cap lock fee t1 t2 t3 t4 t5 s = .ok () t) :
    (fee = 0 ∧ t = s) ∨
    (0 < fee.toNat ∧ ∃ u : SvmState,
      portfolioEquityState u p + fee.toNat = portfolioEquityState s p ∧
      legEquityState u p i + fee.toNat = legEquityState s p i ∧
      Market.read u m = Market.read s m ∧
      (∀ j : UInt64, j.toNat < 8 →
        (Leg.read u (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
      MemStackOr s u (Wall d m p (legPtrAt p i)) ∧
      u.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
        TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have h := hRun
  unfold liqFeeBlock at h
  by_cases hp : fee > 0
  · simp only [hp, ↓reduceIte] at h
    have hff := minU_toNat fee cap
    unfold minU at hff
    have hSplit : (feeFreeOf fee cap).toNat + (fee - feeFreeOf fee cap).toNat = fee.toNat := by
      have hle : (feeFreeOf fee cap).toNat ≤ fee.toNat := by
        change (minU fee cap).toNat ≤ fee.toNat
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      rw [u64_sub_toNat hle]
      omega
    have hCore : ∃ u : SvmState,
        (PortfolioHeader.read u p).capital.toNat + (feeFreeOf fee cap).toNat = cap.toNat ∧
        (PortfolioHeader.read u p).totalLockedMm.toNat + (fee - feeFreeOf fee cap).toNat =
          (PortfolioHeader.read s p).totalLockedMm.toNat ∧
        (Leg.read u (legPtrAt p i)).lockedMm.toNat + (fee - feeFreeOf fee cap).toNat = lock.toNat ∧
        (Leg.read u (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl ∧
        Market.read u m = Market.read s m ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ i →
          Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
        MemStackOr s u (Wall d m p (legPtrAt p i)) ∧ u.stackSp = s.stackSp ∧
        LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
          TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t := by
      by_cases hf : (if fee < cap then fee else cap) > 0
      all_goals
        by_cases hl : fee - (if fee < cap then fee else cap) > 0
        all_goals
          simp only [hf, hl, ↓reduceIte] at h
      iterate 2
        setH PortfolioHeader.read_after_set_capital
        have hSpCap := storeU64_sp hk
        rotate_left
      iterate 2
        setL Leg.read_after_set_lockedMm
        have hSpLk := storeU64_sp hk
        sbH PortfolioHeader.read_after_sub_totalLockedMm
        have hSpTot := subU64At_sp hk
        rotate_left 2
      all_goals
        sbD Dex.read_after_sub_totalCapital
        have hSpDc := subU64At_sp hk
        sbD Dex.read_after_sub_vaultBalance
        have hSpDv := subU64At_sp hk
        getD Dex.get_decimals_ok_iff
        getD Dex.get_vaultBump_ok_iff
        refine ⟨_, ?_, ?_, ?_, by rw [c.rl], c.rm, fun j hj ne => Ctx.other_leg pf hi hj ne.symm c,
          c.w, by grind only, h⟩
        · rw [c.rh]
          unfold feeFreeOf
          u64_arith
        · rw [c.rh]
          unfold feeFreeOf
          u64_arith
        · rw [c.rl]
          unfold feeFreeOf
          u64_arith
    obtain ⟨u, hUCap, hUTot, hULock, hUPnl, hUMkt, hUOth, hUW, hUSp, hUCpi⟩ := hCore
    have hPnlAll : ∀ j : UInt64, j.toNat < 8 →
        (Leg.read u (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl := by
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ hUPnl
      · exact congrArg Leg.posPnl (hUOth j hj hji)
    have hSum := sumPosPnl_eq_of_legs hPnlAll
    refine Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, u, ?_, ?_, hUMkt, hPnlAll, hUOth, hUW, hUSp, hUCpi⟩
    · unfold portfolioEquityState
      rw [hSum, hCap]
      omega
    · unfold legEquityState
      rw [hCap, hLock, hUPnl]
      omega
  · simp only [hp, ↓reduceIte] at h
    exact Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp h).2⟩

/-- Memory above `STACK_MEM_HI` agreeing across a frame preserves `portfolioEquityState`
and `legEquityState`. -/
theorem equity_eq_of_memStackOr {p i : Ptr} (vp : SpanValid p PflOff.size) (hi : i.toNat < 8)
    {s t : SvmState} {W : Ptr → Prop} (frame : MemStackOr s t W)
    (clean : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    portfolioEquityState t p = portfolioEquityState s p ∧
    legEquityState t p i = legEquityState s p i := by
  have hH := PortfolioHeader.read_eq_of_memStackOr (vp.mono (by decide)) frame
    fun x hx => clean x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩
  have hL : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
    intro j hj
    have hSub : ∀ x, inSpan (legPtrAt p j) Leg.size x → inSpan p PflOff.size x := fun x hx =>
      Specs.legLayout.elemSpan_sub_totalSpan vp hj ((legLayout_ptr p j).symm ▸ hx)
    have hValid : SpanValid (legPtrAt p j) Leg.size :=
      portfolioLayout.slot_spanValid (TypedKernelInvPfl.portfolio_frame vp) hj
    exact Leg.read_eq_of_memStackOr hValid frame fun x hx => clean x (hSub x hx)
  have hSum := sumPosPnl_eq_of_legs fun j hj => congrArg Leg.posPnl (hL j hj)
  exact ⟨hH, hL, by simp [portfolioEquityState, hH, hSum], by simp [legEquityState, hH, hL i hi]⟩

/-- A `verifyLegFreshAgainstMkt` call with `requireLocked = true` enforces `entryK = kSide`. -/
theorem verifyLegFreshAgainstMkt_entryK_eq {pfl lp pid cur : Ptr} {mkt : AccountView} {s t : SvmState}
    (h : verifyLegFreshAgainstMkt pfl lp mkt pid cur true s = .ok () t) :
    (Leg.read s lp).entryK =
      if (Leg.read s lp).side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).kLong
      else (Market.read s (AccountView.dataPtr mkt)).kShort := by
  rcases verifyLegFreshAgainstMkt_spec pfl lp mkt pid cur true s t h with
    ⟨_, hEk, _⟩ | ⟨_, hFalse, _⟩
  · unfold Specs.kSideOf at hEk
    by_cases hl : (Leg.read s lp).side = SIDE_LONG
    · simpa only [hl, beq_self_eq_true, ↓reduceIte] using hEk
    · simpa only [hl, beq_iff_eq, ↓reduceIte] using hEk
  · exact Bool.noConfusion hFalse

/-- When `freshCtx` has `nArr = 1` and `mktArr[0] = mkt`, `verifyLegMktFresh ... true` on a leg
whose `leg.market = mkt.key` enforces `leg.entryK = kSide`! -/
theorem verifyLegMktFresh_entryK_eq {p lp freshCtx cur : Ptr} {mkt : AccountView} {s t : SvmState}
    (vm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (hN : (FreshCtx.read s freshCtx).nArr = 1)
    (hM0 : s.readU64 ((FreshCtx.read s freshCtx).mktArr) = mkt)
    (hKey : readPubkey s (lp + Leg.marketOff) = readPubkey s (AccountView.keyPtr mkt))
    (h : verifyLegMktFresh p lp freshCtx cur true s = .ok () t) :
    (Leg.read s lp).entryK =
      if (Leg.read s lp).side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).kLong
      else (Market.read s (AccountView.dataPtr mkt)).kShort := by
  unfold verifyLegMktFresh at h
  svm_peel_body h
  have hPos1 : (1 : UInt64) > 0 := by decide
  simp only [hN, hPos1, ↓reduceIte] at h
  obtain ⟨m1, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  unfold findMktInArrLoop at hFind
  have h01 : (0 : UInt64) < 1 := by decide
  simp only [h01] at hFind
  replace hFind := SvmPeel.bind_loadU64_ok hFind
  have hAdd0 : (FreshCtx.read s freshCtx).mktArr + (0 : UInt64) * 8 =
      (FreshCtx.read s freshCtx).mktArr := u64_add_0 _
  rw [hAdd0, hM0] at hFind
  obtain ⟨bEq, _, hPeq, hRest⟩ := (bind_ok_iff ..).mp hFind
  obtain ⟨hb, rfl⟩ := (pubkeyEq_ok_iff ..).mp hPeq
  simp only [hKey.symm, decide_true] at hb
  subst hb
  simp only [↓reduceIte] at hRest
  obtain ⟨hm1, rfl⟩ := (pure_ok_iff ..).mp hRest
  subst m1
  have hMktNz : mkt ≠ 0 := by
    intro hz
    have h1 := vm.1
    unfold AccountView.dataPtr at h1
    rw [hz] at h1
    exact absurd h1 (by decide)
  simp only [bne_iff_ne] at h
  rw [ite_eq_left hMktNz] at h
  simp only [pure_bind] at h
  obtain ⟨_, hVer⟩ := bind_require_ok h
  exact verifyLegFreshAgainstMkt_entryK_eq hVer

#print axioms findOrAllocLegSlot_equity
#print axioms liqFeeBlock_equity
#print axioms equity_eq_of_memStackOr
#print axioms verifyLegFreshAgainstMkt_entryK_eq
#print axioms verifyLegMktFresh_entryK_eq
end Percolator.Verify.TypedLiqMode1Helpers2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Helpers2."
