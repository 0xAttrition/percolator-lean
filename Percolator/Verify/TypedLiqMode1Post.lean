/-
  Post-state lemmas for `debitLegRaw`, `freeLegIfEmpty`, `mode1Rest`, and `mode0Phase`
  (Issue #137): proves partial-liquidation post-equity and firewall self-sufficiency, plus
  exact `capital + totalLockedMm` and `posPnl` preservation across both liquidation modes.
-/
import Percolator.Verify.TypedLiqSettleSpec
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec

namespace Percolator.Verify.TypedLiqMode1Post

/-- Partial `debitLegRaw` (`rawSub < rawBasis`) preserves `MarginFieldsEq`, keeps `side`/`entryK`/
    `posPnl`, sets `rawBasis := rawBasis - rawSub`, sets `cachedMm := newMarginNat`, preserves
    `capital + lockedMm` and `capital + totalLockedMm`, and yields isolated-firewall
    self-sufficiency (`cachedMm' ≤ lockedMm' + posPnl'`). -/
theorem debitLegRaw_partial_post {d m p : Ptr} (pf : PFrame d m p) {i rawSub cur : UInt64}
    (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 40)
    (hSide : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT)
    (hLt : rawSub.toNat < (Leg.read s (legPtrAt p i)).rawBasis.toNat)
    (hCapFit : (PortfolioHeader.read s p).capital.toNat +
      (Leg.read s (legPtrAt p i)).lockedMm.toNat < 2 ^ 64)
    (hRun : debitLegRaw m p i rawSub cur s = .ok () t) :
    let L := Leg.read s (legPtrAt p i)
    let M := Market.read s m
    let L' := Leg.read t (legPtrAt p i)
    let H' := PortfolioHeader.read t p
    let remRaw := L.rawBasis - rawSub
    let remMm := marginAdlFloorNat
      (effQtyCeilNat remRaw.toNat (sideOi L.side M).toNat (sideRaw L.side M).toNat)
      (sideOi L.side M).toNat (sideRaw L.side M).toNat M.markPrice.toNat M.mmBps.toNat M.minMm.toNat
    MarginFieldsEq M (Market.read t m) ∧
    L'.side = L.side ∧ L'.rawBasis = remRaw ∧ L'.entryK = L.entryK ∧ L'.posPnl = L.posPnl ∧
    L'.cachedMm.toNat = newMarginNat L' M M.mmBps ∧
    (M.minMm.toNat ≤ remMm → L'.cachedMm.toNat = remMm) ∧
    H'.capital.toNat + L'.lockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + L.lockedMm.toNat ∧
    H'.capital.toNat + H'.totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (M.minMm.toNat ≤ remMm →
      remMm ≤ (PortfolioHeader.read s p).capital.toNat + L.lockedMm.toNat + L.posPnl.toNat →
      L'.cachedMm.toNat ≤ H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat ∧
      L'.cachedMm.toNat ≤ L'.lockedMm.toNat + L'.posPnl.toNat) := by
  have f := pf.leg hi
  unfold debitLegRaw at hRun
  obtain ⟨raw0, sA, hRaw, h1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hRawEq, hSa⟩ := (Leg.get_rawBasis_ok_iff ..).mp hRaw
  rw [hSa] at h1
  subst hRawEq
  obtain ⟨_, s1, hSet, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hL1, hMem1⟩ := Leg.read_after_set_rawBasis (legPtrAt p i) _ s s1 f.vl hSet
  have hM1 : Market.read s1 m = Market.read s m :=
    Market.read_eq_of_memStackOr f.vm hMem1 fun _ hx hw =>
      not_inSpan_of_spansDisjoint f.ml (inFieldSpans_inSpan f.vl (by decide) hw) hx
  have hH1 : PortfolioHeader.read s1 p = PortfolioHeader.read s p :=
    PortfolioHeader.read_eq_of_memStackOr f.vp hMem1 fun _ hx hw =>
      not_inSpan_of_spansDisjoint f.pl (inFieldSpans_inSpan f.vl (by decide) hw) hx
  have hRemPos : 0 < ((Leg.read s (legPtrAt p i)).rawBasis - rawSub).toNat := by
    rw [MathAuto.toNat_sub_eq (Nat.le_of_lt hLt)]
    omega
  have hRemNe : (Leg.read s (legPtrAt p i)).rawBasis - rawSub ≠ 0 := by
    intro e
    rw [e, UInt64.toNat_zero] at hRemPos
    omega
  simp only [beq_iff_eq, hRemNe, ↓reduceIte] at h2
  have hRoom1 : StackRoom s1 40 := StackRoom.of_sp_eq room (storeU64_sp hSet)
  obtain ⟨newMm, _, hNewMm, _, ctx, hLock, _, _, _⟩ :=
    syncLegMargins_spec pf hi cur s1 t rfl rfl rfl rfl hRoom1 h2
  have hMfe : MarginFieldsEq (Market.read s m) (Market.read t m) :=
    (hM1.symm.trans ctx.rm.symm) ▸ MarginFieldsEq.refl _
  have hSide' : (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side := by
    rw [ctx.rl, hL1]
  have hRaw' : (Leg.read t (legPtrAt p i)).rawBasis =
      (Leg.read s (legPtrAt p i)).rawBasis - rawSub := by
    rw [ctx.rl, hL1]
  have hEk' : (Leg.read t (legPtrAt p i)).entryK = (Leg.read s (legPtrAt p i)).entryK := by
    rw [ctx.rl, hL1]
  have hPnl' : (Leg.read t (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl := by
    rw [ctx.rl, hL1]
  have hMm1 : newMarginNat (Leg.read t (legPtrAt p i)) (Market.read s m) (Market.read s m).mmBps =
      newMarginNat (Leg.read s1 (legPtrAt p i)) (Market.read s1 m) (Market.read s1 m).mmBps := by
    rw [hM1]
    unfold newMarginNat effNat
    rw [hSide', hRaw', hL1]
  have hEffEq : effNat (Leg.read s1 (legPtrAt p i)) (Market.read s m) =
      effQtyCeilNat ((Leg.read s (legPtrAt p i)).rawBasis - rawSub).toNat
        (sideOi (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat
        (sideRaw (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat := by
    unfold effNat effQtyCeilNat sideOi sideRaw
    rw [hL1]
    dsimp only
    simp only [hSide, hRemNe, or_self, ↓reduceIte]
    by_cases hrz : (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG
        then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort) = 0
    · simp [hrz]
    · have hrz' : (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG
          then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort).toNat ≠ 0 :=
        fun e => hrz (UInt64.toNat_inj.mp e)
      by_cases hge : (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG
          then (Market.read s m).oiLong else (Market.read s m).oiShort) ≥
          (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG
          then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort)
      · have hge' := UInt64.le_iff_toNat_le.mp hge
        simp [hrz, hrz', hge, hge']
      · have hge' : ¬ (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG
            then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort).toNat ≤
            (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG
            then (Market.read s m).oiLong else (Market.read s m).oiShort).toNat :=
          fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        simp [hrz, hrz', hge, hge']
  have hRemMmEq : (Market.read s m).minMm.toNat ≤ marginAdlFloorNat
        (effQtyCeilNat ((Leg.read s (legPtrAt p i)).rawBasis - rawSub).toNat
          (sideOi (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat
          (sideRaw (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat)
        (sideOi (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat
        (sideRaw (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat
        (Market.read s m).markPrice.toNat (Market.read s m).mmBps.toNat
        (Market.read s m).minMm.toNat →
      (Leg.read t (legPtrAt p i)).cachedMm.toNat = marginAdlFloorNat
        (effQtyCeilNat ((Leg.read s (legPtrAt p i)).rawBasis - rawSub).toNat
          (sideOi (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat
          (sideRaw (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat)
        (sideOi (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat
        (sideRaw (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat
        (Market.read s m).markPrice.toNat (Market.read s m).mmBps.toNat
        (Market.read s m).minMm.toNat := by
    intro hMin
    rw [ctx.rl, hNewMm, hM1]
    unfold newMarginNat
    rw [hEffEq, hL1]
    dsimp only
    unfold sideOi sideRaw at hMin ⊢
    have hNlt : ¬ marginAdlFloorNat
        (effQtyCeilNat ((Leg.read s (legPtrAt p i)).rawBasis - rawSub).toNat
          (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).oiLong
           else (Market.read s m).oiShort).toNat
          (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).rawBasisLong
           else (Market.read s m).rawBasisShort).toNat)
        (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).oiLong
         else (Market.read s m).oiShort).toNat
        (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).rawBasisLong
         else (Market.read s m).rawBasisShort).toNat
        (Market.read s m).markPrice.toNat (Market.read s m).mmBps.toNat
        (Market.read s m).minMm.toNat < (Market.read s m).minMm.toNat := Nat.not_lt.mpr hMin
    simp only [hNlt, and_false, ↓reduceIte]
  have hCapTot : (PortfolioHeader.read t p).capital.toNat +
      (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat +
      (PortfolioHeader.read s p).totalLockedMm.toNat := by
    rw [ctx.rh, ← hH1]
    exact hLock.1
  have hCapLeg : (PortfolioHeader.read t p).capital.toNat +
      (Leg.read t (legPtrAt p i)).lockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat +
      (Leg.read s (legPtrAt p i)).lockedMm.toNat := by
    rw [ctx.rh, ctx.rl]
    dsimp only
    have hL1' := hLock.1
    have hL2' := hLock.2
    have hC1 : (PortfolioHeader.read s1 p).capital = (PortfolioHeader.read s p).capital :=
      congrArg PortfolioHeader.capital hH1
    have hLk1 : (Leg.read s1 (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm := by
      rw [hL1]
    have hC1' : (PortfolioHeader.read s1 p).capital.toNat =
        (PortfolioHeader.read s p).capital.toNat := congrArg UInt64.toNat hC1
    have hLk1' : (Leg.read s1 (legPtrAt p i)).lockedMm.toNat =
        (Leg.read s (legPtrAt p i)).lockedMm.toNat := congrArg UInt64.toNat hLk1
    omega
  have hCmNm : (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMm.toNat := by rw [ctx.rl]
  have hCmEq : (Leg.read t (legPtrAt p i)).cachedMm.toNat =
      newMarginNat (Leg.read t (legPtrAt p i)) (Market.read s m) (Market.read s m).mmBps :=
    hCmNm.trans (hNewMm.trans hMm1.symm)
  refine ⟨hMfe, hSide', hRaw', hEk', hPnl', hCmEq, hRemMmEq,
    hCapLeg, hCapTot, fun hMin hEq => ?_⟩
  have hCm := hRemMmEq hMin
  have hPost : (lockRebal (Leg.read s1 (legPtrAt p i)).lockedMm newMm
        (PortfolioHeader.read s1 p).capital (PortfolioHeader.read s1 p).totalLockedMm).2.1.toNat +
      (lockRebal (Leg.read s1 (legPtrAt p i)).lockedMm newMm
        (PortfolioHeader.read s1 p).capital (PortfolioHeader.read s1 p).totalLockedMm).1.toNat =
      (PortfolioHeader.read s1 p).capital.toNat + (Leg.read s1 (legPtrAt p i)).lockedMm.toNat ∧
      newMm.toNat ≤ (lockRebal (Leg.read s1 (legPtrAt p i)).lockedMm newMm
        (PortfolioHeader.read s1 p).capital (PortfolioHeader.read s1 p).totalLockedMm).1.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat := by
    apply lockRebal_post_ge
    · rw [hH1, hL1]
      exact hCapFit
    · rw [hH1, hL1]
      dsimp only
      omega
  have hLkT : (Leg.read t (legPtrAt p i)).lockedMm =
      (lockRebal (Leg.read s1 (legPtrAt p i)).lockedMm newMm
        (PortfolioHeader.read s1 p).capital (PortfolioHeader.read s1 p).totalLockedMm).1 := by
    rw [ctx.rl]
  have hCmT : (Leg.read t (legPtrAt p i)).cachedMm = newMm := by rw [ctx.rl]
  refine ⟨?_, ?_⟩
  · rw [hCapLeg, hPnl', hCm]
    exact hEq
  · rw [hLkT, hPnl', hCmT]
    exact hPost.2

/-- `freeLegIfEmpty` is a no-op on any open leg (`side ≠ SIDE_FLAT`). -/
theorem freeLegIfEmpty_open_eq {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (hSide : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT)
    (h : freeLegIfEmpty p i s = .ok () t) : t = s :=
  (freeLegIfEmpty_spec pf i hi s t h).2.2.1 (fun hc => hSide hc.2.1)

/-- `debitFreeK` preserves `capital + totalLockedMm` and every leg's `posPnl` unconditionally
    (partial or full). -/
theorem debitFreeK_cap_and_pnl {d m p : Ptr} (pf : PFrame d m p) {i rawSub cur : UInt64}
    (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 40)
    (h : debitFreeK m p i rawSub cur s = .ok () t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl) := by
  obtain ⟨_, s1, hDeb, hFree⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, ctx, _⟩ := rawLeg_effect (side := none) pf hi room hDeb
  have hDebProps : (PortfolioHeader.read s1 p).capital.toNat +
      (PortfolioHeader.read s1 p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read s1 (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl := by
    unfold debitLegRaw at hDeb
    have f := pf.leg hi
    obtain ⟨_, sA, h1, hDeb⟩ := (bind_ok_iff ..).mp hDeb
    obtain ⟨_, hSa⟩ := (Leg.get_rawBasis_ok_iff ..).mp h1
    rw [hSa] at hDeb
    obtain ⟨_, sB, h2, hDeb⟩ := (bind_ok_iff ..).mp hDeb
    obtain ⟨hLb, hMemb⟩ := Leg.read_after_set_rawBasis (legPtrAt p i) _ s sB f.vl h2
    have hHb : PortfolioHeader.read sB p = PortfolioHeader.read s p :=
      PortfolioHeader.read_eq_of_memStackOr f.vp hMemb fun _ hx hw =>
        not_inSpan_of_spansDisjoint f.pl (inFieldSpans_inSpan f.vl (by decide) hw) hx
    have hRb : StackRoom sB 40 := StackRoom.of_sp_eq room (storeU64_sp h2)
    split at hDeb
    · obtain ⟨_, sC, h3, hDeb⟩ := (bind_ok_iff ..).mp hDeb
      obtain ⟨hLc, hMemc⟩ := Leg.read_after_set_side (legPtrAt p i) SIDE_FLAT sB sC f.vl h3
      have hHc : PortfolioHeader.read sC p = PortfolioHeader.read sB p :=
        PortfolioHeader.read_eq_of_memStackOr f.vp hMemc fun _ hx hw =>
          not_inSpan_of_spansDisjoint f.pl (inFieldSpans_inSpan f.vl (by decide) hw) hx
      obtain ⟨_, sD, h4, hDeb⟩ := (bind_ok_iff ..).mp hDeb
      obtain ⟨_, _, _, _, hMemd⟩ := Market.read_after_sub_activeLegs m 1 _ _ sC sD f.vm h4
      have hHd : PortfolioHeader.read sD p = PortfolioHeader.read sC p :=
        PortfolioHeader.read_eq_of_memStackOr f.vp hMemd fun _ hx hw =>
          not_inSpan_of_spansDisjoint f.mp hx (inFieldSpans_inSpan f.vm (by decide) hw)
      have hLd : Leg.read sD (legPtrAt p i) = Leg.read sC (legPtrAt p i) :=
        Leg.read_eq_of_memStackOr f.vl hMemd fun _ hx hw =>
          not_inSpan_of_spansDisjoint f.ml hx (inFieldSpans_inSpan f.vm (by decide) hw)
      have hRd : StackRoom sD 40 :=
        StackRoom.of_sp_eq (StackRoom.of_sp_eq hRb (storeU8_sp h3)) (subU64At_sp h4)
      have hS := (syncLegMargins_sums pf hi cur sD s1 hRd hDeb).2.2.2.1
      obtain ⟨_, _, _, _, cS, _, _, _, _⟩ :=
        syncLegMargins_spec pf hi cur sD s1 rfl rfl rfl rfl hRd hDeb
      rw [hHd, hHc, hHb] at hS
      exact ⟨hS, by rw [cS.rl, hLd, hLc, hLb]⟩
    · have hS := (syncLegMargins_sums pf hi cur sB s1 hRb hDeb).2.2.2.1
      obtain ⟨_, _, _, _, cS, _, _, _, _⟩ :=
        syncLegMargins_spec pf hi cur sB s1 rfl rfl rfl rfl hRb hDeb
      rw [hHb] at hS
      exact ⟨hS, by rw [cS.rl, hLb]⟩
  have hPnl1 : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read s1 (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      exact hDebProps.2
    · exact congrArg Leg.posPnl (Ctx.other_leg pf hi hj (Ne.symm hji) ctx)
  obtain ⟨_, hClear, hNoop, hOth, hHfree, _, _⟩ := freeLegIfEmpty_spec pf i hi s1 t hFree
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hHfree]
    exact hDebProps.1
  · by_cases hji : j = i
    · subst hji
      by_cases hCond : (Leg.read s1 (legPtrAt p j)).active ≠ 0 ∧
          (Leg.read s1 (legPtrAt p j)).side = SIDE_FLAT ∧
          (Leg.read s1 (legPtrAt p j)).rawBasis = 0 ∧
          (Leg.read s1 (legPtrAt p j)).posPnl = 0 ∧
          (Leg.read s1 (legPtrAt p j)).lockedMm = 0
      · rw [hClear hCond, ← hPnl1 j hj, hCond.2.2.2.1]
        rfl
      · rw [hNoop hCond, hPnl1 j hj]
    · rw [hOth j hj hji, hPnl1 j hj]

end Percolator.Verify.TypedLiqMode1Post

#print axioms Percolator.Verify.TypedLiqMode1Post.debitLegRaw_partial_post
#print axioms Percolator.Verify.TypedLiqMode1Post.freeLegIfEmpty_open_eq
#print axioms Percolator.Verify.TypedLiqMode1Post.debitFreeK_cap_and_pnl
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Post."
