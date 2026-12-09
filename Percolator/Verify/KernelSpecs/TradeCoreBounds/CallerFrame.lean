/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds.CallerFrame
  CallerFramePres specs for all kernel primitives, tradeCore, and tradeNettedCore.
-/
import Percolator.Verify.KernelSpecs.TradeCoreBounds.Common

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal

namespace Internal
theorem cf_mulDiv64 {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') : CallerFramePres 8 s s' := by
  have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64_ok_spec a b d q s s' hSp.1 h
  exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩
end Internal

namespace Internal
theorem cf_mulDiv64Ceil {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : CallerFramePres 8 s s' := by
  have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64Ceil_ok_spec a b d q s s' hSp.1 h
  exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩
end Internal

namespace Internal
theorem cf_mulDiv64Sat {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64Sat a b d s = .ok q s') : CallerFramePres 8 s s' := by
  unfold Program.mulDiv64Sat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · exact cf_mulDiv64 hSp hMd
end Internal

namespace Internal
theorem cf_mulDiv64CeilSat {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64CeilSat a b d s = .ok q s') : CallerFramePres 8 s s' := by
  unfold Program.mulDiv64CeilSat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · rw [bind_ok_iff] at hMd; rcases hMd with ⟨qv, s1, h1, h2⟩
    have c1 := cf_mulDiv64 hSp h1
    have hs' : s' = s1 := by
      rcases ite_sol_cases h2 with hM | h2
      · exact ((pure_ok_iff _ _ _ _).mp hM).2
      · rcases ite_sol_cases h2 with hLo | hHi
        · rcases ite_sol_cases hLo with h0 | h1'
          · exact ((pure_ok_iff _ _ _ _).mp h0).2
          · exact ((pure_ok_iff _ _ _ _).mp h1').2
        · rcases ite_sol_cases hHi with h0 | h1'
          · exact ((pure_ok_iff _ _ _ _).mp h0).2
          · exact ((pure_ok_iff _ _ _ _).mp h1').2
    subst hs'; exact c1
end Internal

namespace Internal
theorem cf_getClockSlot {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Program.getClockSlot s = .ok r s') : CallerFramePres 40 s s' := by
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have h40 : 40 ≤ s.stackSp.toNat := by have := hSp.1; omega
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40u]; exact h40), h40u]
  have hNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have : (s.stackSp - 40).toNat = 0 := by rw [h0]; rfl
    have := hSp.1; omega
  have ⟨_, hSp', hMem⟩ := getClockSlot_ok_spec r s s' h40 hNe ((prog_getClockSlot_ok_iff_leanSVM r s s').mp h)
  exact ⟨by unfold StackStep; rw [hSp', hSubNat]; omega,
    fun x hx _ => hMem x (fun hin => by unfold inSpan at hin; rw [hSubNat, h40u] at hin; omega)⟩
end Internal

namespace Internal
theorem cf_computeMarginReq {q p bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : Program.computeMarginReq q p bps s = .ok r s') : CallerFramePres 16 s s' := by
  unfold Program.computeMarginReq at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 16
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨n, s1, h1, h2⟩
    have c1 := cf_mulDiv64Ceil (hSp.mono (by omega)) h1
    exact c1.trans (cf_mulDiv64Ceil (c1.1.room_after (need := 8) hSp) h2)
end Internal

private theorem cf_computeMarginWithFloor {q p bps fl r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : Program.computeMarginWithFloor q p bps fl s = .ok r s') : CallerFramePres 16 s s' := by
  unfold Program.computeMarginWithFloor at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 16
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨v, s1, h1, h2⟩
    rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'
    exact cf_computeMarginReq hSp h1

namespace Internal
theorem cf_deriveAdlU64 {oi rb r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.deriveAdlU64 oi rb s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.deriveAdlU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · exact cf_mulDiv64 hSp hNz
end Internal

private theorem cf_proportionalRawRedU64 {qty rL rS oiS r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.proportionalRawRedU64 qty rL rS oiS s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.proportionalRawRedU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      exact cf_mulDiv64Ceil hSp hMd

namespace Internal
theorem cf_postAdlRawAddU64 {qty oiS rS r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.postAdlRawAddU64 qty oiS rS s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.postAdlRawAddU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have ⟨_, hNz⟩ := bind_require_ok hNz
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · have ⟨_, hNe⟩ := bind_require_ok hNe
      rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      exact cf_mulDiv64 hSp hMd
end Internal

namespace TradeCoreBoundsInternal
theorem cf_legCloseCapU64 {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.legCloseCapU64 mD fD mid side s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.legCloseCapU64 at h
  rcases bind_pureM_ok (findLegLoop_pure fD mid 0) h with ⟨slot, _, h⟩
  rcases ite_sol_cases h with h1 | h1
  · rw [pure_ok_iff] at h1; rcases h1 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with h2 | h2
    · rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · have h2 := bind_loadU64_ok h2
      rcases ite_sol_cases h2 with h3 | h3
      · rw [pure_ok_iff] at h3; rcases h3 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
      · have h3 := bind_loadU64_ok h3; have h3 := bind_loadU64_ok h3
        rcases ite_sol_cases h3 with h4 | h4
        · rw [pure_ok_iff] at h4; rcases h4 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
        · rcases ite_sol_cases h4 with h5 | h5
          · rw [pure_ok_iff] at h5; rcases h5 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
          · rw [bind_ok_iff] at h5; rcases h5 with ⟨_, s1, hMd, hRet⟩
            rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
            exact cf_mulDiv64 hSp hMd

end TradeCoreBoundsInternal

private theorem cf_legEffectiveQty {mD lp r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.legEffectiveQty mD lp s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.legEffectiveQty at h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have hNz := bind_loadU64_ok hNz
    exact cf_mulDiv64 hSp hNz

private theorem cf_syncLegMargins {mD fD slot cur : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (hIdx : slot.toNat < 8) (hSp : StackRoom s 40)
    (h : Program.syncLegMargins mD fD slot cur s = .ok () s') : CallerFramePres 40 s s' := by
  have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.syncLegMargins at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨eff, s1, hEff, h⟩
  have c1 := cf_legEffectiveQty (hSp.mono (by omega)) hEff
  have hSp1 : StackRoom s1 32 := c1.1.room_after (need := 32) hSp
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨newMm, s2, hMm, h⟩
  have c2 := cf_computeMarginWithFloor (hSp1.mono (by omega)) hMm
  have hSp2 : StackRoom s2 16 := c2.1.room_after (need := 16) hSp1
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨newIm, s3, hIm, h⟩
  have c3 := cf_computeMarginWithFloor hSp2 hIm
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, w1, h⟩; have cw1 := CallerFramePres.of_storeU64 hf (by decide) w1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s5, w2, h⟩; have cw2 := CallerFramePres.of_storeU64 hf (by decide) w2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s6, w3, h⟩; have cw3 := CallerFramePres.of_storeU64 hLpV (by decide) w3
  rw [bind_ok_iff] at h; rcases h with ⟨_, s7, w4, h⟩; have cw4 := CallerFramePres.of_storeU64 hLpV (by decide) w4
  rw [bind_ok_iff] at h; rcases h with ⟨_, s8, w5, h⟩; have cw5 := CallerFramePres.of_storeU64 hLpV (by decide) w5
  rw [bind_ok_iff] at h; rcases h with ⟨_, s9, w6, h⟩; have cw6 := CallerFramePres.of_storeU8 hLpV (by decide) w6
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s10, w7, h⟩; have cw7 := CallerFramePres.of_storeU8 hLpV (by decide) w7
  have h := bind_loadU64_ok h
  have cTail : CallerFramePres 0 s10 s' := by
    rcases ite_sol_cases h with hRel | hNRel
    · rw [bind_ok_iff] at hRel; rcases hRel with ⟨_, sa, wa, hRel⟩
      rw [bind_ok_iff] at hRel; rcases hRel with ⟨_, sb, wb, wc⟩
      exact ((CallerFramePres.of_storeU64 hLpV (by decide) wa).trans
        (CallerFramePres.of_subU64At hf (by decide) wb)).trans (CallerFramePres.of_addU64At hf (by decide) wc)
    · rcases ite_sol_cases hNRel with hNeed | hNo
      · have hNeed := bind_loadU64_ok hNeed
        rcases ite_sol_cases hNeed with hTop | hNoTop
        · rw [bind_ok_iff] at hTop; rcases hTop with ⟨_, sa, wa, hTop⟩
          rw [bind_ok_iff] at hTop; rcases hTop with ⟨_, sb, wb, wc⟩
          exact ((CallerFramePres.of_storeU64 hf (by decide) wa).trans
            (CallerFramePres.of_addU64At hf (by decide) wb)).trans
            (CallerFramePres.of_storeU64 hLpV (by decide) wc)
        · rw [pure_ok_iff] at hNoTop; rcases hNoTop with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s10 0
      · rw [pure_ok_iff] at hNo; rcases hNo with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s10 0
  exact (((((((((c1.trans c2).trans c3).trans cw1).trans cw2).trans cw3).trans cw4).trans cw5).trans cw6).trans cw7).trans cTail |>.mono (by omega)

private theorem cf_verifyLegFreshAgainstMkt {fD lp mkt progId cur : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s 24) (h : Program.verifyLegFreshAgainstMkt fD lp mkt progId cur reqL s = .ok () s') :
    CallerFramePres 24 s s' := by
  unfold Program.verifyLegFreshAgainstMkt at h
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (PureM.dataLen _) h with ⟨_, _, h⟩
  have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU32_ok h; have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU8_ok h
  rcases ite_sol_cases h with hNorm | hBk
  · have ⟨_, hNorm⟩ := bind_require_ok hNorm; have ⟨_, hNorm⟩ := bind_require_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU8_ok hNorm; have ⟨_, hNorm⟩ := bind_require_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm
    rw [bind_ok_iff] at hNorm; rcases hNorm with ⟨_, s1, h1, hNorm⟩
    have c1 := cf_mulDiv64 (hSp.mono (by omega)) h1
    rw [bind_ok_iff] at hNorm; rcases hNorm with ⟨_, s2, h2, hNorm⟩
    have c2 := cf_computeMarginWithFloor (c1.1.room_after (need := 16) hSp) h2
    have hNorm := bind_loadU64_ok hNorm; rw [require_ok_iff] at hNorm; rcases hNorm with ⟨_, hs'⟩; subst s'
    exact (c1.trans c2).mono (by omega)
  · have ⟨_, hBk⟩ := bind_require_ok hBk; have hBk := bind_loadU64_ok hBk
    rw [bind_ok_iff] at hBk; rcases hBk with ⟨_, s1, h1, hBk⟩
    have c1 := cf_mulDiv64CeilSat (hSp.mono (by omega)) h1
    have hBk := bind_loadU64_ok hBk; have hBk := bind_loadU64_ok hBk
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hBk with ⟨_, _, hBk⟩
    have hBk := bind_loadU64_ok hBk
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hBk with ⟨_, _, hBk⟩
    rw [require_ok_iff] at hBk; rcases hBk with ⟨_, hs'⟩; subst s'
    exact c1.mono (by omega)

private theorem cf_verifyLegMktFresh {fD lp fCtx cur : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s 24) (h : Program.verifyLegMktFresh fD lp fCtx cur reqL s = .ok () s') :
    CallerFramePres 24 s s' := by
  unfold Program.verifyLegMktFresh at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases do_if_val_jp_ok h with ⟨m1, s1, hm1, h⟩
  have hs1 : s1 = s := by
    by_cases hna : s.readU64 (fCtx + 16) > 0
    · simp only [hna, ↓reduceIte] at hm1; exact findMktInArrLoop_pure _ _ _ _ s m1 s1 hm1
    · simp only [hna, ↓reduceIte, pure_ok_iff] at hm1; exact hm1.2
  subst s1
  have hTail : ∀ (mF : UInt64),
      (SolanaM.require (mF != 0) PErr.stalePortfolioLeg >>= fun _ =>
        Program.verifyLegFreshAgainstMkt fD lp mF (s.readU64 (fCtx + 0)) cur reqL) s = .ok () s' →
      CallerFramePres 24 s s' := fun mF ht => by
    have ⟨_, ht⟩ := bind_require_ok ht
    exact cf_verifyLegFreshAgainstMkt hSp ht
  dsimp only at h
  rcases ite_sol_cases h with hP | hElse
  · rw [bind_ok_iff] at hP; rcases hP with ⟨mF, sa, hp, ht⟩
    rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hTail mF ht
  · rcases ite_sol_cases hElse with hTr | hNTr
    · rw [bind_ok_iff] at hTr; rcases hTr with ⟨mF, sa, hft, ht⟩
      have hsa := findMktInTrailLoop_pure _ _ _ s mF sa hft; subst sa; exact hTail mF ht
    · rw [bind_ok_iff] at hNTr; rcases hNTr with ⟨mF, sa, hp, ht⟩
      rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hTail mF ht

private theorem cf_checkAllLegsFreshLoop {fD fCtx cur idx : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (h : Program.checkAllLegsFreshLoop fD fCtx cur idx reqL s = .ok () s') :
    CallerFramePres ((MAX_LEGS - idx).toNat * 24) s s' := by
  unfold Program.checkAllLegsFreshLoop at h
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte] at h
    rw [pure_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s _
  · simp only [hge, ↓reduceDIte] at h
    have hlt : idx.toNat < 8 := Nat.lt_of_not_ge fun h0 => hge (UInt64.le_iff_toNat_le.mpr h0)
    have hStepN : (MAX_LEGS - idx).toNat * 24 = 24 + (MAX_LEGS - (idx + 1)).toNat * 24 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
      have ha : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8, ha]; omega
    have h := bind_loadU8_ok h
    have hOne : ∃ s1, CallerFramePres 24 s s1 ∧ Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL s1 = .ok () s' := by
      rcases ite_sol_cases h with hAct | hNoAct
      · have hAct := bind_loadU8_ok hAct
        rcases ite_sol_cases hAct with hNF | hFl
        · have hNF := bind_loadU64_ok hNF; have ⟨_, hNF⟩ := bind_require_ok hNF
          have hF : (if (fCtx != 0) = true then
              Program.verifyLegMktFresh fD (Program.legPtrAt fD idx) fCtx cur reqL >>= fun _ =>
                Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL
            else Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL) s = .ok () s' := by
            rcases ite_sol_cases hNF with hReq | hNReq
            · have hReq := bind_loadU8_ok hReq; have hReq := bind_loadU64_ok hReq; have hReq := bind_loadU64_ok hReq
              have ⟨_, hReq⟩ := bind_require_ok hReq; exact hReq
            · exact hNReq
          rcases ite_sol_cases hF with hV | hNV
          · rw [bind_ok_iff] at hV; rcases hV with ⟨_, s1, hv, hRec⟩
            exact ⟨s1, cf_verifyLegMktFresh (hSp.mono (by omega)) hv, hRec⟩
          · exact ⟨s, CallerFramePres.refl s 24, hNV⟩
        · exact ⟨s, CallerFramePres.refl s 24, hFl⟩
      · exact ⟨s, CallerFramePres.refl s 24, hNoAct⟩
    rcases hOne with ⟨s1, c1, hRec⟩
    have c2 := cf_checkAllLegsFreshLoop (c1.1.room_after (need := (MAX_LEGS - (idx + 1)).toNat * 24) (hSp.mono (by rw [hStepN]; omega))) hRec
    rw [hStepN]; exact c1.trans c2
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have _ : idx.toNat < 8 := Nat.lt_of_not_ge fun h0 => hge (UInt64.le_iff_toNat_le.mpr h0)
  have h8 : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have ha : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8, ha]; omega

private theorem cf_requirePortfolioIm {fD fCtx cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 192)
    (h : Program.requirePortfolioIm fD fCtx cur s = .ok () s') : CallerFramePres 192 s s' := by
  unfold Program.requirePortfolioIm at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hLoop, h⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have c1 := cf_checkAllLegsFreshLoop (by rw [h192]; exact hSp) hLoop
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  have h := bind_loadU64_ok h; rw [require_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'
  rw [h192] at c1; exact c1

namespace Internal
theorem cf_applyExecSpread {mD fLD fSD qty ep : UInt64} {cl : Bool} {s s' : SvmState}
    (hfL : PflPtrValid fLD) (hfS : PflPtrValid fSD) (hSp : StackRoom s 16)
    (h : Program.applyExecSpread mD fLD fSD qty ep cl s = .ok () s') : CallerFramePres 16 s s' := by
  unfold Program.applyExecSpread at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 16
  · have hNz := bind_loadU64_ok hNz
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 16
    · have hTail : ∀ (st : SvmState), StackRoom st 8 →
          (do let spread ← Math.mulDiv64Ceil qty (if ep > s.readU64 (mD + MktOff.markPrice) then ep - s.readU64 (mD + MktOff.markPrice) else s.readU64 (mD + MktOff.markPrice) - ep) POS_SCALE
              if spread > 0 then
                if ep > s.readU64 (mD + MktOff.markPrice) then do
                  let cL ← loadU64 fLD PflOff.capital
                  SolanaM.require (cL >= spread) PErr.insufficientFunds
                  storeU64 fLD PflOff.capital (cL - spread)
                  Program.addU64At fSD PflOff.capital spread
                else do
                  let cS ← loadU64 fSD PflOff.capital
                  SolanaM.require (cS >= spread) PErr.insufficientFunds
                  storeU64 fSD PflOff.capital (cS - spread)
                  Program.addU64At fLD PflOff.capital spread
              else pure ()) st = .ok () s' → CallerFramePres 8 st s' := fun st hsp hSpd => by
        rw [bind_ok_iff] at hSpd; rcases hSpd with ⟨sp, s2, hMd, hSpd⟩
        have c2 := cf_mulDiv64Ceil hsp hMd
        have c3 : CallerFramePres 0 s2 s' := by
          rcases ite_sol_cases hSpd with hPos | hZ
          · rcases ite_sol_cases hPos with hGt | hLe
            · have hGt := bind_loadU64_ok hGt; have ⟨_, hGt⟩ := bind_require_ok hGt
              rw [bind_ok_iff] at hGt; rcases hGt with ⟨_, s3, hw, ha⟩
              exact (CallerFramePres.of_storeU64 hfL (by decide) hw).trans (CallerFramePres.of_addU64At hfS (by decide) ha)
            · have hLe := bind_loadU64_ok hLe; have ⟨_, hLe⟩ := bind_require_ok hLe
              rw [bind_ok_iff] at hLe; rcases hLe with ⟨_, s3, hw, ha⟩
              exact (CallerFramePres.of_storeU64 hfS (by decide) hw).trans (CallerFramePres.of_addU64At hfL (by decide) ha)
          · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s2 0
        exact (c2.trans c3).mono (by omega)
      rcases ite_sol_cases hNe with hC | hNC
      · have hC := bind_loadU64_ok hC
        have hC := bind_loadU64_ok hC
        rw [bind_ok_iff] at hC; rcases hC with ⟨_, s1, hMd, hC⟩
        have ⟨_, hRest⟩ := bind_require_ok hC
        have c1 := cf_mulDiv64 (hSp.mono (by omega)) hMd
        exact (c1.trans (hTail s1 (c1.1.room_after (need := 8) hSp) hRest)).mono (by omega)
      · exact (hTail s (hSp.mono (by omega)) hNC).mono (by omega)
end Internal

private theorem cf_creditTradeFee {dD mD tot : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD)
    (h : Program.creditTradeFee dD mD tot s = .ok () s') : CallerFramePres 0 s s' := by
  unfold Program.creditTradeFee at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h3⟩
  exact ((CallerFramePres.of_subU64At hd (by decide) h1).trans (CallerFramePres.of_addU64At hm (by decide) h2)).trans
    (CallerFramePres.of_addU64At hd (by decide) h3)

private theorem cf_if_unit_jp {α : Type} {c : Prop} [Decidable c] {a : SolanaM Unit} {k : Unit → SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then (a >>= k) else k ()) s = .ok r s') :
    ∃ s1, (a s = .ok () s1 ∨ s1 = s) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨_, s1, ha, hk⟩; exact ⟨s1, Or.inl ha, hk⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨s, Or.inr rfl, h⟩

namespace Internal
theorem cf_if_unit2_jp {α : Type} {c : Prop} [Decidable c] {a b : SolanaM Unit} {k : Unit → SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then (a >>= fun _ => b >>= k) else k ()) s = .ok r s') :
    ∃ s1, ((∃ sa, a s = .ok () sa ∧ b sa = .ok () s1) ∨ s1 = s) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨_, sa, ha, _, s1, hb, hk⟩; exact ⟨s1, Or.inl ⟨sa, ha, hb⟩, hk⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨s, Or.inr rfl, h⟩
end Internal

private theorem cf_realizeFrontedPnl {dD mD fD pp rPool totPnl availIns r : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD)
    (h : Program.realizeFrontedPnl dD mD fD pp rPool totPnl availIns s = .ok r s') : CallerFramePres 0 s s' := by
  unfold Program.realizeFrontedPnl at h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rcases ite_sol_cases h with hDo | hRet
  · rcases cf_if_unit2_jp hDo with ⟨s1, h1, hDo⟩
    have c1 : CallerFramePres 0 s s1 := by
      rcases h1 with ⟨sa, ha, hb⟩ | rfl
      · exact (CallerFramePres.of_subU64At hm (by decide) ha).trans (CallerFramePres.of_subU64At hd (by decide) hb)
      · exact CallerFramePres.refl _ 0
    have h2 : ∃ s2, CallerFramePres 0 s1 s2 ∧
        (Program.addU64At fD PflOff.capital pp >>= fun _ =>
          Program.addU64At dD DexOff.totalCapital pp >>= fun _ =>
          Program.subU64At mD MktOff.totalPosPnl pp >>= fun _ => pure 0) s2 = .ok r s' := by
      rcases ite_sol_cases hDo with hI | hN
      · rw [bind_ok_iff] at hI; rcases hI with ⟨_, sa, ha, hI⟩
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sb, hb, hI⟩
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sc, hc, hI⟩
        have hI := bind_loadU64_ok hI
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sd, hd', ht⟩
        exact ⟨sd, (((CallerFramePres.of_subU64At hm (by decide) ha).trans (CallerFramePres.of_subU64At hd (by decide) hb)).trans
          (CallerFramePres.of_addU64At hm (by decide) hc)).trans (CallerFramePres.of_storeU64 hm (by decide) hd'), ht⟩
      · exact ⟨s1, CallerFramePres.refl _ 0, hN⟩
    rcases h2 with ⟨s2, c2, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sc, hc, hR⟩
    rw [pure_ok_iff] at hR; rcases hR with ⟨_, rfl⟩
    exact ((c1.trans c2).trans (((CallerFramePres.of_addU64At hf (by decide) ha).trans (CallerFramePres.of_addU64At hd (by decide) hb)).trans
      (CallerFramePres.of_subU64At hm (by decide) hc))).mono (by omega)
  · rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 0

namespace Internal
theorem cf_realizeWinnerPnl {dD mD fD pp r : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hSp : StackRoom s 8)
    (h : Program.realizeWinnerPnl dD mD fD pp s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.realizeWinnerPnl at h
  rcases ite_sol_cases h with h0 | h1
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have h1 := bind_loadU64_ok h1; have h1 := bind_loadU64_ok h1; have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with hEsc | hNorm
    · rw [pure_ok_iff] at hEsc; rcases hEsc with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · rcases ite_sol_cases hNorm with hFull | hFront
      · rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, a, h1, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, b, h2, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, c, h3, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, d, h4, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, e, h5, hR⟩
        rw [pure_ok_iff] at hR; rcases hR with ⟨_, rfl⟩
        exact (((((CallerFramePres.of_subU64At hm (by decide) h1).trans (CallerFramePres.of_subU64At hd (by decide) h2)).trans
          (CallerFramePres.of_addU64At hf (by decide) h3)).trans (CallerFramePres.of_addU64At hd (by decide) h4)).trans
          (CallerFramePres.of_subU64At hm (by decide) h5)).mono (by omega)
      · have hFront := bind_loadU16_ok hFront
        rcases ite_sol_cases hFront with hFr | hPend
        · have hFr := bind_loadU64_ok hFr; have hFr := bind_loadU64_ok hFr
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFr with ⟨nav, _, hFr⟩
          rcases do_if_val_jp_ok hFr with ⟨capIns, s1, hCap, hRF⟩
          have c1 : CallerFramePres 8 s s1 := by
            rcases ite_sol_cases hCap with hP | hMd
            · rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst s1; exact CallerFramePres.refl s 8
            · exact cf_mulDiv64 hSp hMd
          exact (c1.trans (cf_realizeFrontedPnl hd hm hf hRF)).mono (by omega)
        · rw [pure_ok_iff] at hPend; rcases hPend with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
end Internal

private theorem cf_creditMarketFromLoser {dD mD capDeb : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD)
    (h : Program.creditMarketFromLoser dD mD capDeb s = .ok () s') : CallerFramePres 0 s s' := by
  unfold Program.creditMarketFromLoser at h
  have h := bind_loadU64_ok h
  have h1 : ∃ s1, CallerFramePres 0 s s1 ∧
      (if capDeb - (if capDeb < s.readU64 (mD + MktOff.insFronted) then capDeb else s.readU64 (mD + MktOff.insFronted)) > 0 then
        Program.addU64At mD MktOff.realizedPool (capDeb - (if capDeb < s.readU64 (mD + MktOff.insFronted) then capDeb else s.readU64 (mD + MktOff.insFronted))) >>= fun _ =>
        Program.addU64At dD DexOff.totalResidual (capDeb - (if capDeb < s.readU64 (mD + MktOff.insFronted) then capDeb else s.readU64 (mD + MktOff.insFronted)))
      else pure ()) s1 = .ok () s' := by
    rcases ite_sol_cases h with hR | hN
    · rw [bind_ok_iff] at hR; rcases hR with ⟨_, sa, ha, hR⟩
      rw [bind_ok_iff] at hR; rcases hR with ⟨_, sb, hb, hR⟩
      rw [bind_ok_iff] at hR; rcases hR with ⟨_, sc, hc, hR⟩
      have hR := bind_loadU64_ok hR
      rw [bind_ok_iff] at hR; rcases hR with ⟨_, sd, hd', ht⟩
      exact ⟨sd, (((CallerFramePres.of_subU64At hm (by decide) ha).trans (CallerFramePres.of_addU64At hm (by decide) hb)).trans
        (CallerFramePres.of_addU64At hd (by decide) hc)).trans (CallerFramePres.of_storeU64 hm (by decide) hd'), ht⟩
    · exact ⟨s, CallerFramePres.refl s 0, hN⟩
  rcases h1 with ⟨s1, c1, h⟩
  have c2 : CallerFramePres 0 s1 s' := by
    rcases ite_sol_cases h with hT | hZ
    · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, ha, hb⟩
      exact (CallerFramePres.of_addU64At hm (by decide) ha).trans (CallerFramePres.of_addU64At hd (by decide) hb)
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s1 0
  exact (c1.trans c2).mono (by omega)

private theorem cf_settleFirewallLoss {dD mD fD lp pp loss : UInt64} {ab : Bool} {r : UInt64 × UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hl : SpanValid lp PflOff.legStride)
    (h : Program.settleFirewallLoss dD mD fD lp pp loss ab s = .ok r s') : CallerFramePres 0 s s' := by
  unfold Program.settleFirewallLoss at h
  rcases cf_if_unit_jp h with ⟨s1, h1, h⟩
  have c1 : CallerFramePres 0 s s1 := by
    rcases h1 with h1 | rfl
    · exact CallerFramePres.of_subU64At hm (by decide) h1
    · exact CallerFramePres.refl _ 0
  have h := bind_loadU64_ok h
  rcases cf_if_unit_jp h with ⟨s2, h2, h⟩
  have c2 : CallerFramePres 0 s1 s2 := by
    rcases h2 with h2 | rfl
    · exact CallerFramePres.of_storeU64 hf (by decide) h2
    · exact CallerFramePres.refl _ 0
  have h := bind_loadU64_ok h
  rcases cf_if_unit2_jp h with ⟨s3, h3, h⟩
  have c3 : CallerFramePres 0 s2 s3 := by
    rcases h3 with ⟨sa, ha, hb⟩ | rfl
    · exact (CallerFramePres.of_storeU64 hl (by decide) ha).trans (CallerFramePres.of_subU64At hf (by decide) hb)
    · exact CallerFramePres.refl _ 0
  rw [bind_ok_iff] at h; rcases h with ⟨sf, s4, hWo, h⟩
  have c4 : CallerFramePres 0 s3 s4 := by
    unfold Program.writeOffShortfall at hWo
    rcases ite_sol_cases hWo with h0 | hNz
    · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact CallerFramePres.refl _ 0
    · rcases ite_sol_cases hNz with hFail | hW
      · unfold SolanaM.fail at hFail; cases hFail
      · have hW := bind_loadU64_ok hW
        rcases ite_sol_cases hW with hC | hZ
        · rw [bind_ok_iff] at hC; rcases hC with ⟨_, sa, ha, hC⟩
          rw [bind_ok_iff] at hC; rcases hC with ⟨_, sb, hb, hC⟩
          have hC := bind_loadU64_ok hC
          rw [bind_ok_iff] at hC; rcases hC with ⟨_, sc, hc, hC⟩
          rw [bind_ok_iff] at hC; rcases hC with ⟨_, sd, hCr, hr⟩
          rw [pure_ok_iff] at hr; rcases hr with ⟨_, rfl⟩
          exact (((CallerFramePres.of_subU64At hm (by decide) ha).trans (CallerFramePres.of_subU64At hd (by decide) hb)).trans
            (CallerFramePres.of_storeU64 hm (by decide) hc)).trans (cf_creditMarketFromLoser hd hm hCr)
        · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact CallerFramePres.refl _ 0
  have c5 : CallerFramePres 0 s4 s' := by
    rcases ite_sol_cases h with hP | hZ
    · rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa, ha, hP⟩
      rw [bind_ok_iff] at hP; rcases hP with ⟨_, sb, hCr, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
      exact (CallerFramePres.of_subU64At hd (by decide) ha).trans (cf_creditMarketFromLoser hd hm hCr)
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact CallerFramePres.refl _ 0
  exact ((((c1.trans c2).trans c3).trans c4).trans c5).mono (by omega)

namespace Internal
theorem cf_settleAndRefreshLeg {dD mD fD slot cur sf : UInt64} {ab : Bool} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hIdx : slot.toNat < 8)
    (hSp : StackRoom s 56) (h : Program.settleAndRefreshLeg dD mD fD slot cur ab s = .ok sf s') :
    CallerFramePres 56 s s' := by
  have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.settleAndRefreshLeg at h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have hTail : ∀ (pp sf0 : UInt64) (st : SvmState), StackRoom st 48 →
      (do let posPnl ← Program.realizeWinnerPnl dD mD fD pp
          storeU64 (Program.legPtrAt fD slot) LegOff.posPnl posPnl
          Program.syncLegMargins mD fD slot cur
          return sf0) st = .ok sf s' → CallerFramePres 48 st s' := fun pp sf0 st hsp ht => by
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s2, hRel, ht⟩
    have c2 := cf_realizeWinnerPnl hd hm hf (hsp.mono (by omega)) hRel
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s3, hSt, ht⟩
    have c3 := CallerFramePres.of_storeU64 hLpV (by decide) hSt
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s4, hSy, hRet⟩
    have c4 := cf_syncLegMargins hf hIdx (c3.1.room_after (need := 40) (c2.1.room_after (need := 40) hsp)) hSy
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
    exact ((c2.trans c3).trans c4).mono (by omega)
  dsimp only at h
  rcases ite_sol_cases h with hAct | hNo
  · have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
    have hAfterK : ∀ (pp sf0 : UInt64) (st : SvmState), StackRoom st 48 →
        (do storeU64 (Program.legPtrAt fD slot) LegOff.entryK
              (s.readU64 (mD + if s.readU8 (Program.legPtrAt fD slot + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            let posPnl ← Program.realizeWinnerPnl dD mD fD pp
            storeU64 (Program.legPtrAt fD slot) LegOff.posPnl posPnl
            Program.syncLegMargins mD fD slot cur
            return sf0) st = .ok sf s' → CallerFramePres 48 st s' := fun pp sf0 st hsp hk => by
      rw [bind_ok_iff] at hk; rcases hk with ⟨_, sb, hSt, hk⟩
      have cb := CallerFramePres.of_storeU64 hLpV (by decide) hSt
      exact (cb.trans (hTail pp sf0 sb (cb.1.room_after (need := 48) hsp) hk)).mono (by omega)
    rcases ite_sol_cases hAct with hG | hL
    · rw [bind_ok_iff] at hG; rcases hG with ⟨_, sb, hMd, hCr⟩
      have cb := cf_mulDiv64Sat (hSp.mono (by omega)) hMd
      rw [bind_ok_iff] at hCr; rcases hCr with ⟨pp', sc, hCs, hK⟩
      unfold Program.creditSatGain at hCs
      have hCs := bind_loadU64_ok hCs
      rw [bind_ok_iff] at hCs; rcases hCs with ⟨_, sd, hSt, hR2⟩
      rw [pure_ok_iff] at hR2; rcases hR2 with ⟨_, hsc⟩; subst sc
      have c1 := cb.trans (CallerFramePres.of_storeU64 hm (by decide) hSt)
      exact (c1.trans (hAfterK pp' 0 sd (c1.1.room_after (need := 48) hSp) hK)).mono (by omega)
    · rcases ite_sol_cases hL with hLoss | hEq
      · rw [bind_ok_iff] at hLoss; rcases hLoss with ⟨_, sb, hMd, hLoss⟩
        have cb := cf_mulDiv64CeilSat (hSp.mono (by omega)) hMd
        rw [bind_ok_iff] at hLoss; rcases hLoss with ⟨⟨pp', sf'⟩, sc, hFl, hLoss⟩
        have cc := cf_settleFirewallLoss hd hm hf hLpV hFl
        rcases ite_sol_cases hLoss with hW | hP
        · have hW := bind_loadU8_ok hW
          rcases ite_sol_cases hW with hWD | hNoWD
          · rw [bind_ok_iff] at hWD; rcases hWD with ⟨_, sd1, hSt1, hK⟩
            have c1 := (cb.trans cc).trans (CallerFramePres.of_storeU8 hm (by decide) hSt1)
            exact (c1.trans (hAfterK pp' sf' sd1 (c1.1.room_after (need := 48) hSp) hK)).mono (by omega)
          · have c1 := cb.trans cc
            exact (c1.trans (hAfterK pp' sf' sc (c1.1.room_after (need := 48) hSp) hNoWD)).mono (by omega)
        · have c1 := cb.trans cc
          exact (c1.trans (hAfterK pp' sf' sc (c1.1.room_after (need := 48) hSp) hP)).mono (by omega)
      · exact (hAfterK _ 0 s (hSp.mono (by omega)) hEq).mono (by omega)
  · exact (hTail _ 0 s (hSp.mono (by omega)) hNo).mono (by omega)
end Internal

namespace Internal
theorem cf_findOrAllocLegSlot {fD mKey mid slot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (h : Program.findOrAllocLegSlot fD mKey mid s = .ok slot s') :
    CallerFramePres 0 s s' ∧ slot.toNat < 8 := by
  have ⟨hSlot, hSpEq, hMem⟩ := findOrAllocLegSlot_spec fD mKey mid slot s s' hf h
  exact ⟨CallerFramePres.of_accWrite hSpEq hMem (fun x h2 =>
    Nat.le_trans hf.1 (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hSlot h2)).1), hSlot⟩
end Internal

private theorem cf_freeLegIfEmpty {fD slot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (hIdx : slot.toNat < 8) (h : Program.freeLegIfEmpty fD slot s = .ok () s') :
    CallerFramePres 0 s s' := by
  have ⟨hMem, hSpEq, _, _⟩ := kernel_freeLegIfEmpty_spec fD slot s s' hf hIdx h
  exact CallerFramePres.of_accWrite hSpEq hMem (fun x h2 =>
    Nat.le_trans hf.1 (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2)).1)

private theorem cf_sideCapAndRedU64 {oiS rMktS rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Program.sideCapAndRedU64 oiS rMktS rLeg qty s = .ok red s') :
    CallerFramePres 16 s s' := by
  unfold Program.sideCapAndRedU64 at h
  have ⟨_, h⟩ := bind_require_ok h
  have hC1 : ∃ cap s1, CallerFramePres 8 s s1 ∧
      (do SolanaM.require (decide (qty ≤ cap)) PErr.invalidParams
          let red0 ← Program.proportionalRawRedU64 qty rLeg rMktS oiS
          let red := if (qty == cap) = true then rLeg else red0
          SolanaM.require (decide (red > 0) && decide (rLeg ≥ red) && decide (rMktS ≥ red)) PErr.invalidParams
          pure red) s1 = .ok red s' := by
    rcases ite_sol_cases h with hEq | hNe
    · rw [bind_ok_iff] at hEq; rcases hEq with ⟨cap, s1, hP, hRest⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst s1
      exact ⟨cap, s, CallerFramePres.refl s 8, hRest⟩
    · rw [bind_ok_iff] at hNe; rcases hNe with ⟨q, s1a, hMd, hNe⟩
      rw [bind_ok_iff] at hNe; rcases hNe with ⟨cap, s1, hP, hRest⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst s1
      exact ⟨cap, s1a, cf_mulDiv64 (hSp.mono (by omega)) hMd, hRest⟩
  rcases hC1 with ⟨cap, s1, c1, h⟩
  have ⟨_, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨red0, s2, hRed, h⟩
  have c2 := cf_proportionalRawRedU64 (c1.1.room_after (need := 8) (hSp.mono (by omega))) hRed
  have ⟨_, hRet⟩ := bind_require_ok h
  rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
  exact (c1.trans c2).mono (by omega)

private theorem cf_creditLegRaw {mD fD slot : UInt64} {targetSide : UInt8} {rawAdd cur : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hIdx : slot.toNat < 8)
    (hSp : StackRoom s 40) (h : Program.creditLegRaw mD fD slot targetSide rawAdd cur s = .ok () s') :
    CallerFramePres 40 s s' := by
  have hLp := legPtrAt_spanValid hf hIdx
  unfold Program.creditLegRaw at h
  have h := bind_loadU8_ok h
  have hInit : ∀ (rest : SolanaM Unit),
      (if (s.readU8 (Program.legPtrAt fD slot + LegOff.side) == SIDE_FLAT) = true then do
        storeU8 (Program.legPtrAt fD slot) LegOff.side targetSide
        let __do_lift ← loadU64 mD (if (targetSide == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)
        storeU64 (Program.legPtrAt fD slot) LegOff.entryK __do_lift
        Program.addU64At mD MktOff.activeLegs 1
        rest
      else rest) s = .ok () s' → ∃ s1, CallerFramePres 0 s s1 ∧ rest s1 = .ok () s' := fun rest hI => by
    rcases ite_sol_cases hI with hT | hF
    · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, w1, hT⟩
      have hT := bind_loadU64_ok hT
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, sb, w2, hT⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, s1, w3, hRest⟩
      exact ⟨s1, ((CallerFramePres.of_storeU8 hLp (by decide) w1).trans
        (CallerFramePres.of_storeU64 hLp (by decide) w2)).trans
        (CallerFramePres.of_addU64At hm (by decide) w3), hRest⟩
    · exact ⟨s, CallerFramePres.refl s 0, hF⟩
  rcases hInit _ h with ⟨s1, c1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, wAdd, hSy⟩
  have c2 := c1.trans (CallerFramePres.of_addU64At hLp (by decide) wAdd)
  exact (c2.trans (cf_syncLegMargins hf hIdx (c2.1.room_after (need := 40) hSp) hSy)).mono (by omega)

private theorem cf_debitLegRaw {mD fD slot rawSub cur : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hIdx : slot.toNat < 8)
    (hSp : StackRoom s 40) (h : Program.debitLegRaw mD fD slot rawSub cur s = .ok () s') :
    CallerFramePres 40 s s' := by
  have hLp := legPtrAt_spanValid hf hIdx
  unfold Program.debitLegRaw at h
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, w1, h⟩
  have c1 := CallerFramePres.of_storeU64 hLp (by decide) w1
  rcases cf_if_unit2_jp h with ⟨s2, hClr, hSy⟩
  have c2 : CallerFramePres 0 s1 s2 := by
    rcases hClr with ⟨sa, wa, wb⟩ | rfl
    · exact (CallerFramePres.of_storeU8 hLp (by decide) wa).trans (CallerFramePres.of_subU64At hm (by decide) wb)
    · exact CallerFramePres.refl _ 0
  have c12 := c1.trans c2
  exact (c12.trans (cf_syncLegMargins hf hIdx (c12.1.room_after (need := 40) hSp) hSy)).mono (by omega)

namespace Internal
theorem cf_bilateralReduceCore {mD fLD fSD slotL slotS qty redL redS cur : UInt64}
    {reqPos : Bool} {s s' : SvmState}
    (hm : MktPtrValid mD) (hfL : PflPtrValid fLD) (hfS : PflPtrValid fSD)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hSp : StackRoom s 112)
    (h : Program.bilateralReduceCore mD fLD fSD slotL slotS qty redL redS cur reqPos s = .ok () s') :
    CallerFramePres 112 s s' := by
  unfold Program.bilateralReduceCore at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have ⟨_, h⟩ := bind_require_ok h; have ⟨_, h⟩ := bind_require_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨adlL', s1, hDL, h⟩
  have c1 := cf_deriveAdlU64 (hSp.mono (by omega)) hDL
  have hSp1 : StackRoom s1 104 := c1.1.room_after (need := 104) hSp
  rw [bind_ok_iff] at h; rcases h with ⟨adlS', s2, hDS, h⟩
  have c2 := cf_deriveAdlU64 (hSp1.mono (by omega)) hDS
  have hSp2 : StackRoom s2 96 := c2.1.room_after (need := 96) hSp1
  have hOptEff : ∀ (rest : SolanaM Unit),
      (if reqPos = true then do
        if s.readU64 (Program.legPtrAt fLD slotL + LegOff.rawBasis) - redL > 0 then do
          let __do_lift ← Math.mulDiv64 (s.readU64 (Program.legPtrAt fLD slotL + LegOff.rawBasis) - redL) adlL' ADL_ONE
          SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
        else pure ()
        if s.readU64 (Program.legPtrAt fSD slotS + LegOff.rawBasis) - redS > 0 then do
          let __do_lift ← Math.mulDiv64 (s.readU64 (Program.legPtrAt fSD slotS + LegOff.rawBasis) - redS) adlS' ADL_ONE
          SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
        else pure ()
        rest
      else rest) s2 = .ok () s' → ∃ s4, CallerFramePres 16 s2 s4 ∧ rest s4 = .ok () s' := fun rest hE => by
    rcases ite_sol_cases hE with hReq | hNoReq
    · have hEL : ∀ (r2 : SolanaM Unit),
          (if s.readU64 (Program.legPtrAt fLD slotL + LegOff.rawBasis) - redL > 0 then do
            let __do_lift ← Math.mulDiv64 (s.readU64 (Program.legPtrAt fLD slotL + LegOff.rawBasis) - redL) adlL' ADL_ONE
            SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
            r2
          else r2) s2 = .ok () s' → ∃ s3, CallerFramePres 8 s2 s3 ∧ r2 s3 = .ok () s' := fun r2 h1 => by
        rcases ite_sol_cases h1 with hP | hZ
        · rw [bind_ok_iff] at hP; rcases hP with ⟨_, s3, hMd, hP⟩
          have ⟨_, hR⟩ := bind_require_ok hP
          exact ⟨s3, cf_mulDiv64 (hSp2.mono (by omega)) hMd, hR⟩
        · exact ⟨s2, CallerFramePres.refl s2 8, hZ⟩
      rcases hEL _ hReq with ⟨s3, c3, hReq⟩
      have hSp3 : StackRoom s3 88 := c3.1.room_after (need := 88) hSp2
      rcases ite_sol_cases hReq with hP | hZ
      · rw [bind_ok_iff] at hP; rcases hP with ⟨_, s4, hMd, hP⟩
        have ⟨_, hR⟩ := bind_require_ok hP
        exact ⟨s4, (c3.trans (cf_mulDiv64 (hSp3.mono (by omega)) hMd)).mono (by omega), hR⟩
      · exact ⟨s3, c3.mono (by omega), hZ⟩
    · exact ⟨s2, CallerFramePres.refl s2 16, hNoReq⟩
  rcases hOptEff _ h with ⟨s4, c4, h⟩
  have hSp4 : StackRoom s4 80 := c4.1.room_after (need := 80) hSp2
  rw [bind_ok_iff] at h; rcases h with ⟨_, st1, w1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, st2, w2, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, st3, w3, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, st4, w4, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, st5, w5, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s5, w6, h⟩
  have c5 : CallerFramePres 0 s4 s5 :=
    (((((CallerFramePres.of_storeU64 hm (by decide) w1).trans
      (CallerFramePres.of_storeU64 hm (by decide) w2)).trans
      (CallerFramePres.of_storeU64 hm (by decide) w3)).trans
      (CallerFramePres.of_storeU64 hm (by decide) w4)).trans
      (CallerFramePres.of_storeU64 hm (by decide) w5)).trans
      (CallerFramePres.of_storeU64 hm (by decide) w6)
  rw [bind_ok_iff] at h; rcases h with ⟨_, s6, hDebL, hDebS⟩
  have c6 := cf_debitLegRaw hm hfL hIdxL (c5.1.room_after (need := 80) hSp4 |>.mono (by omega)) hDebL
  have hSp6 : StackRoom s6 40 := c6.1.room_after (need := 40) (c5.1.room_after (need := 80) hSp4)
  have c7 := cf_debitLegRaw hm hfS hIdxS hSp6 hDebS
  exact ((((((c1.trans c2).trans c4).trans c5).trans c6).trans c7).mono (by omega))
end Internal

theorem cf_tradeCore {dData mData fLData fSData argsPtr : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    CallerFramePres (tradeCoreStackNeed (s.readU8 (argsPtr + 8))) s s' := by
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have hNeedGe41 : 41 ≤ tradeCoreStackNeed (s.readU8 (argsPtr + 8)) := by
    unfold tradeCoreStackNeed; split <;> omega
  have cClk := cf_getClockSlot (hSp.mono hNeedGe41) hClk
  have hSpClkRaw : StackRoom sClk (tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) :=
    cClk.1.room_after (need := tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) (hSp.mono (by omega))
  have hok := bind_loadU64_ok hok
  by_cases hMode0B : (s.readU8 (argsPtr + 8) == 0) = true
  · -- Mode 0
    have hMode0Eq : s.readU8 (argsPtr + 8) = 0 := beq_iff_eq.mp hMode0B
    have hNeedEq : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 736 := by
      unfold tradeCoreStackNeed; rw [hMode0Eq]; rfl
    have hSpClk : StackRoom sClk 696 := by rw [hNeedEq] at hSpClkRaw; exact hSpClkRaw
    have hM0 := hok; simp only [hMode0B, ↓reduceIte] at hM0
    have ⟨_, hM0⟩ := bind_require_ok hM0
    rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hM0 with ⟨_, _, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨slotL, s1, hFL, hM0⟩
    have ⟨c1, hIdxL⟩ := cf_findOrAllocLegSlot hfL hFL
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨slotS, s2, hFS, hM0⟩
    have ⟨c2, hIdxS⟩ := cf_findOrAllocLegSlot hfS hFS
    have c02 := c1.trans c2
    have hSp2 : StackRoom s2 696 := c02.1.room_after (need := 696) hSpClk
    have hM0 := bind_loadU8_ok hM0; have hM0 := bind_loadU8_ok hM0
    have ⟨_, hM0⟩ := bind_require_ok hM0; have ⟨_, hM0⟩ := bind_require_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s3, hSetL, hM0⟩
    have c3 := cf_settleAndRefreshLeg hd hm hfL hIdxL (hSp2.mono (by omega)) hSetL
    have hSp3 : StackRoom s3 640 := c3.1.room_after (need := 640) hSp2
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s4, hSetS, hM0⟩
    have c4 := cf_settleAndRefreshLeg hd hm hfS hIdxS (hSp3.mono (by omega)) hSetS
    have hSp4 : StackRoom s4 584 := c4.1.room_after (need := 584) hSp3
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s5, hSpr, hM0⟩
    have c5 := cf_applyExecSpread hfL hfS (hSp4.mono (by omega)) hSpr
    have hSp5 : StackRoom s5 568 := c5.1.room_after (need := 568) hSp4
    have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨oiL', _, hM0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨oiS', _, hM0⟩
    have ⟨_, hM0⟩ := bind_require_ok hM0; have hM0 := bind_loadU64_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s6, hON, hM0⟩
    have c6 := cf_mulDiv64Ceil (hSp5.mono (by omega)) hON
    have ⟨_, hM0⟩ := bind_require_ok hM0
    have hSp6 : StackRoom s6 560 := c6.1.room_after (need := 560) hSp5
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨rawAddL, s7, hRAL, hM0⟩
    have c7 := cf_postAdlRawAddU64 (hSp6.mono (by omega)) hRAL
    have hSp7 : StackRoom s7 552 := c7.1.room_after (need := 552) hSp6
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨rawAddS, s8, hRAS, hM0⟩
    have c8 := cf_postAdlRawAddU64 (hSp7.mono (by omega)) hRAS
    have hSp8 : StackRoom s8 544 := c8.1.room_after (need := 544) hSp7
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨rL', _, hM0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨rS', _, hM0⟩
    have ⟨_, hM0⟩ := bind_require_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨adlL', s8a, hDL, hM0⟩
    have cDL := cf_deriveAdlU64 (hSp8.mono (by omega)) hDL
    have hSp8a : StackRoom s8a 536 := cDL.1.room_after (need := 536) hSp8
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨adlS', s8b, hDS, hM0⟩
    have cDS := cf_deriveAdlU64 (hSp8a.mono (by omega)) hDS
    have hSp8b : StackRoom s8b 528 := cDS.1.room_after (need := 528) hSp8a
    have hM0 := bind_loadU64_ok hM0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨_, _, hM0⟩
    have hM0 := bind_loadU64_ok hM0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨_, _, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s8c, hEL, hM0⟩
    have cEL := cf_mulDiv64 (hSp8b.mono (by omega)) hEL
    have hSp8c : StackRoom s8c 520 := cEL.1.room_after (need := 520) hSp8b
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s8d, hES, hM0⟩
    have cES := cf_mulDiv64 (hSp8c.mono (by omega)) hES
    have hSp8d : StackRoom s8d 512 := cES.1.room_after (need := 512) hSp8c
    have ⟨_, hM0⟩ := bind_require_ok hM0
    have hM0 := bind_loadU64_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨fee, s9, hFee, hM0⟩
    have c9 := cf_computeMarginReq (hSp8d.mono (by omega)) hFee
    have hSp9 : StackRoom s9 496 := c9.1.room_after (need := 496) hSp8d
    have hFeeBlk : ∀ (rest : SolanaM Unit),
        (if fee > 0 then do
          let cL ← loadU64 fLData PflOff.capital
          let cS ← loadU64 fSData PflOff.capital
          SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
          storeU64 fLData PflOff.capital (cL - fee)
          storeU64 fSData PflOff.capital (cS - fee)
          let __do_lift ← checkedAdd64 fee fee
          Program.creditTradeFee dData mData __do_lift
          rest
        else rest) s9 = .ok () s' → ∃ s10, CallerFramePres 24 s9 s10 ∧ rest s10 = .ok () s' := fun rest hF => by
      rcases ite_sol_cases hF with hPos | hZero
      · have hPos := bind_loadU64_ok hPos; have hPos := bind_loadU64_ok hPos; have ⟨_, hPos⟩ := bind_require_ok hPos
        rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, wa, hPos⟩
        rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sb, wb, hPos⟩
        rcases bind_pureM_ok (PureM.checkedAdd64 fee fee) hPos with ⟨_, _, hPos⟩
        rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s10, hc, hRest⟩
        have cA := ((CallerFramePres.of_storeU64 hfL (by decide) wa).trans
          (CallerFramePres.of_storeU64 hfS (by decide) wb)).trans (cf_creditTradeFee hd hm hc)
        exact ⟨s10, cA.mono (by omega), hRest⟩
      · exact ⟨s9, CallerFramePres.refl s9 24, hZero⟩
    rcases hFeeBlk _ hM0 with ⟨s10, c10, hM0⟩
    have hSp10 : StackRoom s10 472 := c10.1.room_after (need := 472) hSp9
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st1, w1, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st2, w2, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st3, w3, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st4, w4, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, st5, w5, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11, w6, hM0⟩
    have c11 : CallerFramePres 0 s10 s11 :=
      (((((CallerFramePres.of_storeU64 hm (by decide) w1).trans
        (CallerFramePres.of_storeU64 hm (by decide) w2)).trans
        (CallerFramePres.of_storeU64 hm (by decide) w3)).trans
        (CallerFramePres.of_storeU64 hm (by decide) w4)).trans
        (CallerFramePres.of_storeU64 hm (by decide) w5)).trans
        (CallerFramePres.of_storeU64 hm (by decide) w6)
    have hSp11 : StackRoom s11 472 := c11.1.room_after (need := 472) hSp10
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s12, hCrL, hM0⟩
    have c12 := cf_creditLegRaw hm hfL hIdxL (hSp11.mono (by omega)) hCrL
    have hSp12 : StackRoom s12 432 := c12.1.room_after (need := 432) hSp11
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s13, hCrS, hM0⟩
    have c13 := cf_creditLegRaw hm hfS hIdxS (hSp12.mono (by omega)) hCrS
    have hSp13 : StackRoom s13 392 := c13.1.room_after (need := 392) hSp12
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s14, hImL, hImS⟩
    have c14 := cf_requirePortfolioIm (hSp13.mono (by omega)) hImL
    have hSp14 : StackRoom s14 200 := c14.1.room_after (need := 200) hSp13
    have c15 := cf_requirePortfolioIm (hSp14.mono (by omega)) hImS
    exact (cClk.trans ((((((((((((((((((c02.trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans cDL).trans cDS).trans cEL).trans cES).trans c9).trans c10).trans c11).trans c12).trans c13).trans c14).trans c15))).mono (by rw [hNeedEq]; omega)
  · have hModeNe0 : s.readU8 (argsPtr + 8) ≠ 0 := fun h => hMode0B (beq_iff_eq.mpr h)
    have hNeedEq : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 704 := by
      unfold tradeCoreStackNeed; simp [hModeNe0]
    have hSpClk : StackRoom sClk 664 := by rw [hNeedEq] at hSpClkRaw; exact hSpClkRaw
    have hNot0 := hok; simp only [hMode0B, Bool.false_eq_true, ↓reduceIte] at hNot0
    rcases ite_sol_cases hNot0 with hM1 | hNot01
    · -- Mode 1
      have ⟨_, hM1⟩ := bind_require_ok hM1
      rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hM1 with ⟨slotL, _, hM1⟩
      rcases bind_pureM_ok (findLegLoop_pure fSData _ 0) hM1 with ⟨slotS, _, hM1⟩
      have ⟨hSl, hM1⟩ := bind_require_ok hM1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSl
      have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSl.1
      have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSl.2
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hM1 with ⟨_, _, hM1⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hM1 with ⟨_, _, hM1⟩
      have hM1 := bind_loadU8_ok hM1; have hM1 := bind_loadU8_ok hM1; have ⟨_, hM1⟩ := bind_require_ok hM1
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s1, hSetL, hM1⟩
      have c1 := cf_settleAndRefreshLeg hd hm hfL hIdxL (hSpClk.mono (by omega)) hSetL
      have hSp1 : StackRoom s1 608 := c1.1.room_after (need := 608) hSpClk
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s2, hSetS, hM1⟩
      have c2 := cf_settleAndRefreshLeg hd hm hfS hIdxS (hSp1.mono (by omega)) hSetS
      have hSp2 : StackRoom s2 552 := c2.1.room_after (need := 552) hSp1
      have hM1 := bind_loadU64_ok hM1; have hM1 := bind_loadU64_ok hM1; have hM1 := bind_loadU64_ok hM1; have hM1 := bind_loadU64_ok hM1; have hM1 := bind_loadU64_ok hM1; have hM1 := bind_loadU64_ok hM1
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨redL, s3, hSCL, hM1⟩
      have c3 := cf_sideCapAndRedU64 (hSp2.mono (by omega)) hSCL
      have hSp3 : StackRoom s3 536 := c3.1.room_after (need := 536) hSp2
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨redS, s4, hSCS, hM1⟩
      have c4 := cf_sideCapAndRedU64 (hSp3.mono (by omega)) hSCS
      have hSp4 : StackRoom s4 520 := c4.1.room_after (need := 520) hSp3
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s5, hBR, hM1⟩
      have c5 := cf_bilateralReduceCore hm hfL hfS hIdxL hIdxS (hSp4.mono (by omega)) hBR
      have hSp5 : StackRoom s5 408 := c5.1.room_after (need := 408) hSp4
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s6, hSpr, hM1⟩
      have c6 := cf_applyExecSpread hfS hfL (hSp5.mono (by omega)) hSpr
      have hSp6 : StackRoom s6 392 := c6.1.room_after (need := 392) hSp5
      have hM1 := bind_loadU64_ok hM1
      have hOptIm : ∀ (rest : SolanaM Unit),
          (if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != s6.readU64 (mData + MktOff.markPrice)) = true then
            if s.readU64 (argsPtr + 24) > s6.readU64 (mData + MktOff.markPrice) then
              Program.requirePortfolioIm fSData (s.readU64 (argsPtr + 32)) curSlot >>= fun _ => rest
            else
              Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot >>= fun _ => rest
          else rest) s6 = .ok () s' → ∃ s7, CallerFramePres 192 s6 s7 ∧ rest s7 = .ok () s' := fun rest hStep => by
        rcases ite_sol_cases hStep with hIm | hSkip
        · rcases ite_sol_cases hIm with hImS | hImL
          · rw [bind_ok_iff] at hImS; rcases hImS with ⟨_, s7, hI, hRest⟩
            exact ⟨s7, cf_requirePortfolioIm (hSp6.mono (by omega)) hI, hRest⟩
          · rw [bind_ok_iff] at hImL; rcases hImL with ⟨_, s7, hI, hRest⟩
            exact ⟨s7, cf_requirePortfolioIm (hSp6.mono (by omega)) hI, hRest⟩
        · exact ⟨s6, CallerFramePres.refl s6 192, hSkip⟩
      rcases hOptIm _ hM1 with ⟨s7, c7, hM1⟩
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s8, hFrL, hFrS⟩
      have c8 := cf_freeLegIfEmpty hfL hIdxL hFrL
      have c9 := cf_freeLegIfEmpty hfS hIdxS hFrS
      exact (cClk.trans (((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9))).mono (by rw [hNeedEq]; omega)
    · rcases ite_sol_cases hNot01 with hM23 | hFail
      · -- Mode 2 / 3
        have ⟨_, hM23⟩ := bind_require_ok hM23
        have hM23' : (do
            let oiSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)
            let rMktSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
            SolanaM.require (decide (oiSide > 0) && decide (s.readU64 (argsPtr + 16) ≤ oiSide)) PErr.invalidParams
            let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
            SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
            Program.requireKeyEq (s.readU64 (argsPtr + 0)) (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
            let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
            SolanaM.require (__do_lift == if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let slotBuy ← Program.findOrAllocLegSlot fSData (s.readU64 (argsPtr + 0)) (sClk.readU64 (mData + MktOff.marketId))
            let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
            SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
            let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
            let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
            let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell (s.readU64 (argsPtr + 16))
            let rSell' := rSell - rawXfer
            if rSell' > 0 then do
              let adlSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.adlLong else MktOff.adlShort)
              let __do_lift ← Math.mulDiv64 rSell' adlSide ADL_ONE
              SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
            else pure ()
            Program.debitLegRaw mData fLData slotSell rawXfer curSlot
            if (s.readU8 (argsPtr + 8) == 2) = true then Program.applyExecSpread mData fSData fLData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
            else Program.applyExecSpread mData fLData fSData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
            let markP ← loadU64 mData MktOff.markPrice
            let __do_lift ← loadU64 mData MktOff.tradeFeeBps
            let fee ← Program.computeMarginReq (s.readU64 (argsPtr + 16)) markP __do_lift
            if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
            else pure ()
            Program.creditLegRaw mData fSData slotBuy (if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
            Program.requirePortfolioIm fSData (s.readU64 (argsPtr + 32)) curSlot
            if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != markP) = true then
              if ((s.readU8 (argsPtr + 8) == 2 && decide (s.readU64 (argsPtr + 24) < markP)) ||
                  (s.readU8 (argsPtr + 8) == 3 && decide (s.readU64 (argsPtr + 24) > markP))) = true then
                Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot
              else pure ()
            else pure ()
            Program.freeLegIfEmpty fLData slotSell) sClk = .ok () s' := by
          rcases ite_sol_cases hM23 with hAct | hWd
          · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hAct with ⟨_, _, hT⟩; exact hT
          · exact hWd
        have hM23 := bind_loadU64_ok hM23'; have hM23 := bind_loadU64_ok hM23
        have ⟨_, hM23⟩ := bind_require_ok hM23
        rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hM23 with ⟨slotSell, _, hM23⟩
        have ⟨hSl, hM23⟩ := bind_require_ok hM23
        have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSl)
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hM23 with ⟨_, _, hM23⟩
        have hM23 := bind_loadU8_ok hM23; have ⟨_, hM23⟩ := bind_require_ok hM23
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨slotBuy, s1, hAlloc, hM23⟩
        have ⟨c1, hIdxBuy⟩ := cf_findOrAllocLegSlot hfS hAlloc
        have hSp1 : StackRoom s1 664 := c1.1.room_after (need := 664) hSpClk
        have hM23 := bind_loadU8_ok hM23; have ⟨_, hM23⟩ := bind_require_ok hM23
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s2, hSetL, hM23⟩
        have c2 := cf_settleAndRefreshLeg hd hm hfL hIdxSell (hSp1.mono (by omega)) hSetL
        have hSp2 : StackRoom s2 608 := c2.1.room_after (need := 608) hSp1
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s3, hSetS, hM23⟩
        have c3 := cf_settleAndRefreshLeg hd hm hfS hIdxBuy (hSp2.mono (by omega)) hSetS
        have hSp3 : StackRoom s3 552 := c3.1.room_after (need := 552) hSp2
        have hM23 := bind_loadU64_ok hM23
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨rawXfer, s4, hSC, hM23⟩
        have c4 := cf_sideCapAndRedU64 (hSp3.mono (by omega)) hSC
        have hSp4 : StackRoom s4 536 := c4.1.room_after (need := 536) hSp3
        have hOptEff : ∀ (rest : SolanaM Unit),
            (if s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer > 0 then do
              let adlSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.adlLong else MktOff.adlShort)
              let __do_lift ← Math.mulDiv64 (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer) adlSide ADL_ONE
              SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
              rest
            else rest) s4 = .ok () s' → ∃ s5, CallerFramePres 8 s4 s5 ∧ rest s5 = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with hPos | hZero
          · have hPos := bind_loadU64_ok hPos
            rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s5, hMd, hPos⟩
            have ⟨_, hRest⟩ := bind_require_ok hPos
            exact ⟨s5, cf_mulDiv64 (hSp4.mono (by omega)) hMd, hRest⟩
          · exact ⟨s4, CallerFramePres.refl s4 8, hZero⟩
        rcases hOptEff _ hM23 with ⟨s5, c5, hM23⟩
        have hSp5 : StackRoom s5 528 := c5.1.room_after (need := 528) hSp4
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s6, hDeb, hM23⟩
        have c6 := cf_debitLegRaw hm hfL hIdxSell (hSp5.mono (by omega)) hDeb
        have hSp6 : StackRoom s6 488 := c6.1.room_after (need := 488) hSp5
        have hOptSpr : ∀ (rest : SolanaM Unit),
            (if (s.readU8 (argsPtr + 8) == 2) = true then Program.applyExecSpread mData fSData fLData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) >>= fun _ => rest
             else Program.applyExecSpread mData fLData fSData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) >>= fun _ => rest) s6 = .ok () s' →
            ∃ s7, CallerFramePres 16 s6 s7 ∧ rest s7 = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with h2 | h3
          · rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s7, hSpr, hRest⟩
            exact ⟨s7, cf_applyExecSpread hfS hfL (hSp6.mono (by omega)) hSpr, hRest⟩
          · rw [bind_ok_iff] at h3; rcases h3 with ⟨_, s7, hSpr, hRest⟩
            exact ⟨s7, cf_applyExecSpread hfL hfS (hSp6.mono (by omega)) hSpr, hRest⟩
        rcases hOptSpr _ hM23 with ⟨s7, c7, hM23⟩
        have hSp7 : StackRoom s7 472 := c7.1.room_after (need := 472) hSp6
        have hM23 := bind_loadU64_ok hM23; have hM23 := bind_loadU64_ok hM23
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨fee, s8, hFee, hM23⟩
        have c8 := cf_computeMarginReq (hSp7.mono (by omega)) hFee
        have hSp8 : StackRoom s8 456 := c8.1.room_after (need := 456) hSp7
        have hOptFee : ∀ (rest : SolanaM Unit),
            (if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
              rest
            else rest) s8 = .ok () s' →
            ∃ s9, CallerFramePres 24 s8 s9 ∧ rest s9 = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with hP | hZ
          · have hP := bind_loadU64_ok hP; have ⟨_, hP⟩ := bind_require_ok hP
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa, wa, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, s9, hc, hRest⟩
            have cA := (CallerFramePres.of_storeU64 hfS (by decide) wa).trans (cf_creditTradeFee hd hm hc)
            exact ⟨s9, cA.mono (by omega), hRest⟩
          · exact ⟨s8, CallerFramePres.refl s8 24, hZ⟩
        rcases hOptFee _ hM23 with ⟨s9, c9, hM23⟩
        have hSp9 : StackRoom s9 432 := c9.1.room_after (need := 432) hSp8
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s10, hCrBuy, hM23⟩
        have c10 := cf_creditLegRaw hm hfS hIdxBuy (hSp9.mono (by omega)) hCrBuy
        have hSp10 : StackRoom s10 392 := c10.1.room_after (need := 392) hSp9
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s11, hImS, hM23⟩
        have c11 := cf_requirePortfolioIm (hSp10.mono (by omega)) hImS
        have hSp11 : StackRoom s11 200 := c11.1.room_after (need := 200) hSp10
        have hOptImL : ∀ (rest : SolanaM Unit),
            (if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != s7.readU64 (mData + MktOff.markPrice)) = true then
              if ((s.readU8 (argsPtr + 8) == 2 && decide (s.readU64 (argsPtr + 24) < s7.readU64 (mData + MktOff.markPrice))) ||
                  (s.readU8 (argsPtr + 8) == 3 && decide (s.readU64 (argsPtr + 24) > s7.readU64 (mData + MktOff.markPrice)))) = true then
                Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot >>= fun _ => rest
              else rest
            else rest) s11 = .ok () s' →
            ∃ s12, CallerFramePres 192 s11 s12 ∧ rest s12 = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with h1 | h0
          · rcases ite_sol_cases h1 with hI | h0'
            · rw [bind_ok_iff] at hI; rcases hI with ⟨_, s12, hImL, hRest⟩
              exact ⟨s12, cf_requirePortfolioIm (hSp11.mono (by omega)) hImL, hRest⟩
            · exact ⟨s11, CallerFramePres.refl s11 192, h0'⟩
          · exact ⟨s11, CallerFramePres.refl s11 192, h0⟩
        rcases hOptImL _ hM23 with ⟨s12, c12, hFrL⟩
        have c13 := cf_freeLegIfEmpty hfL hIdxSell hFrL
        exact (cClk.trans (((((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12).trans c13))).mono (by rw [hNeedEq]; omega)
      · unfold SolanaM.fail at hFail; cases hFail

theorem cf_tradeNettedCore {dData mData fBuyer fSeller argsPtr : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    CallerFramePres 2232 s s' := by
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have c1 := TradeCoreBoundsInternal.cf_legCloseCapU64 (hSp.mono (by omega)) hCB
  have hSp1 : StackRoom s1 2224 := c1.1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have c2 := TradeCoreBoundsInternal.cf_legCloseCapU64 (hSp1.mono (by omega)) hCS
  have hSp2 : StackRoom s2 2216 := c2.1.room_after (need := 2216) hSp1
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubNat : (s2.stackSp - 40).toNat = s2.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by have := hSp2.1; omega), h40]
  have hHi := STACK_MEM_HI.toNat_lt
  have hSubBound : (s2.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2.1; have := hSp2.2; omega
  -- Helper predicate: preserves `[s2.stackSp, STACK_MEM_HI)` (which contains `[s.stackSp, STACK_MEM_HI)`)
  let P (n : Nat) (st1 st2 : SvmState) : Prop :=
    StackStep st1 st2 n ∧ ∀ x : UInt64, s2.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → st2.mem x = st1.mem x
  have hPTrans : ∀ {n1 n2 : Nat} {a b c : SvmState}, P n1 a b → P n2 b c → P (n1 + n2) a c :=
    fun h1 h2 => ⟨h1.1.trans h2.1, fun x hx1 hx2 => (h2.2 x hx1 hx2).trans (h1.2 x hx1 hx2)⟩
  have hPMono : ∀ {n1 n2 : Nat} {a b : SvmState}, P n1 a b → n1 ≤ n2 → P n2 a b :=
    fun h hle => ⟨stackStep_mono h.1 hle, h.2⟩
  have hPOfCf : ∀ {n : Nat} {a b : SvmState}, a.stackSp.toNat ≤ s2.stackSp.toNat → CallerFramePres n a b → P n a b :=
    fun hle h => ⟨h.1, fun x hx1 hx2 => h.2 x (Nat.le_trans hle hx1) hx2⟩
  have hPW64 : ∀ {off v : UInt64} {a b : SvmState}, off.toNat + 8 ≤ 40 →
      storeU64 (s2.stackSp - 40) off v a = .ok () b → P 0 a b := by
    intro off v a b hfit hw; rw [storeU64_ok_iff] at hw; subst b
    have hAdd : (s2.stackSp - 40 + off).toNat = (s2.stackSp - 40).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine ⟨StackStep.refl a 0, fun x hx _ => mem_writeU64_outside_span a _ x v (by omega) fun hin => ?_⟩
    unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; have := hSp2.1; omega
  have hPW8 : ∀ {off : UInt64} {v : UInt8} {a b : SvmState}, off.toNat + 1 ≤ 40 →
      storeU8 (s2.stackSp - 40) off v a = .ok () b → P 0 a b := by
    intro off v a b hfit hw; rw [storeU8_ok_iff] at hw; subst b
    have hAdd : (s2.stackSp - 40 + off).toNat = (s2.stackSp - 40).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine ⟨StackStep.refl a 0, fun x hx _ => mem_writeU8_outside a _ x v fun hin => ?_⟩
    unfold inSpan at hin; have : (1 : UInt64).toNat = 1 := rfl; have := hSp2.1; omega
  have hP2_3a : P 40 s2 { s2 with stackSp := s2.stackSp - 40 } :=
    ⟨⟨by change s2.stackSp.toNat - 40 ≤ (s2.stackSp - 40).toNat; omega,
      by change (s2.stackSp - 40).toNat ≤ s2.stackSp.toNat; omega⟩, fun _ _ _ => rfl⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩
  have hP2_3 : P 40 s2 s3 := hPMono (hPTrans (hPTrans (hPTrans hP2_3a (hPW64 (by decide) hW1)) (hPW64 (by decide) hW2)) (hPW64 (by decide) hW3)) (by omega)
  have hSp3 : StackRoom s3 2176 := hP2_3.1.room_after (need := 2176) hSp2
  have hModeAt8_2 : ∀ (st : SvmState) (v q : UInt64),
      ((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU64 ((s2.stackSp - 40) + 16) q).readU8 ((s2.stackSp - 40) + 8) = v.toUInt8 := by
    intro st v q
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNW16 : ((s2.stackSp - 40) + 16).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW8 : ((s2.stackSp - 40) + 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNotIn16 : ¬ inSpan ((s2.stackSp - 40) + 16) 8 ((s2.stackSp - 40) + 8) := by
      unfold inSpan
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]; omega
    change ((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU64 ((s2.stackSp - 40) + 16) q).mem ((s2.stackSp - 40) + 8) = _
    rw [mem_writeU64_outside_span _ _ _ q hNW16 hNotIn16]
    exact readU8_writeU64_same st ((s2.stackSp - 40) + 8) v hNW8
  have hModeAt8_3 : ∀ (st : SvmState) (v q : UInt64) (aw : UInt8),
      (((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU8 ((s2.stackSp - 40) + 9) aw).writeU64 ((s2.stackSp - 40) + 16) q).readU8 ((s2.stackSp - 40) + 8) = v.toUInt8 := by
    intro st v q aw
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h9 : (9 : UInt64).toNat = 9 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNW16 : ((s2.stackSp - 40) + 16).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW8 : ((s2.stackSp - 40) + 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNotIn16 : ¬ inSpan ((s2.stackSp - 40) + 16) 8 ((s2.stackSp - 40) + 8) := by
      unfold inSpan
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]; omega
    have hNe9 : (s2.stackSp - 40) + 8 ≠ (s2.stackSp - 40) + 9 := fun heq => by
      have hNat := congrArg UInt64.toNat heq
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hNat; omega
    change (((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU8 ((s2.stackSp - 40) + 9) aw).writeU64 ((s2.stackSp - 40) + 16) q).mem ((s2.stackSp - 40) + 8) = _
    rw [mem_writeU64_outside_span _ _ _ q hNW16 hNotIn16, mem_writeU8_ne _ _ _ aw hNe9]
    exact readU8_writeU64_same st ((s2.stackSp - 40) + 8) v hNW8
  have hPhase3 : ∀ (rem2 : UInt64) (st : SvmState), P 1480 s2 st → StackRoom st 736 →
      (if rem2 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem2
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' → P 2216 s2 s' := fun rem2 st hPst hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, w1, hPos⟩
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sb, w2, hTC⟩
      have hPst_b : P 1480 s2 sb := hPMono (hPTrans (hPTrans hPst (hPW64 (by decide) w1)) (hPW64 (by decide) w2)) (by omega)
      have hSpb : StackRoom sb 736 := ((hPW64 (by decide) w1).1.trans (hPW64 (by decide) w2).1).room_after (need := 736) hSpSt
      rw [storeU64_ok_iff] at w1 w2
      have hMode0 : sb.readU8 ((s2.stackSp - 40) + 8) = 0 := by rw [w2, w1]; exact hModeAt8_2 st 0 rem2
      have hNeed0 : tradeCoreStackNeed (sb.readU8 ((s2.stackSp - 40) + 8)) = 736 := by
        unfold tradeCoreStackNeed; rw [hMode0]; rfl
      have hCf := cf_tradeCore hd hm hfB hfS (by rw [hNeed0]; exact hSpb) hTC
      rw [hNeed0] at hCf
      exact hPMono (hPTrans hPst_b (hPOfCf hPst_b.1.2 hCf)) (by omega)
    · rw [pure_ok_iff] at hZero; rcases hZero with ⟨_, hs'⟩; subst s'; exact hPMono hPst (by omega)
  have hPhase2 : ∀ (rem1 : UInt64) (st : SvmState), P 760 s2 st → StackRoom st 1456 →
      (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
        let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 (s2.stackSp - 40) 8 2
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remS then rem1 else remS)
          Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remS then rem1 else remS))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if remB > 0 then do
          storeU64 (s2.stackSp - 40) 8 3
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB)
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remB then rem1 else remB))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if rem1 > 0 then do
          storeU64 (s2.stackSp - 40) 8 0
          storeU64 (s2.stackSp - 40) 16 rem1
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
        else pure ()
      else if rem1 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem1
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' → P 2216 s2 s' := fun rem1 st hPst hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨remS, sa, hRS, hPos⟩
      have ca := hPOfCf hPst.1.2 (TradeCoreBoundsInternal.cf_legCloseCapU64 (hSpSt.mono (by omega)) hRS)
      have hPa := hPTrans hPst ca; have hSpa : StackRoom sa 1448 := ca.1.room_after (need := 1448) hSpSt
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨remB, sb, hRB, hPos⟩
      have cb := hPOfCf hPa.1.2 (TradeCoreBoundsInternal.cf_legCloseCapU64 (hSpa.mono (by omega)) hRB)
      have hPb := hPTrans hPa cb; have hSpb : StackRoom sb 1440 := cb.1.room_after (need := 1440) hSpa
      rcases ite_sol_cases hPos with hS | hNotS
      · rw [bind_ok_iff] at hS; rcases hS with ⟨_, sc, w1, hS⟩
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, sd, w2, hS⟩
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, se, hTC, hTail⟩
        have hPd := hPTrans (hPTrans hPb (hPW64 (by decide) w1)) (hPW64 (by decide) w2)
        have hSpd : StackRoom sd 1440 := ((hPW64 (by decide) w1).1.trans (hPW64 (by decide) w2).1).room_after (need := 1440) hSpb
        rw [storeU64_ok_iff] at w1 w2
        have hMode2 : sd.readU8 ((s2.stackSp - 40) + 8) = 2 := by rw [w2, w1]; exact hModeAt8_2 sb 2 _
        have hNeed2 : tradeCoreStackNeed (sd.readU8 ((s2.stackSp - 40) + 8)) = 704 := by
          unfold tradeCoreStackNeed; rw [hMode2]; rfl
        have hCf := cf_tradeCore hd hm hfS hfB (by rw [hNeed2]; exact hSpd.mono (by omega)) hTC
        rw [hNeed2] at hCf
        have ce := hPOfCf hPd.1.2 hCf
        exact hPhase3 _ se (hPMono (hPTrans hPd ce) (by omega)) (ce.1.room_after (need := 736) hSpd) hTail
      · rcases ite_sol_cases hNotS with hB | hSkip
        · rw [bind_ok_iff] at hB; rcases hB with ⟨_, sc, w1, hB⟩
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, sd, w2, hB⟩
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, se, hTC, hTail⟩
          have hPd := hPTrans (hPTrans hPb (hPW64 (by decide) w1)) (hPW64 (by decide) w2)
          have hSpd : StackRoom sd 1440 := ((hPW64 (by decide) w1).1.trans (hPW64 (by decide) w2).1).room_after (need := 1440) hSpb
          rw [storeU64_ok_iff] at w1 w2
          have hMode3 : sd.readU8 ((s2.stackSp - 40) + 8) = 3 := by rw [w2, w1]; exact hModeAt8_2 sb 3 _
          have hNeed3 : tradeCoreStackNeed (sd.readU8 ((s2.stackSp - 40) + 8)) = 704 := by
            unfold tradeCoreStackNeed; rw [hMode3]; rfl
          have hCf := cf_tradeCore hd hm hfB hfS (by rw [hNeed3]; exact hSpd.mono (by omega)) hTC
          rw [hNeed3] at hCf
          have ce := hPOfCf hPd.1.2 hCf
          exact hPhase3 _ se (hPMono (hPTrans hPd ce) (by omega)) (ce.1.room_after (need := 736) hSpd) hTail
        · exact hPhase3 rem1 sb (hPMono hPb (by omega)) (hSpb.mono (by omega)) hSkip
    · exact hPhase3 rem1 st (hPMono hPst (by omega)) (hSpSt.mono (by omega)) hZero
  have hP2_end : P 2216 s2 s' := by
    rcases ite_sol_cases hok with hBoth | hNoBoth
    · rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4a, w1, hBoth⟩
      rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4b, w2, hBoth⟩
      rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4c, w3, hBoth⟩
      rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4, hTC1, hTail⟩
      have hP4c := hPTrans (hPTrans (hPTrans hP2_3 (hPW64 (by decide) w1)) (hPW8 (by decide) w2)) (hPW64 (by decide) w3)
      have hSp4c : StackRoom s4c 2176 := (((hPW64 (by decide) w1).1.trans (hPW8 (by decide) w2).1).trans (hPW64 (by decide) w3).1).room_after (need := 2176) hSp3
      rw [storeU64_ok_iff] at w1 w3; rw [storeU8_ok_iff] at w2
      have hMode1 : s4c.readU8 ((s2.stackSp - 40) + 8) = 1 := by rw [w3, w2, w1]; exact hModeAt8_3 s3 1 _ _
      have hNeed1 : tradeCoreStackNeed (s4c.readU8 ((s2.stackSp - 40) + 8)) = 704 := by
        unfold tradeCoreStackNeed; rw [hMode1]; rfl
      have hCf := cf_tradeCore hd hm hfS hfB (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1
      rw [hNeed1] at hCf
      have c4 := hPOfCf hP4c.1.2 hCf
      exact hPhase2 _ s4 (hPMono (hPTrans hP4c c4) (by omega)) (c4.1.room_after (need := 1456) (hSp4c.mono (by omega))) hTail
    · exact hPhase2 _ s3 (hPMono hP2_3 (by omega)) (hSp3.mono (by omega)) hNoBoth
  exact ((c1.trans c2).trans hP2_end).mono (by omega)


end Percolator.Verify.KernelSpecs
