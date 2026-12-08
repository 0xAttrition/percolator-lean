/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds
  CallerFramePres and exact bounded-trade capital, fee, spread, effQty, and margin specs.
-/
import Percolator.Verify.KernelSpecs.TradeCore

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal

/-! ===========================================================================
    SECTION 5: ITEM 2 — EXACT BOUNDED-TRADE CAPITAL, FEE, SPREAD, & LOSS SPECS
               (`TradeCoreCapPost`, `TradeCorePost`, `kernel_tradeCore_spec`,
                `kernel_tradeNettedCore_spec`)
    =========================================================================== -/

/-! #### 5A. Caller-Stack Frame Preservation (`CallerFramePres`) -/

/-- Caller-stack frame preservation: `stackSp` decreases by at most `n` bytes and all
    caller-owned stack bytes in `[s.stackSp, STACK_MEM_HI)` are byte-for-byte unchanged. -/
def CallerFramePres (n : Nat) (s s' : SvmState) : Prop :=
  StackStep s s' n ∧
  ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x

theorem CallerFramePres.refl (s : SvmState) (n : Nat) : CallerFramePres n s s :=
  ⟨StackStep.refl s n, fun _ _ _ => rfl⟩

theorem CallerFramePres.mono {n1 n2 : Nat} {s s' : SvmState}
    (h : CallerFramePres n1 s s') (hle : n1 ≤ n2) : CallerFramePres n2 s s' :=
  ⟨stackStep_mono h.1 hle, h.2⟩

theorem CallerFramePres.trans {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : CallerFramePres n1 s s1) (h2 : CallerFramePres n2 s1 s2) :
    CallerFramePres (n1 + n2) s s2 :=
  ⟨h1.1.trans h2.1, fun x hx1 hx2 => (h2.2 x (Nat.le_trans h1.1.2 hx1) hx2).trans (h1.2 x hx1 hx2)⟩

theorem CallerFramePres.readU64_eq {n : Nat} {s s' : SvmState} {p : UInt64}
    (h : CallerFramePres n s s')
    (hLo : s.stackSp.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    s'.readU64 p = s.readU64 p := by
  have hNW : p.toNat + 8 ≤ 2 ^ 64 := Nat.le_trans hHi (Nat.le_of_lt STACK_MEM_HI.toNat_lt)
  exact readU64_eq_of_memEqRange hNW fun x hx => by
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [h8] at hx
    exact h.2 x (by omega) (by omega)

theorem CallerFramePres.readU8_eq {n : Nat} {s s' : SvmState} {p : UInt64}
    (h : CallerFramePres n s s')
    (hLo : s.stackSp.toNat ≤ p.toNat) (hHi : p.toNat < STACK_MEM_HI.toNat) :
    s'.readU8 p = s.readU8 p := h.2 p hLo hHi

theorem CallerFramePres.of_accWrite {s s' : SvmState} {R : UInt64 → Prop}
    (hSp : s'.stackSp = s.stackSp) (hMem : memEqOutside s'.mem s.mem R)
    (hR : ∀ x, R x → STACK_MEM_HI.toNat ≤ x.toNat) : CallerFramePres 0 s s' :=
  ⟨by unfold StackStep; rw [hSp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    fun x _ hx => hMem x (fun hr => absurd (hR x hr) (by omega))⟩

theorem CallerFramePres.of_storeU64 {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : storeU64 b o v s = .ok () s') : CallerFramePres 0 s s' := by
  rw [storeU64_ok_iff] at h; subst s'
  have hNW := (hv.off_noWrap (off := o) (w := 8) hfit (by decide)).2.1
  exact ⟨StackStep.refl s 0, fun x _ hx =>
    mem_writeU64_outside_span s (b + o) x v hNW fun hin =>
      by have := (hv.inSpan_sub hfit hin).1; have := hv.1; omega⟩

theorem CallerFramePres.of_storeU8 {b len o : UInt64} {v : UInt8} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 1 ≤ len.toNat)
    (h : storeU8 b o v s = .ok () s') : CallerFramePres 0 s s' := by
  rw [storeU8_ok_iff] at h; subst s'
  exact ⟨StackStep.refl s 0, fun x _ hx =>
    mem_writeU8_outside s (b + o) x v fun hin =>
      by have := (hv.inSpan_sub (w := 1) hfit hin).1; have := hv.1; omega⟩

theorem CallerFramePres.of_addU64At {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : Program.addU64At b o v s = .ok () s') : CallerFramePres 0 s s' := by
  have ⟨hm, sp, _⟩ := addU64At_step hv hfit h
  exact CallerFramePres.of_accWrite sp hm fun x hx =>
    Nat.le_trans hv.1 (hv.inSpan_sub hfit hx).1

theorem CallerFramePres.of_subU64At {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : Program.subU64At b o v s = .ok () s') : CallerFramePres 0 s s' := by
  have ⟨hm, sp, _⟩ := subU64At_step hv hfit h
  exact CallerFramePres.of_accWrite sp hm fun x hx =>
    Nat.le_trans hv.1 (hv.inSpan_sub hfit hx).1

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

private theorem cf_legCloseCapU64 {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState}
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
  have c1 := cf_legCloseCapU64 (hSp.mono (by omega)) hCB
  have hSp1 : StackRoom s1 2224 := c1.1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have c2 := cf_legCloseCapU64 (hSp1.mono (by omega)) hCS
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
      have ca := hPOfCf hPst.1.2 (cf_legCloseCapU64 (hSpSt.mono (by omega)) hRS)
      have hPa := hPTrans hPst ca; have hSpa : StackRoom sa 1448 := ca.1.room_after (need := 1448) hSpSt
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨remB, sb, hRB, hPos⟩
      have cb := hPOfCf hPa.1.2 (cf_legCloseCapU64 (hSpa.mono (by omega)) hRB)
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

/-! #### 5B. Svm-Level Portfolio Capital, Leg Cleanliness, & Loss Potential -/

/-- Svm-level total portfolio capital `freeCapital + totalLockedMm` (matches `Spec.acctPflTotalCap`). -/
def svmPflTotalCap (fData : Ptr) (s : SvmState) : Nat :=
  (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat

/-- Svm-level portfolio leg cleanliness invariant (matches `Spec.PflLegsClean`):
    any active leg slot with `rawBasis = 0` has `side = SIDE_FLAT`. -/
def SvmPflLegsClean (fData : Ptr) (s : SvmState) : Prop :=
  ∀ i : UInt64, i.toNat < 8 →
    s.readU8 (Program.legPtrAt fData i + LegOff.active) ≠ 0 →
    s.readU64 (Program.legPtrAt fData i + LegOff.rawBasis) = 0 →
    s.readU8 (Program.legPtrAt fData i + LegOff.side) = SIDE_FLAT

/-- Pre-state settlement loss of slot `i` of `fData` against market `mData` (matches `Spec.acctLegSettleLoss`). -/
def svmLegLossAt (mData fData : Ptr) (i : UInt64) (s : SvmState) : Nat :=
  let lp := Program.legPtrAt fData i
  let side := s.readU8 (lp + LegOff.side)
  let rawB := (s.readU64 (lp + LegOff.rawBasis)).toNat
  let entryK := (s.readU64 (lp + LegOff.entryK)).toNat
  let kSide := (s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat
  if s.readU8 (lp + LegOff.active) ≠ 0 ∧
     s.readU64 (lp + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
     side ≠ SIDE_FLAT ∧ 0 < rawB ∧ kSide < entryK
  then mulDivCeilSatNat rawB (entryK - kSide) (POS_SCALE * K_SCALE).toNat
  else 0

/-- Sum of `svmLegLossAt` across all `MAX_LEGS = 8` slots of `fData` on market `mData`
    (matches `Spec.acctPflMktLossSum`). -/
def svmPflMktLossSum (mData fData : Ptr) (s : SvmState) : Nat :=
  svmLegLossAt mData fData 0 s + svmLegLossAt mData fData 1 s +
  svmLegLossAt mData fData 2 s + svmLegLossAt mData fData 3 s +
  svmLegLossAt mData fData 4 s + svmLegLossAt mData fData 5 s +
  svmLegLossAt mData fData 6 s + svmLegLossAt mData fData 7 s

theorem legPtrAt_disj_slots {fData i j : UInt64} (hf : PflPtrValid fData)
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j) :
    spansDisjoint (Program.legPtrAt fData i) PflOff.legStride (Program.legPtrAt fData j) PflOff.legStride := by
  have hni := legPtrAt_toNat hf hi
  have hnj := legPtrAt_toNat hf hj
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hneN : i.toNat ≠ j.toNat := fun h => hne (UInt64.toNat_inj.mp h)
  unfold spansDisjoint; rw [hni, hnj, hStr]
  by_cases hlt : i.toNat < j.toNat
  · left; omega
  · right; omega

theorem svmLegLossAt_eq_of_fields {mData fData i : UInt64} {s1 s2 : SvmState}
    (hMidM : s2.readU64 (mData + MktOff.marketId) = s1.readU64 (mData + MktOff.marketId))
    (hKL : s2.readU64 (mData + MktOff.kLong) = s1.readU64 (mData + MktOff.kLong))
    (hKS : s2.readU64 (mData + MktOff.kShort) = s1.readU64 (mData + MktOff.kShort))
    (hAct : s2.readU8 (Program.legPtrAt fData i + LegOff.active) = s1.readU8 (Program.legPtrAt fData i + LegOff.active))
    (hSide : s2.readU8 (Program.legPtrAt fData i + LegOff.side) = s1.readU8 (Program.legPtrAt fData i + LegOff.side))
    (hMidL : s2.readU64 (Program.legPtrAt fData i + LegOff.marketId) = s1.readU64 (Program.legPtrAt fData i + LegOff.marketId))
    (hRaw : s2.readU64 (Program.legPtrAt fData i + LegOff.rawBasis) = s1.readU64 (Program.legPtrAt fData i + LegOff.rawBasis))
    (hEK : s2.readU64 (Program.legPtrAt fData i + LegOff.entryK) = s1.readU64 (Program.legPtrAt fData i + LegOff.entryK)) :
    svmLegLossAt mData fData i s2 = svmLegLossAt mData fData i s1 := by
  unfold svmLegLossAt
  dsimp only
  rw [hMidM, hAct, hSide, hMidL, hRaw, hEK]
  by_cases hL : (s1.readU8 (Program.legPtrAt fData i + LegOff.side) == SIDE_LONG) = true
  · simp only [hL, ↓reduceIte, hKL]
  · simp only [hL, Bool.false_eq_true, ↓reduceIte, hKS]

theorem svmLegLossAt_zero_of_side_flat {mData fData i : UInt64} {s : SvmState}
    (h : s.readU8 (Program.legPtrAt fData i + LegOff.side) = SIDE_FLAT) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

theorem svmLegLossAt_zero_of_inactive {mData fData i : UInt64} {s : SvmState}
    (h : s.readU8 (Program.legPtrAt fData i + LegOff.active) = 0) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

theorem svmLegLossAt_zero_of_entryK_eq {mData fData i : UInt64} {s : SvmState}
    (h : s.readU64 (Program.legPtrAt fData i + LegOff.entryK) =
      s.readU64 (mData + if s.readU8 (Program.legPtrAt fData i + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

namespace Internal
theorem u64_lt_8_cases {i : UInt64} (hi : i.toNat < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
         i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
end Internal

theorem svmLegLossAt_le_sum {mData fData idx : UInt64} {s : SvmState} (hIdx : idx.toNat < 8) :
    svmLegLossAt mData fData idx s ≤ svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rcases u64_lt_8_cases hIdx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem svmPflMktLossSum_single_slot_zero {mData fData idx : UInt64} {s s' : SvmState}
    (hIdx : idx.toNat < 8)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ idx → svmLegLossAt mData fData j s' = svmLegLossAt mData fData j s)
    (hZero : svmLegLossAt mData fData idx s' = 0) :
    svmLegLossAt mData fData idx s + svmPflMktLossSum mData fData s' = svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rcases u64_lt_8_cases hIdx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hZero, hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hZero, hOther 2 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hZero, hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide), hZero,
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hZero, hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hZero, hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hZero,
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide),
        hOther 6 (by decide) (by decide), hZero]; omega

theorem svmPflMktLossSum_eq_of_slots {mData fData : UInt64} {s s' : SvmState}
    (hAll : ∀ j : UInt64, j.toNat < 8 → svmLegLossAt mData fData j s' = svmLegLossAt mData fData j s) :
    svmPflMktLossSum mData fData s' = svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rw [hAll 0 (by decide), hAll 1 (by decide), hAll 2 (by decide), hAll 3 (by decide),
      hAll 4 (by decide), hAll 5 (by decide), hAll 6 (by decide), hAll 7 (by decide)]

/-- If `OtherMktLegsPres fData mid s s'` holds, then for ANY other market `mOther`
    whose `marketId ≠ mid` and whose `marketId, kLong, kShort` are unchanged between `s` and `s'`,
    `svmPflMktLossSum mOther fData s' = svmPflMktLossSum mOther fData s`. -/
theorem OtherMktLegsPres.preserves_other_lossSum
    {fData mOther : Ptr} {mid : UInt64} {s s' : SvmState}
    (hOth : OtherMktLegsPres fData mid s s')
    (hNe : s.readU64 (mOther + MktOff.marketId) ≠ mid)
    (hMidEq : s'.readU64 (mOther + MktOff.marketId) = s.readU64 (mOther + MktOff.marketId))
    (hKLEq : s'.readU64 (mOther + MktOff.kLong) = s.readU64 (mOther + MktOff.kLong))
    (hKSEq : s'.readU64 (mOther + MktOff.kShort) = s.readU64 (mOther + MktOff.kShort)) :
    svmPflMktLossSum mOther fData s' = svmPflMktLossSum mOther fData s := by
  apply svmPflMktLossSum_eq_of_slots
  intro j hj
  by_cases hOtherLeg : s.readU8 (Program.legPtrAt fData j + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt fData j + LegOff.marketId) ≠ mid
  · have hBytes := (hOth j hj).1 hOtherLeg
    exact svmLegLossAt_eq_of_fields hMidEq hKLEq hKSEq
      (legBytes_readU8_eq (by decide) hBytes)
      (legBytes_readU8_eq (by decide) hBytes)
      (legBytes_readU64_eq (by decide) hBytes)
      (legBytes_readU64_eq (by decide) hBytes)
      (legBytes_readU64_eq (by decide) hBytes)
  · have hOr : s.readU8 (Program.legPtrAt fData j + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt fData j + LegOff.marketId) = mid := by
      by_cases hA : s.readU8 (Program.legPtrAt fData j + LegOff.active) = 0
      · exact Or.inl hA
      · exact Or.inr (Classical.byContradiction fun hne => hOtherLeg ⟨hA, hne⟩)
    have hOr' := (hOth j hj).2 hOr
    have hZ : svmLegLossAt mOther fData j s = 0 := by
      rcases hOr with h0 | hM
      · exact svmLegLossAt_zero_of_inactive h0
      · unfold svmLegLossAt; dsimp only; rw [hM]; simp [Ne.symm hNe]
    have hZ' : svmLegLossAt mOther fData j s' = 0 := by
      rcases hOr' with h0 | hM
      · exact svmLegLossAt_zero_of_inactive h0
      · unfold svmLegLossAt; dsimp only; rw [hM, hMidEq]; simp [Ne.symm hNe]
    rw [hZ, hZ']

theorem svmPflLegsClean_of_single_slot {fData idx : UInt64} {s s' : SvmState}
    (hClean : SvmPflLegsClean fData s)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      s'.readU8 (Program.legPtrAt fData j + LegOff.active) = s.readU8 (Program.legPtrAt fData j + LegOff.active) ∧
      s'.readU8 (Program.legPtrAt fData j + LegOff.side) = s.readU8 (Program.legPtrAt fData j + LegOff.side) ∧
      s'.readU64 (Program.legPtrAt fData j + LegOff.rawBasis) = s.readU64 (Program.legPtrAt fData j + LegOff.rawBasis))
    (hSlot : s'.readU8 (Program.legPtrAt fData idx + LegOff.active) ≠ 0 →
      s'.readU64 (Program.legPtrAt fData idx + LegOff.rawBasis) = 0 →
      s'.readU8 (Program.legPtrAt fData idx + LegOff.side) = SIDE_FLAT) :
    SvmPflLegsClean fData s' := fun j hj hAct hRaw => by
  by_cases hEq : j = idx
  · subst hEq; exact hSlot hAct hRaw
  · have ⟨hA, hS, hR⟩ := hOther j hj hEq
    rw [hS]; exact hClean j hj (by rw [← hA]; exact hAct) (by rw [← hR]; exact hRaw)

/-! #### 5C. `TradeCoreCapPost` & Unified `TradeCorePost` (Item 2) -/

/-- SVM-level mirror of `Spec.MktTradeNetOpened`: true whenever post-state `s'` holds a non-flat leg
    on `mData.marketId` that was NOT solely a strict same-side position reduction from `s`. -/
def SvmMktTradeNetOpened (mData fData : Ptr) (s s' : SvmState) : Prop :=
  ∃ j : UInt64, j.toNat < 8 ∧
    let lp' := Program.legPtrAt fData j
    s'.readU8 (lp' + LegOff.active) ≠ 0 ∧
    s'.readU64 (lp' + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    s'.readU8 (lp' + LegOff.side) ≠ SIDE_FLAT ∧
    (∀ slot : UInt64, slot.toNat < 8 →
      let lp := Program.legPtrAt fData slot
      s.readU8 (lp + LegOff.active) ≠ 0 →
      s.readU64 (lp + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) →
      (∀ k : UInt64, k.toNat < slot.toNat →
        s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s.readU64 (mData + MktOff.marketId)) →
      (j = slot ∨ s.readU8 (lp' + LegOff.active) = 0 ∨
        s.readU64 (lp' + LegOff.marketId) ≠ s.readU64 (mData + MktOff.marketId)) ∧
      (s.readU8 (lp + LegOff.side) = SIDE_FLAT ∨
       s'.readU8 (lp' + LegOff.side) ≠ s.readU8 (lp + LegOff.side) ∨
       (s.readU64 (lp + LegOff.rawBasis)).toNat ≤ (s'.readU64 (lp' + LegOff.rawBasis)).toNat))

/-- Compositional pure-reduction transition invariant on `fData` w.r.t. market `mData`:
    no new non-flat leg for `mid` is created or un-flattened, and the first active matching
    leg (if it remains active and non-flat) strictly decreases same-side `rawBasis`. -/
def SvmMktPureReduce (mData fData : Ptr) (s s' : SvmState) : Prop :=
  let mid := s.readU64 (mData + MktOff.marketId)
  s'.readU64 (mData + MktOff.marketId) = mid ∧
  (∀ j : UInt64, j.toNat < 8 →
    let lp' := Program.legPtrAt fData j
    s'.readU8 (lp' + LegOff.active) ≠ 0 → s'.readU64 (lp' + LegOff.marketId) = mid →
    s.readU8 (lp' + LegOff.active) ≠ 0 ∧ s.readU64 (lp' + LegOff.marketId) = mid ∧
    (s'.readU8 (lp' + LegOff.side) ≠ SIDE_FLAT →
      s.readU8 (lp' + LegOff.side) = s'.readU8 (lp' + LegOff.side) ∧
      (s'.readU64 (lp' + LegOff.rawBasis)).toNat ≤ (s.readU64 (lp' + LegOff.rawBasis)).toNat)) ∧
  (∀ slot : UInt64, slot.toNat < 8 →
    let lp := Program.legPtrAt fData slot
    s.readU8 (lp + LegOff.active) ≠ 0 → s.readU64 (lp + LegOff.marketId) = mid →
    (∀ k : UInt64, k.toNat < slot.toNat →
      s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ mid) →
    s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
    s'.readU8 (lp + LegOff.active) ≠ 0 → s'.readU64 (lp + LegOff.marketId) = mid →
    s'.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    (s'.readU64 (lp + LegOff.rawBasis)).toNat < (s.readU64 (lp + LegOff.rawBasis)).toNat)

private theorem memEqOutside_leg_fields_eq {fX j : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX) (hj : j.toNat < 8)
    (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (Program.legPtrAt fX j) PflOff.legStride x → ¬ R x) :
    let lp := Program.legPtrAt fX j
    s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
    s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
    s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
    s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
    s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := by
  have hLpV := legPtrAt_spanValid hf hj
  refine ⟨hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hMem (fun hr =>
            hDisj _ (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide)
              ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩) hr),
          hLpV.memEqOutside_readU8 (off := LegOff.side) (by decide) hMem (fun hr =>
            hDisj _ (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide)
              ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.rawBasis) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.entryK) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr)⟩

private theorem memEqOutside_totalCap_eq {fX : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX) (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisjC : ∀ x, inSpan (fX + PflOff.capital) 8 x → ¬ R x)
    (hDisjL : ∀ x, inSpan (fX + PflOff.totalLockedMm) 8 x → ¬ R x) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 := by
  unfold svmPflTotalCap
  rw [hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) hMem hDisjC,
      hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hMem hDisjL]

private theorem memEqOutside_acc_readU64_eq {b len o : UInt64} {s1 s2 : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat) (hAcc : AccMemUnchanged s1 s2) :
    s2.readU64 (b + o) = s1.readU64 (b + o) :=
  hv.memEqOutside_readU64 (R := fun _ => False) hfit (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)

private theorem memEqOutside_acc_readU8_eq {b len o : UInt64} {s1 s2 : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 1 ≤ len.toNat) (hAcc : AccMemUnchanged s1 s2) :
    s2.readU8 (b + o) = s1.readU8 (b + o) :=
  hv.memEqOutside_readU8 (R := fun _ => False) hfit (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun h => h)

namespace Internal
theorem accMem_preserves_leg_fields {fX j : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hj : j.toNat < 8) (hAcc : AccMemUnchanged s1 s2) :
    let lp := Program.legPtrAt fX j
    s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
    s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
    s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
    s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
    s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) :=
  memEqOutside_leg_fields_eq hf hj (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)
end Internal

private theorem accMem_preserves_totalCap {fX : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 :=
  memEqOutside_totalCap_eq hf (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h) (fun _ _ h => h)

private theorem accMem_preserves_clean {fX : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) (h : SvmPflLegsClean fX s1) :
    SvmPflLegsClean fX s2 := fun i hi hAct hRaw => by
  have ⟨hA, hS, _, hR, _⟩ := accMem_preserves_leg_fields hf hi hAcc
  rw [hS]; exact h i hi (by rw [← hA]; exact hAct) (by rw [← hR]; exact hRaw)

private theorem accMem_preserves_lossSum {mData fX : UInt64} {s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) :
    svmPflMktLossSum mData fX s2 = svmPflMktLossSum mData fX s1 :=
  svmPflMktLossSum_eq_of_slots fun j hj => by
    have ⟨hA, hS, hM, hR, hE⟩ := accMem_preserves_leg_fields hf hj hAcc
    exact svmLegLossAt_eq_of_fields
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      hA hS hM hR hE

private theorem exists_min_active_leg (fData mid : Ptr) (s : SvmState)
    (hEx : ∃ j : UInt64, j.toNat < 8 ∧
      s.readU8 (Program.legPtrAt fData j + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt fData j + LegOff.marketId) = mid) :
    ∃ slot : UInt64, slot.toNat < 8 ∧
      s.readU8 (Program.legPtrAt fData slot + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt fData slot + LegOff.marketId) = mid ∧
      (∀ k : UInt64, k.toNat < slot.toNat →
        s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ mid) := by
  have hStep : ∀ n : Nat, (∃ j : UInt64, j.toNat ≤ n ∧ j.toNat < 8 ∧
      s.readU8 (Program.legPtrAt fData j + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt fData j + LegOff.marketId) = mid) →
      ∃ slot : UInt64, slot.toNat < 8 ∧
        s.readU8 (Program.legPtrAt fData slot + LegOff.active) ≠ 0 ∧
        s.readU64 (Program.legPtrAt fData slot + LegOff.marketId) = mid ∧
        (∀ k : UInt64, k.toNat < slot.toNat →
          s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
          s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ mid) := by
    intro n
    induction n with
    | zero =>
      rintro ⟨j, hj0, hj8, hA, hM⟩
      refine ⟨j, hj8, hA, hM, fun k hk => by omega⟩
    | succ m ih =>
      rintro ⟨j, hjm, hj8, hA, hM⟩
      by_cases hPrev : ∃ j' : UInt64, j'.toNat ≤ m ∧ j'.toNat < 8 ∧
          s.readU8 (Program.legPtrAt fData j' + LegOff.active) ≠ 0 ∧
          s.readU64 (Program.legPtrAt fData j' + LegOff.marketId) = mid
      · exact ih hPrev
      · refine ⟨j, hj8, hA, hM, fun k hk hAk hMk => hPrev ⟨k, by omega, by omega, hAk, hMk⟩⟩
  rcases hEx with ⟨j, hj, hA, hM⟩
  exact hStep 7 ⟨j, by omega, hj, hA, hM⟩

private theorem SvmMktPureReduce.trans {mData fData : Ptr} {s0 s1 s2 : SvmState}
    (h01 : SvmMktPureReduce mData fData s0 s1)
    (h12 : SvmMktPureReduce mData fData s1 s2) :
    SvmMktPureReduce mData fData s0 s2 := by
  rcases h01 with ⟨hM1, hJ1, hS1⟩
  rcases h12 with ⟨hM2, hJ2, hS2⟩
  refine ⟨hM2.trans hM1, fun j hj hA hMid => ?_, fun slot hsl hA0 hMid0 hMin0 hSd0 hA2 hMid2 hSd2 => ?_⟩
  · rw [hM1] at hJ2
    obtain ⟨hA1, hMid1, hR1⟩ := hJ2 j hj hA hMid
    obtain ⟨hA0, hMid0, hR0⟩ := hJ1 j hj hA1 hMid1
    refine ⟨hA0, hMid0, fun hSd => ?_⟩
    obtain ⟨hSd1, hLe1⟩ := hR1 hSd
    obtain ⟨hSd0, hLe0⟩ := hR0 (by rw [hSd1]; exact hSd)
    exact ⟨hSd0.trans hSd1, Nat.le_trans hLe1 hLe0⟩
  · rw [hM1] at hJ2 hS2
    obtain ⟨hA1, hMid1, hR1⟩ := hJ2 slot hsl hA2 hMid2
    obtain ⟨hSd1, hLe1⟩ := hR1 hSd2
    have hMin1 : ∀ k : UInt64, k.toNat < slot.toNat →
        s1.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s1.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s0.readU64 (mData + MktOff.marketId) := fun k hk hAk hMk => by
      obtain ⟨hAk0, hMk0, _⟩ := hJ1 k (by omega) hAk hMk
      exact hMin0 k hk hAk0 hMk0
    obtain ⟨hSdEq1, hRLt1⟩ := hS1 slot hsl hA0 hMid0 hMin0 hSd0 hA1 hMid1 (by rw [hSd1]; exact hSd2)
    have hLt2 := Nat.lt_of_le_of_lt hLe1 hRLt1
    exact ⟨hSd1.symm.trans hSdEq1, hLt2⟩

private theorem SvmMktPureReduce.not_netOpened {mData fData : Ptr} {s s' : SvmState}
    (hRed : SvmMktPureReduce mData fData s s') :
    ¬ SvmMktTradeNetOpened mData fData s s' := fun hNet => by
  rcases hRed with ⟨_, hJ, hS⟩
  rcases hNet with ⟨j, hj, hAj', hMj', hSj', hForAll⟩
  obtain ⟨hAj, hMj, hR⟩ := hJ j hj hAj' hMj'
  obtain ⟨hSjEq, _⟩ := hR hSj'
  obtain ⟨slot, hsl, hAs, hMs, hMin⟩ := exists_min_active_leg fData (s.readU64 (mData + MktOff.marketId)) s ⟨j, hj, hAj, hMj⟩
  obtain ⟨hEq, hBr⟩ := hForAll slot hsl hAs hMs hMin
  have hJS : j = slot := by
    rcases hEq with rfl | h0 | hNe
    · rfl
    · exact absurd h0 hAj
    · exact absurd hMj hNe
  subst hJS
  have hSjNe : s.readU8 (Program.legPtrAt fData j + LegOff.side) ≠ SIDE_FLAT := by rw [hSjEq]; exact hSj'
  obtain ⟨hEqSd, hLtRaw⟩ := hS j hj hAs hMs hMin hSjNe hAj' hMj' hSj'
  rcases hBr with hFl | hNeSd | hLeRaw
  · exact hSjNe hFl
  · exact hNeSd hEqSd
  · omega

private theorem SvmMktPureReduce.acc_pre {mData fData : Ptr} {s0 s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hAcc : AccMemUnchanged s0 s1)
    (hRed : SvmMktPureReduce mData fData s1 s2) :
    SvmMktPureReduce mData fData s0 s2 := by
  have hMid := memEqOutside_acc_readU64_eq hm (o := MktOff.marketId) (by decide) hAcc
  have hL : ∀ k : UInt64, k.toNat < 8 → _ := fun k hk => accMem_preserves_leg_fields hf hk hAcc
  rcases hRed with ⟨hM, hJ, hS⟩
  refine ⟨by rw [hMid] at hM; exact hM, fun j hj hA' hMid' => ?_, fun slot hsl hA0 hMid0 hMin0 hSd0 hA' hMid' hSd' => ?_⟩
  · rw [hMid] at hJ
    obtain ⟨hA1, hM1, hR⟩ := hJ j hj hA' hMid'
    have p := hL j hj
    exact ⟨by rw [p.1] at hA1; exact hA1, by rw [p.2.2.1] at hM1; exact hM1, fun hSd => by
      have ⟨h1, h2⟩ := hR hSd; exact ⟨(p.2.1).symm.trans h1, by rw [p.2.2.2.1] at h2; exact h2⟩⟩
  · have ps := hL slot hsl
    rw [hMid] at hS
    refine hS slot hsl (by rw [ps.1]; exact hA0) (by rw [ps.2.2.1]; exact hMid0)
      (fun k hk ha hmk => ?_) (by rw [ps.2.1]; exact hSd0) hA' hMid' hSd' |> fun ⟨h1, h2⟩ =>
      ⟨h1.trans ps.2.1, by rw [ps.2.2.2.1] at h2; exact h2⟩
    have pk := hL k (by omega)
    exact hMin0 k hk (by rw [← pk.1]; exact ha) (by rw [← pk.2.2.1]; exact hmk)

private theorem SvmMktPureReduce.acc_post {mData fData : Ptr} {s0 s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hAcc : AccMemUnchanged s1 s2)
    (hRed : SvmMktPureReduce mData fData s0 s1) :
    SvmMktPureReduce mData fData s0 s2 := by
  have hMid := memEqOutside_acc_readU64_eq hm (o := MktOff.marketId) (by decide) hAcc
  have hL : ∀ k : UInt64, k.toNat < 8 → _ := fun k hk => accMem_preserves_leg_fields hf hk hAcc
  rcases hRed with ⟨hM, hJ, hS⟩
  refine ⟨hMid.trans hM, fun j hj hA' hMid' => ?_, fun slot hsl hA0 hMid0 hMin0 hSd0 hA' hMid' hSd' => ?_⟩
  · have pj := hL j hj
    exact hJ j hj (by rw [← pj.1]; exact hA') (by rw [← pj.2.2.1]; exact hMid') |> fun ⟨hA0, hM0, hR⟩ =>
      ⟨hA0, hM0, fun hSd => by
        obtain ⟨h1, h2⟩ := hR (by rw [← pj.2.1]; exact hSd)
        exact ⟨h1.trans pj.2.1.symm, by rw [pj.2.2.2.1]; exact h2⟩⟩
  · have ps := hL slot hsl
    have ⟨h1, h2⟩ := hS slot hsl hA0 hMid0 hMin0 hSd0 (by rw [← ps.1]; exact hA') (by rw [← ps.2.2.1]; exact hMid') (by rw [← ps.2.1]; exact hSd')
    exact ⟨ps.2.1.trans h1, by rw [ps.2.2.2.1]; exact h2⟩

private theorem svmMktTradeNetOpened_acc_pre_iff {mData fData : Ptr} {s0 s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hAcc : AccMemUnchanged s0 s1) :
    SvmMktTradeNetOpened mData fData s0 s2 ↔ SvmMktTradeNetOpened mData fData s1 s2 := by
  have hMid := memEqOutside_acc_readU64_eq hm (o := MktOff.marketId) (by decide) hAcc
  have hL : ∀ k : UInt64, k.toNat < 8 → _ := fun k hk => accMem_preserves_leg_fields hf hk hAcc
  constructor <;> rintro ⟨j, hj, hAj', hMj', hSj', hForAll⟩ <;> refine ⟨j, hj, hAj', ?_, hSj', fun slot hsl hAs hMs hMin => ?_⟩
  · exact hMj'.trans hMid.symm
  · have pj := hL j hj; have ps := hL slot hsl
    have hMin0 : ∀ k : UInt64, k.toNat < slot.toNat → s0.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s0.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s0.readU64 (mData + MktOff.marketId) := fun k hk ha hm' => by
      have pk := hL k (by omega)
      have hm1 : s1.readU64 (Program.legPtrAt fData k + LegOff.marketId) = s1.readU64 (mData + MktOff.marketId) := by
        rw [pk.2.2.1, hm', hMid]
      exact hMin k hk (by rw [pk.1]; exact ha) hm1
    obtain ⟨h1, h2⟩ := hForAll slot hsl (by rw [← ps.1]; exact hAs) (by rw [← ps.2.2.1, ← hMid]; exact hMs) hMin0
    refine ⟨?_, ?_⟩
    · rcases h1 with rfl | h0 | hNe
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by rw [pj.1]; exact h0))
      · exact Or.inr (Or.inr (by rw [pj.2.2.1, hMid]; exact hNe))
    · rcases h2 with hFl | hNeSd | hLeR
      · exact Or.inl (by rw [ps.2.1]; exact hFl)
      · exact Or.inr (Or.inl (by rw [ps.2.1]; exact hNeSd))
      · exact Or.inr (Or.inr (by rw [ps.2.2.2.1]; exact hLeR))
  · exact hMj'.trans hMid
  · have pj := hL j hj; have ps := hL slot hsl
    have hMin1 : ∀ k : UInt64, k.toNat < slot.toNat → s1.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
        s1.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s1.readU64 (mData + MktOff.marketId) := fun k hk ha hm' => by
      have pk := hL k (by omega)
      have hm0 : s0.readU64 (Program.legPtrAt fData k + LegOff.marketId) = s0.readU64 (mData + MktOff.marketId) := by
        rw [← pk.2.2.1, hm', hMid]
      exact hMin k hk (by rw [← pk.1]; exact ha) hm0
    obtain ⟨h1, h2⟩ := hForAll slot hsl (by rw [ps.1]; exact hAs) (by rw [ps.2.2.1, hMid]; exact hMs) hMin1
    refine ⟨?_, ?_⟩
    · rcases h1 with rfl | h0 | hNe
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by rw [← pj.1]; exact h0))
      · exact Or.inr (Or.inr (by rw [← pj.2.2.1, ← hMid]; exact hNe))
    · rcases h2 with hFl | hNeSd | hLeR
      · exact Or.inl (by rw [← ps.2.1]; exact hFl)
      · exact Or.inr (Or.inl (by rw [← ps.2.1]; exact hNeSd))
      · exact Or.inr (Or.inr (by rw [← ps.2.2.2.1]; exact hLeR))

private theorem svmMktPureReduce_of_single_slot {mData fData slotX : Ptr} {s s' : SvmState}
    (hIdx : slotX.toNat < 8)
    (hMidMkt : s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fData j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis))
    (hSlotAct : s.readU8 (Program.legPtrAt fData slotX + LegOff.active) ≠ 0)
    (hSlotMid : s.readU64 (Program.legPtrAt fData slotX + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hSlotMin : ∀ k : UInt64, k.toNat < slotX.toNat →
      s.readU8 (Program.legPtrAt fData k + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt fData k + LegOff.marketId) ≠ s.readU64 (mData + MktOff.marketId))
    (hSlotReduce : s'.readU8 (Program.legPtrAt fData slotX + LegOff.active) ≠ 0 →
      s'.readU64 (Program.legPtrAt fData slotX + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) →
      s'.readU8 (Program.legPtrAt fData slotX + LegOff.side) ≠ SIDE_FLAT →
      s'.readU8 (Program.legPtrAt fData slotX + LegOff.side) = s.readU8 (Program.legPtrAt fData slotX + LegOff.side) ∧
      (s'.readU64 (Program.legPtrAt fData slotX + LegOff.rawBasis)).toNat <
        (s.readU64 (Program.legPtrAt fData slotX + LegOff.rawBasis)).toNat) :
    SvmMktPureReduce mData fData s s' := by
  refine ⟨hMidMkt, fun j hj hA' hM' => ?_, fun slot hsl hA0 hM0 hMin0 hSd0 hA' hM' hSd' => ?_⟩
  · by_cases hEq : j = slotX
    · subst hEq
      exact ⟨hSlotAct, hSlotMid, fun hSd' => by
        obtain ⟨h1, h2⟩ := hSlotReduce hA' hM' hSd'; exact ⟨h1.symm, Nat.le_of_lt h2⟩⟩
    · have p := hOth j hj hEq
      exact ⟨p.1 ▸ hA', p.2.2.1 ▸ hM', fun _ => ⟨p.2.1.symm, by rw [p.2.2.2]; exact Nat.le_refl _⟩⟩
  · have hEq : slot = slotX := by
      rcases Nat.lt_trichotomy slot.toNat slotX.toNat with h1 | h2 | h3
      · exact absurd hM0 (hSlotMin slot h1 hA0)
      · exact UInt64.toNat_inj.mp h2
      · exact absurd hSlotMid (hMin0 slotX h3 hSlotAct)
    subst hEq; exact hSlotReduce hA' hM' hSd'

/-- **Item 2 Exact Per-Portfolio Capital, Fee, Spread, & Settlement-Loss Postcondition**:
    Bounds BOTH portfolios' `totalCap = freeCapital + totalLockedMm` loss across `tradeCore`
    (`mode ∈ {0,1,2,3}`) and `tradeNettedCore` (`mode = 4`) by exact byte-linked protocol terms:
    - `feeL, feeS ≤ maxTradeFeeNat mode qty markP feeBps` with `feeL + feeS = ΔrewardAccrued`,
    - `spreadLPaid + spreadSPaid ≤ maxTradeSpreadNat mode qty execPrice markP`,
    - exact `maxMoveBps` spread clamp whenever clamping is active,
    - `svmPflTotalCap fX s ≤ svmPflTotalCap fX s' + settleLossX + feeX + spreadXPaid`,
    - `settleLossX ≤ svmPflMktLossSum mData fX s` (unconditionally for `mode ≠ 4`, and under
      `SvmPflLegsClean` for `mode = 4`), plus exact telescoping
      `settleLossX + svmPflMktLossSum mData fX s' ≤ svmPflMktLossSum mData fX s` under `SvmPflLegsClean`. -/
def TradeCoreCapPost (mData fLData fSData : Ptr)
    (mode : UInt8) (qty execPrice : Nat) (allowWideClose : UInt8) (s s' : SvmState) : Prop :=
  let markP := (s.readU64 (mData + MktOff.markPrice)).toNat
  let feeBps := (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
  let openCapBps := (svmMktOpenSpreadCapBps mData s).toNat
  0 < qty ∧
  (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
  (((mode = 0 ∨ mode = 2 ∨ mode = 3) ∨ ((mode = 1 ∨ mode = 4) ∧ allowWideClose = 0) ∨
      (mode = 4 ∧ (SvmMktTradeNetOpened mData fLData s s' ∨ SvmMktTradeNetOpened mData fSData s s'))) →
    execPrice ≠ 0 →
    natAbsDiff execPrice markP ≤ mulDivNat markP openCapBps BPS_DEN.toNat) ∧
  ((mode = 0 ∨ ((mode = 2 ∨ mode = 3 ∨ mode = 4) ∧ SvmMktTradeNetOpened mData fLData s s')) →
    (s'.readU64 (fLData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fLData s') ∧
  ((mode = 0 ∨ ((mode = 2 ∨ mode = 3 ∨ mode = 4) ∧ SvmMktTradeNetOpened mData fSData s s')) →
    (s'.readU64 (fSData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fSData s') ∧
  ((mode = 1 → SvmMktPureReduce mData fLData s s' ∧ SvmMktPureReduce mData fSData s s') ∧
   ((mode = 2 ∨ mode = 3) →
     ((s'.readU64 (fLData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fLData s' ∨ SvmMktPureReduce mData fLData s s') ∧
     ((s'.readU64 (fSData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fSData s' ∨ SvmMktPureReduce mData fSData s s'))) ∧
  (SvmPflLegsClean fLData s → SvmPflLegsClean fLData s') ∧
  (SvmPflLegsClean fSData s → SvmPflLegsClean fSData s') ∧
  ∃ settleLossL settleLossS feeL feeS spreadLPaid spreadSPaid : Nat,
    feeL ≤ maxTradeFeeNat mode qty markP feeBps ∧
    feeS ≤ maxTradeFeeNat mode qty markP feeBps ∧
    feeL + feeS = (s'.readU64 (mData + MktOff.rewardAccrued)).toNat - (s.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
    spreadLPaid + spreadSPaid ≤ maxTradeSpreadNat mode qty execPrice markP ∧
    svmPflTotalCap fLData s ≤ svmPflTotalCap fLData s' + settleLossL + feeL + spreadLPaid ∧
    svmPflTotalCap fSData s ≤ svmPflTotalCap fSData s' + settleLossS + feeS + spreadSPaid ∧
    ((mode ≠ 4 ∨ SvmPflLegsClean fLData s) → settleLossL ≤ svmPflMktLossSum mData fLData s) ∧
    ((mode ≠ 4 ∨ SvmPflLegsClean fSData s) → settleLossS ≤ svmPflMktLossSum mData fSData s) ∧
    (SvmPflLegsClean fLData s → settleLossL + svmPflMktLossSum mData fLData s' ≤ svmPflMktLossSum mData fLData s) ∧
    (SvmPflLegsClean fSData s → settleLossS + svmPflMktLossSum mData fSData s' ≤ svmPflMktLossSum mData fSData s)

theorem TradeCoreCapPost.symm_pfl {mData fLData fSData : Ptr} {mode : UInt8}
    {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCoreCapPost mData fSData fLData mode qty execPrice allowWideClose s s') :
    TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose s s' := by
  rcases h with ⟨hq, hm, hcl, himS, himL, hRed, hclS, hclL, sS, sL, fS, fL, spS, spL, hfS, hfL, hRew, hSp, hCapS, hCapL, hLeS, hLeL, hTelS, hTelL⟩
  refine ⟨hq, hm, fun hCond => hcl (by rcases hCond with h | h | ⟨h4, hO⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h4, hO.symm⟩)),
    himL, himS, ⟨fun h1 => (hRed.1 h1).symm, fun h23 => (hRed.2 h23).symm⟩,
    hclL, hclS, sL, sS, fL, fS, spL, spS, hfL, hfS, by omega, by omega, hCapL, hCapS, hLeL, hLeS, hTelL, hTelS⟩

/-- Lift `TradeCoreCapPost` across a read-only account prefix (`AccMemUnchanged s sa`). -/
theorem TradeCoreCapPost.pre_accMem {mData fLData fSData : Ptr}
    {mode : UInt8} {qty execPrice : Nat} {allowWideClose : UInt8} {s sa s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hAcc : AccMemUnchanged s sa)
    (h : TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose sa s') :
    TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose s s' := by
  have hM : memEqOutside sa.mem s.mem (MemStackOr (fun _ => False)) := memEqOutside_weaken hAcc fun _ h => Or.inl h
  have hMR64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 ho hM (fun _ _ h => h)
  have hPflCap : ∀ {fX : Ptr}, PflPtrValid fX → svmPflTotalCap fX sa = svmPflTotalCap fX s := fun {fX} hf => by
    unfold svmPflTotalCap
    rw [hf.memEqOutside_readU64 (by decide) hM (fun _ _ h => h),
        hf.memEqOutside_readU64 (by decide) hM (fun _ _ h => h)]
  have hPflCl : ∀ {fX : Ptr}, PflPtrValid fX → (SvmPflLegsClean fX s → SvmPflLegsClean fX sa) := fun {fX} hf hCl j hj hAct hRaw => by
    have p := accMem_preserves_leg_fields hf hj hAcc
    rw [p.2.1]; exact hCl j hj (by rw [← p.1]; exact hAct) (by rw [← p.2.2.2.1]; exact hRaw)
  have hPflLoss : ∀ {fX : Ptr}, PflPtrValid fX → svmPflMktLossSum mData fX sa = svmPflMktLossSum mData fX s := fun {fX} hf => by
    apply svmPflMktLossSum_eq_of_slots; intro j hj
    have p := accMem_preserves_leg_fields hf hj hAcc
    exact svmLegLossAt_eq_of_fields (hMR64 MktOff.marketId (by decide)) (hMR64 MktOff.kLong (by decide)) (hMR64 MktOff.kShort (by decide))
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hCapBps : svmMktOpenSpreadCapBps mData sa = svmMktOpenSpreadCapBps mData s := by
    unfold svmMktOpenSpreadCapBps; rw [hMR64 MktOff.imBps (by decide), hMR64 MktOff.mmBps (by decide)]
  unfold TradeCoreCapPost at h ⊢
  rw [hMR64 MktOff.markPrice (by decide), hMR64 MktOff.tradeFeeBps (by decide), hCapBps,
      hMR64 MktOff.rewardAccrued (by decide), hPflCap hfL, hPflCap hfS, hPflLoss hfL, hPflLoss hfS] at h
  rcases h with ⟨hq, hm', hcl, himL, himS, hRed, hclL, hclS, sL, sS, fL, fS, spL, spS, hfL', hfS', hRew, hSp, hCL, hCS, hLeL, hLeS, hTelL, hTelS⟩
  refine ⟨hq, hm', fun hCond hNe => hcl (by
      rcases hCond with h | h | ⟨h4, hO⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h4, hO.elim (fun h => Or.inl ((svmMktTradeNetOpened_acc_pre_iff hm hfL hAcc).mp h))
          (fun h => Or.inr ((svmMktTradeNetOpened_acc_pre_iff hm hfS hAcc).mp h))⟩)) hNe,
    fun hCond => himL (hCond.elim Or.inl (fun ⟨hM, hO⟩ => Or.inr ⟨hM, (svmMktTradeNetOpened_acc_pre_iff hm hfL hAcc).mp hO⟩)),
    fun hCond => himS (hCond.elim Or.inl (fun ⟨hM, hO⟩ => Or.inr ⟨hM, (svmMktTradeNetOpened_acc_pre_iff hm hfS hAcc).mp hO⟩)),
    ⟨fun h1 => let ⟨rL, rS⟩ := hRed.1 h1; ⟨rL.acc_pre hm hfL hAcc, rS.acc_pre hm hfS hAcc⟩,
     fun h23 => let ⟨rL, rS⟩ := hRed.2 h23
       ⟨rL.elim Or.inl (fun r => Or.inr (r.acc_pre hm hfL hAcc)),
        rS.elim Or.inl (fun r => Or.inr (r.acc_pre hm hfS hAcc))⟩⟩,
    fun hCl => hclL (hPflCl hfL hCl), fun hCl => hclS (hPflCl hfS hCl),
    sL, sS, fL, fS, spL, spS, hfL', hfS', hRew, hSp, hCL, hCS,
    fun hOr => hLeL (hOr.elim Or.inl (fun hC => Or.inr (hPflCl hfL hC))),
    fun hOr => hLeS (hOr.elim Or.inl (fun hC => Or.inr (hPflCl hfS hC))),
    fun hCl => hTelL (hPflCl hfL hCl), fun hCl => hTelS (hPflCl hfS hCl)⟩

/-- **`ActiveLegMarginPositive` / Positive Effective Quantity (`TradeCoreEffQtyPost`)** for
    `Program.tradeCore` (`mode ∈ {0, 1, 2, 3}`):
    - `mode = 0`: both touched legs (`slotL`, `slotS`) have strictly positive `rawBasis'` AND
      strictly positive effective quantity `0 < mulDivNat rawBasis' adlSide' ADL_ONE.toNat`,
      and `SvmPflMktEffQtyPos` is preserved on BOTH portfolios whenever ADL scales do not decrease;
    - `mode = 1`: both touched legs (`slotL`, `slotS`) satisfy `0 < rawBasis' → 0 < mulDivNat rawBasis' adlSide' ADL_ONE.toNat`,
      and `SvmPflMktEffQtyPos` is preserved on BOTH portfolios whenever ADL scales do not decrease;
    - `mode = 2 ∨ mode = 3`: the touched seller leg (`slotSell` in `fLData`) satisfies
      `0 < rawBasis' → 0 < mulDivNat rawBasis' adlSide' ADL_ONE.toNat`,
      and `SvmPflMktEffQtyPos` is preserved on seller `fLData` whenever ADL scales do not decrease. -/
def TradeCoreEffQtyPost (mData fLData fSData : Ptr) (mode : UInt8) (s s' : SvmState) : Prop :=
  let adlL' := (s'.readU64 (mData + MktOff.adlLong)).toNat
  let adlS' := (s'.readU64 (mData + MktOff.adlShort)).toNat
  let adlMono :=
    (s.readU64 (mData + MktOff.adlLong)).toNat ≤ adlL' ∧
    (s.readU64 (mData + MktOff.adlShort)).toNat ≤ adlS'
  (mode = 0 →
    (∃ slotL slotS : UInt64, slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
      let rL' := (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
      let rS' := (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
      s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG ∧
      s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT ∧
      0 < rL' ∧ 0 < mulDivNat rL' adlL' ADL_ONE.toNat ∧
      0 < rS' ∧ 0 < mulDivNat rS' adlS' ADL_ONE.toNat) ∧
    (adlMono →
      (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∧
      (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))) ∧
  (mode = 1 →
    (∃ slotL slotS : UInt64, slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
      let rL' := (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
      let rS' := (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
      (s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 → 0 < rL' →
        s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG ∧
        0 < mulDivNat rL' adlL' ADL_ONE.toNat) ∧
      (s'.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 → 0 < rS' →
        s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT ∧
        0 < mulDivNat rS' adlS' ADL_ONE.toNat)) ∧
    (adlMono →
      (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∧
      (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))) ∧
  ((mode = 2 ∨ mode = 3) →
    let adlSide' := if mode = 2 then adlL' else adlS'
    (∃ slotSell : UInt64, slotSell.toNat < 8 ∧
      let rSell' := (s'.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat
      s'.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 → 0 < rSell' →
        0 < mulDivNat rSell' adlSide' ADL_ONE.toNat) ∧
    (adlMono → SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s'))

/-- Symmetric `ActiveLegMarginPositive` / positive-effective-quantity bundle for `TradeCorePost`
    (invariant under `TradeCorePost.symm_pfl`, covering all `mode ∈ {0, 1, 2, 3, 4}`). -/
def TradeCoreEffQtyPostSym (mData fLData fSData : Ptr) (mode : UInt8) (s s' : SvmState) : Prop :=
  let adlL' := (s'.readU64 (mData + MktOff.adlLong)).toNat
  let adlS' := (s'.readU64 (mData + MktOff.adlShort)).toNat
  let adlMono :=
    (s.readU64 (mData + MktOff.adlLong)).toNat ≤ adlL' ∧
    (s.readU64 (mData + MktOff.adlShort)).toNat ≤ adlS'
  (mode = 0 →
    (∃ slotL slotS : UInt64, slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
      let rL' := (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
      let rS' := (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
      let aL := if s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG then adlL' else adlS'
      let aS := if s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_LONG then adlL' else adlS'
      0 < rL' ∧ 0 < mulDivNat rL' aL ADL_ONE.toNat ∧
      0 < rS' ∧ 0 < mulDivNat rS' aS ADL_ONE.toNat) ∧
    (adlMono →
      (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∧
      (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))) ∧
  (mode = 1 →
    (∃ slotL slotS : UInt64, slotL.toNat < 8 ∧ slotS.toNat < 8 ∧
      let rL' := (s'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
      let rS' := (s'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
      let aL := if s'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG then adlL' else adlS'
      let aS := if s'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_LONG then adlL' else adlS'
      (s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 → 0 < rL' → 0 < mulDivNat rL' aL ADL_ONE.toNat) ∧
      (s'.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 → 0 < rS' → 0 < mulDivNat rS' aS ADL_ONE.toNat)) ∧
    (adlMono →
      (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∧
      (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))) ∧
  ((mode = 2 ∨ mode = 3) →
    adlMono →
    (SvmPflMktEffQtyPos mData fLData s → SvmPflMktEffQtyPos mData fLData s') ∨
    (SvmPflMktEffQtyPos mData fSData s → SvmPflMktEffQtyPos mData fSData s'))

theorem TradeCoreEffQtyPost.toSym {mData fLData fSData : Ptr} {mode : UInt8} {s s' : SvmState}
    (h : TradeCoreEffQtyPost mData fLData fSData mode s s') :
    TradeCoreEffQtyPostSym mData fLData fSData mode s s' := by
  have hSNeL : SIDE_SHORT ≠ SIDE_LONG := by decide
  refine ⟨fun hm0 => ?_, fun hm1 => ?_, fun hm23 hMono => Or.inl ((h.2.2 hm23).2 hMono)⟩
  · rcases h.1 hm0 with ⟨⟨sL, sS, hL, hS, hSideL, hSideS, hRL, hEL, hRS, hES⟩, hPres⟩
    exact ⟨⟨sL, sS, hL, hS, hRL, by rw [hSideL]; simp [hEL], hRS, by rw [hSideS]; simp [hSNeL, hES]⟩, hPres⟩
  · rcases h.2.1 hm1 with ⟨⟨sL, sS, hL, hS, hFL, hFS⟩, hPres⟩
    refine ⟨⟨sL, sS, hL, hS, fun hA hPos => ?_, fun hA hPos => ?_⟩, hPres⟩
    · have ⟨hSideL, hEL⟩ := hFL hA hPos; rw [hSideL]; simp [hEL]
    · have ⟨hSideS, hES⟩ := hFS hA hPos; rw [hSideS]; simp [hSNeL, hES]

theorem TradeCoreEffQtyPostSym.symm_pfl {mData fLData fSData : Ptr} {mode : UInt8} {s s' : SvmState}
    (h : TradeCoreEffQtyPostSym mData fSData fLData mode s s') :
    TradeCoreEffQtyPostSym mData fLData fSData mode s s' :=
  ⟨fun hm0 =>
    let ⟨⟨sS, sL, hS, hL, hRS, hES, hRL, hEL⟩, hP⟩ := h.1 hm0
    ⟨⟨sL, sS, hL, hS, hRL, hEL, hRS, hES⟩, fun hM => ⟨(hP hM).2, (hP hM).1⟩⟩,
   fun hm1 =>
    let ⟨⟨sS, sL, hS, hL, hFS, hFL⟩, hP⟩ := h.2.1 hm1
    ⟨⟨sL, sS, hL, hS, hFL, hFS⟩, fun hM => ⟨(hP hM).2, (hP hM).1⟩⟩,
   fun hm23 hM => (h.2.2 hm23 hM).elim Or.inr Or.inl⟩

private theorem svmPflMktEffQtyPos_of_single_slot {mData fX slotX : Ptr} {s s' : SvmState}
    (hMid : s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hAdlL : (s.readU64 (mData + MktOff.adlLong)).toNat ≤ (s'.readU64 (mData + MktOff.adlLong)).toNat)
    (hAdlS : (s.readU64 (mData + MktOff.adlShort)).toNat ≤ (s'.readU64 (mData + MktOff.adlShort)).toNat)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis))
    (hSlot :
      let lp := Program.legPtrAt fX slotX
      s'.readU8 (lp + LegOff.active) ≠ 0 →
      s'.readU64 (lp + LegOff.marketId) = s'.readU64 (mData + MktOff.marketId) →
      0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat →
      let adlSide := if s'.readU8 (lp + LegOff.side) = SIDE_LONG
        then s'.readU64 (mData + MktOff.adlLong) else s'.readU64 (mData + MktOff.adlShort)
      0 < mulDivNat (s'.readU64 (lp + LegOff.rawBasis)).toNat adlSide.toNat ADL_ONE.toNat)
    (hPre : SvmPflMktEffQtyPos mData fX s) :
    SvmPflMktEffQtyPos mData fX s' := by
  dsimp only [SvmPflMktEffQtyPos] at hPre ⊢
  intro j hj hAct hMidJ hRawPos
  by_cases hEq : j = slotX
  · subst hEq; exact hSlot hAct hMidJ hRawPos
  · have ⟨hA, hS, hM, hR⟩ := hOther j hj hEq
    have hOld := hPre j hj (hA ▸ hAct) (by rw [← hM, hMidJ, hMid]) (hR ▸ hRawPos)
    rw [hS, hR]
    unfold mulDivNat at hOld ⊢
    by_cases hSide : s.readU8 (Program.legPtrAt fX j + LegOff.side) = SIDE_LONG
    · simp only [hSide, ↓reduceIte] at hOld ⊢
      exact Nat.lt_of_lt_of_le hOld (Nat.div_le_div_right (Nat.mul_le_mul_left _ hAdlL))
    · simp only [hSide, ↓reduceIte] at hOld ⊢
      exact Nat.lt_of_lt_of_le hOld (Nat.div_le_div_right (Nat.mul_le_mul_left _ hAdlS))

/-- **Unified `TradeCorePost`**: single unconditional postcondition bundle consumed directly by
    BOTH Op 11 (`HandlerFramesB`) AND Op 23 (`HandlerFramesC`). Combines:
    - `core`: `TradeCoreCorePost` (4-bucket conservation, `SvmMktMaxFrontValid` + origination-cap
      disjunction, implication-form `SvmMktAdlProRataInv`,
      `SvmAdlScaleBound` + `adlMono` (`NoNonBankruptcyAdlDilution`), P4 value conservation,
      and `OtherMktLegsPres` for both portfolios);
    - `cap`: `TradeCoreCapPost` (exact fee, spread, settlement-loss, `svmPflTotalCap`, and
      `SvmPflLegsClean` bounds);
    - `cf`: `CallerFramePres` (stack-frame preservation for caller buffers such as `argsPtr`/`ctxBuf`);
    - `effQty`: `TradeCoreEffQtyPostSym` (`ActiveLegMarginPositive` / positive-effective-quantity
      enforcement on trade opens, partials, and closes). -/
structure TradeCorePost (dData mData fLData fSData : Ptr) (nStack : Nat)
    (mode : UInt8) (qty execPrice : Nat) (allowWideClose : UInt8) (s s' : SvmState) : Prop where
  core   : TradeCoreCorePost dData mData fLData fSData nStack s s'
  cap    : TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose s s'
  cf     : CallerFramePres nStack s s'
  effQty : TradeCoreEffQtyPostSym mData fLData fSData mode s s'

theorem TradeCorePost.mono {dData mData fLData fSData : Ptr} {n1 n2 : Nat}
    {mode : UInt8} {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCorePost dData mData fLData fSData n1 mode qty execPrice allowWideClose s s')
    (hle : n1 ≤ n2) :
    TradeCorePost dData mData fLData fSData n2 mode qty execPrice allowWideClose s s' :=
  ⟨h.core.mono hle, h.cap, h.cf.mono hle, h.effQty⟩

theorem TradeCorePost.symm_pfl {dData mData fLData fSData : Ptr} {n : Nat}
    {mode : UInt8} {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCorePost dData mData fSData fLData n mode qty execPrice allowWideClose s s') :
    TradeCorePost dData mData fLData fSData n mode qty execPrice allowWideClose s s' :=
  ⟨h.core.symm_pfl, h.cap.symm_pfl, h.cf, h.effQty.symm_pfl⟩

/-! #### 5D. Exact Proofs of `kernel_tradeCore_cap_spec`, `kernel_tradeNettedCore_cap_spec`,
              `kernel_tradeCore_spec`, and `kernel_tradeNettedCore_spec` -/

/-- Helper: if `memEqOutside s2.mem s1.mem (MemStackOr R)` where `R` is disjoint from `fX`'s
    entire `PflOff.size` span AND from `mData.{marketId, kLong, kShort}`, then `fX`'s
    `totalCap`, `SvmPflLegsClean`, and `svmPflMktLossSum` are all preserved. -/
private theorem spansDisj_contra {b1 l1 b2 l2 x : UInt64}
    (hd : spansDisjoint b1 l1 b2 l2) (h1 : inSpan b1 l1 x) (h2 : inSpan b2 l2 x) : False :=
  not_inSpan_of_spansDisjoint hd h2 h1

private theorem disj_pfl_preserves_all {mData fX : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX)
    (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisjF : ∀ x, inSpan fX PflOff.size x → ¬ R x)
    (hMidM : s2.readU64 (mData + MktOff.marketId) = s1.readU64 (mData + MktOff.marketId))
    (hKL : s2.readU64 (mData + MktOff.kLong) = s1.readU64 (mData + MktOff.kLong))
    (hKS : s2.readU64 (mData + MktOff.kShort) = s1.readU64 (mData + MktOff.kShort)) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 ∧
    (SvmPflLegsClean fX s1 → SvmPflLegsClean fX s2) ∧
    svmPflMktLossSum mData fX s2 = svmPflMktLossSum mData fX s1 ∧
    (∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fX j
      s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK)) := by
  have hLeg : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fX j
      s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hf hj hMem (fun x hx =>
      hDisjF x (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hj hx)))
  refine ⟨memEqOutside_totalCap_eq hf hMem
            (fun x hx => hDisjF x (hf.inSpan_sub (by decide) hx))
            (fun x hx => hDisjF x (hf.inSpan_sub (by decide) hx)),
          fun hCl j hj hA hR => by
            have ⟨ha, hs, _, hr, _⟩ := hLeg j hj
            rw [hs]; exact hCl j hj (by rw [← ha]; exact hA) (by rw [← hr]; exact hR),
          svmPflMktLossSum_eq_of_slots fun j hj => by
            have ⟨ha, hs, hm', hr, he⟩ := hLeg j hj
            exact svmLegLossAt_eq_of_fields hMidM hKL hKS ha hs hm' hr he,
          hLeg⟩

/-- Helper for `findOrAllocLegSlot`: preserves `totalCap`, `SvmPflLegsClean`, `svmPflMktLossSum`,
    all other slots `j ≠ slot`, and guarantees `active' ≠ 0 ∧ marketId' = mid`. -/
private theorem findOrAllocLegSlot_cap_pres {mData fX mktKey mid slot : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hok : Program.findOrAllocLegSlot fX mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧
    s'.readU8 (Program.legPtrAt fX slot + LegOff.active) ≠ 0 ∧
    s'.readU64 (Program.legPtrAt fX slot + LegOff.marketId) = mid ∧
    svmPflTotalCap fX s' = svmPflTotalCap fX s ∧
    (SvmPflLegsClean fX s → SvmPflLegsClean fX s') ∧
    svmPflMktLossSum mData fX s' = svmPflMktLossSum mData fX s ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) := by
  have ⟨hIdx, _, hMem⟩ := findOrAllocLegSlot_spec fX mktKey mid slot s s' hf hok
  have ⟨_, hAct, hMid, hCase⟩ := findOrAllocLegSlot_leg_props fX mktKey mid slot s s' hf hok
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan (Program.legPtrAt fX slot) PflOff.legStride x)) :=
    memEqOutside_weaken hMem (fun _ h => Or.inr h)
  have hMemF : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem (fun _ h2 => Or.inr (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2)))
  have hMkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMemF fun x hx hr => not_inSpan_of_spansDisjoint hMF hr (hm.inSpan_sub hf' hx)
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdr := legPtrAt_disj_hdr hf hIdx
  have hCap : svmPflTotalCap fX s' = svmPflTotalCap fX s :=
    memEqOutside_totalCap_eq hf hMemW
      (fun x hx h => not_inSpan_of_spansDisjoint hDisjHdr h (hHdrV.inSpan_sub (by decide) hx))
      (fun x hx h => not_inSpan_of_spansDisjoint hDisjHdr h (hHdrV.inSpan_sub (by decide) hx))
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMemW fun _ hx hs =>
      not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) hs hx
  refine ⟨hIdx, hAct, hMid, hCap, fun hCl => ?_, ?_, hOther, hMkt, hMemF⟩
  · rcases hCase with rfl | ⟨_, hSFl, _⟩
    · exact hCl
    · exact svmPflLegsClean_of_single_slot hCl
        (fun j hj hne => by have ⟨ha, hs, _, hr, _⟩ := hOther j hj hne; exact ⟨ha, hs, hr⟩)
        (fun _ _ => hSFl)
  · rcases hCase with rfl | ⟨hA0, hSFl, _⟩
    · rfl
    · refine svmPflMktLossSum_eq_of_slots fun j hj => ?_
      by_cases hEq : j = slot
      · subst hEq
        rw [svmLegLossAt_zero_of_side_flat hSFl, svmLegLossAt_zero_of_inactive hA0]
      · have ⟨ha, hs, hm', hr, he⟩ := hOther j hj hEq
        exact svmLegLossAt_eq_of_fields (hMkt MktOff.marketId (by decide))
          (hMkt MktOff.kLong (by decide)) (hMkt MktOff.kShort (by decide)) ha hs hm' hr he

/-- Helper for `settleAndRefreshLeg` on `fX` slot `slotX`: packages the exact `totalCap` bound,
    `entryK = kSide`, preservation of `other slots`, preservation of `mData.{marketId, kLong, kShort,
    markPrice, tradeFeeBps, maxMoveBps, rewardAccrued}`, and `MemStackOr` containment. -/
private theorem settleAndRefreshLeg_cap_helper {dData mData fX slotX curSlot sf : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fX PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hSp : StackRoom s 56)
    (hAct : s.readU8 (Program.legPtrAt fX slotX + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hok : Program.settleAndRefreshLeg dData mData fX slotX curSlot false s = .ok sf s') :
    let lp := Program.legPtrAt fX slotX
    svmPflTotalCap fX s ≤ svmPflTotalCap fX s' + svmLegLossAt mData fX slotX s ∧
    (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) ∧
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lpj := Program.legPtrAt fX j
      s'.readU8 (lpj + LegOff.active) = s.readU8 (lpj + LegOff.active) ∧
      s'.readU8 (lpj + LegOff.side) = s.readU8 (lpj + LegOff.side) ∧
      s'.readU64 (lpj + LegOff.marketId) = s.readU64 (lpj + LegOff.marketId) ∧
      s'.readU64 (lpj + LegOff.rawBasis) = s.readU64 (lpj + LegOff.rawBasis) ∧
      s'.readU64 (lpj + LegOff.entryK) = s.readU64 (lpj + LegOff.entryK)) ∧
    (s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
     s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧
     s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
     s'.readU64 (mData + MktOff.markPrice) = s.readU64 (mData + MktOff.markPrice) ∧
     s'.readU64 (mData + MktOff.tradeFeeBps) = s.readU64 (mData + MktOff.tradeFeeBps) ∧
     svmMktOpenSpreadCapBps mData s' = svmMktOpenSpreadCapBps mData s ∧
     s'.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fX PflOff.size x)) ∧
    StackStep s s' 56 := by
  have ⟨hCap, hEK, hA, hS, hM, hR⟩ :=
    kernel_settleAndRefreshLeg_cap_and_entryK dData mData fX slotX curSlot sf false s s'
      hd hm hf hIdx hDM hDF hMF hSp hok
  have ⟨hMem, hSt, _⟩ :=
    kernel_settleAndRefreshLeg_spec dData mData fX slotX curSlot sf false s s'
      hd hm hf hIdx hDM hDF hMF hSp hok
  have hLossEq :
      (if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat ∧
          (s.readU64 (mData + if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
            (s.readU64 (Program.legPtrAt fX slotX + LegOff.entryK)).toNat
       then mulDivCeilSatNat (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat
         ((s.readU64 (Program.legPtrAt fX slotX + LegOff.entryK)).toNat -
          (s.readU64 (mData + if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat)
         (POS_SCALE * K_SCALE).toNat else 0) = svmLegLossAt mData fX slotX s := by
    unfold svmLegLossAt; dsimp only; simp [hAct, hMid]
  rw [hLossEq] at hCap
  have hMktField : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumRepaid, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 =>
    hm.memEqOutside_readU64 hf' hMem fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
      · exact Bool.noConfusion hcF
      · exact not_inSpan_of_spansDisjoint hMF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf) (hm.inSpan_sub hf' hx)
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lpj := Program.legPtrAt fX j
      s'.readU8 (lpj + LegOff.active) = s.readU8 (lpj + LegOff.active) ∧
      s'.readU8 (lpj + LegOff.side) = s.readU8 (lpj + LegOff.side) ∧
      s'.readU64 (lpj + LegOff.marketId) = s.readU64 (lpj + LegOff.marketId) ∧
      s'.readU64 (lpj + LegOff.rawBasis) = s.readU64 (lpj + LegOff.rawBasis) ∧
      s'.readU64 (lpj + LegOff.entryK) = s.readU64 (lpj + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMem fun x hx hr => by
      have hxF : inSpan fX PflOff.size x := hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hj hx)
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact Bool.noConfusion hcF
      · rcases h with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) h hx
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem fun _ hx => hx.elim Or.inl fun hr => Or.inr (by
      rcases hr with h | h | h | h | h | h | h | h | h | ⟨hcF, _⟩ | h
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Bool.noConfusion hcF
      · exact Or.inr (Or.inr ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf)))
  exact ⟨hCap, hEK, hA, hS, hM, hR, hOther,
    ⟨hMktField MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.tradeFeeBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     by unfold svmMktOpenSpreadCapBps
        rw [hMktField MktOff.imBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hMktField MktOff.mmBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
     hMktField MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hMemW, hSt⟩

/-- Helper for `freeLegIfEmpty`: preserves `totalCap`, preserves `SvmPflLegsClean` and
    `svmLegLossAt slotX = 0`, preserves all other slots `j ≠ slotX` and all `mData` fields. -/
private theorem freeLegIfEmpty_cap_helper {mData fX slotX : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hok : Program.freeLegIfEmpty fX slotX s = .ok () s') :
    svmPflTotalCap fX s' = svmPflTotalCap fX s ∧
    (SvmPflLegsClean fX s → SvmPflLegsClean fX s') ∧
    (svmLegLossAt mData fX slotX s = 0 → svmLegLossAt mData fX slotX s' = 0) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) := by
  have ⟨hMem, _, hC, hL⟩ := kernel_freeLegIfEmpty_spec fX slotX s s' hf hIdx hok
  have hSt := kernel_freeLegIfEmpty_state fX slotX s s' hf hIdx hok
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (FreeLegFootprint fX slotX)) :=
    memEqOutside_weaken hMem (fun _ h => Or.inr h)
  have hMemF : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem fun _ h2 => Or.inr (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2))
  have hMkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMemF fun x hx hr => not_inSpan_of_spansDisjoint hMF hr (hm.inSpan_sub hf' hx)
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMemW fun _ hx hs =>
      not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) hs hx
  refine ⟨by unfold svmPflTotalCap; rw [hC, hL], fun hCl => ?_, fun hZ => ?_, hOther, hMkt, hMemF⟩
  · rcases hSt with rfl | ⟨_, _, hA0⟩
    · exact hCl
    · exact svmPflLegsClean_of_single_slot hCl
        (fun j hj hne => by have ⟨ha, hs, _, hr, _⟩ := hOther j hj hne; exact ⟨ha, hs, hr⟩)
        (fun hAct _ => absurd hA0 hAct)
  · rcases hSt with rfl | ⟨_, _, hA0⟩
    · exact hZ
    · exact svmLegLossAt_zero_of_inactive hA0

/-- Helper: Mode 0 optional fee deduction + `creditTradeFee` block. -/
private theorem tradeCore_mode0_fee_helper
    {dData mData fLData fSData fee : UInt64} {s9 sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp9r : StackRoom s9 496)
    (hStep : (if fee > 0 then do
        let cL ← loadU64 fLData PflOff.capital
        let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee)
        storeU64 fSData PflOff.capital (cS - fee)
        let __do_lift ← checkedAdd64 fee fee
        let __r ← Program.creditTradeFee dData mData __do_lift
        jp __r
      else jp ()) s9 = .ok () sOut) :
    ∃ s10, StackRoom s10 464 ∧
      svmPflTotalCap fLData s10 + fee.toNat = svmPflTotalCap fLData s9 ∧
      svmPflTotalCap fSData s10 + fee.toNat = svmPflTotalCap fSData s9 ∧
      (s10.readU64 (mData + MktOff.rewardAccrued)).toNat = (s9.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat + fee.toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
        s10.readU64 (mData + o) = s9.readU64 (mData + o)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fLData j
        s10.readU8 (lp + LegOff.active) = s9.readU8 (lp + LegOff.active) ∧
        s10.readU8 (lp + LegOff.side) = s9.readU8 (lp + LegOff.side) ∧
        s10.readU64 (lp + LegOff.marketId) = s9.readU64 (lp + LegOff.marketId) ∧
        s10.readU64 (lp + LegOff.rawBasis) = s9.readU64 (lp + LegOff.rawBasis) ∧
        s10.readU64 (lp + LegOff.entryK) = s9.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fSData j
        s10.readU8 (lp + LegOff.active) = s9.readU8 (lp + LegOff.active) ∧
        s10.readU8 (lp + LegOff.side) = s9.readU8 (lp + LegOff.side) ∧
        s10.readU64 (lp + LegOff.marketId) = s9.readU64 (lp + LegOff.marketId) ∧
        s10.readU64 (lp + LegOff.rawBasis) = s9.readU64 (lp + LegOff.rawBasis) ∧
        s10.readU64 (lp + LegOff.entryK) = s9.readU64 (lp + LegOff.entryK)) ∧
      jp () s10 = .ok () sOut := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hfL.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_S := fun o hf' => (hfS.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  by_cases hFPos : fee > 0
  · simp only [hFPos, ↓reduceIte] at hStep
    have hStep := bind_loadU64_ok hStep; have hStep := bind_loadU64_ok hStep
    have ⟨hReqF, hStep⟩ := bind_require_ok hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hReqF
    have hCLGe : fee.toNat ≤ (s9.readU64 (fLData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp hReqF.1
    have hCSGe : fee.toNat ≤ (s9.readU64 (fSData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp hReqF.2
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, hStL, hStep⟩; rw [storeU64_ok_iff] at hStL
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sb, hStS, hStep⟩; rw [storeU64_ok_iff] at hStS
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hStep with ⟨totF, hAddF, hStep⟩
    rw [checkedAdd64_ok_iff] at hAddF
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s10, hCred, hTail⟩
    have ⟨hMCr, hSpCr, _, _, _, _, hRewCr, _⟩ := kernel_creditTradeFee_spec dData mData totF sb s10 hd hm hDM hCred
    have hSp10 : StackRoom s10 464 := by
      have hEq : s10.stackSp = s9.stackSp := by rw [hSpCr, hStS, hStL]; rfl
      unfold StackRoom at hSp9r ⊢; rw [hEq]; exact ⟨by omega, hSp9r.2⟩
    have hM9_10 : memEqOutside s10.mem s9.mem (MemStackOr (fun x =>
        inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x ∨
        CreditTradeFeeFootprint dData mData x)) := fun x hx => by
      rw [hMCr x (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
          hStS, mem_writeU64_outside_span sa _ x _ (hNW_S PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          hStL, mem_writeU64_outside_span s9 _ x _ (hNW_L PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
    have hCapEqCr : ∀ (fX : Ptr) (hfX : PflPtrValid fX) (hDFX : spansDisjoint dData DexOff.size fX PflOff.size)
        (hMFX : spansDisjoint mData MktOff.size fX PflOff.size) (o : UInt64) (hf' : o.toNat + 8 ≤ PflOff.size.toNat),
        s10.readU64 (fX + o) = sb.readU64 (fX + o) := fun fX hfX hDFX hMFX o hf' =>
      DoStep.readU64_eq_of_mem_eq_outside (hfX.off_noWrap (w := 8) hf' (by decide)).2.1 hMCr fun x hx hr => by
        rcases hr with h | h | h
        · exact spansDisj_contra hDFX (hd.inSpan_sub (by decide) h) (hfX.inSpan_sub hf' hx)
        · exact spansDisj_contra hDFX (hd.inSpan_sub (by decide) h) (hfX.inSpan_sub hf' hx)
        · exact spansDisj_contra hMFX (hm.inSpan_sub (by decide) h) (hfX.inSpan_sub hf' hx)
    have hCL10 : s10.readU64 (fLData + PflOff.capital) = s9.readU64 (fLData + PflOff.capital) - fee := by
      have h1 : sb.readU64 (fLData + PflOff.capital) = sa.readU64 (fLData + PflOff.capital) := by
        rw [hStS]
        exact readU64_eq_of_memEqRange (hNW_L PflOff.capital (by decide)) fun x hx =>
          mem_writeU64_outside_span sa _ x _ (hNW_S PflOff.capital (by decide))
            (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h))
      rw [hCapEqCr fLData hfL hDFL hMFL PflOff.capital (by decide), h1, hStL, SvmState.readU64_writeU64_same]
    have hCS10 : s10.readU64 (fSData + PflOff.capital) = s9.readU64 (fSData + PflOff.capital) - fee := by
      rw [hCapEqCr fSData hfS hDFS hMFS PflOff.capital (by decide), hStS, SvmState.readU64_writeU64_same]
    have hLL10 : s10.readU64 (fLData + PflOff.totalLockedMm) = s9.readU64 (fLData + PflOff.totalLockedMm) :=
      hfL.memEqOutside_readU64 (by decide) hM9_10 fun x hx hr => by
        rcases hr with h | h | (h | h | h)
        · exact spanValid_field_disj hfL (by decide) (by decide) (by decide) hx h
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx)
    have hLS10 : s10.readU64 (fSData + PflOff.totalLockedMm) = s9.readU64 (fSData + PflOff.totalLockedMm) :=
      hfS.memEqOutside_readU64 (by decide) hM9_10 fun x hx hr => by
        rcases hr with h | h | (h | h | h)
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spanValid_field_disj hfS (by decide) (by decide) (by decide) hx h
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
    have hRew10 : (s10.readU64 (mData + MktOff.rewardAccrued)).toNat = (s9.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat + fee.toNat := by
      have hEqSb : sb.readU64 (mData + MktOff.rewardAccrued) = s9.readU64 (mData + MktOff.rewardAccrued) := by
        have h1 : sb.readU64 (mData + MktOff.rewardAccrued) = sa.readU64 (mData + MktOff.rewardAccrued) := by
          rw [hStS]
          exact readU64_eq_of_memEqRange (hNW_M MktOff.rewardAccrued (by decide)) fun x hx =>
            mem_writeU64_outside_span sa _ x _ (hNW_S PflOff.capital (by decide))
              (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub (by decide) hx))
        have h2 : sa.readU64 (mData + MktOff.rewardAccrued) = s9.readU64 (mData + MktOff.rewardAccrued) := by
          rw [hStL]
          exact readU64_eq_of_memEqRange (hNW_M MktOff.rewardAccrued (by decide)) fun x hx =>
            mem_writeU64_outside_span s9 _ x _ (hNW_L PflOff.capital (by decide))
              (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub (by decide) hx))
        exact h1.trans h2
      rw [hRewCr, hEqSb, hAddF.2.2.1]; omega
    refine ⟨s10, hSp10,
      by unfold svmPflTotalCap; rw [hCL10, hLL10, u64_sub_toNat_noWrap hCLGe]; omega,
      by unfold svmPflTotalCap; rw [hCS10, hLS10, u64_sub_toNat_noWrap hCSGe]; omega,
      hRew10,
      fun o hf' d1 => hm.memEqOutside_readU64 hf' hM9_10 fun x hx hr => by
        rcases hr with h | h | (h | h | h)
        · exact not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)
        · exact not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d1 hx h,
      fun j hj => memEqOutside_leg_fields_eq hfL hj hM9_10 fun x hx hr => by
        have hxF := hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)
        rcases hr with h | h | (h | h | h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h)
        · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF,
      fun j hj => memEqOutside_leg_fields_eq hfS hj hM9_10 fun x hx hr => by
        have hxF := hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)
        rcases hr with h | h | (h | h | h)
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF,
      hTail⟩
  · simp only [hFPos, ↓reduceIte] at hStep
    have hF0 : fee.toNat = 0 := by
      have hGe : ¬ (0 < fee.toNat) := fun h => hFPos (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    exact ⟨s9, hSp9r.mono (by omega), by omega, by omega, by omega,
      fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, hStep⟩

/-- Shared preservation helper for `LegRawFootprint mData fX slotX` (`creditLegRaw` & `debitLegRaw`). -/
private theorem legRawFootprint_preserves {mData fX slotX : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fX slotX))) :
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan mData MktOff.size x ∨ inSpan fX PflOff.size x)) := by
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  refine ⟨fun o hf' hDisj => hm.memEqOutside_readU64 hf' hMem fun x hx hr =>
      hr.elim (spanValid_field_disj hm hf' (by decide) hDisj hx)
        (fun h => not_inSpan_of_spansDisjoint hMF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf) (hm.inSpan_sub hf' hx)),
    fun j hj hne => memEqOutside_leg_fields_eq hf hj hMem fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hMF (hm.inSpan_sub (by decide) h) (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hj hx)))
        (fun h => by
          rcases h with h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) h hx),
    memEqOutside_weaken hMem fun _ hx => hx.elim Or.inl fun hr => Or.inr
      (hr.elim (fun h => Or.inl (hm.inSpan_sub (by decide) h))
        (fun h => Or.inr ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf)))⟩

/-- Shared preservation helper for `BilateralReduceFootprint`. -/
private theorem bilateralReduce_preserves {mData fLData fSData slotL slotS : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (BilateralReduceFootprint mData fLData fSData slotL slotS))) :
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) := by
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  refine ⟨fun o hf' d1 d2 d3 d4 d5 d6 d7 => hm.memEqOutside_readU64 hf' hMem fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
      · exact h.elim (spanValid_field_disj hm hf' (by decide) d7 hx)
          (fun h2 => not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdxL h2).subset_pfl hfL) (hm.inSpan_sub hf' hx))
      · exact h.elim (spanValid_field_disj hm hf' (by decide) d7 hx)
          (fun h2 => not_inSpan_of_spansDisjoint hMFS ((syncLegFootprint_sub_pflMut hfS hIdxS h2).subset_pfl hfS) (hm.inSpan_sub hf' hx)),
    fun j hj hne => memEqOutside_leg_fields_eq hfL hj hMem fun x hx hr => by
      have hxF : inSpan fLData PflOff.size x := hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)
      rcases hr with h | h | h | h | h | h | h | h
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · rcases h with h | h
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · rcases h with h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfL hj hIdxL hne) h hx
      · exact h.elim (fun h2 => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h2) hxF)
          (fun h2 => spansDisj_contra hLS hxF ((syncLegFootprint_sub_pflMut hfS hIdxS h2).subset_pfl hfS)),
    fun j hj hne => memEqOutside_leg_fields_eq hfS hj hMem fun x hx hr => by
      have hxF : inSpan fSData PflOff.size x := hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)
      rcases hr with h | h | h | h | h | h | h | h
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact h.elim (fun h2 => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h2) hxF)
          (fun h2 => spansDisj_contra hLS ((syncLegFootprint_sub_pflMut hfL hIdxL h2).subset_pfl hfL) hxF)
      · rcases h with h | h
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · rcases h with h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfS hj hIdxS hne) h hx⟩

/-- Mode 0 (`tradeCore`) exact capital/fee/spread/loss + positive-effQty proof (factored via `creditLegRaw`). -/
private theorem tradeCore_mode0_cap_spec
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {sClk sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 696)
    (hQtyPos : 0 < qty.toNat)
    (hMode0 : (do
      SolanaM.require (sClk.readU8 (mData + MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
      Program.checkOracleFresh mData curSlot
      let slotL ← Program.findOrAllocLegSlot fLData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
      let slotS ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
      let sL ← loadU8 (Program.legPtrAt fLData slotL) LegOff.side
      let sS ← loadU8 (Program.legPtrAt fSData slotS) LegOff.side
      SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
      SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
      Program.applyExecSpread mData fLData fSData qty execPrice
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong
      let rS ← loadU64 mData MktOff.rawBasisShort
      let maxOi ← loadU64 mData MktOff.maxOi
      let oiL' ← checkedAdd64 oiL qty
      let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (decide (oiL' ≤ maxOi) && decide (oiS' ≤ maxOi)) PErr.oiLimitExceeded
      let markP ← loadU64 mData MktOff.markPrice
      let openNot ← Math.mulDiv64Ceil (if oiL' > oiS' then oiL' else oiS') markP POS_SCALE
      SolanaM.require (decide (openNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
      let rawAddL ← Program.postAdlRawAddU64 qty oiL rL
      let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL
      let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (decide (rL' ≤ MAX_RAW) && decide (rS' ≤ MAX_RAW) && decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.oiLimitExceeded
      let adlL' ← Program.deriveAdlU64 oiL' rL'
      let adlS' ← Program.deriveAdlU64 oiS' rS'
      let __do_lift ← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis
      let newRawL ← checkedAdd64 __do_lift rawAddL
      let __do_lift ← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis
      let newRawS ← checkedAdd64 __do_lift rawAddS
      let __do_lift ← Math.mulDiv64 newRawL adlL' ADL_ONE
      let __do_lift_1 ← Math.mulDiv64 newRawS adlS' ADL_ONE
      SolanaM.require (decide (__do_lift > 0) && decide (__do_lift_1 > 0)) PErr.invalidParams
      let __do_lift ← loadU64 mData MktOff.tradeFeeBps
      let fee ← Program.computeMarginReq qty markP __do_lift
      if fee > 0 then do
        let cL ← loadU64 fLData PflOff.capital
        let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee)
        storeU64 fSData PflOff.capital (cS - fee)
        let __do_lift ← checkedAdd64 fee fee
        Program.creditTradeFee dData mData __do_lift
      else pure ()
      storeU64 mData MktOff.oiLong oiL'
      storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'
      storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong adlL'
      storeU64 mData MktOff.adlShort adlS'
      Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
      Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot) sClk = .ok () sOut) :
    ∃ sBody, sOut.mem = sBody.mem ∧
      TradeCoreCapPost mData fLData fSData 0 qty.toNat execPrice.toNat 0 sClk sBody ∧
      TradeCoreEffQtyPost mData fLData fSData 0 sClk sBody := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have ⟨_, hMode0⟩ := bind_require_ok hMode0
  rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hMode0 with ⟨_, _, hMode0⟩
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotL, s1, hFL, hMode0⟩
  have pFL := findOrAllocLegSlot_cap_pres hm hfL hMFL hFL
  have hSp1 : StackRoom s1 696 := by
    have ⟨_, hSpEq, _⟩ := findOrAllocLegSlot_spec fLData mktKeyPtr _ slotL sClk s1 hfL hFL
    unfold StackRoom at hSpClk ⊢; rw [hSpEq]; exact hSpClk
  have pS01 := disj_pfl_preserves_all hfS pFL.2.2.2.2.2.2.2.2 (fun x hx hr => spansDisj_contra hLS hr hx)
    (pFL.2.2.2.2.2.2.2.1 MktOff.marketId (by decide)) (pFL.2.2.2.2.2.2.2.1 MktOff.kLong (by decide)) (pFL.2.2.2.2.2.2.2.1 MktOff.kShort (by decide))
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotS, s2, hFS, hMode0⟩
  have pFS := findOrAllocLegSlot_cap_pres hm hfS hMFS hFS
  have hSp2 : StackRoom s2 696 := by
    have ⟨_, hSpEq, _⟩ := findOrAllocLegSlot_spec fSData mktKeyPtr _ slotS s1 s2 hfS hFS
    unfold StackRoom at hSp1 ⊢; rw [hSpEq]; exact hSp1
  have pL12 := disj_pfl_preserves_all hfL pFS.2.2.2.2.2.2.2.2 (fun x hx hr => spansDisj_contra hLS hx hr)
    (pFS.2.2.2.2.2.2.2.1 MktOff.marketId (by decide)) (pFS.2.2.2.2.2.2.2.1 MktOff.kLong (by decide)) (pFS.2.2.2.2.2.2.2.1 MktOff.kShort (by decide))
  have hMkt02 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s2.readU64 (mData + o) = sClk.readU64 (mData + o) :=
    fun o hf' => (pFS.2.2.2.2.2.2.2.1 o hf').trans (pFL.2.2.2.2.2.2.2.1 o hf')
  have hMode0 := bind_loadU8_ok hMode0; have hMode0 := bind_loadU8_ok hMode0
  have ⟨hReqSL, hMode0⟩ := bind_require_ok hMode0; have ⟨hReqSS, hMode0⟩ := bind_require_ok hMode0
  simp only [Bool.or_eq_true, beq_iff_eq] at hReqSL hReqSS
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s3, hSetL, hMode0⟩
  have pSetL := settleAndRefreshLeg_cap_helper hd hm hfL pFL.1 hDM hDFL hMFL (hSp2.mono (by omega))
    (by rw [(pL12.2.2.2 slotL pFL.1).1]; exact pFL.2.1)
    (by rw [(pL12.2.2.2 slotL pFL.1).2.2.1, pFL.2.2.1, hMkt02 MktOff.marketId (by decide)]) hSetL
  have hSp3 : StackRoom s3 640 := pSetL.2.2.2.2.2.2.2.2.2.room_after (need := 640) hSp2
  have pS23 := disj_pfl_preserves_all hfS pSetL.2.2.2.2.2.2.2.2.1 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFS h hx
      · exact spansDisj_contra hMFS h hx
      · exact spansDisj_contra hLS h hx) pSetL.2.2.2.2.2.2.2.1.1 pSetL.2.2.2.2.2.2.2.1.2.1 pSetL.2.2.2.2.2.2.2.1.2.2.1
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s4, hSetS, hMode0⟩
  have pSetS := settleAndRefreshLeg_cap_helper hd hm hfS pFS.1 hDM hDFS hMFS (hSp3.mono (by omega))
    (by rw [(pS23.2.2.2 slotS pFS.1).1]; exact pFS.2.1)
    (by rw [(pS23.2.2.2 slotS pFS.1).2.2.1, pFS.2.2.1, pSetL.2.2.2.2.2.2.2.1.1, hMkt02 MktOff.marketId (by decide)]) hSetS
  have hSp4 : StackRoom s4 584 := pSetS.2.2.2.2.2.2.2.2.2.room_after (need := 584) hSp3
  have pL34 := disj_pfl_preserves_all hfL pSetS.2.2.2.2.2.2.2.2.1 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFL h hx
      · exact spansDisj_contra hMFL h hx
      · exact spansDisj_contra hLS hx h) pSetS.2.2.2.2.2.2.2.1.1 pSetS.2.2.2.2.2.2.2.1.2.1 pSetS.2.2.2.2.2.2.2.1.2.2.1
  -- Spread
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s5, hSpr, hMode0⟩
  have ⟨hMSpr, hStSpr, _, hClamp, spL, spS, hSpLe, hCL5, hCS5⟩ :=
    kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s4 s5 hfL hfS hLS (hSp4.mono (by omega)) hSpr
  have hSp5 : StackRoom s5 568 := hStSpr.room_after (need := 568) hSp4
  have hMkt45 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s5.readU64 (mData + o) = s4.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
        (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
  have hLegL45 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fLData j
      s5.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) ∧
      s5.readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) ∧
      s5.readU64 (lp + LegOff.marketId) = s4.readU64 (lp + LegOff.marketId) ∧
      s5.readU64 (lp + LegOff.rawBasis) = s4.readU64 (lp + LegOff.rawBasis) ∧
      s5.readU64 (lp + LegOff.entryK) = s4.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfL hj hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)) (hfS.inSpan_sub (by decide) h))
  have hLegS45 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fSData j
      s5.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) ∧
      s5.readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) ∧
      s5.readU64 (lp + LegOff.marketId) = s4.readU64 (lp + LegOff.marketId) ∧
      s5.readU64 (lp + LegOff.rawBasis) = s4.readU64 (lp + LegOff.rawBasis) ∧
      s5.readU64 (lp + LegOff.entryK) = s4.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfS hj hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h))
  have hCapL45 : svmPflTotalCap fLData s5 + spL = svmPflTotalCap fLData s4 + spS := by
    have hL : s5.readU64 (fLData + PflOff.totalLockedMm) = s4.readU64 (fLData + PflOff.totalLockedMm) :=
      hfL.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
        hr.elim (spanValid_field_disj hfL (by decide) (by decide) (by decide) hx)
          (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h))
    unfold svmPflTotalCap; rw [hL]; omega
  have hCapS45 : svmPflTotalCap fSData s5 + spS = svmPflTotalCap fSData s4 + spL := by
    have hL : s5.readU64 (fSData + PflOff.totalLockedMm) = s4.readU64 (fSData + PflOff.totalLockedMm) :=
      hfS.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
        hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
          (spanValid_field_disj hfS (by decide) (by decide) (by decide) hx)
    unfold svmPflTotalCap; rw [hL]; omega
  -- Pure math + fee computation (`s5 → s9`)
  have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiL', _, hMode0⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiS', _, hMode0⟩
  have ⟨_, hMode0⟩ := bind_require_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s6, hON, hMode0⟩
  have ⟨_, _, _, _, _, hSt56, hA56, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ POS_SCALE _ s5 s6 (hSp5.mono (by omega)) hON
  have ⟨_, hMode0⟩ := bind_require_ok hMode0
  have hSp6 : StackRoom s6 560 := hSt56.room_after (need := 560) hSp5
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddL, s7, hRAL, hMode0⟩
  have ⟨hA67, hSt67, _, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddL s6 s7 (hSp6.mono (by omega)) hRAL
  have hSp7 : StackRoom s7 552 := hSt67.room_after (need := 552) hSp6
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddS, s8, hRAS, hMode0⟩
  have ⟨hA78, hSt78, _, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddS s7 s8 (hSp7.mono (by omega)) hRAS
  have hSp8 : StackRoom s8 544 := hSt78.room_after (need := 544) hSp7
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rL', _, hMode0⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rS', _, hMode0⟩
  have ⟨_, hMode0⟩ := bind_require_ok hMode0
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlL', s8a, hDL, hMode0⟩
  have ⟨_, hADL, hStDL⟩ := deriveAdlU64_spec oiL' rL' adlL' s8 s8a (hSp8.mono (by omega)) hDL
  have hSp8a : StackRoom s8a 536 := hStDL.room_after (need := 536) hSp8
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlS', s8b, hDS, hMode0⟩
  have ⟨_, hADS, hStDS⟩ := deriveAdlU64_spec oiS' rS' adlS' s8a s8b (hSp8a.mono (by omega)) hDS
  have hSp8b : StackRoom s8b 528 := hStDS.room_after (need := 528) hSp8a
  have hMode0 := bind_loadU64_ok hMode0
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨newRawL, hAddRL, hMode0⟩
  have hMode0 := bind_loadU64_ok hMode0
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨newRawS, hAddRS, hMode0⟩
  rw [checkedAdd64_ok_iff] at hAddRL hAddRS
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨effL, s8c, hEL, hMode0⟩
  have ⟨_, hELVal, _, _, hStEL, hAEL, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawL adlL' ADL_ONE effL s8b s8c (hSp8b.mono (by omega)) hEL
  rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hELVal
  have hSp8c : StackRoom s8c 520 := hStEL.room_after (need := 520) hSp8b
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨effS, s8d, hES, hMode0⟩
  have ⟨_, hESVal, _, _, hStES, hAES, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawS adlS' ADL_ONE effS s8c s8d (hSp8c.mono (by omega)) hES
  rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hESVal
  have hSp8d : StackRoom s8d 512 := hStES.room_after (need := 512) hSp8c
  have ⟨hEffPosB, hMode0⟩ := bind_require_ok hMode0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEffPosB
  have hEffLPos : 0 < mulDivNat newRawL.toNat adlL'.toNat ADL_ONE.toNat := by
    rw [← hELVal]; exact UInt64.lt_iff_toNat_lt.mp hEffPosB.1
  have hEffSPos : 0 < mulDivNat newRawS.toNat adlS'.toNat ADL_ONE.toNat := by
    rw [← hESVal]; exact UInt64.lt_iff_toNat_lt.mp hEffPosB.2
  have hNewRawLPos : 0 < newRawL.toNat := by
    by_cases h0 : newRawL.toNat = 0
    · rw [h0] at hEffLPos; unfold mulDivNat at hEffLPos; simp at hEffLPos
    · omega
  have hNewRawSPos : 0 < newRawS.toNat := by
    by_cases h0 : newRawS.toNat = 0
    · rw [h0] at hEffSPos; unfold mulDivNat at hEffSPos; simp at hEffSPos
    · omega
  have hMode0 := bind_loadU64_ok hMode0
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨fee, s9, hFee, hMode0⟩
  have ⟨hFeeEq, hA89, hSt89⟩ := computeMarginReq_spec qty _ _ fee s8d s9 (hSp8d.mono (by omega)) hFee
  have hSp9 : StackRoom s9 496 := hSt89.room_after (need := 496) hSp8d
  have hA56' : AccMemUnchanged s5 s6 := hA56
  have hAEL' : AccMemUnchanged s8b s8c := hAEL
  have hAES' : AccMemUnchanged s8c s8d := hAES
  have hA58b : AccMemUnchanged s5 s8b := (((hA56'.trans hA67).trans hA78).trans hADL).trans hADS
  have hA58d : AccMemUnchanged s5 s8d := (hA58b.trans hAEL').trans hAES'
  have hA59 : AccMemUnchanged s5 s9 := hA58d.trans hA89
  have hFeeLe : fee.toNat ≤ maxTradeFeeNat 0 qty.toNat (s4.readU64 (mData + MktOff.markPrice)).toNat
      (s4.readU64 (mData + MktOff.tradeFeeBps)).toNat := by
    rw [hFeeEq, memEqOutside_acc_readU64_eq hm (o := MktOff.tradeFeeBps) (by decide) hA58d,
        hMkt45 MktOff.markPrice (by decide), hMkt45 MktOff.tradeFeeBps (by decide)]
    exact Nat.le_refl _
  -- Fee block (`s9 → s10`)
  rcases tradeCore_mode0_fee_helper hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp9 hMode0 with
    ⟨s10, hSp10, hCapL9_10, hCapS9_10, hRew9_10, hMkt9_10, hLegL9_10, hLegS9_10, hMode0⟩
  -- 6 market OI/rawBasis/ADL stores (`s10 → s11`)
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st1, w1, hMode0⟩; rw [storeU64_ok_iff] at w1
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st2, w2, hMode0⟩; rw [storeU64_ok_iff] at w2
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st3, w3, hMode0⟩; rw [storeU64_ok_iff] at w3
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st4, w4, hMode0⟩; rw [storeU64_ok_iff] at w4
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st5, w5, hMode0⟩; rw [storeU64_ok_iff] at w5
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s11, w6, hMode0⟩; rw [storeU64_ok_iff] at w6
  have hM10_11 : memEqOutside s11.mem s10.mem (MemStackOr (fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)) := fun x hx => by
    rw [w6, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
        w5, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        w4, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        w3, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        w2, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        w1, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
  have hM10_11M : memEqOutside s11.mem s10.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) :=
    memEqOutside_weaken hM10_11 fun _ h => h.elim Or.inl fun hr => Or.inr (by
      rcases hr with h | h | h | h | h | h <;> exact hm.inSpan_sub (by decide) h)
  have hMkt10_11 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      s11.readU64 (mData + o) = s10.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 =>
    hm.memEqOutside_readU64 hf' hM10_11 fun x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
  have hAdlL11 : s11.readU64 (mData + MktOff.adlLong) = adlL' := by
    have h1 : s11.readU64 (mData + MktOff.adlLong) = st5.readU64 (mData + MktOff.adlLong) := by
      rw [w6]; exact readU64_eq_of_memEqRange (hNW_M MktOff.adlLong (by decide)) fun x hx =>
        mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlShort (by decide)) (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
    rw [h1, w5]; exact SvmState.readU64_writeU64_same _ _ _
  have hAdlS11 : s11.readU64 (mData + MktOff.adlShort) = adlS' := by
    rw [w6]; exact SvmState.readU64_writeU64_same _ _ _
  have hSp11 : StackRoom s11 464 := by unfold StackRoom at hSp10 ⊢; rw [w6, w5, w4, w3, w2, w1]; exact hSp10
  have pL10_11 := disj_pfl_preserves_all hfL hM10_11M (fun x hx hr => spansDisj_contra hMFL hr hx)
    (hMkt10_11 MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hMkt10_11 MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hMkt10_11 MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have pS10_11 := disj_pfl_preserves_all hfS hM10_11M (fun x hx hr => spansDisj_contra hMFS hr hx)
    (hMkt10_11 MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hMkt10_11 MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hMkt10_11 MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  -- Factored `creditLegRaw` × 2 (`s11 → s12 → s13`)
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s12, hCrL, hMode0⟩
  have ⟨hMCrL, hStCrL, hRawL12, hSideL12, hEKL12, _, hActL12, hMidL12, hCapL12, _⟩ :=
    kernel_creditLegRaw_spec mData fLData slotL SIDE_LONG rawAddL curSlot s11 s12 hm hfL pFL.1 hMFL (hSp11.mono (by omega)) hCrL
  have ⟨hMkt11_12, hOthL11_12, hMCrLW⟩ := legRawFootprint_preserves hm hfL pFL.1 hMFL hMCrL
  have hSp12 : StackRoom s12 424 := hStCrL.room_after (need := 424) hSp11
  have pS11_12 := disj_pfl_preserves_all hfS hMCrLW (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFS h hx) (fun h => spansDisj_contra hLS h hx))
    (hMkt11_12 MktOff.marketId (by decide) (by decide)) (hMkt11_12 MktOff.kLong (by decide) (by decide)) (hMkt11_12 MktOff.kShort (by decide) (by decide))
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s13, hCrS, hMode0⟩
  have ⟨hMCrS, hStCrS, hRawS13, hSideS13, hEKS13, _, hActS13, hMidS13, hCapS13, _⟩ :=
    kernel_creditLegRaw_spec mData fSData slotS SIDE_SHORT rawAddS curSlot s12 s13 hm hfS pFS.1 hMFS (hSp12.mono (by omega)) hCrS
  have ⟨hMkt12_13, hOthS12_13, hMCrSW⟩ := legRawFootprint_preserves hm hfS pFS.1 hMFS hMCrS
  have hSp13 : StackRoom s13 384 := hStCrS.room_after (need := 384) hSp12
  have pL12_13 := disj_pfl_preserves_all hfL hMCrSW (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFL h hx) (fun h => spansDisj_contra hLS hx h))
    (hMkt12_13 MktOff.marketId (by decide) (by decide)) (hMkt12_13 MktOff.kLong (by decide) (by decide)) (hMkt12_13 MktOff.kShort (by decide) (by decide))
  -- `requirePortfolioIm` × 2 (`s13 → sOut`)
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s14, hImL, hImS⟩
  have ⟨hA13_14, hSt13_14, hImL13⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13.mono (by omega)) hImL
  have hSp14 : StackRoom s14 192 := hSt13_14.room_after (need := 192) hSp13
  let sBody := sOut
  have ⟨hA14_B, _, hImS14⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s14 sBody hfS hSp14 hImS
  have hA13_B : AccMemUnchanged s13 sBody := hA13_14.trans hA14_B
  have hImLPost : (sBody.readU64 (fLData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fLData sBody := by
    rw [memEqOutside_acc_readU64_eq hfL (by decide) hA13_B, accMem_preserves_totalCap hfL hA13_B]
    exact hImL13
  have hImSPost : (sBody.readU64 (fSData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fSData sBody := by
    rw [memEqOutside_acc_readU64_eq hfS (by decide) hA14_B, accMem_preserves_totalCap hfS hA14_B]
    exact hImS14
  have hMemLog : sOut.mem = sBody.mem := rfl
  -- Assemble market/leg/capital facts at `sBody`
  have hMkt4_11 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      s11.readU64 (mData + o) = s4.readU64 (mData + o) := fun o hf' dr d1 d2 d3 d4 d5 d6 => by
    rw [hMkt10_11 o hf' d1 d2 d3 d4 d5 d6, hMkt9_10 o hf' dr, memEqOutside_acc_readU64_eq hm hf' hA59, hMkt45 o hf']
  have hMkt4_B : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      sBody.readU64 (mData + o) = s4.readU64 (mData + o) := fun o hf' dr d1 d2 d3 d4 d5 d6 da => by
    rw [memEqOutside_acc_readU64_eq hm hf' hA13_B, hMkt12_13 o hf' da, hMkt11_12 o hf' da, hMkt4_11 o hf' dr d1 d2 d3 d4 d5 d6]
  have hMkt04_mp : s4.readU64 (mData + MktOff.markPrice) = sClk.readU64 (mData + MktOff.markPrice) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.1, hMkt02 MktOff.markPrice (by decide)]
  have hMkt04_bps : s4.readU64 (mData + MktOff.tradeFeeBps) = sClk.readU64 (mData + MktOff.tradeFeeBps) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.1, hMkt02 MktOff.tradeFeeBps (by decide)]
  have hMkt04_mmb : svmMktOpenSpreadCapBps mData s4 = svmMktOpenSpreadCapBps mData sClk := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.1]
    unfold svmMktOpenSpreadCapBps
    rw [hMkt02 MktOff.imBps (by decide), hMkt02 MktOff.mmBps (by decide)]
  have hMkt04_rew : s4.readU64 (mData + MktOff.rewardAccrued) = sClk.readU64 (mData + MktOff.rewardAccrued) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.2, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.2, hMkt02 MktOff.rewardAccrued (by decide)]
  have hAdlLB : sBody.readU64 (mData + MktOff.adlLong) = adlL' := by
    rw [memEqOutside_acc_readU64_eq hm (by decide) hA13_B, hMkt12_13 MktOff.adlLong (by decide) (by decide),
        hMkt11_12 MktOff.adlLong (by decide) (by decide), hAdlL11]
  have hAdlSB : sBody.readU64 (mData + MktOff.adlShort) = adlS' := by
    rw [memEqOutside_acc_readU64_eq hm (by decide) hA13_B, hMkt12_13 MktOff.adlShort (by decide) (by decide),
        hMkt11_12 MktOff.adlShort (by decide) (by decide), hAdlS11]
  have hRewB : (sBody.readU64 (mData + MktOff.rewardAccrued)).toNat = (sClk.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat + fee.toNat := by
    rw [memEqOutside_acc_readU64_eq hm (by decide) hA13_B, hMkt12_13 MktOff.rewardAccrued (by decide) (by decide),
        hMkt11_12 MktOff.rewardAccrued (by decide) (by decide),
        hMkt10_11 MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hRew9_10, memEqOutside_acc_readU64_eq hm (by decide) hA59, hMkt45 MktOff.rewardAccrued (by decide), hMkt04_rew]
  -- Chain leg fields from `s4 → s11`
  have hLegL4_11 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fLData j
      s11.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) ∧
      s11.readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) ∧
      s11.readU64 (lp + LegOff.marketId) = s4.readU64 (lp + LegOff.marketId) ∧
      s11.readU64 (lp + LegOff.rawBasis) = s4.readU64 (lp + LegOff.rawBasis) ∧
      s11.readU64 (lp + LegOff.entryK) = s4.readU64 (lp + LegOff.entryK) := fun j hj => by
    have p1 := hLegL45 j hj; have p2 := accMem_preserves_leg_fields hfL hj hA59
    have p3 := hLegL9_10 j hj; have p4 := pL10_11.2.2.2 j hj
    exact ⟨p4.1.trans (p3.1.trans (p2.1.trans p1.1)), p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)),
      p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)),
      p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)),
      p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))⟩
  have hLegS4_12 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fSData j
      s12.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) ∧
      s12.readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) ∧
      s12.readU64 (lp + LegOff.marketId) = s4.readU64 (lp + LegOff.marketId) ∧
      s12.readU64 (lp + LegOff.rawBasis) = s4.readU64 (lp + LegOff.rawBasis) ∧
      s12.readU64 (lp + LegOff.entryK) = s4.readU64 (lp + LegOff.entryK) := fun j hj => by
    have p1 := hLegS45 j hj; have p2 := accMem_preserves_leg_fields hfS hj hA59
    have p3 := hLegS9_10 j hj; have p4 := pS10_11.2.2.2 j hj; have p5 := pS11_12.2.2.2 j hj
    exact ⟨p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1))),
      p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1))),
      p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1))),
      p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))),
      p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)))⟩
  have hOthL2_B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      sBody.readU8 (lp + LegOff.active) = s2.readU8 (lp + LegOff.active) ∧
      sBody.readU8 (lp + LegOff.side) = s2.readU8 (lp + LegOff.side) ∧
      sBody.readU64 (lp + LegOff.marketId) = s2.readU64 (lp + LegOff.marketId) ∧
      sBody.readU64 (lp + LegOff.rawBasis) = s2.readU64 (lp + LegOff.rawBasis) ∧
      sBody.readU64 (lp + LegOff.entryK) = s2.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetL.2.2.2.2.2.2.1 j hj hne; have p2 := pL34.2.2.2 j hj; have p3 := hLegL4_11 j hj
    have p4 := hOthL11_12 j hj hne; have p5 := pL12_13.2.2.2 j hj; have p6 := accMem_preserves_leg_fields hfL hj hA13_B
    exact ⟨p6.1.trans (p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1)))),
      p6.2.1.trans (p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)))),
      p6.2.2.1.trans (p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)))),
      p6.2.2.2.1.trans (p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)))),
      p6.2.2.2.2.trans (p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))))⟩
  have hOthS3_B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      sBody.readU8 (lp + LegOff.active) = s3.readU8 (lp + LegOff.active) ∧
      sBody.readU8 (lp + LegOff.side) = s3.readU8 (lp + LegOff.side) ∧
      sBody.readU64 (lp + LegOff.marketId) = s3.readU64 (lp + LegOff.marketId) ∧
      sBody.readU64 (lp + LegOff.rawBasis) = s3.readU64 (lp + LegOff.rawBasis) ∧
      sBody.readU64 (lp + LegOff.entryK) = s3.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetS.2.2.2.2.2.2.1 j hj hne; have p2 := hLegS4_12 j hj
    have p3 := hOthS12_13 j hj hne; have p4 := accMem_preserves_leg_fields hfS hj hA13_B
    exact ⟨p4.1.trans (p3.1.trans (p2.1.trans p1.1)), p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)),
      p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)),
      p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)),
      p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))⟩
  -- Slot L & S values at `sBody`
  have hSlotL12_B := accMem_preserves_leg_fields hfL pFL.1 hA13_B
  have hSlotS13_B := accMem_preserves_leg_fields hfS pFS.1 hA13_B
  have hRawL11Eq : s11.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = s8b.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) := by
    rw [(hLegL4_11 slotL pFL.1).2.2.2.1, (accMem_preserves_leg_fields hfL pFL.1 hA58b).2.2.2.1, (hLegL45 slotL pFL.1).2.2.2.1]
  have hRawS12Eq : s12.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) = s8b.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) := by
    rw [(hLegS4_12 slotS pFS.1).2.2.2.1, (accMem_preserves_leg_fields hfS pFS.1 hA58b).2.2.2.1, (hLegS45 slotS pFS.1).2.2.2.1]
  have hRawLBNat : (sBody.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat = newRawL.toNat := by
    rw [hSlotL12_B.2.2.2.1, (pL12_13.2.2.2 slotL pFL.1).2.2.2.1, hRawL12, hRawL11Eq, hAddRL.2.2.1]
  have hRawSBNat : (sBody.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat = newRawS.toNat := by
    rw [hSlotS13_B.2.2.2.1, hRawS13, hRawS12Eq, hAddRS.2.2.1]
  have hSideL11Eq : s11.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) := by
    rw [(hLegL4_11 slotL pFL.1).2.1, (pL34.2.2.2 slotL pFL.1).2.1, pSetL.2.2.2.1]
  have hSideS12Eq : s12.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) := by
    rw [(hLegS4_12 slotS pFS.1).2.1, pSetS.2.2.2.1, (pS23.2.2.2 slotS pFS.1).2.1]
  have hSideLOut : sBody.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
    rw [hSlotL12_B.2.1, (pL12_13.2.2.2 slotL pFL.1).2.1, hSideL12, hSideL11Eq]
    rcases hReqSL with h | h <;> simp [h]
  have hSideSOut : sBody.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
    rw [hSlotS13_B.2.1, hSideS13, hSideS12Eq]
    rcases hReqSS with h | h <;> simp [h]
  have hMid0B : sBody.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId) := by
    rw [hMkt4_B MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1, hMkt02 MktOff.marketId (by decide)]
  have hEffPost : TradeCoreEffQtyPost mData fLData fSData 0 sClk sBody := by
    have hSNeL : SIDE_SHORT ≠ SIDE_LONG := by decide
    refine ⟨fun _ => ⟨⟨slotL, slotS, pFL.1, pFS.1, hSideLOut, hSideSOut,
      by rw [hRawLBNat]; exact hNewRawLPos, by rw [hRawLBNat, hAdlLB]; exact hEffLPos,
      by rw [hRawSBNat]; exact hNewRawSPos, by rw [hRawSBNat, hAdlSB]; exact hEffSPos⟩,
      fun hMono => ⟨?_, ?_⟩⟩,
      fun h => absurd h (by decide),
      fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
    · exact svmPflMktEffQtyPos_of_single_slot hMid0B hMono.1 hMono.2
        (fun j hj hne => by
          have p1 := pFL.2.2.2.2.2.2.1 j hj hne; have p2 := pL12.2.2.2 j hj; have p3 := hOthL2_B j hj hne
          exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
            p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)⟩)
        (fun _ _ _ => by rw [hSideLOut, hRawLBNat, hAdlLB]; simp only [↓reduceIte]; exact hEffLPos)
    · exact svmPflMktEffQtyPos_of_single_slot hMid0B hMono.1 hMono.2
        (fun j hj hne => by
          have p0 := pS01.2.2.2 j hj; have p1 := pFS.2.2.2.2.2.2.1 j hj hne; have p2 := pS23.2.2.2 j hj; have p3 := hOthS3_B j hj hne
          exact ⟨p3.1.trans (p2.1.trans (p1.1.trans p0.1)), p3.2.1.trans (p2.2.1.trans (p1.2.1.trans p0.2.1)),
            p3.2.2.1.trans (p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1)),
            p3.2.2.2.1.trans (p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1))⟩)
        (fun _ _ _ => by rw [hSideSOut, hRawSBNat, hAdlSB]; simp only [hSNeL, ↓reduceIte]; exact hEffSPos)
  have hCapL_4B : svmPflTotalCap fLData sBody + fee.toNat + spL = svmPflTotalCap fLData s4 + spS := by
    have h1 := accMem_preserves_totalCap hfL hA13_B; have h2 := pL12_13.1
    have h3 : svmPflTotalCap fLData s12 = svmPflTotalCap fLData s11 := hCapL12
    have h4 := pL10_11.1; have h5 := accMem_preserves_totalCap hfL hA59; omega
  have hCapS_4B : svmPflTotalCap fSData sBody + fee.toNat + spS = svmPflTotalCap fSData s4 + spL := by
    have h1 := accMem_preserves_totalCap hfS hA13_B
    have h2 : svmPflTotalCap fSData s13 = svmPflTotalCap fSData s12 := hCapS13
    have h3 := pS11_12.1; have h4 := pS10_11.1; have h5 := accMem_preserves_totalCap hfS hA59; omega
  let lossL := svmLegLossAt mData fLData slotL s2
  let lossS := svmLegLossAt mData fSData slotS s3
  refine ⟨sBody, hMemLog, ⟨hQtyPos, Or.inl rfl, fun _ hNe => ?_, fun _ => hImLPost, fun _ => hImSPost,
    ⟨fun h => absurd h (by decide), fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩,
    fun hCl => ?_, fun hCl => ?_,
    lossL, lossS, fee.toNat, fee.toNat, spL, spS,
    by rw [← hMkt04_mp, ← hMkt04_bps]; exact hFeeLe,
    by rw [← hMkt04_mp, ← hMkt04_bps]; exact hFeeLe,
    by omega,
    by rw [← hMkt04_mp]; exact hSpLe,
    by have := pFL.2.2.2.1; have := pL12.1; have := pSetL.1; have := pL34.1; omega,
    by have := pS01.1; have := pFS.2.2.2.1; have := pS23.1; have := pSetS.1; omega,
    fun _ => by rw [← pFL.2.2.2.2.2.1, ← pL12.2.2.1]; exact svmLegLossAt_le_sum pFL.1,
    fun _ => by rw [← pS01.2.2.1, ← pFS.2.2.2.2.2.1, ← pS23.2.2.1]; exact svmLegLossAt_le_sum pFS.1,
    fun hCl => ?_, fun hCl => ?_⟩, hEffPost⟩
  · have hC := hClamp rfl (fun h => hNe (by rw [h]; rfl))
    rw [hMkt04_mp, hMkt04_mmb] at hC; exact hC
  · exact svmPflLegsClean_of_single_slot (pL12.2.1 (pFL.2.2.2.2.1 hCl))
      (fun j hj hne => by have p := hOthL2_B j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => by have := congrArg UInt64.toNat hR; rw [hRawLBNat] at this; change newRawL.toNat = 0 at this; omega)
  · exact svmPflLegsClean_of_single_slot (pS23.2.1 (pFS.2.2.2.2.1 (pS01.2.1 hCl)))
      (fun j hj hne => by have p := hOthS3_B j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => by have := congrArg UInt64.toNat hR; rw [hRawSBNat] at this; change newRawS.toNat = 0 at this; omega)
  · have hZ : svmLegLossAt mData fLData slotL sBody = 0 := by
      apply svmLegLossAt_zero_of_entryK_eq
      rw [hSideLOut, hSlotL12_B.2.2.2.2, (pL12_13.2.2.2 slotL pFL.1).2.2.2.2, hEKL12, hSideL11Eq]; simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hFl : (s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_FLAT) = true
      · simp only [hFl, ↓reduceIte]
        rw [hMkt4_B MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hMkt4_11 MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      · simp only [hFl, Bool.false_eq_true, ↓reduceIte]
        have hNeFl : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ≠ SIDE_FLAT := fun h => hFl (beq_iff_eq.mpr h)
        have hIsL := hReqSL.elim (fun h => absurd h hNeFl) id
        have hRPos2 : 0 < (s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat := by
          by_cases h0 : (s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat = 0
          · exact absurd (pL12.2.1 (pFL.2.2.2.2.1 hCl) slotL pFL.1 (by rw [(pL12.2.2.2 slotL pFL.1).1]; exact pFL.2.1) (UInt64.toNat_inj.mp h0)) hNeFl
          · omega
        have hEK3 := pSetL.2.1 hNeFl hRPos2
        rw [(hLegL4_11 slotL pFL.1).2.2.2.2, (pL34.2.2.2 slotL pFL.1).2.2.2.2, hEK3, hIsL,
            hMkt4_B MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1]; simp only [beq_self_eq_true, ↓reduceIte]
    have hEq := svmPflMktLossSum_single_slot_zero pFL.1 (fun j hj hne => by
      have p := hOthL2_B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hMkt4_B MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1])
        (by rw [hMkt4_B MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1])
        (by rw [hMkt4_B MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.1])
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hZ
    rw [pL12.2.2.1, pFL.2.2.2.2.2.1] at hEq; omega
  · have hZ : svmLegLossAt mData fSData slotS sBody = 0 := by
      have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
      apply svmLegLossAt_zero_of_entryK_eq
      rw [hSideSOut, hSlotS13_B.2.2.2.2, hEKS13, hSideS12Eq]; simp only [hSNeL, Bool.false_eq_true, ↓reduceIte]
      by_cases hFl : (s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) == SIDE_FLAT) = true
      · simp only [hFl, ↓reduceIte]
        rw [hMkt4_B MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hMkt11_12 MktOff.kShort (by decide) (by decide),
            hMkt4_11 MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      · simp only [hFl, Bool.false_eq_true, ↓reduceIte]
        have hNeFl2 : s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ≠ SIDE_FLAT := fun h => hFl (beq_iff_eq.mpr h)
        have hIsS3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT :=
          (pS23.2.2.2 slotS pFS.1).2.1.trans (hReqSS.elim (fun h => absurd h hNeFl2) id)
        have hNeFl3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ≠ SIDE_FLAT := by rw [hIsS3]; decide
        have hRPos3 : 0 < (s3.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat := by
          by_cases h0 : (s3.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat = 0
          · exact absurd (pS23.2.1 (pFS.2.2.2.2.1 (pS01.2.1 hCl)) slotS pFS.1 (by rw [(pS23.2.2.2 slotS pFS.1).1]; exact pFS.2.1) (UInt64.toNat_inj.mp h0)) hNeFl3
          · omega
        have hEK4 := pSetS.2.1 hNeFl3 hRPos3
        rw [(hLegS4_12 slotS pFS.1).2.2.2.2, hEK4, hIsS3,
            hMkt4_B MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            pSetS.2.2.2.2.2.2.2.1.2.2.1]; simp only [hSNeL, Bool.false_eq_true, ↓reduceIte]
    have hEq := svmPflMktLossSum_single_slot_zero pFS.1 (fun j hj hne => by
      have p := hOthS3_B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hMkt4_B MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.1])
        (by rw [hMkt4_B MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.2.1])
        (by rw [hMkt4_B MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.2.2.1])
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hZ
    rw [pS23.2.2.1, pFS.2.2.2.2.2.1, pS01.2.2.1] at hEq; omega

/-- Mode 1 (`tradeCore`) exact capital/fee/spread/loss + positive-effQty proof (factored via `sideCapAndRedU64` + `bilateralReduceCore`). -/
private theorem tradeCore_mode1_cap_spec
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {allowWideClose : UInt8} {sClk sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 664)
    (hQtyPos : 0 < qty.toNat)
    (hMode1 : (do
      SolanaM.require (sClk.readU8 (mData + MktOff.status) == STATUS_ACTIVE || sClk.readU8 (mData + MktOff.status) == STATUS_WINDDOWN) PErr.invalidStatus
      let slotL ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
      let slotS ← Program.findLegLoop fSData (sClk.readU64 (mData + MktOff.marketId)) 0
      SolanaM.require (decide (slotL < MAX_LEGS) && decide (slotS < MAX_LEGS)) PErr.legNotFound
      Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotL + LegOff.market) PErr.marketMismatch
      Program.requireKeyEq mktKeyPtr (Program.legPtrAt fSData slotS + LegOff.market) PErr.marketMismatch
      let __do_lift ← loadU8 (Program.legPtrAt fLData slotL) LegOff.side
      let __do_lift_1 ← loadU8 (Program.legPtrAt fSData slotS) LegOff.side
      SolanaM.require (__do_lift == SIDE_LONG && __do_lift_1 == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rLegL ← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis
      let rLegS ← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis
      let rMktL ← loadU64 mData MktOff.rawBasisLong
      let rMktS ← loadU64 mData MktOff.rawBasisShort
      let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL qty
      let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS qty
      Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot true
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if (execPrice != 0 && execPrice != markP) = true then
        if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot
        else Program.requirePortfolioIm fLData freshCtx curSlot
      else pure ()
      Program.freeLegIfEmpty fLData slotL
      Program.freeLegIfEmpty fSData slotS) sClk = .ok () sOut) :
    ∃ sBody, sOut.mem = sBody.mem ∧
      TradeCoreCapPost mData fLData fSData 1 qty.toNat execPrice.toNat allowWideClose sClk sBody ∧
      TradeCoreEffQtyPost mData fLData fSData 1 sClk sBody := by
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have ⟨_, hMode1⟩ := bind_require_ok hMode1
  rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hMode1 with ⟨slotL, hFindL, hMode1⟩
  rcases bind_pureM_ok (findLegLoop_pure fSData _ 0) hMode1 with ⟨slotS, hFindS, hMode1⟩
  have ⟨hSl, hMode1⟩ := bind_require_ok hMode1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSl
  have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSl.1
  have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSl.2
  have ⟨_, hActL0, hMidL0⟩ := findLegLoop_found fLData _ 0 slotL sClk sClk hFindL hIdxL
  have hMinL0 : ∀ k : UInt64, k.toNat < slotL.toNat →
      sClk.readU8 (Program.legPtrAt fLData k + LegOff.active) ≠ 0 →
      sClk.readU64 (Program.legPtrAt fLData k + LegOff.marketId) ≠ sClk.readU64 (mData + MktOff.marketId) :=
    fun k hk => findLegLoop_min_idx fLData _ 0 slotL sClk sClk hFindL hIdxL k (Nat.zero_le _) hk
  have ⟨_, hActS0, hMidS0⟩ := findLegLoop_found fSData _ 0 slotS sClk sClk hFindS hIdxS
  have hMinS0 : ∀ k : UInt64, k.toNat < slotS.toNat →
      sClk.readU8 (Program.legPtrAt fSData k + LegOff.active) ≠ 0 →
      sClk.readU64 (Program.legPtrAt fSData k + LegOff.marketId) ≠ sClk.readU64 (mData + MktOff.marketId) :=
    fun k hk => findLegLoop_min_idx fSData _ 0 slotS sClk sClk hFindS hIdxS k (Nat.zero_le _) hk
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
  have hMode1 := bind_loadU8_ok hMode1; have hMode1 := bind_loadU8_ok hMode1
  have ⟨hSides, hMode1⟩ := bind_require_ok hMode1
  simp only [Bool.and_eq_true, beq_iff_eq] at hSides
  have ⟨hSideL0, hSideS0⟩ := hSides
  -- Settle both legs (`sClk → s1 → s2`)
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s1, hSetL, hMode1⟩
  have pSetL := settleAndRefreshLeg_cap_helper hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hActL0 hMidL0 hSetL
  have hSp1 : StackRoom s1 608 := pSetL.2.2.2.2.2.2.2.2.2.room_after (need := 608) hSpClk
  have pS01 := disj_pfl_preserves_all hfS pSetL.2.2.2.2.2.2.2.2.1 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFS h hx
      · exact spansDisj_contra hMFS h hx
      · exact spansDisj_contra hLS h hx) pSetL.2.2.2.2.2.2.2.1.1 pSetL.2.2.2.2.2.2.2.1.2.1 pSetL.2.2.2.2.2.2.2.1.2.2.1
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s2, hSetS, hMode1⟩
  have pSetS := settleAndRefreshLeg_cap_helper hd hm hfS hIdxS hDM hDFS hMFS (hSp1.mono (by omega))
    (by rw [(pS01.2.2.2 slotS hIdxS).1]; exact hActS0)
    (by rw [(pS01.2.2.2 slotS hIdxS).2.2.1, hMidS0, pSetL.2.2.2.2.2.2.2.1.1]) hSetS
  have hSp2 : StackRoom s2 552 := pSetS.2.2.2.2.2.2.2.2.2.room_after (need := 552) hSp1
  have pL12 := disj_pfl_preserves_all hfL pSetS.2.2.2.2.2.2.2.2.1 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFL h hx
      · exact spansDisj_contra hMFL h hx
      · exact spansDisj_contra hLS hx h) pSetS.2.2.2.2.2.2.2.1.1 pSetS.2.2.2.2.2.2.2.1.2.1 pSetS.2.2.2.2.2.2.2.1.2.2.1
  -- `sideCapAndRedU64` × 2 (`s2 → s3 → s4`)
  have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s3, hSCL, hMode1⟩
  have ⟨hA23, hSt23, _, hRLPos2, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redL s2 s3 (hSp2.mono (by omega)) hSCL
  have hSp3 : StackRoom s3 536 := hSt23.room_after (need := 536) hSp2
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s4, hSCS, hMode1⟩
  have ⟨hA34, hSt34, _, hRSPos2, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redS s3 s4 (hSp3.mono (by omega)) hSCS
  have hSp4 : StackRoom s4 520 := hSt34.room_after (need := 520) hSp3
  have hA24 := hA23.trans hA34
  -- `bilateralReduceCore` (`s4 → s5`)
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s5, hBR, hMode1⟩
  have hBRP := kernel_bilateralReduceCore_spec mData fLData fSData slotL slotS qty redL redS curSlot true
    s4 s5 hm hfL hfS hIdxL hIdxS hMFL hMFS hLS (hSp4.mono (by omega)) hBR
  have ⟨hMkt45, hOthL45, hOthS45⟩ := bilateralReduce_preserves hm hfL hfS hIdxL hIdxS hMFL hMFS hLS hBRP.memOut
  have hSp5 : StackRoom s5 408 := hBRP.st.room_after (need := 408) hSp4
  -- `applyExecSpread` (`s5 → s6`)
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s6, hSpr, hMode1⟩
  have ⟨hMSpr, hStSpr, _, hClamp, spS, spL, hSpLe, hCS6, hCL6⟩ :=
    kernel_applyExecSpread_spec mData fSData fLData qty execPrice (allowWideClose == 0) s5 s6 hfS hfL (spansDisjoint_symm hLS) (hSp5.mono (by omega)) hSpr
  have hSp6 : StackRoom s6 392 := hStSpr.room_after (need := 392) hSp5
  have hMkt56 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s6.readU64 (mData + o) = s5.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
        (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
  have hLegL56 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fLData j
      s6.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      s6.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      s6.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      s6.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      s6.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfL hj hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)) (hfS.inSpan_sub (by decide) h))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h))
  have hLegS56 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fSData j
      s6.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      s6.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      s6.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      s6.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      s6.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfS hj hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
  have hCapL56 : svmPflTotalCap fLData s6 + spL = svmPflTotalCap fLData s5 + spS := by
    have hL : s6.readU64 (fLData + PflOff.totalLockedMm) = s5.readU64 (fLData + PflOff.totalLockedMm) :=
      hfL.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
        hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h))
          (spanValid_field_disj hfL (by decide) (by decide) (by decide) hx)
    unfold svmPflTotalCap; rw [hL]; omega
  have hCapS56 : svmPflTotalCap fSData s6 + spS = svmPflTotalCap fSData s5 + spL := by
    have hL : s6.readU64 (fSData + PflOff.totalLockedMm) = s5.readU64 (fSData + PflOff.totalLockedMm) :=
      hfS.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
        hr.elim (spanValid_field_disj hfS (by decide) (by decide) (by decide) hx)
          (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
    unfold svmPflTotalCap; rw [hL]; omega
  -- Optional `requirePortfolioIm` (`s6 → s7`)
  have hMode1 := bind_loadU64_ok hMode1
  have hOptIm : ∃ s7, AccMemUnchanged s6 s7 ∧
      (Program.freeLegIfEmpty fLData slotL >>= fun _ =>
        Program.freeLegIfEmpty fSData slotS) s7 = .ok () sOut := by
    rcases ite_sol_cases hMode1 with hIm | hSkip
    · rcases ite_sol_cases hIm with hImS | hImL
      · rw [bind_ok_iff] at hImS; rcases hImS with ⟨_, s7, hI, hT⟩
        have ⟨hA, _, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s6 s7 hfS (hSp6.mono (by omega)) hI
        exact ⟨s7, hA, hT⟩
      · rw [bind_ok_iff] at hImL; rcases hImL with ⟨_, s7, hI, hT⟩
        have ⟨hA, _, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s6 s7 hfL (hSp6.mono (by omega)) hI
        exact ⟨s7, hA, hT⟩
    · exact ⟨s6, AccMemUnchanged.refl s6, hSkip⟩
  rcases hOptIm with ⟨s7, hA67, hMode1⟩
  -- `freeLegIfEmpty` × 2 (`s7 → s8 → sOut`)
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s8, hFrL, hFrS⟩
  have ⟨hCapL78, hClL78, hZL78, hOthL78, hMkt78, hMemF78⟩ := freeLegIfEmpty_cap_helper hm hfL hIdxL hMFL hFrL
  have hStFrL := kernel_freeLegIfEmpty_state fLData slotL s7 s8 hfL hIdxL hFrL
  have pS78 := disj_pfl_preserves_all hfS hMemF78 (fun x hx hr => spansDisj_contra hLS hr hx)
    (hMkt78 MktOff.marketId (by decide)) (hMkt78 MktOff.kLong (by decide)) (hMkt78 MktOff.kShort (by decide))
  have ⟨hCapS8B, hClS8B, hZS8B, hOthS8B, hMkt8B, hMemF8B⟩ := freeLegIfEmpty_cap_helper hm hfS hIdxS hMFS hFrS
  have hStFrS := kernel_freeLegIfEmpty_state fSData slotS s8 sOut hfS hIdxS hFrS
  have pL8B := disj_pfl_preserves_all hfL hMemF8B (fun x hx hr => spansDisj_contra hLS hx hr)
    (hMkt8B MktOff.marketId (by decide)) (hMkt8B MktOff.kLong (by decide)) (hMkt8B MktOff.kShort (by decide))
  -- Assemble market/leg/capital/loss facts
  have hMkt2_B : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      sOut.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 d7 => by
    rw [hMkt8B o hf', hMkt78 o hf', memEqOutside_acc_readU64_eq hm hf' hA67, hMkt56 o hf',
        hMkt45 o hf' d1 d2 d3 d4 d5 d6 d7, memEqOutside_acc_readU64_eq hm hf' hA24]
  have hMkt02_mp : s2.readU64 (mData + MktOff.markPrice) = sClk.readU64 (mData + MktOff.markPrice) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.1]
  have hMkt02_mmb : svmMktOpenSpreadCapBps mData s2 = svmMktOpenSpreadCapBps mData sClk := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.1]
  have hMkt02_rew : s2.readU64 (mData + MktOff.rewardAccrued) = sClk.readU64 (mData + MktOff.rewardAccrued) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.2, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.2]
  have hMkt05_mp : s5.readU64 (mData + MktOff.markPrice) = sClk.readU64 (mData + MktOff.markPrice) := by
    rw [hMkt45 MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        memEqOutside_acc_readU64_eq hm (by decide) hA24, hMkt02_mp]
  have hMkt05_mmb : svmMktOpenSpreadCapBps mData s5 = svmMktOpenSpreadCapBps mData sClk := by
    rw [← hMkt02_mmb]; unfold svmMktOpenSpreadCapBps
    rw [hMkt45 MktOff.imBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hMkt45 MktOff.mmBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        memEqOutside_acc_readU64_eq hm (by decide) hA24,
        memEqOutside_acc_readU64_eq hm (by decide) hA24]
  have hAdlL5B : sOut.readU64 (mData + MktOff.adlLong) = s5.readU64 (mData + MktOff.adlLong) := by
    rw [hMkt8B MktOff.adlLong (by decide), hMkt78 MktOff.adlLong (by decide),
        memEqOutside_acc_readU64_eq hm (by decide) hA67, hMkt56 MktOff.adlLong (by decide)]
  have hAdlS5B : sOut.readU64 (mData + MktOff.adlShort) = s5.readU64 (mData + MktOff.adlShort) := by
    rw [hMkt8B MktOff.adlShort (by decide), hMkt78 MktOff.adlShort (by decide),
        memEqOutside_acc_readU64_eq hm (by decide) hA67, hMkt56 MktOff.adlShort (by decide)]
  have hOthL0_7 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      s7.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
      s7.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
      s7.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
      s7.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
      s7.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetL.2.2.2.2.2.2.1 j hj hne; have p2 := pL12.2.2.2 j hj
    have p3 := accMem_preserves_leg_fields hfL hj hA24; have p4 := hOthL45 j hj hne
    have p5 := hLegL56 j hj; have p6 := accMem_preserves_leg_fields hfL hj hA67
    exact ⟨p6.1.trans (p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1)))),
      p6.2.1.trans (p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)))),
      p6.2.2.1.trans (p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)))),
      p6.2.2.2.1.trans (p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)))),
      p6.2.2.2.2.trans (p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))))⟩
  have hOthS1_8 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      s8.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s8.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s8.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s8.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s8.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetS.2.2.2.2.2.2.1 j hj hne; have p2 := accMem_preserves_leg_fields hfS hj hA24
    have p3 := hOthS45 j hj hne; have p4 := hLegS56 j hj; have p5 := accMem_preserves_leg_fields hfS hj hA67
    have p6 := pS78.2.2.2 j hj
    exact ⟨p6.1.trans (p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1)))),
      p6.2.1.trans (p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)))),
      p6.2.2.1.trans (p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)))),
      p6.2.2.2.1.trans (p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)))),
      p6.2.2.2.2.trans (p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))))⟩
  have hSideL4 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
    rw [(accMem_preserves_leg_fields hfL hIdxL hA24).2.1, (pL12.2.2.2 slotL hIdxL).2.1, pSetL.2.2.2.1, hSideL0]
  have hSideS4 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
    rw [(accMem_preserves_leg_fields hfS hIdxS hA24).2.1, pSetS.2.2.2.1, (pS01.2.2.2 slotS hIdxS).2.1, hSideS0]
  have hSlotS58 : let lp := Program.legPtrAt fSData slotS
      s8.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      s8.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      s8.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      s8.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      s8.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK) := by
    have p1 := hLegS56 slotS hIdxS; have p2 := accMem_preserves_leg_fields hfS hIdxS hA67; have p3 := pS78.2.2.2 slotS hIdxS
    exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
      p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
      p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩
  have hMid0B : sOut.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId) := by
    rw [hMkt2_B MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1]
  have hEffL_slot : sOut.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 →
      0 < (sOut.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat →
      sOut.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG ∧
      0 < mulDivNat (sOut.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
            (sOut.readU64 (mData + MktOff.adlLong)).toNat ADL_ONE.toNat := fun hAct hRPos => by
    rw [(pL8B.2.2.2 slotL hIdxL).1] at hAct
    rcases hStFrL with hEq8 | ⟨_, _, hA0⟩
    · have hR5 : s7.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = s5.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) :=
        ((accMem_preserves_leg_fields hfL hIdxL hA67).2.2.2.1).trans (hLegL56 slotL hIdxL).2.2.2.1
      have hS5 : s7.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s5.readU8 (Program.legPtrAt fLData slotL + LegOff.side) :=
        ((accMem_preserves_leg_fields hfL hIdxL hA67).2.1).trans (hLegL56 slotL hIdxL).2.1
      rw [(pL8B.2.2.2 slotL hIdxL).2.2.2.1, hEq8, hR5] at hRPos
      have hNe0 : (s4.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL == 0) = false := by
        rw [← hBRP.rLegL']; exact beq_eq_false_iff_ne.mpr fun h => by rw [h] at hRPos; change 0 < 0 at hRPos; omega
      refine ⟨by rw [(pL8B.2.2.2 slotL hIdxL).2.1, hEq8, hS5, hBRP.sideL', hNe0, hSideL4]; rfl,
              by rw [(pL8B.2.2.2 slotL hIdxL).2.2.2.1, hEq8, hR5, hAdlL5B]; exact hBRP.effPosL' rfl hRPos⟩
    · exact absurd hA0 hAct
  have hEffS_slot : sOut.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 →
      0 < (sOut.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat →
      sOut.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT ∧
      0 < mulDivNat (sOut.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
            (sOut.readU64 (mData + MktOff.adlShort)).toNat ADL_ONE.toNat := fun hAct hRPos => by
    rcases hStFrS with rfl | ⟨_, _, hA0⟩
    · rw [hSlotS58.2.2.2.1] at hRPos
      have hNe0 : (s4.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS == 0) = false := by
        rw [← hBRP.rLegS']; exact beq_eq_false_iff_ne.mpr fun h => by rw [h] at hRPos; change 0 < 0 at hRPos; omega
      refine ⟨by rw [hSlotS58.2.1, hBRP.sideS', hNe0, hSideS4]; rfl,
              by rw [hSlotS58.2.2.2.1, hAdlS5B]; exact hBRP.effPosS' rfl hRPos⟩
    · exact absurd hA0 hAct
  have hEffPost : TradeCoreEffQtyPost mData fLData fSData 1 sClk sOut := by
    have hSNeL : SIDE_SHORT ≠ SIDE_LONG := by decide
    refine ⟨fun h => absurd h (by decide),
      fun _ => ⟨⟨slotL, slotS, hIdxL, hIdxS, hEffL_slot, hEffS_slot⟩, fun hMono => ⟨?_, ?_⟩⟩,
      fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
    · exact svmPflMktEffQtyPos_of_single_slot hMid0B hMono.1 hMono.2
        (fun j hj hne => by
          have p1 := hOthL0_7 j hj hne; have p2 := hOthL78 j hj hne; have p3 := pL8B.2.2.2 j hj
          exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
            p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)⟩)
        (fun hAct _ hRPos => by have ⟨hS, hE⟩ := hEffL_slot hAct hRPos; rw [hS]; simp only [↓reduceIte]; exact hE)
    · exact svmPflMktEffQtyPos_of_single_slot hMid0B hMono.1 hMono.2
        (fun j hj hne => by
          have p0 := pS01.2.2.2 j hj; have p1 := hOthS1_8 j hj hne; have p2 := hOthS8B j hj hne
          exact ⟨p2.1.trans (p1.1.trans p0.1), p2.2.1.trans (p1.2.1.trans p0.2.1),
            p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1), p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1)⟩)
        (fun hAct _ hRPos => by have ⟨hS, hE⟩ := hEffS_slot hAct hRPos; rw [hS]; simp only [hSNeL, ↓reduceIte]; exact hE)
  let lossL := svmLegLossAt mData fLData slotL sClk
  let lossS := svmLegLossAt mData fSData slotS s1
  have hPureRedL : SvmMktPureReduce mData fLData sClk sOut := by
    refine svmMktPureReduce_of_single_slot hIdxL hMid0B
      (fun j hj hne => by
        have p1 := hOthL0_7 j hj hne; have p2 := hOthL78 j hj hne; have p3 := pL8B.2.2.2 j hj
        exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
          p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)⟩)
      hActL0 hMidL0 hMinL0 (fun hAct _ hSdNe => by
        rw [(pL8B.2.2.2 slotL hIdxL).1] at hAct
        rcases hStFrL with hEq8 | ⟨_, _, hA0⟩
        · have hR5 := ((accMem_preserves_leg_fields hfL hIdxL hA67).2.2.2.1).trans (hLegL56 slotL hIdxL).2.2.2.1
          have hS5 := ((accMem_preserves_leg_fields hfL hIdxL hA67).2.1).trans (hLegL56 slotL hIdxL).2.1
          rw [(pL8B.2.2.2 slotL hIdxL).2.1, hEq8, hS5] at hSdNe
          have hNe0 : s4.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL ≠ 0 := fun h0 =>
            hSdNe (by rw [hBRP.sideL', beq_iff_eq.mpr h0]; rfl)
          refine ⟨?_, ?_⟩
          · rw [(pL8B.2.2.2 slotL hIdxL).2.1, hEq8, hS5, hBRP.sideL', beq_eq_false_iff_ne.mpr hNe0]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hSideL4, hSideL0]
          · rw [(pL8B.2.2.2 slotL hIdxL).2.2.2.1, hEq8, hR5, hBRP.rLegL',
                (accMem_preserves_leg_fields hfL hIdxL hA24).2.2.2.1, (pL12.2.2.2 slotL hIdxL).2.2.2.1, pSetL.2.2.2.2.2.1]
            have hLeL := hBRP.redLLeLeg
            rw [(accMem_preserves_leg_fields hfL hIdxL hA24).2.2.2.1, (pL12.2.2.2 slotL hIdxL).2.2.2.1, pSetL.2.2.2.2.2.1] at hLeL
            rw [u64_sub_toNat_noWrap hLeL]; have := hBRP.redLPos; omega
        · exact absurd hA0 hAct)
  have hPureRedS : SvmMktPureReduce mData fSData sClk sOut := by
    refine svmMktPureReduce_of_single_slot hIdxS hMid0B
      (fun j hj hne => by
        have p0 := pS01.2.2.2 j hj; have p1 := hOthS1_8 j hj hne; have p2 := hOthS8B j hj hne
        exact ⟨p2.1.trans (p1.1.trans p0.1), p2.2.1.trans (p1.2.1.trans p0.2.1),
          p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1), p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1)⟩)
      hActS0 hMidS0 hMinS0 (fun hAct _ hSdNe => by
        rcases hStFrS with rfl | ⟨_, _, hA0⟩
        · rw [hSlotS58.2.1] at hSdNe
          have hNe0 : s4.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS ≠ 0 := fun h0 =>
            hSdNe (by rw [hBRP.sideS', beq_iff_eq.mpr h0]; rfl)
          refine ⟨?_, ?_⟩
          · rw [hSlotS58.2.1, hBRP.sideS', beq_eq_false_iff_ne.mpr hNe0]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hSideS4, hSideS0]
          · rw [hSlotS58.2.2.2.1, hBRP.rLegS',
                (accMem_preserves_leg_fields hfS hIdxS hA24).2.2.2.1, pSetS.2.2.2.2.2.1, (pS01.2.2.2 slotS hIdxS).2.2.2.1]
            have hLeS := hBRP.redSLeLeg
            rw [(accMem_preserves_leg_fields hfS hIdxS hA24).2.2.2.1, pSetS.2.2.2.2.2.1, (pS01.2.2.2 slotS hIdxS).2.2.2.1] at hLeS
            rw [u64_sub_toNat_noWrap hLeS]; have := hBRP.redSPos; omega
        · exact absurd hA0 hAct)
  refine ⟨sOut, rfl, ⟨hQtyPos, Or.inr (Or.inl rfl), fun hCond hNe => ?_,
    fun h => absurd h (by rintro (h0 | ⟨h234, hO⟩); exact absurd h0 (by decide); exact hPureRedL.not_netOpened hO),
    fun h => absurd h (by rintro (h0 | ⟨h234, hO⟩); exact absurd h0 (by decide); exact hPureRedS.not_netOpened hO),
    ⟨fun _ => ⟨hPureRedL, hPureRedS⟩, fun h => h.elim (fun h2 => absurd h2 (by decide)) (fun h3 => absurd h3 (by decide))⟩,
    fun hCl => ?_, fun hCl => ?_,
    lossL, lossS, 0, 0, spL, spS, Nat.zero_le _, Nat.zero_le _,
    by rw [hMkt2_B MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMkt02_rew]; omega,
    by rw [← hMkt05_mp]; simp only [maxTradeSpreadNat, show (1 : UInt8) ≠ 4 by decide, ↓reduceIte, Nat.add_zero]; omega,
    by have := pSetL.1; have := pL12.1; have := accMem_preserves_totalCap hfL hA24; have := hBRP.capL';
       have := accMem_preserves_totalCap hfL hA67; have := pL8B.1; unfold svmPflTotalCap at *; omega,
    by have := pS01.1; have := pSetS.1; have := accMem_preserves_totalCap hfS hA24; have := hBRP.capS';
       have := accMem_preserves_totalCap hfS hA67; have := pS78.1; unfold svmPflTotalCap at *; omega,
    fun _ => svmLegLossAt_le_sum hIdxL,
    fun _ => by rw [← pS01.2.2.1]; exact svmLegLossAt_le_sum hIdxS,
    fun hCl => ?_, fun hCl => ?_⟩, hEffPost⟩
  · have hAw : (allowWideClose == 0) = true := by
      rcases hCond with (h | h | h) | ⟨_, hAw⟩ | ⟨h4, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact beq_iff_eq.mpr hAw
      · exact absurd h4 (by decide)
    have hC := hClamp hAw (fun h => hNe (by rw [h]; rfl))
    rw [hMkt05_mp, hMkt05_mmb] at hC; exact hC
  · apply pL8B.2.1; apply hClL78
    exact svmPflLegsClean_of_single_slot hCl
      (fun j hj hne => by have p := hOthL0_7 j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => by
        rw [(accMem_preserves_leg_fields hfL hIdxL hA67).2.2.2.1, (hLegL56 slotL hIdxL).2.2.2.1, hBRP.rLegL'] at hR
        rw [(accMem_preserves_leg_fields hfL hIdxL hA67).2.1, (hLegL56 slotL hIdxL).2.1, hBRP.sideL', beq_iff_eq.mpr hR]; rfl)
  · apply hClS8B
    exact svmPflLegsClean_of_single_slot (pS01.2.1 hCl)
      (fun j hj hne => by have p := hOthS1_8 j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => by
        rw [hSlotS58.2.2.2.1, hBRP.rLegS'] at hR
        rw [hSlotS58.2.1, hBRP.sideS', beq_iff_eq.mpr hR]; rfl)
  · have hZL7 : svmLegLossAt mData fLData slotL s7 = 0 := by
      by_cases hR0 : s4.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL = 0
      · exact svmLegLossAt_zero_of_side_flat (by rw [(accMem_preserves_leg_fields hfL hIdxL hA67).2.1, (hLegL56 slotL hIdxL).2.1, hBRP.sideL', beq_iff_eq.mpr hR0]; rfl)
      · apply svmLegLossAt_zero_of_entryK_eq
        have hRPos0 : 0 < (sClk.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat := by
          rw [← pSetL.2.2.2.2.2.1, ← (pL12.2.2.2 slotL hIdxL).2.2.2.1]; exact hRLPos2
        have hEK1 := pSetL.2.1 (by rw [hSideL0]; decide) hRPos0
        rw [(accMem_preserves_leg_fields hfL hIdxL hA67).2.1, (hLegL56 slotL hIdxL).2.1, hBRP.sideL',
            (accMem_preserves_leg_fields hfL hIdxL hA67).2.2.2.2, (hLegL56 slotL hIdxL).2.2.2.2, hBRP.entryKL',
            (accMem_preserves_leg_fields hfL hIdxL hA24).2.2.2.2, (pL12.2.2.2 slotL hIdxL).2.2.2.2, hEK1, hSideL4, hSideL0]
        simp only [beq_eq_false_iff_ne.mpr hR0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [memEqOutside_acc_readU64_eq hm (o := MktOff.kLong) (by decide) hA67, hMkt56 MktOff.kLong (by decide),
            hMkt45 MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            memEqOutside_acc_readU64_eq hm (o := MktOff.kLong) (by decide) hA24, pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1]
    have hZLB : svmLegLossAt mData fLData slotL sOut = 0 := by
      have hZL8 := hZL78 hZL7
      have p := pL8B.2.2.2 slotL hIdxL
      rw [svmLegLossAt_eq_of_fields (hMkt8B MktOff.marketId (by decide)) (hMkt8B MktOff.kLong (by decide)) (hMkt8B MktOff.kShort (by decide))
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2, hZL8]
    have hEq := svmPflMktLossSum_single_slot_zero hIdxL (fun j hj hne => by
      have p1 := hOthL0_7 j hj hne; have p2 := hOthL78 j hj hne; have p3 := pL8B.2.2.2 j hj
      exact svmLegLossAt_eq_of_fields
        (by rw [hMkt2_B MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1])
        (by rw [hMkt2_B MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1])
        (by rw [hMkt2_B MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.1])
        (p3.1.trans (p2.1.trans p1.1)) (p3.2.1.trans (p2.2.1.trans p1.2.1))
        (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)) (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))
        (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))) hZLB
    omega
  · have hZS8 : svmLegLossAt mData fSData slotS s8 = 0 := by
      have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
      by_cases hR0 : s4.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS = 0
      · exact svmLegLossAt_zero_of_side_flat (by rw [hSlotS58.2.1, hBRP.sideS', beq_iff_eq.mpr hR0]; rfl)
      · apply svmLegLossAt_zero_of_entryK_eq
        have hRPos1 : 0 < (s1.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat := by
          rw [← pSetS.2.2.2.2.2.1]; exact hRSPos2
        have hSideS1 : s1.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT :=
          (pS01.2.2.2 slotS hIdxS).2.1.trans hSideS0
        have hEK2 := pSetS.2.1 (by rw [hSideS1]; decide) hRPos1
        rw [hSlotS58.2.1, hBRP.sideS', hSlotS58.2.2.2.2, hBRP.entryKS',
            (accMem_preserves_leg_fields hfS hIdxS hA24).2.2.2.2, hEK2, hSideS4, hSideS1]
        simp only [beq_eq_false_iff_ne.mpr hR0, Bool.false_eq_true, ↓reduceIte, hSNeL]
        rw [hMkt78 MktOff.kShort (by decide), memEqOutside_acc_readU64_eq hm (o := MktOff.kShort) (by decide) hA67,
            hMkt56 MktOff.kShort (by decide),
            hMkt45 MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            memEqOutside_acc_readU64_eq hm (o := MktOff.kShort) (by decide) hA24, pSetS.2.2.2.2.2.2.2.1.2.2.1]
    have hZSB := hZS8B hZS8
    have hEq := svmPflMktLossSum_single_slot_zero hIdxS (fun j hj hne => by
      have p1 := hOthS1_8 j hj hne; have p2 := hOthS8B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hMkt2_B MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.1])
        (by rw [hMkt2_B MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.2.1])
        (by rw [hMkt2_B MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                pSetS.2.2.2.2.2.2.2.1.2.2.1])
        (p2.1.trans p1.1) (p2.2.1.trans p1.2.1) (p2.2.2.1.trans p1.2.2.1) (p2.2.2.2.1.trans p1.2.2.2.1) (p2.2.2.2.2.trans p1.2.2.2.2)) hZSB
    rw [pS01.2.2.1] at hEq; omega

/-- Helper: Mode 2/3 optional buyer fee deduction + `creditTradeFee`. -/
private theorem tradeCore_mode23_fee_helper
    {dData mData fLData fSData fee : UInt64} {s9 sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp9 : StackRoom s9 456)
    (hStep : (if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        let __r ← Program.creditTradeFee dData mData fee
        jp __r
      else jp ()) s9 = .ok () sOut) :
    ∃ s10, StackRoom s10 432 ∧
      svmPflTotalCap fLData s10 = svmPflTotalCap fLData s9 ∧
      svmPflTotalCap fSData s10 + fee.toNat = svmPflTotalCap fSData s9 ∧
      (s10.readU64 (mData + MktOff.rewardAccrued)).toNat = (s9.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
        s10.readU64 (mData + o) = s9.readU64 (mData + o)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fLData j
        s10.readU8 (lp + LegOff.active) = s9.readU8 (lp + LegOff.active) ∧
        s10.readU8 (lp + LegOff.side) = s9.readU8 (lp + LegOff.side) ∧
        s10.readU64 (lp + LegOff.marketId) = s9.readU64 (lp + LegOff.marketId) ∧
        s10.readU64 (lp + LegOff.rawBasis) = s9.readU64 (lp + LegOff.rawBasis) ∧
        s10.readU64 (lp + LegOff.entryK) = s9.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fSData j
        s10.readU8 (lp + LegOff.active) = s9.readU8 (lp + LegOff.active) ∧
        s10.readU8 (lp + LegOff.side) = s9.readU8 (lp + LegOff.side) ∧
        s10.readU64 (lp + LegOff.marketId) = s9.readU64 (lp + LegOff.marketId) ∧
        s10.readU64 (lp + LegOff.rawBasis) = s9.readU64 (lp + LegOff.rawBasis) ∧
        s10.readU64 (lp + LegOff.entryK) = s9.readU64 (lp + LegOff.entryK)) ∧
      jp () s10 = .ok () sOut := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_S := fun o hf' => (hfS.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  by_cases hFPos : fee > 0
  · simp only [hFPos, ↓reduceIte] at hStep
    have hStep := bind_loadU64_ok hStep
    have ⟨hReqF, hStep⟩ := bind_require_ok hStep
    have hCSGe : fee.toNat ≤ (s9.readU64 (fSData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReqF)
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, hStS, hStep⟩; rw [storeU64_ok_iff] at hStS
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s10, hCred, hTail⟩
    have ⟨hMCr, hSpCr, _, _, _, _, hRewCr, _⟩ := kernel_creditTradeFee_spec dData mData fee sa s10 hd hm hDM hCred
    have hSp10 : StackRoom s10 432 := by
      have hEq : s10.stackSp = s9.stackSp := by rw [hSpCr, hStS]; rfl
      unfold StackRoom at hSp9 ⊢; rw [hEq]; exact ⟨by omega, hSp9.2⟩
    have hM9_10 : memEqOutside s10.mem s9.mem (MemStackOr (fun x =>
        inSpan (fSData + PflOff.capital) 8 x ∨ CreditTradeFeeFootprint dData mData x)) := fun x hx => by
      rw [hMCr x (fun h => hx (Or.inr (Or.inr h))),
          hStS, mem_writeU64_outside_span s9 _ x _ (hNW_S PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
    have hCS10 : s10.readU64 (fSData + PflOff.capital) = s9.readU64 (fSData + PflOff.capital) - fee := by
      rw [DoStep.readU64_eq_of_mem_eq_outside (hNW_S PflOff.capital (by decide)) hMCr (fun x hx hr => by
            rcases hr with h | h | h
            · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
            · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
            · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)),
          hStS, SvmState.readU64_writeU64_same]
    have hLS10 : s10.readU64 (fSData + PflOff.totalLockedMm) = s9.readU64 (fSData + PflOff.totalLockedMm) :=
      hfS.memEqOutside_readU64 (by decide) hM9_10 fun x hx hr => by
        rcases hr with h | (h | h | h)
        · exact spanValid_field_disj hfS (by decide) (by decide) (by decide) hx h
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
    have hRew10 : (s10.readU64 (mData + MktOff.rewardAccrued)).toNat = (s9.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat := by
      have hEqSa : sa.readU64 (mData + MktOff.rewardAccrued) = s9.readU64 (mData + MktOff.rewardAccrued) := by
        rw [hStS]
        exact readU64_eq_of_memEqRange (hNW_M MktOff.rewardAccrued (by decide)) fun x hx =>
          mem_writeU64_outside_span s9 _ x _ (hNW_S PflOff.capital (by decide))
            (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub (by decide) hx))
      rw [hRewCr, hEqSa]
    refine ⟨s10, hSp10,
      memEqOutside_totalCap_eq hfL hM9_10
        (fun x hx hr => by
          have hxF := hfL.inSpan_sub (by decide) hx
          rcases hr with h | (h | h | h)
          · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) h)
          · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF)
        (fun x hx hr => by
          have hxF := hfL.inSpan_sub (by decide) hx
          rcases hr with h | (h | h | h)
          · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) h)
          · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF),
      by unfold svmPflTotalCap; rw [hCS10, hLS10, u64_sub_toNat_noWrap hCSGe]; omega,
      hRew10,
      fun o hf' d1 => hm.memEqOutside_readU64 hf' hM9_10 fun x hx hr => by
        rcases hr with h | (h | h | h)
        · exact not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d1 hx h,
      fun j hj => memEqOutside_leg_fields_eq hfL hj hM9_10 fun x hx hr => by
        have hxF := hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)
        rcases hr with h | (h | h | h)
        · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF,
      fun j hj => memEqOutside_leg_fields_eq hfS hj hM9_10 fun x hx hr => by
        have hxF := hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)
        rcases hr with h | (h | h | h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF,
      hTail⟩
  · simp only [hFPos, ↓reduceIte] at hStep
    have hF0 : fee.toNat = 0 := by
      have hGe : ¬ (0 < fee.toNat) := fun h => hFPos (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    exact ⟨s9, hSp9.mono (by omega), rfl, by omega, by omega,
      fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, hStep⟩


/-- Helper: peel optional `checkOracleFresh` without duplicating the continuation `do` block. -/
private theorem tradeCore_optFresh_helper
    {mData curSlot : UInt64} {cond : Bool} {s sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hStep : (if cond = true then Program.checkOracleFresh mData curSlot >>= jp else jp ()) s = .ok () sOut) :
    jp () s = .ok () sOut := by
  rcases ite_sol_cases hStep with hA | hW
  · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hA with ⟨⟨⟩, _, ht⟩; exact ht
  · exact hW


/-- Helper: Mode 2/3 directional `applyExecSpread` (`s7 → s8`). -/
private theorem tradeCore_mode23_spread_helper
    {mData fLData fSData qty execPrice : UInt64} {mode : UInt8} {s7 sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp7 : StackRoom s7 488)
    (hStep : (if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice >>= jp
       else Program.applyExecSpread mData fLData fSData qty execPrice >>= jp) s7 = .ok () sOut) :
    ∃ s8, StackRoom s8 472 ∧
      (execPrice ≠ 0 → natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (s7.readU64 (mData + MktOff.markPrice)).toNat (svmMktOpenSpreadCapBps mData s7).toNat BPS_DEN.toNat) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s8.readU64 (mData + o) = s7.readU64 (mData + o)) ∧
      s8.readU64 (fLData + PflOff.totalLockedMm) = s7.readU64 (fLData + PflOff.totalLockedMm) ∧
      s8.readU64 (fSData + PflOff.totalLockedMm) = s7.readU64 (fSData + PflOff.totalLockedMm) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fLData j
        s8.readU8 (lp + LegOff.active) = s7.readU8 (lp + LegOff.active) ∧
        s8.readU8 (lp + LegOff.side) = s7.readU8 (lp + LegOff.side) ∧
        s8.readU64 (lp + LegOff.marketId) = s7.readU64 (lp + LegOff.marketId) ∧
        s8.readU64 (lp + LegOff.rawBasis) = s7.readU64 (lp + LegOff.rawBasis) ∧
        s8.readU64 (lp + LegOff.entryK) = s7.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fSData j
        s8.readU8 (lp + LegOff.active) = s7.readU8 (lp + LegOff.active) ∧
        s8.readU8 (lp + LegOff.side) = s7.readU8 (lp + LegOff.side) ∧
        s8.readU64 (lp + LegOff.marketId) = s7.readU64 (lp + LegOff.marketId) ∧
        s8.readU64 (lp + LegOff.rawBasis) = s7.readU64 (lp + LegOff.rawBasis) ∧
        s8.readU64 (lp + LegOff.entryK) = s7.readU64 (lp + LegOff.entryK)) ∧
      (∃ spL spS : Nat,
        spL + spS ≤ (if execPrice.toNat = 0 ∨ execPrice.toNat = (s7.readU64 (mData + MktOff.markPrice)).toNat then 0
          else mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat) ∧
        (s8.readU64 (fLData + PflOff.capital)).toNat + spL = (s7.readU64 (fLData + PflOff.capital)).toNat + spS ∧
        (s8.readU64 (fSData + PflOff.capital)).toNat + spS = (s7.readU64 (fSData + PflOff.capital)).toNat + spL) ∧
      jp () s8 = .ok () sOut := by
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hCore : ∃ s8, memEqOutside s8.mem s7.mem (MemStackOr (ApplySpreadFootprint fLData fSData)) ∧ StackStep s7 s8 16 ∧
      (execPrice ≠ 0 → natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (s7.readU64 (mData + MktOff.markPrice)).toNat (svmMktOpenSpreadCapBps mData s7).toNat BPS_DEN.toNat) ∧
      (∃ spL spS : Nat,
        spL + spS ≤ (if execPrice.toNat = 0 ∨ execPrice.toNat = (s7.readU64 (mData + MktOff.markPrice)).toNat then 0
          else mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat) ∧
        (s8.readU64 (fLData + PflOff.capital)).toNat + spL = (s7.readU64 (fLData + PflOff.capital)).toNat + spS ∧
        (s8.readU64 (fSData + PflOff.capital)).toNat + spS = (s7.readU64 (fSData + PflOff.capital)).toNat + spL) ∧
      jp () s8 = .ok () sOut := by
    by_cases hm2 : (mode == 2) = true
    · simp only [hm2, ↓reduceIte] at hStep
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s8, hSpr, hRest⟩
      have ⟨hM, hSt, _, hCl, spS, spL, hLe, hCS, hCL⟩ :=
        kernel_applyExecSpread_spec mData fSData fLData qty execPrice true s7 s8 hfS hfL (spansDisjoint_symm hLS) (hSp7.mono (by omega)) hSpr
      exact ⟨s8, memEqOutside_weaken hM (fun _ h => h.elim Or.inl (fun h2 => Or.inr (h2.elim Or.inr Or.inl))), hSt,
        fun hne => hCl rfl hne, ⟨spL, spS, by omega, hCL, hCS⟩, hRest⟩
    · simp only [hm2, Bool.false_eq_true, ↓reduceIte] at hStep
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s8, hSpr, hRest⟩
      have ⟨hM, hSt, _, hCl, spL, spS, hLe, hCL, hCS⟩ :=
        kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s7 s8 hfL hfS hLS (hSp7.mono (by omega)) hSpr
      exact ⟨s8, hM, hSt, fun hne => hCl rfl hne, ⟨spL, spS, hLe, hCL, hCS⟩, hRest⟩
  rcases hCore with ⟨s8, hMSpr, hStSpr, hClamp, hSp, hRest⟩
  exact ⟨s8, hStSpr.room_after (need := 472) hSp7, hClamp,
    fun o hf' => hm.memEqOutside_readU64 hf' hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
        (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)),
    hfL.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
      hr.elim (spanValid_field_disj hfL (by decide) (by decide) (by decide) hx)
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h)),
    hfS.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
        (spanValid_field_disj hfS (by decide) (by decide) (by decide) hx),
    fun j hj => memEqOutside_leg_fields_eq hfL hj hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)) (hfS.inSpan_sub (by decide) h)),
    fun j hj => memEqOutside_leg_fields_eq hfS hj hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)),
    hSp, hRest⟩


/-- Mode 2 / 3 (`tradeCore` hand-off) exact capital/fee/spread/loss + positive-effQty proof
    (factored via `sideCapAndRedU64`, `debitLegRaw`, and `creditLegRaw`). -/
private theorem tradeCore_mode23_cap_spec
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {mode allowWideClose : UInt8} {sClk sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 664)
    (hQtyPos : 0 < qty.toNat)
    (hModeEq : mode = 2 ∨ mode = 3)
    (hMode23 : (do
      SolanaM.require (sClk.readU8 (mData + MktOff.status) == STATUS_ACTIVE || sClk.readU8 (mData + MktOff.status) == STATUS_WINDDOWN) PErr.invalidStatus
      if (sClk.readU8 (mData + MktOff.status) == STATUS_ACTIVE) = true then Program.checkOracleFresh mData curSlot else pure ()
      let oiSide ← loadU64 mData (if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)
      let rMktSide ← loadU64 mData (if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
      SolanaM.require (decide (oiSide > 0) && decide (qty ≤ oiSide)) PErr.invalidParams
      let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
      SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
      Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
      let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
      SolanaM.require (__do_lift == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
      let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
      let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
      let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
      let rSell' := rSell - rawXfer
      if rSell' > 0 then do
        let adlSide ← loadU64 mData (if (mode == 2) = true then MktOff.adlLong else MktOff.adlShort)
        let __do_lift ← Math.mulDiv64 rSell' adlSide ADL_ONE
        SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
      else pure ()
      Program.debitLegRaw mData fLData slotSell rawXfer curSlot
      if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
      else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let __do_lift ← loadU64 mData MktOff.tradeFeeBps
      let fee ← Program.computeMarginReq qty markP __do_lift
      if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
      else pure ()
      Program.creditLegRaw mData fSData slotBuy (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if (execPrice != 0 && execPrice != markP) = true then
        if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
          Program.requirePortfolioIm fLData freshCtx curSlot
        else pure ()
      else pure ()
      Program.freeLegIfEmpty fLData slotSell) sClk = .ok () sOut) :
    ∃ sBody, sOut.mem = sBody.mem ∧
      TradeCoreCapPost mData fLData fSData mode qty.toNat execPrice.toNat allowWideClose sClk sBody ∧
      TradeCoreEffQtyPost mData fLData fSData mode sClk sBody := by
  have ⟨_, hMode23⟩ := bind_require_ok hMode23
  have hMode23 := tradeCore_optFresh_helper hMode23
  have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
  have ⟨_, hMode23⟩ := bind_require_ok hMode23
  rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hMode23 with ⟨slotSell, hFindSell, hMode23⟩
  have ⟨hSlB, hMode23⟩ := bind_require_ok hMode23
  have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have ⟨_, hActSell0, hMidSell0⟩ := findLegLoop_found fLData _ 0 slotSell sClk sClk hFindSell hIdxSell
  have hMinSell0 : ∀ k : UInt64, k.toNat < slotSell.toNat →
      sClk.readU8 (Program.legPtrAt fLData k + LegOff.active) ≠ 0 →
      sClk.readU64 (Program.legPtrAt fLData k + LegOff.marketId) ≠ sClk.readU64 (mData + MktOff.marketId) :=
    fun k hk => findLegLoop_min_idx fLData _ 0 slotSell sClk sClk hFindSell hIdxSell k (Nat.zero_le _) hk
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode23 with ⟨_, _, hMode23⟩
  have hMode23 := bind_loadU8_ok hMode23; have ⟨hSideSellB, hMode23⟩ := bind_require_ok hMode23
  let targetSide : UInt8 := if (mode == 2) = true then SIDE_LONG else SIDE_SHORT
  let kOff : UInt64 := if (mode == 2) = true then MktOff.kLong else MktOff.kShort
  let adlOff : UInt64 := if (mode == 2) = true then MktOff.adlLong else MktOff.adlShort
  have hTgtNeFl : targetSide ≠ SIDE_FLAT := by dsimp only [targetSide]; split <;> decide
  have hTgtK : (if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) = kOff := by
    dsimp only [targetSide, kOff]; split <;> rfl
  have hKFit : kOff.toNat + 8 ≤ MktOff.size.toNat := by dsimp only [kOff]; split <;> decide
  have hKDisjRew : ({ off := kOff, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true := by
    dsimp only [kOff]; split <;> decide
  have hKDisjAct : ({ off := kOff, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true := by
    dsimp only [kOff]; split <;> decide
  have hAdlFit : adlOff.toNat + 8 ≤ MktOff.size.toNat := by dsimp only [adlOff]; split <;> decide
  have hAdlDisjRew : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true := by
    dsimp only [adlOff]; split <;> decide
  have hAdlDisjAct : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true := by
    dsimp only [adlOff]; split <;> decide
  have hSideSell0 : sClk.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := beq_iff_eq.mp hSideSellB
  -- Alloc buyer slot (`sClk → s1`)
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨slotBuy, s1, hAlloc, hMode23⟩
  have pFS := findOrAllocLegSlot_cap_pres hm hfS hMFS hAlloc
  have hSp1 : StackRoom s1 664 := by
    have ⟨_, hSpEq, _⟩ := findOrAllocLegSlot_spec fSData mktKeyPtr _ slotBuy sClk s1 hfS hAlloc
    unfold StackRoom at hSpClk ⊢; rw [hSpEq]; exact hSpClk
  have pL01 := disj_pfl_preserves_all hfL pFS.2.2.2.2.2.2.2.2 (fun x hx hr => spansDisj_contra hLS hx hr)
    (pFS.2.2.2.2.2.2.2.1 MktOff.marketId (by decide)) (pFS.2.2.2.2.2.2.2.1 MktOff.kLong (by decide)) (pFS.2.2.2.2.2.2.2.1 MktOff.kShort (by decide))
  have hMode23 := bind_loadU8_ok hMode23; have ⟨hReqSBuy, hMode23⟩ := bind_require_ok hMode23
  simp only [Bool.or_eq_true, beq_iff_eq] at hReqSBuy
  -- Settle both legs (`s1 → s2 → s3`)
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s2, hSetL, hMode23⟩
  have pSetL := settleAndRefreshLeg_cap_helper hd hm hfL hIdxSell hDM hDFL hMFL (hSp1.mono (by omega))
    (by rw [(pL01.2.2.2 slotSell hIdxSell).1]; exact hActSell0)
    (by rw [(pL01.2.2.2 slotSell hIdxSell).2.2.1, hMidSell0, pFS.2.2.2.2.2.2.2.1 MktOff.marketId (by decide)]) hSetL
  have hSp2 : StackRoom s2 608 := pSetL.2.2.2.2.2.2.2.2.2.room_after (need := 608) hSp1
  have pS12 := disj_pfl_preserves_all hfS pSetL.2.2.2.2.2.2.2.2.1 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFS h hx
      · exact spansDisj_contra hMFS h hx
      · exact spansDisj_contra hLS h hx) pSetL.2.2.2.2.2.2.2.1.1 pSetL.2.2.2.2.2.2.2.1.2.1 pSetL.2.2.2.2.2.2.2.1.2.2.1
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s3, hSetS, hMode23⟩
  have pSetS := settleAndRefreshLeg_cap_helper hd hm hfS pFS.1 hDM hDFS hMFS (hSp2.mono (by omega))
    (by rw [(pS12.2.2.2 slotBuy pFS.1).1]; exact pFS.2.1)
    (by rw [(pS12.2.2.2 slotBuy pFS.1).2.2.1, pFS.2.2.1, pSetL.2.2.2.2.2.2.2.1.1, pFS.2.2.2.2.2.2.2.1 MktOff.marketId (by decide)]) hSetS
  have hSp3 : StackRoom s3 552 := pSetS.2.2.2.2.2.2.2.2.2.room_after (need := 552) hSp2
  have pL23 := disj_pfl_preserves_all hfL pSetS.2.2.2.2.2.2.2.2.1 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFL h hx
      · exact spansDisj_contra hMFL h hx
      · exact spansDisj_contra hLS hx h) pSetS.2.2.2.2.2.2.2.1.1 pSetS.2.2.2.2.2.2.2.1.2.1 pSetS.2.2.2.2.2.2.2.1.2.2.1
  -- `sideCapAndRedU64` (`s3 → s4`) + optional seller rem-eff check (`s4 → s5`)
  have hMode23 := bind_loadU64_ok hMode23
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s4, hSC, hMode23⟩
  have ⟨hA34, hSt34, _, hRSellPos3, _, hXferPos, hXferLeLeg, _, _, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty rawXfer s3 s4 (hSp3.mono (by omega)) hSC
  have hSp4 : StackRoom s4 536 := hSt34.room_after (need := 536) hSp3
  have hOptEff : ∀ (rest : SolanaM Unit),
      (if s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer > 0 then do
        let adlSide ← loadU64 mData adlOff
        let __do_lift ← Math.mulDiv64 (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer) adlSide ADL_ONE
        SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
        rest
      else rest) s4 = .ok () sOut →
      ∃ s5, AccMemUnchanged s4 s5 ∧ StackRoom s5 528 ∧
        (0 < (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer).toNat →
          0 < mulDivNat (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer).toNat
                (s4.readU64 (mData + adlOff)).toNat ADL_ONE.toNat) ∧
        rest s5 = .ok () sOut := fun rest hE => by
    by_cases hPos : s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer > 0
    · simp only [hPos, ↓reduceIte] at hE
      have hE := bind_loadU64_ok hE
      rw [bind_ok_iff] at hE; rcases hE with ⟨v, s5, hMd, hE⟩
      have ⟨_, hV, _, _, hStE, hAE, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE v s4 s5 (hSp4.mono (by omega)) hMd
      rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hV
      have ⟨hVp, hRest⟩ := bind_require_ok hE
      exact ⟨s5, hAE, hStE.room_after (need := 528) hSp4, fun _ => by rw [← hV]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hVp), hRest⟩
    · simp only [hPos, ↓reduceIte] at hE
      exact ⟨s4, AccMemUnchanged.refl s4, hSp4.mono (by omega),
        fun hP => absurd (UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < _ from hP)) hPos, hE⟩
  rcases hOptEff _ hMode23 with ⟨s5, hA45, hSp5, hEffSell4, hMode23⟩
  have hA35 := hA34.trans hA45
  -- Factored `debitLegRaw` on seller (`s5 → s6`)
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s6, hDeb, hMode23⟩
  have ⟨hMDeb, hStDeb, hRawSell6, hSideSell6, hEKSell6, _, hActSell6, hMidSell6, hCapL56, _⟩ :=
    kernel_debitLegRaw_spec mData fLData slotSell rawXfer curSlot s5 s6 hm hfL hIdxSell hMFL (hSp5.mono (by omega)) hDeb
  have ⟨hMkt56, hOthL56, hMDebW⟩ := legRawFootprint_preserves hm hfL hIdxSell hMFL hMDeb
  have hSp6 : StackRoom s6 488 := hStDeb.room_after (need := 488) hSp5
  have pS56 := disj_pfl_preserves_all hfS hMDebW (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFS h hx) (fun h => spansDisj_contra hLS h hx))
    (hMkt56 MktOff.marketId (by decide) (by decide)) (hMkt56 MktOff.kLong (by decide) (by decide)) (hMkt56 MktOff.kShort (by decide) (by decide))
  -- Spread (`s6 → s7`)
  rcases tradeCore_mode23_spread_helper hm hfL hfS hMFL hMFS hLS hSp6 hMode23 with
    ⟨s7, hSp7, hClamp, hMkt67, hLockL67, hLockS67, hLegL67, hLegS67, ⟨spL, spS, hSpLe, hCL7, hCS7⟩, hMode23⟩
  have hCapL67 : svmPflTotalCap fLData s7 + spL = svmPflTotalCap fLData s6 + spS := by unfold svmPflTotalCap; rw [hLockL67]; omega
  have hCapS67 : svmPflTotalCap fSData s7 + spS = svmPflTotalCap fSData s6 + spL := by unfold svmPflTotalCap; rw [hLockS67]; omega
  -- Fee computation (`s7 → s8`) + buyer fee block (`s8 → s9`)
  have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨fee, s8, hFee, hMode23⟩
  have ⟨hFeeEq, hA78, hSt78⟩ := computeMarginReq_spec qty _ _ fee s7 s8 (hSp7.mono (by omega)) hFee
  have hSp8 : StackRoom s8 456 := hSt78.room_after (need := 456) hSp7
  rcases tradeCore_mode23_fee_helper hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp8 hMode23 with
    ⟨s9, hSp9, hCapL89, hCapS89, hRew89, hMkt89, hLegL89, hLegS89, hMode23⟩
  -- Factored `creditLegRaw` on buyer (`s9 → s10`)
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s10, hCrBuy, hMode23⟩
  have ⟨hMCr, hStCr, hRawBuy10, hSideBuy10, hEKBuy10, _, hActBuy10, hMidBuy10, hCapS9_10, _⟩ :=
    kernel_creditLegRaw_spec mData fSData slotBuy targetSide rawXfer curSlot s9 s10 hm hfS pFS.1 hMFS (hSp9.mono (by omega)) hCrBuy
  have ⟨hMkt9_10, hOthS9_10, hMCrW⟩ := legRawFootprint_preserves hm hfS pFS.1 hMFS hMCr
  have hSp10 : StackRoom s10 392 := hStCr.room_after (need := 392) hSp9
  have pL9_10 := disj_pfl_preserves_all hfL hMCrW (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFL h hx) (fun h => spansDisj_contra hLS hx h))
    (hMkt9_10 MktOff.marketId (by decide) (by decide)) (hMkt9_10 MktOff.kLong (by decide) (by decide)) (hMkt9_10 MktOff.kShort (by decide) (by decide))
  -- `requirePortfolioIm` S + optional `requirePortfolioIm` L (`s10 → s11 → s12`)
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s11, hImS, hMode23⟩
  have ⟨hA10_11, hSt10_11, hImS10⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s10 s11 hfS (hSp10.mono (by omega)) hImS
  have hSp11 : StackRoom s11 200 := hSt10_11.room_after (need := 200) hSp10
  have hOptImL : ∃ s12, AccMemUnchanged s11 s12 ∧
      Program.freeLegIfEmpty fLData slotSell s12 = .ok () sOut := by
    rcases ite_sol_cases hMode23 with h1 | h0
    · rcases ite_sol_cases h1 with hI | h0'
      · rw [bind_ok_iff] at hI; rcases hI with ⟨_, s12, hImL, hT⟩
        have ⟨hA, _, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s11 s12 hfL (hSp11.mono (by omega)) hImL
        exact ⟨s12, hA, hT⟩
      · exact ⟨s11, AccMemUnchanged.refl s11, h0'⟩
    · exact ⟨s11, AccMemUnchanged.refl s11, h0⟩
  rcases hOptImL with ⟨s12, hA11_12, hFrL⟩
  have hA10_12 := hA10_11.trans hA11_12
  -- `freeLegIfEmpty` L (`s12 → sOut`)
  have ⟨hCapL12_B, hClL12_B, hZL12_B, hOthL12_B, hMkt12_B, hMemF12_B⟩ := freeLegIfEmpty_cap_helper hm hfL hIdxSell hMFL hFrL
  have hStFrL := kernel_freeLegIfEmpty_state fLData slotSell s12 sOut hfL hIdxSell hFrL
  have pS12_B := disj_pfl_preserves_all hfS hMemF12_B (fun x hx hr => spansDisj_contra hLS hr hx)
    (hMkt12_B MktOff.marketId (by decide)) (hMkt12_B MktOff.kLong (by decide)) (hMkt12_B MktOff.kShort (by decide))
  -- Assemble market/leg/capital/loss facts
  have hMkt3_B : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      sOut.readU64 (mData + o) = s3.readU64 (mData + o) := fun o hf' dr da => by
    rw [hMkt12_B o hf', memEqOutside_acc_readU64_eq hm hf' hA10_12, hMkt9_10 o hf' da, hMkt89 o hf' dr,
        memEqOutside_acc_readU64_eq hm hf' hA78, hMkt67 o hf', hMkt56 o hf' da, memEqOutside_acc_readU64_eq hm hf' hA35]
  have hMkt3_6 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s6.readU64 (mData + o) = s3.readU64 (mData + o) := fun o hf' da => by
    rw [hMkt56 o hf' da, memEqOutside_acc_readU64_eq hm hf' hA35]
  have hMkt03_mp : s3.readU64 (mData + MktOff.markPrice) = sClk.readU64 (mData + MktOff.markPrice) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.1, pFS.2.2.2.2.2.2.2.1 MktOff.markPrice (by decide)]
  have hMkt03_bps : s3.readU64 (mData + MktOff.tradeFeeBps) = sClk.readU64 (mData + MktOff.tradeFeeBps) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.1, pFS.2.2.2.2.2.2.2.1 MktOff.tradeFeeBps (by decide)]
  have hMkt03_mmb : svmMktOpenSpreadCapBps mData s3 = svmMktOpenSpreadCapBps mData sClk := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.1]
    unfold svmMktOpenSpreadCapBps
    rw [pFS.2.2.2.2.2.2.2.1 MktOff.imBps (by decide),
        pFS.2.2.2.2.2.2.2.1 MktOff.mmBps (by decide)]
  have hMkt03_rew : s3.readU64 (mData + MktOff.rewardAccrued) = sClk.readU64 (mData + MktOff.rewardAccrued) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.2, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.2, pFS.2.2.2.2.2.2.2.1 MktOff.rewardAccrued (by decide)]
  have hFeeLe : fee.toNat ≤ maxTradeFeeNat mode qty.toNat (sClk.readU64 (mData + MktOff.markPrice)).toNat
      (sClk.readU64 (mData + MktOff.tradeFeeBps)).toNat := by
    have hM : maxTradeFeeNat mode qty.toNat (sClk.readU64 (mData + MktOff.markPrice)).toNat
        (sClk.readU64 (mData + MktOff.tradeFeeBps)).toNat =
        marginReqNat qty.toNat (sClk.readU64 (mData + MktOff.markPrice)).toNat
          (sClk.readU64 (mData + MktOff.tradeFeeBps)).toNat := by
      unfold maxTradeFeeNat; rcases hModeEq with rfl | rfl <;> simp
    rw [hM, hFeeEq, hMkt67 MktOff.markPrice (by decide), hMkt67 MktOff.tradeFeeBps (by decide),
        hMkt3_6 MktOff.markPrice (by decide) (by decide), hMkt3_6 MktOff.tradeFeeBps (by decide) (by decide),
        hMkt03_mp, hMkt03_bps]
    exact Nat.le_refl _
  have hRewB : (sOut.readU64 (mData + MktOff.rewardAccrued)).toNat = (sClk.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat := by
    rw [hMkt12_B MktOff.rewardAccrued (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA10_12,
        hMkt9_10 MktOff.rewardAccrued (by decide) (by decide), hRew89,
        memEqOutside_acc_readU64_eq hm (by decide) hA78, hMkt67 MktOff.rewardAccrued (by decide),
        hMkt3_6 MktOff.rewardAccrued (by decide) (by decide), hMkt03_rew]
  have hLegL6_12 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fLData j
      s12.readU8 (lp + LegOff.active) = s6.readU8 (lp + LegOff.active) ∧
      s12.readU8 (lp + LegOff.side) = s6.readU8 (lp + LegOff.side) ∧
      s12.readU64 (lp + LegOff.marketId) = s6.readU64 (lp + LegOff.marketId) ∧
      s12.readU64 (lp + LegOff.rawBasis) = s6.readU64 (lp + LegOff.rawBasis) ∧
      s12.readU64 (lp + LegOff.entryK) = s6.readU64 (lp + LegOff.entryK) := fun j hj => by
    have p1 := hLegL67 j hj; have p2 := accMem_preserves_leg_fields hfL hj hA78
    have p3 := hLegL89 j hj; have p4 := pL9_10.2.2.2 j hj; have p5 := accMem_preserves_leg_fields hfL hj hA10_12
    exact ⟨p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1))),
      p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1))),
      p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1))),
      p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))),
      p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)))⟩
  have hLegS3_9 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fSData j
      s9.readU8 (lp + LegOff.active) = s3.readU8 (lp + LegOff.active) ∧
      s9.readU8 (lp + LegOff.side) = s3.readU8 (lp + LegOff.side) ∧
      s9.readU64 (lp + LegOff.marketId) = s3.readU64 (lp + LegOff.marketId) ∧
      s9.readU64 (lp + LegOff.rawBasis) = s3.readU64 (lp + LegOff.rawBasis) ∧
      s9.readU64 (lp + LegOff.entryK) = s3.readU64 (lp + LegOff.entryK) := fun j hj => by
    have p1 := accMem_preserves_leg_fields hfS hj hA35; have p2 := pS56.2.2.2 j hj
    have p3 := hLegS67 j hj; have p4 := accMem_preserves_leg_fields hfS hj hA78; have p5 := hLegS89 j hj
    exact ⟨p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1))),
      p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1))),
      p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1))),
      p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))),
      p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)))⟩
  have hOthL1_12 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotSell →
      let lp := Program.legPtrAt fLData j
      s12.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s12.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s12.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s12.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s12.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetL.2.2.2.2.2.2.1 j hj hne; have p2 := pL23.2.2.2 j hj
    have p3 := accMem_preserves_leg_fields hfL hj hA35; have p4 := hOthL56 j hj hne; have p5 := hLegL6_12 j hj
    exact ⟨p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1))),
      p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1))),
      p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1))),
      p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))),
      p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)))⟩
  have hOthS2_B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotBuy →
      let lp := Program.legPtrAt fSData j
      sOut.readU8 (lp + LegOff.active) = s2.readU8 (lp + LegOff.active) ∧
      sOut.readU8 (lp + LegOff.side) = s2.readU8 (lp + LegOff.side) ∧
      sOut.readU64 (lp + LegOff.marketId) = s2.readU64 (lp + LegOff.marketId) ∧
      sOut.readU64 (lp + LegOff.rawBasis) = s2.readU64 (lp + LegOff.rawBasis) ∧
      sOut.readU64 (lp + LegOff.entryK) = s2.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetS.2.2.2.2.2.2.1 j hj hne; have p2 := hLegS3_9 j hj; have p3 := hOthS9_10 j hj hne
    have p4 := accMem_preserves_leg_fields hfS hj hA10_12; have p5 := pS12_B.2.2.2 j hj
    exact ⟨p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1))),
      p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1))),
      p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1))),
      p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))),
      p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)))⟩
  have hSideSell5 : s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := by
    rw [(accMem_preserves_leg_fields hfL hIdxSell hA35).2.1, (pL23.2.2.2 slotSell hIdxSell).2.1,
        pSetL.2.2.2.1, (pL01.2.2.2 slotSell hIdxSell).2.1, hSideSell0]
  have hRawSell5 : s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) = s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) :=
    (accMem_preserves_leg_fields hfL hIdxSell hA35).2.2.2.1
  have hMid0B : sOut.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId) := by
    rw [hMkt3_B MktOff.marketId (by decide) (by decide) (by decide),
        pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1, pFS.2.2.2.2.2.2.2.1 MktOff.marketId (by decide)]
  have hAdlB_eq_4 : sOut.readU64 (mData + adlOff) = s4.readU64 (mData + adlOff) := by
    rw [hMkt3_B adlOff hAdlFit hAdlDisjRew hAdlDisjAct, ← memEqOutside_acc_readU64_eq hm hAdlFit hA34]
  have hEffSell_B : sOut.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 →
      0 < (sOut.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat →
      0 < mulDivNat (sOut.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat
            (if mode = 2 then (sOut.readU64 (mData + MktOff.adlLong)).toNat else (sOut.readU64 (mData + MktOff.adlShort)).toNat)
            ADL_ONE.toNat := fun hAct hRPos => by
    rcases hStFrL with hEqB | ⟨_, _, hA0⟩
    · rw [hEqB] at hRPos ⊢
      have hR12 : s12.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) =
          s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer := by
        rw [(hLegL6_12 slotSell hIdxSell).2.2.2.1, hRawSell6, hRawSell5]
      rw [hR12] at hRPos ⊢
      have hAdlIf : (if mode = 2 then (s12.readU64 (mData + MktOff.adlLong)).toNat else (s12.readU64 (mData + MktOff.adlShort)).toNat) =
          (s12.readU64 (mData + adlOff)).toNat := by
        dsimp only [adlOff]; rcases hModeEq with rfl | rfl <;> rfl
      rw [hAdlIf, ← hEqB, hAdlB_eq_4]; exact hEffSell4 hRPos
    · exact absurd hA0 hAct
  have hEffPost : TradeCoreEffQtyPost mData fLData fSData mode sClk sOut := by
    have hSNeL : SIDE_SHORT ≠ SIDE_LONG := by decide
    refine ⟨fun h => hModeEq.elim (fun h2 => absurd (h2.symm.trans h) (by decide)) (fun h3 => absurd (h3.symm.trans h) (by decide)),
      fun h => hModeEq.elim (fun h2 => absurd (h2.symm.trans h) (by decide)) (fun h3 => absurd (h3.symm.trans h) (by decide)),
      fun _ => ⟨⟨slotSell, hIdxSell, hEffSell_B⟩, fun hMono => ?_⟩⟩
    exact svmPflMktEffQtyPos_of_single_slot hMid0B hMono.1 hMono.2
      (fun j hj hne => by
        have p0 := pL01.2.2.2 j hj; have p1 := hOthL1_12 j hj hne; have p2 := hOthL12_B j hj hne
        exact ⟨p2.1.trans (p1.1.trans p0.1), p2.2.1.trans (p1.2.1.trans p0.2.1),
          p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1), p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1)⟩)
      (fun hAct _ hRPos => by
        have hE := hEffSell_B hAct hRPos
        rcases hStFrL with hEqB | ⟨_, _, hA0⟩
        · rw [hEqB] at hRPos hE ⊢
          have hRNe0 : s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer ≠ 0 := fun h => by
            rw [(hLegL6_12 slotSell hIdxSell).2.2.2.1, hRawSell6, h] at hRPos; change 0 < 0 at hRPos; omega
          have hSB : s12.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := by
            simp only [(hLegL6_12 slotSell hIdxSell).2.1, hSideSell6, beq_eq_false_iff_ne.mpr hRNe0, Bool.false_eq_true, ↓reduceIte, hSideSell5]
          rw [hSB]; dsimp only [targetSide] at *
          rcases hModeEq with rfl | rfl
          · simp only [beq_self_eq_true, ↓reduceIte] at hE ⊢; exact hE
          · simp only [show ((3 : UInt8) == 2) = false by decide, Bool.false_eq_true, ↓reduceIte, hSNeL] at hE ⊢; exact hE
        · exact absurd hA0 hAct)
  let lossL := svmLegLossAt mData fLData slotSell s1
  let lossS := svmLegLossAt mData fSData slotBuy s2
  have hPureRedSell : SvmMktPureReduce mData fLData sClk sOut := by
    refine svmMktPureReduce_of_single_slot hIdxSell hMid0B
      (fun j hj hne => by
        have p0 := pL01.2.2.2 j hj; have p1 := hOthL1_12 j hj hne; have p2 := hOthL12_B j hj hne
        exact ⟨p2.1.trans (p1.1.trans p0.1), p2.2.1.trans (p1.2.1.trans p0.2.1),
          p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1), p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1)⟩)
      hActSell0 hMidSell0 hMinSell0 (fun hAct _ hSdNe => by
        rcases hStFrL with hEqB | ⟨_, _, hA0⟩
        · rw [hEqB, (hLegL6_12 slotSell hIdxSell).2.1] at hSdNe
          have hNe0 : s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer ≠ 0 := fun h0 =>
            hSdNe (by rw [hSideSell6, beq_iff_eq.mpr h0]; rfl)
          refine ⟨?_, ?_⟩
          · rw [hEqB, (hLegL6_12 slotSell hIdxSell).2.1, hSideSell6, beq_eq_false_iff_ne.mpr hNe0]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hSideSell5, hSideSell0]
          · rw [hEqB, (hLegL6_12 slotSell hIdxSell).2.2.2.1, hRawSell6, hRawSell5,
                (pL23.2.2.2 slotSell hIdxSell).2.2.2.1, pSetL.2.2.2.2.2.1, (pL01.2.2.2 slotSell hIdxSell).2.2.2.1]
            rw [(pL23.2.2.2 slotSell hIdxSell).2.2.2.1, pSetL.2.2.2.2.2.1, (pL01.2.2.2 slotSell hIdxSell).2.2.2.1] at hXferLeLeg
            rw [u64_sub_toNat_noWrap hXferLeLeg]; omega
        · exact absurd hA0 hAct)
  have hImSPost : (sOut.readU64 (fSData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fSData sOut := by
    have hImEq : sOut.readU64 (fSData + PflOff.totalIm) = s10.readU64 (fSData + PflOff.totalIm) := by
      have h1 : sOut.readU64 (fSData + PflOff.totalIm) = s12.readU64 (fSData + PflOff.totalIm) :=
        hfS.memEqOutside_readU64 (by decide) hMemF12_B fun x hx hr =>
          spansDisj_contra hLS hr (hfS.inSpan_sub (by decide) hx)
      rw [h1, memEqOutside_acc_readU64_eq hfS (by decide) hA10_12]
    rw [hImEq, pS12_B.1, accMem_preserves_totalCap hfS hA10_12]
    exact hImS10
  refine ⟨sOut, rfl, ⟨hQtyPos, hModeEq.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))),
    fun _ hNe => ?_,
    fun h => absurd h (by rintro (h0 | ⟨_, hO⟩); exact hModeEq.elim (fun h2 => absurd (h2.symm.trans h0) (by decide)) (fun h3 => absurd (h3.symm.trans h0) (by decide)); exact hPureRedSell.not_netOpened hO),
    fun _ => hImSPost,
    ⟨fun h1 => absurd h1 (hModeEq.elim (fun h2 => by rw [h2]; decide) (fun h3 => by rw [h3]; decide)),
     fun _ => ⟨Or.inr hPureRedSell, Or.inl hImSPost⟩⟩,
    fun hCl => ?_, fun hCl => ?_,
    lossL, lossS, 0, fee.toNat, spL, spS, Nat.zero_le _, hFeeLe, by omega,
    by rw [← hMkt03_mp, ← hMkt3_6 MktOff.markPrice (by decide) (by decide)]
       unfold maxTradeSpreadNat; rcases hModeEq with rfl | rfl <;> exact hSpLe,
    by have := pL01.1; have := pSetL.1; have := pL23.1; have := accMem_preserves_totalCap hfL hA35
       have := accMem_preserves_totalCap hfL hA78; have := pL9_10.1; have := accMem_preserves_totalCap hfL hA10_12
       unfold svmPflTotalCap at *; omega,
    by have := pFS.2.2.2.1; have := pS12.1; have := pSetS.1; have := accMem_preserves_totalCap hfS hA35
       have := pS56.1; have := accMem_preserves_totalCap hfS hA78; have := accMem_preserves_totalCap hfS hA10_12
       have := pS12_B.1; unfold svmPflTotalCap at *; omega,
    fun _ => by rw [← pL01.2.2.1]; exact svmLegLossAt_le_sum hIdxSell,
    fun _ => by rw [← pFS.2.2.2.2.2.1, ← pS12.2.2.1]; exact svmLegLossAt_le_sum pFS.1,
    fun hCl => ?_, fun hCl => ?_⟩, hEffPost⟩
  · have hC := hClamp (fun h => hNe (by rw [h]; rfl))
    have hCap36 : svmMktOpenSpreadCapBps mData s6 = svmMktOpenSpreadCapBps mData s3 := by
      unfold svmMktOpenSpreadCapBps
      rw [hMkt3_6 MktOff.imBps (by decide) (by decide),
          hMkt3_6 MktOff.mmBps (by decide) (by decide)]
    rw [hMkt3_6 MktOff.markPrice (by decide) (by decide), hCap36, hMkt03_mp, hMkt03_mmb] at hC
    exact hC
  · apply hClL12_B
    exact svmPflLegsClean_of_single_slot (pL01.2.1 hCl)
      (fun j hj hne => by have p := hOthL1_12 j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => by
        rw [(hLegL6_12 slotSell hIdxSell).2.2.2.1, hRawSell6] at hR
        rw [(hLegL6_12 slotSell hIdxSell).2.1, hSideSell6, beq_iff_eq.mpr hR]; rfl)
  · exact svmPflLegsClean_of_single_slot (pS12.2.1 (pFS.2.2.2.2.1 hCl))
      (fun j hj hne => by have p := hOthS2_B j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => by
        have hRNat := congrArg UInt64.toNat hR
        rw [(pS12_B.2.2.2 slotBuy pFS.1).2.2.2.1, (accMem_preserves_leg_fields hfS pFS.1 hA10_12).2.2.2.1, hRawBuy10] at hRNat
        change _ = 0 at hRNat; omega)
  · have hZL12 : svmLegLossAt mData fLData slotSell s12 = 0 := by
      by_cases hR0 : s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer = 0
      · exact svmLegLossAt_zero_of_side_flat (by rw [(hLegL6_12 slotSell hIdxSell).2.1, hSideSell6, beq_iff_eq.mpr hR0]; rfl)
      · apply svmLegLossAt_zero_of_entryK_eq
        have hRPos1 : 0 < (s1.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat := by
          rw [← pSetL.2.2.2.2.2.1, ← (pL23.2.2.2 slotSell hIdxSell).2.2.2.1]; exact hRSellPos3
        have hSideSell1 : s1.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide :=
          (pL01.2.2.2 slotSell hIdxSell).2.1.trans hSideSell0
        have hEK2 := pSetL.2.1 (by rw [hSideSell1]; exact hTgtNeFl) hRPos1
        simp only [(hLegL6_12 slotSell hIdxSell).2.1, hSideSell6, beq_eq_false_iff_ne.mpr hR0, Bool.false_eq_true, ↓reduceIte, hSideSell5,
            (hLegL6_12 slotSell hIdxSell).2.2.2.2, hEKSell6, (accMem_preserves_leg_fields hfL hIdxSell hA35).2.2.2.2,
            (pL23.2.2.2 slotSell hIdxSell).2.2.2.2, hEK2, hSideSell1, hTgtK,
            memEqOutside_acc_readU64_eq hm hKFit hA10_12, hMkt9_10 kOff hKFit hKDisjAct, hMkt89 kOff hKFit hKDisjRew,
            memEqOutside_acc_readU64_eq hm hKFit hA78, hMkt67 kOff hKFit, hMkt3_6 kOff hKFit hKDisjAct]
        dsimp only [kOff]; split
        · rw [pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1]
        · rw [pSetS.2.2.2.2.2.2.2.1.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.1]
    have hZLB := hZL12_B hZL12
    have hEq := svmPflMktLossSum_single_slot_zero hIdxSell (fun j hj hne => by
      have p1 := hOthL1_12 j hj hne; have p2 := hOthL12_B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hMkt3_B MktOff.marketId (by decide) (by decide) (by decide), pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1])
        (by rw [hMkt3_B MktOff.kLong (by decide) (by decide) (by decide), pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1])
        (by rw [hMkt3_B MktOff.kShort (by decide) (by decide) (by decide), pSetS.2.2.2.2.2.2.2.1.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.1])
        (p2.1.trans p1.1) (p2.2.1.trans p1.2.1) (p2.2.2.1.trans p1.2.2.1) (p2.2.2.2.1.trans p1.2.2.2.1) (p2.2.2.2.2.trans p1.2.2.2.2)) hZLB
    rw [pL01.2.2.1] at hEq; omega
  · have hZSB : svmLegLossAt mData fSData slotBuy sOut = 0 := by
      have hSideBuy9Eq : s9.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) := by
        rw [(hLegS3_9 slotBuy pFS.1).2.1, pSetS.2.2.2.1, (pS12.2.2.2 slotBuy pFS.1).2.1]
      have hTgtEq : (if mode = 2 then SIDE_LONG else SIDE_SHORT) = targetSide := by
        dsimp only [targetSide]; rcases hModeEq with rfl | rfl <;> rfl
      have hSideBuyB : sOut.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := by
        rw [(pS12_B.2.2.2 slotBuy pFS.1).2.1, (accMem_preserves_leg_fields hfS pFS.1 hA10_12).2.1, hSideBuy10, hSideBuy9Eq]
        rcases hReqSBuy with h | h
        · rw [h]; simp
        · rw [h, hTgtEq]; simp [hTgtNeFl]
      apply svmLegLossAt_zero_of_entryK_eq
      rw [hSideBuyB, hTgtK, (pS12_B.2.2.2 slotBuy pFS.1).2.2.2.2, (accMem_preserves_leg_fields hfS pFS.1 hA10_12).2.2.2.2, hEKBuy10, hSideBuy9Eq]
      by_cases hFl : (s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) == SIDE_FLAT) = true
      · simp only [hFl, ↓reduceIte, hTgtK]
        rw [hMkt12_B kOff hKFit, memEqOutside_acc_readU64_eq hm hKFit hA10_12, hMkt9_10 kOff hKFit hKDisjAct]
      · simp only [hFl, Bool.false_eq_true, ↓reduceIte]
        have hNeFl1 : s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) ≠ SIDE_FLAT := fun h => hFl (beq_iff_eq.mpr h)
        have hSideBuy2 : s2.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide :=
          (pS12.2.2.2 slotBuy pFS.1).2.1.trans (hReqSBuy.elim (fun h => absurd h hNeFl1) (fun h => h.trans hTgtEq))
        have hRPos2 : 0 < (s2.readU64 (Program.legPtrAt fSData slotBuy + LegOff.rawBasis)).toNat := by
          by_cases h0 : (s2.readU64 (Program.legPtrAt fSData slotBuy + LegOff.rawBasis)).toNat = 0
          · exact absurd (pS12.2.1 (pFS.2.2.2.2.1 hCl) slotBuy pFS.1 (by rw [(pS12.2.2.2 slotBuy pFS.1).1]; exact pFS.2.1) (UInt64.toNat_inj.mp h0))
              (by rw [hSideBuy2]; exact hTgtNeFl)
          · omega
        have hEK3 := pSetS.2.1 (by rw [hSideBuy2]; exact hTgtNeFl) hRPos2
        rw [(hLegS3_9 slotBuy pFS.1).2.2.2.2, hEK3, hSideBuy2, hTgtK, hMkt3_B kOff hKFit hKDisjRew hKDisjAct]
        dsimp only [kOff]; split
        · rw [pSetS.2.2.2.2.2.2.2.1.2.1]
        · rw [pSetS.2.2.2.2.2.2.2.1.2.2.1]
    have hEq := svmPflMktLossSum_single_slot_zero pFS.1 (fun j hj hne => by
      have p := hOthS2_B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hMkt3_B MktOff.marketId (by decide) (by decide) (by decide), pSetS.2.2.2.2.2.2.2.1.1])
        (by rw [hMkt3_B MktOff.kLong (by decide) (by decide) (by decide), pSetS.2.2.2.2.2.2.2.1.2.1])
        (by rw [hMkt3_B MktOff.kShort (by decide) (by decide) (by decide), pSetS.2.2.2.2.2.2.2.1.2.2.1])
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hZSB
    rw [pS12.2.2.1, pFS.2.2.2.2.2.1] at hEq; omega

private theorem svmMktTradeNetOpened_post_memEq {mData fX : Ptr} {s sClk sBody s' : SvmState}
    (hm : MktPtrValid mData) (hfX : PflPtrValid fX)
    (hAccClk : AccMemUnchanged s sClk) (hMemEq : s'.mem = sBody.mem)
    (hO : SvmMktTradeNetOpened mData fX s s') :
    SvmMktTradeNetOpened mData fX sClk sBody := by
  have hRd64Eq : ∀ p, s'.readU64 p = sBody.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32; simp [hMemEq]
  have hRd8Eq : ∀ p, s'.readU8 p = sBody.readU8 p := fun p => by
    unfold SvmState.readU8; simp [hMemEq]
  have hO1 : SvmMktTradeNetOpened mData fX s sBody := by
    rcases hO with ⟨j, hj, h1, h2, h3, h4⟩
    refine ⟨j, hj, by rw [← hRd8Eq]; exact h1, by rw [← hRd64Eq]; exact h2, by rw [← hRd8Eq]; exact h3,
      fun slot hsl ha hm' hmin => ?_⟩
    obtain ⟨ha1, ha2⟩ := h4 slot hsl ha hm' hmin
    refine ⟨ha1, ?_⟩
    rcases ha2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [← hRd8Eq]; exact h))
    · exact Or.inr (Or.inr (by rw [← hRd64Eq]; exact h))
  exact (svmMktTradeNetOpened_acc_pre_iff hm hfX hAccClk).mp hO1

private theorem svmMktPureReduce_post_memEq {mData fX : Ptr} {s sClk sBody s' : SvmState}
    (hm : MktPtrValid mData) (hfX : PflPtrValid fX)
    (hAccClk : AccMemUnchanged s sClk) (hMemEq : s'.mem = sBody.mem)
    (hR : SvmMktPureReduce mData fX sClk sBody) :
    SvmMktPureReduce mData fX s s' := by
  have hRd64Eq : ∀ p, s'.readU64 p = sBody.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32; simp [hMemEq]
  have hRd8Eq : ∀ p, s'.readU8 p = sBody.readU8 p := fun p => by
    unfold SvmState.readU8; simp [hMemEq]
  rcases hR.acc_pre hm hfX hAccClk with ⟨hM, hJ, hS⟩
  refine ⟨(hRd64Eq _).trans hM, fun j hj hA' hM' => ?_, fun slot hsl hA0 hM0 hMin0 hSd0 hA' hM' hSd' => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hJ j hj (by rw [← hRd8Eq]; exact hA') (by rw [← hRd64Eq]; exact hM')
    refine ⟨h1, h2, fun hSd => ?_⟩
    obtain ⟨hs, hr⟩ := h3 (by rw [← hRd8Eq]; exact hSd)
    exact ⟨hs.trans (hRd8Eq _).symm, by rw [hRd64Eq]; exact hr⟩
  · obtain ⟨hs, hr⟩ := hS slot hsl hA0 hM0 hMin0 hSd0
      (by rw [← hRd8Eq]; exact hA') (by rw [← hRd64Eq]; exact hM') (by rw [← hRd8Eq]; exact hSd')
    exact ⟨(hRd8Eq _).trans hs, by rw [hRd64Eq]; exact hr⟩

/-- Combined capital/fee/spread/loss + `TradeCoreEffQtyPost` (`ActiveLegMarginPositive`) proof for `Program.tradeCore`. -/
private theorem kernel_tradeCore_cap_eff_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCoreCapPost mData fLData fSData
      (s.readU8 (argsPtr + 8))
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' ∧
    TradeCoreEffQtyPost mData fLData fSData (s.readU8 (argsPtr + 8)) s s' := by
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hQtyB, hok⟩ := bind_require_ok hok
  have hQtyPos : 0 < (s.readU64 (argsPtr + 16)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQtyB)
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have hSp704 : StackRoom s 704 := hSp.mono (by unfold tradeCoreStackNeed; split <;> omega)
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp704.mono (by omega)) hClk
  have hok := bind_loadU64_ok hok
  have hSt0Eq : sClk.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) :=
    memEqOutside_acc_readU8_eq hm (by decide) hAccClk
  -- Helper: wrap `s → sClk → sBody → s'` via `AccMemUnchanged` (`getClockSlot`) and `log64`!
  have hLift : ∀ {m : UInt8} {aw : UInt8} {sBody : SvmState},
      TradeCoreCapPost mData fLData fSData m (s.readU64 (argsPtr + 16)).toNat (s.readU64 (argsPtr + 24)).toNat aw sClk sBody →
      TradeCoreEffQtyPost mData fLData fSData m sClk sBody →
      s'.mem = sBody.mem →
      TradeCoreCapPost mData fLData fSData m (s.readU64 (argsPtr + 16)).toNat (s.readU64 (argsPtr + 24)).toNat aw s s' ∧
      TradeCoreEffQtyPost mData fLData fSData m s s' := by
    intro m aw sBody hCap hEff hMemEq
    have hRd64Eq : ∀ p, s'.readU64 p = sBody.readU64 p := fun p => by
      unfold SvmState.readU64 SvmState.readU32; simp [hMemEq]
    have hRd8Eq : ∀ p, s'.readU8 p = sBody.readU8 p := fun p => by unfold SvmState.readU8; simp [hMemEq]
    have hCapL' : svmPflTotalCap fLData s' = svmPflTotalCap fLData sBody := by unfold svmPflTotalCap; rw [hRd64Eq, hRd64Eq]
    have hCapS' : svmPflTotalCap fSData s' = svmPflTotalCap fSData sBody := by unfold svmPflTotalCap; rw [hRd64Eq, hRd64Eq]
    have hSumL' : svmPflMktLossSum mData fLData s' = svmPflMktLossSum mData fLData sBody :=
      svmPflMktLossSum_eq_of_slots fun j _ => svmLegLossAt_eq_of_fields (hRd64Eq _) (hRd64Eq _) (hRd64Eq _) (hRd8Eq _) (hRd8Eq _) (hRd64Eq _) (hRd64Eq _) (hRd64Eq _)
    have hSumS' : svmPflMktLossSum mData fSData s' = svmPflMktLossSum mData fSData sBody :=
      svmPflMktLossSum_eq_of_slots fun j _ => svmLegLossAt_eq_of_fields (hRd64Eq _) (hRd64Eq _) (hRd64Eq _) (hRd8Eq _) (hRd8Eq _) (hRd64Eq _) (hRd64Eq _) (hRd64Eq _)
    have hCl' : ∀ fX, SvmPflLegsClean fX sBody → SvmPflLegsClean fX s' := fun fX h i hi hA hR => by
      rw [hRd8Eq]; exact h i hi (by rw [← hRd8Eq]; exact hA) (by rw [← hRd64Eq]; exact hR)
    have hEffPre : ∀ fX, PflPtrValid fX → SvmPflMktEffQtyPos mData fX s → SvmPflMktEffQtyPos mData fX sClk := by
      intro fX hfX hPre
      dsimp only [SvmPflMktEffQtyPos] at hPre ⊢
      intro j hj hA hMidJ hR
      have p := accMem_preserves_leg_fields hfX hj hAccClk
      have hMidC : sClk.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) :=
        memEqOutside_acc_readU64_eq hm (by decide) hAccClk
      have hAdlLC : sClk.readU64 (mData + MktOff.adlLong) = s.readU64 (mData + MktOff.adlLong) :=
        memEqOutside_acc_readU64_eq hm (by decide) hAccClk
      have hAdlSC : sClk.readU64 (mData + MktOff.adlShort) = s.readU64 (mData + MktOff.adlShort) :=
        memEqOutside_acc_readU64_eq hm (by decide) hAccClk
      rw [p.2.1, p.2.2.2.1, hAdlLC, hAdlSC]
      exact hPre j hj (p.1 ▸ hA) (by rw [← p.2.2.1, hMidJ, hMidC]) (p.2.2.2.1 ▸ hR)
    have hEffPost : ∀ fX, SvmPflMktEffQtyPos mData fX sBody → SvmPflMktEffQtyPos mData fX s' := by
      intro fX hPost
      dsimp only [SvmPflMktEffQtyPos] at hPost ⊢
      intro j hj hA hMidJ hR
      rw [hRd8Eq, hRd64Eq, hRd64Eq, hRd64Eq]
      exact hPost j hj (by rw [← hRd8Eq]; exact hA) (by rw [← hRd64Eq, ← hRd64Eq]; exact hMidJ) (by rw [← hRd64Eq]; exact hR)
    have hAdlLClk : sClk.readU64 (mData + MktOff.adlLong) = s.readU64 (mData + MktOff.adlLong) :=
      memEqOutside_acc_readU64_eq hm (by decide) hAccClk
    have hAdlSClk : sClk.readU64 (mData + MktOff.adlShort) = s.readU64 (mData + MktOff.adlShort) :=
      memEqOutside_acc_readU64_eq hm (by decide) hAccClk
    have hEff' : TradeCoreEffQtyPost mData fLData fSData m s s' := by
      unfold TradeCoreEffQtyPost at hEff ⊢
      refine ⟨fun hm0 => ?_, fun hm1 => ?_, fun hm23 => ?_⟩
      · rcases hEff.1 hm0 with ⟨⟨sL, sS, hL, hS, hSL, hSS, hRL, hEL, hRS, hES⟩, hPres⟩
        refine ⟨⟨sL, sS, hL, hS, by rw [hRd8Eq]; exact hSL, by rw [hRd8Eq]; exact hSS,
          by rw [hRd64Eq]; exact hRL, by rw [hRd64Eq, hRd64Eq]; exact hEL,
          by rw [hRd64Eq]; exact hRS, by rw [hRd64Eq, hRd64Eq]; exact hES⟩, fun hMono => ?_⟩
        have hM' : (sClk.readU64 (mData + MktOff.adlLong)).toNat ≤ (sBody.readU64 (mData + MktOff.adlLong)).toNat ∧
            (sClk.readU64 (mData + MktOff.adlShort)).toNat ≤ (sBody.readU64 (mData + MktOff.adlShort)).toNat := by
          rw [hAdlLClk, hAdlSClk, ← hRd64Eq, ← hRd64Eq]; exact hMono
        exact ⟨fun h => hEffPost fLData ((hPres hM').1 (hEffPre fLData hfL h)),
               fun h => hEffPost fSData ((hPres hM').2 (hEffPre fSData hfS h))⟩
      · rcases hEff.2.1 hm1 with ⟨⟨sL, sS, hL, hS, hFL, hFS⟩, hPres⟩
        refine ⟨⟨sL, sS, hL, hS,
          fun hA hR => by rw [hRd8Eq, hRd64Eq, hRd64Eq]; exact hFL (by rw [← hRd8Eq]; exact hA) (by rw [← hRd64Eq]; exact hR),
          fun hA hR => by rw [hRd8Eq, hRd64Eq, hRd64Eq]; exact hFS (by rw [← hRd8Eq]; exact hA) (by rw [← hRd64Eq]; exact hR)⟩,
          fun hMono => ?_⟩
        have hM' : (sClk.readU64 (mData + MktOff.adlLong)).toNat ≤ (sBody.readU64 (mData + MktOff.adlLong)).toNat ∧
            (sClk.readU64 (mData + MktOff.adlShort)).toNat ≤ (sBody.readU64 (mData + MktOff.adlShort)).toNat := by
          rw [hAdlLClk, hAdlSClk, ← hRd64Eq, ← hRd64Eq]; exact hMono
        exact ⟨fun h => hEffPost fLData ((hPres hM').1 (hEffPre fLData hfL h)),
               fun h => hEffPost fSData ((hPres hM').2 (hEffPre fSData hfS h))⟩
      · rcases hEff.2.2 hm23 with ⟨⟨sSell, hSell, hFSell⟩, hPres⟩
        refine ⟨⟨sSell, hSell, fun hA hR => by
            rw [hRd64Eq, hRd64Eq, hRd64Eq]; exact hFSell (by rw [← hRd8Eq]; exact hA) (by rw [← hRd64Eq]; exact hR)⟩,
          fun hMono h => ?_⟩
        have hM' : (sClk.readU64 (mData + MktOff.adlLong)).toNat ≤ (sBody.readU64 (mData + MktOff.adlLong)).toNat ∧
            (sClk.readU64 (mData + MktOff.adlShort)).toNat ≤ (sBody.readU64 (mData + MktOff.adlShort)).toNat := by
          rw [hAdlLClk, hAdlSClk, ← hRd64Eq, ← hRd64Eq]; exact hMono
        exact hEffPost fLData (hPres hM' (hEffPre fLData hfL h))
    unfold TradeCoreCapPost at hCap ⊢
    have hCapClk : svmMktOpenSpreadCapBps mData sClk = svmMktOpenSpreadCapBps mData s := by
      unfold svmMktOpenSpreadCapBps
      rw [memEqOutside_acc_readU64_eq hm (o := MktOff.imBps) (by decide) hAccClk,
          memEqOutside_acc_readU64_eq hm (o := MktOff.mmBps) (by decide) hAccClk]
    rw [memEqOutside_acc_readU64_eq hm (o := MktOff.markPrice) (by decide) hAccClk,
        memEqOutside_acc_readU64_eq hm (o := MktOff.tradeFeeBps) (by decide) hAccClk,
        hCapClk,
        memEqOutside_acc_readU64_eq hm (o := MktOff.rewardAccrued) (by decide) hAccClk] at hCap
    have hOpenClkBody : ∀ fX, PflPtrValid fX → SvmMktTradeNetOpened mData fX s s' → SvmMktTradeNetOpened mData fX sClk sBody :=
      fun _ hfX hO => svmMktTradeNetOpened_post_memEq hm hfX hAccClk hMemEq hO
    have hRedLift : ∀ fX, PflPtrValid fX → SvmMktPureReduce mData fX sClk sBody → SvmMktPureReduce mData fX s s' :=
      fun _ hfX hR => svmMktPureReduce_post_memEq hm hfX hAccClk hMemEq hR
    rcases hCap with ⟨hq, hm', hcl, himL, himS, hRed, hClL, hClS, sL, sS, fL, fS, spL, spS, hfL', hfS', hRew, hSp', hCL, hCS, hLeL, hLeS, hTelL, hTelS⟩
    refine ⟨⟨hq, hm', fun hCond hNe => hcl (by
        rcases hCond with h | h | ⟨h4, hOr⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h4, hOr.elim (fun h => Or.inl (hOpenClkBody fLData hfL h)) (fun h => Or.inr (hOpenClkBody fSData hfS h))⟩)) hNe,
      fun hCond => by rw [hRd64Eq, hCapL']; exact himL (hCond.elim Or.inl (fun ⟨hM, hO⟩ => Or.inr ⟨hM, hOpenClkBody fLData hfL hO⟩)),
      fun hCond => by rw [hRd64Eq, hCapS']; exact himS (hCond.elim Or.inl (fun ⟨hM, hO⟩ => Or.inr ⟨hM, hOpenClkBody fSData hfS hO⟩)),
      ⟨fun h1 => let ⟨rL, rS⟩ := hRed.1 h1; ⟨hRedLift fLData hfL rL, hRedLift fSData hfS rS⟩,
       fun h23 => let ⟨rL, rS⟩ := hRed.2 h23
         ⟨rL.elim (fun hI => Or.inl (by rw [hRd64Eq, hCapL']; exact hI)) (fun r => Or.inr (hRedLift fLData hfL r)),
          rS.elim (fun hI => Or.inl (by rw [hRd64Eq, hCapS']; exact hI)) (fun r => Or.inr (hRedLift fSData hfS r))⟩⟩,
      fun h => hCl' fLData (hClL (accMem_preserves_clean hfL hAccClk h)),
      fun h => hCl' fSData (hClS (accMem_preserves_clean hfS hAccClk h)),
      sL, sS, fL, fS, spL, spS, hfL', hfS', ?_, hSp', ?_, ?_, ?_, ?_, ?_, ?_⟩, hEff'⟩
    · rw [hRd64Eq]; exact hRew
    · rw [hCapL']; rw [accMem_preserves_totalCap hfL hAccClk] at hCL; exact hCL
    · rw [hCapS']; rw [accMem_preserves_totalCap hfS hAccClk] at hCS; exact hCS
    · intro h; rw [← accMem_preserves_lossSum hm hfL hAccClk]
      exact hLeL (h.elim Or.inl (fun h2 => Or.inr (accMem_preserves_clean hfL hAccClk h2)))
    · intro h; rw [← accMem_preserves_lossSum hm hfS hAccClk]
      exact hLeS (h.elim Or.inl (fun h2 => Or.inr (accMem_preserves_clean hfS hAccClk h2)))
    · intro h; rw [hSumL', ← accMem_preserves_lossSum hm hfL hAccClk]
      exact hTelL (accMem_preserves_clean hfL hAccClk h)
    · intro h; rw [hSumS', ← accMem_preserves_lossSum hm hfS hAccClk]
      exact hTelS (accMem_preserves_clean hfS hAccClk h)
  by_cases hM0 : (s.readU8 (argsPtr + 8) == 0) = true
  · have hEq0 : s.readU8 (argsPtr + 8) = 0 := beq_iff_eq.mp hM0
    have hSp0 : StackRoom s 736 := by unfold tradeCoreStackNeed at hSp; rw [hEq0] at hSp; simpa using hSp
    have hSpClk : StackRoom sClk 696 := hStClk.room_after (need := 696) hSp0
    simp only [hM0, ↓reduceIte] at hok
    rw [← hSt0Eq] at hok
    rcases tradeCore_mode0_cap_spec hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hQtyPos hok with ⟨sBody, hMemLog, hC, hE⟩
    rw [hEq0]
    have hC' : TradeCoreCapPost mData fLData fSData 0 (s.readU64 (argsPtr + 16)).toNat
        (s.readU64 (argsPtr + 24)).toNat (s.readU8 (argsPtr + 9)) sClk sBody := by
      rcases hC with ⟨hq, hm', hcl, himL, himS, hRed, hRest⟩
      exact ⟨hq, hm', fun _ hNe => hcl (Or.inl (Or.inl rfl)) hNe, himL, himS, hRed, hRest⟩
    exact hLift hC' hE hMemLog
  · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hok
    have hSpClk : StackRoom sClk 664 := hStClk.room_after (need := 664) hSp704
    by_cases hM1 : (s.readU8 (argsPtr + 8) == 1) = true
    · have hEq1 : s.readU8 (argsPtr + 8) = 1 := beq_iff_eq.mp hM1
      simp only [hM1, ↓reduceIte] at hok
      rw [← hSt0Eq] at hok
      rcases tradeCore_mode1_cap_spec hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hQtyPos hok with ⟨sBody, hMemLog, hC, hE⟩
      rw [hEq1]; exact hLift hC hE hMemLog
    · simp only [hM1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hM23 : (s.readU8 (argsPtr + 8) == 2 || s.readU8 (argsPtr + 8) == 3) = true
      · simp only [hM23, ↓reduceIte] at hok
        rw [← hSt0Eq] at hok
        simp only [Bool.or_eq_true, beq_iff_eq] at hM23
        rcases tradeCore_mode23_cap_spec hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hQtyPos hM23 hok with ⟨sBody, hMemLog, hC, hE⟩
        exact hLift hC hE hMemLog
      · simp only [hM23, Bool.false_eq_true, ↓reduceIte] at hok
        unfold SolanaM.fail at hok; cases hok

/-- **Item 2 Standalone Capital/Fee/Spread/Loss Spec for `Program.tradeCore`** (`mode ∈ {0,1,2,3}`). -/
theorem kernel_tradeCore_cap_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCoreCapPost mData fLData fSData
      (s.readU8 (argsPtr + 8))
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' :=
  (kernel_tradeCore_cap_eff_spec dData mData fLData fSData argsPtr s s'
    hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hok).1

/-- **`ActiveLegMarginPositive` / Positive Effective Quantity Spec for `Program.tradeCore`** (`mode ∈ {0,1,2,3}`). -/
theorem kernel_tradeCore_effQtyPos_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCoreEffQtyPost mData fLData fSData (s.readU8 (argsPtr + 8)) s s' :=
  (kernel_tradeCore_cap_eff_spec dData mData fLData fSData argsPtr s s'
    hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hok).2

/-- Helper: reading `mData.{marketId, kLong, kShort, markPrice, tradeFeeBps, maxMoveBps}` is preserved by
    `TradeCoreCorePost` (via `TradeCoreFootprint.preserves_mkt_readU64`). -/
private theorem tradeCoreCorePost_preserves_mkt_cfg {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hCore : TradeCoreCorePost dData mData fLData fSData n s s') :
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧
    s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
    s'.readU64 (mData + MktOff.markPrice) = s.readU64 (mData + MktOff.markPrice) ∧
    s'.readU64 (mData + MktOff.tradeFeeBps) = s.readU64 (mData + MktOff.tradeFeeBps) ∧
    svmMktOpenSpreadCapBps mData s' = svmMktOpenSpreadCapBps mData s :=
  ⟨TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.memOut,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.memOut,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.memOut,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.memOut,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.memOut,
   by unfold svmMktOpenSpreadCapBps
      rw [TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.memOut,
          TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.memOut]⟩

namespace Internal
/-- Stack-local `writeU64` within `[subArgs, subArgs + 40)` preserves account memory. -/
theorem netted_stackStore64 (subArgs off v : UInt64) (st : SvmState)
    (hSub : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + 8 ≤ 40) :
    AccMemUnchanged st (st.writeU64 (subArgs + off) v) := fun x hx => by
  have hHi := STACK_MEM_HI.toNat_lt
  have hAdd : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hNW : (subArgs + off).toNat + 8 ≤ 2 ^ 64 := by omega
  exact mem_writeU64_outside_span st (subArgs + off) x v hNW fun hin =>
    hx (by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
end Internal

namespace Internal
/-- Stack-local `writeU8` within `[subArgs, subArgs + 40)` preserves account memory. -/
theorem netted_stackStore8 (subArgs off : UInt64) (v : UInt8) (st : SvmState)
    (hSub : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + 1 ≤ 40) :
    AccMemUnchanged st (st.writeU8 (subArgs + off) v) := fun x hx => by
  have hHi := STACK_MEM_HI.toNat_lt
  have hAdd : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact mem_writeU8_outside st (subArgs + off) x v fun hin =>
    hx (by unfold inSpan at hin; have : (1 : UInt64).toNat = 1 := rfl; omega)
end Internal

/-- Stack-local `writeU64` at `subArgs + o` (`o + 8 ≤ 24`) preserves `readU64 (subArgs + 24)`. -/
private theorem netted_writeDisj24 (subArgs : UInt64) (hSub : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (st : SvmState) (o v : UInt64) (ho : o.toNat + 8 ≤ 24) :
    (st.writeU64 (subArgs + o) v).readU64 (subArgs + 24) = st.readU64 (subArgs + 24) := by
  have hHi := STACK_MEM_HI.toNat_lt
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd24 : (subArgs + 24).toNat = subArgs.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hAddO : (subArgs + o).toNat = subArgs.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  exact readU64_eq_of_memEqRange (by omega) fun x hx =>
    mem_writeU64_outside_span st _ x v (by omega) fun h => by
      unfold inSpan at hx h; omega

/-- Stack-local `writeU8` at `subArgs + 9` preserves `readU64 (subArgs + 24)`. -/
private theorem netted_write8Disj24 (subArgs : UInt64) (hSub : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (st : SvmState) (v : UInt8) :
    (st.writeU8 (subArgs + 9) v).readU64 (subArgs + 24) = st.readU64 (subArgs + 24) := by
  have hHi := STACK_MEM_HI.toNat_lt
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAdd24 : (subArgs + 24).toNat = subArgs.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hAdd9 : (subArgs + 9).toNat = subArgs.toNat + 9 := u64_add_toNat_noWrap (by omega)
  exact readU64_eq_of_memEqRange (by omega) fun x hx =>
    mem_writeU8_outside st _ x v fun h => by
      unfold inSpan at hx h; omega

/-- Per-phase capital/fee/spread/loss summary for Mode 4 (`tradeNettedCore`) composition. -/
private def NettedPhaseSummary (mData fBuyer fSeller : Ptr) (execPrice : UInt64) (allowWide : UInt8)
    (markP feeBps maxMoveBps : Nat) (st1 st2 : SvmState) (q : Nat) (isFeePhase isWide1 allowRed : Bool) : Prop :=
  (0 < q → (isWide1 = false ∨ allowWide = 0) → execPrice.toNat ≠ 0 →
    natAbsDiff execPrice.toNat markP ≤ mulDivNat markP maxMoveBps BPS_DEN.toNat) ∧
  (q = 0 → AccMemUnchanged st1 st2) ∧
  (0 < q → isWide1 = true → SvmMktPureReduce mData fBuyer st1 st2 ∧ SvmMktPureReduce mData fSeller st1 st2) ∧
  (0 < q → isWide1 = false →
    ((st2.readU64 (fBuyer + PflOff.totalIm)).toNat ≤ svmPflTotalCap fBuyer st2 ∨
      (allowRed = true ∧ SvmMktPureReduce mData fBuyer st1 st2)) ∧
    ((st2.readU64 (fSeller + PflOff.totalIm)).toNat ≤ svmPflTotalCap fSeller st2 ∨
      (allowRed = true ∧ SvmMktPureReduce mData fSeller st1 st2))) ∧
  (SvmPflLegsClean fBuyer st1 → SvmPflLegsClean fBuyer st2) ∧
  (SvmPflLegsClean fSeller st1 → SvmPflLegsClean fSeller st2) ∧
  (st1.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (st2.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
  ∃ lB lS fB fS spB spS : Nat,
    fB ≤ (if isFeePhase then marginReqNat q markP feeBps else 0) ∧
    fS ≤ (if isFeePhase then marginReqNat q markP feeBps else 0) ∧
    fB + fS = (st2.readU64 (mData + MktOff.rewardAccrued)).toNat - (st1.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
    spB + spS ≤ (if q = 0 ∨ execPrice.toNat = 0 ∨ execPrice.toNat = markP then 0
      else mulDivCeilNat q (natAbsDiff execPrice.toNat markP) POS_SCALE.toNat) ∧
    svmPflTotalCap fBuyer st1 ≤ svmPflTotalCap fBuyer st2 + lB + fB + spB ∧
    svmPflTotalCap fSeller st1 ≤ svmPflTotalCap fSeller st2 + lS + fS + spS ∧
    (SvmPflLegsClean fBuyer st1 → lB + svmPflMktLossSum mData fBuyer st2 ≤ svmPflMktLossSum mData fBuyer st1) ∧
    (SvmPflLegsClean fSeller st1 → lS + svmPflMktLossSum mData fSeller st2 ≤ svmPflMktLossSum mData fSeller st1)

private theorem netted_phase_zero (mData fBuyer fSeller execPrice : UInt64) (allowWide : UInt8)
    (markP feeBps maxMoveBps : Nat) (st : SvmState) (fp w1 ar : Bool) :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st st 0 fp w1 ar :=
  ⟨fun h0 => absurd h0 (by omega), fun _ => AccMemUnchanged.refl st,
   fun h0 => absurd h0 (by omega), fun h0 => absurd h0 (by omega),
   id, id, Nat.le_refl _,
   0, 0, 0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, by omega, Nat.zero_le _, by omega, by omega,
   fun _ => by omega, fun _ => by omega⟩

private theorem netted_phase_acc {mData fBuyer fSeller execPrice : UInt64} {allowWide : UInt8}
    {markP feeBps maxMoveBps q : Nat} {fp w1 ar : Bool} {st1 st2 : SvmState}
    (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hAcc : AccMemUnchanged st1 st2)
    (hP : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st1 st1 q fp w1 ar) :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st1 st2 q fp w1 ar := by
  rcases hP with ⟨hcl, hq0, hRedW, hImW, _, _, _, lB, lS, fB, fS, spB, spS, hfB', hfS', hRew, hSp', hCB, hCS, hTB, hTS⟩
  have hRewEq : st2.readU64 (mData + MktOff.rewardAccrued) = st1.readU64 (mData + MktOff.rewardAccrued) :=
    memEqOutside_acc_readU64_eq hm (by decide) hAcc
  refine ⟨hcl, fun h0 => (hq0 h0).trans hAcc,
    fun hq hw => let ⟨rB, rS⟩ := hRedW hq hw; ⟨rB.acc_post hm hfB hAcc, rS.acc_post hm hfS hAcc⟩,
    fun hq hw => let ⟨rB, rS⟩ := hImW hq hw
      ⟨rB.elim (fun hI => Or.inl (by rw [memEqOutside_acc_readU64_eq hfB (by decide) hAcc, accMem_preserves_totalCap hfB hAcc]; exact hI))
         (fun ⟨ha, r⟩ => Or.inr ⟨ha, r.acc_post hm hfB hAcc⟩),
       rS.elim (fun hI => Or.inl (by rw [memEqOutside_acc_readU64_eq hfS (by decide) hAcc, accMem_preserves_totalCap hfS hAcc]; exact hI))
         (fun ⟨ha, r⟩ => Or.inr ⟨ha, r.acc_post hm hfS hAcc⟩)⟩,
    accMem_preserves_clean hfB hAcc, accMem_preserves_clean hfS hAcc, by rw [hRewEq]; exact Nat.le_refl _,
    lB, lS, fB, fS, spB, spS, hfB', hfS', by rw [hRewEq]; exact hRew, hSp',
    by rw [accMem_preserves_totalCap hfB hAcc]; exact hCB,
    by rw [accMem_preserves_totalCap hfS hAcc]; exact hCS,
    fun h => by rw [accMem_preserves_lossSum hm hfB hAcc]; exact hTB h,
    fun h => by rw [accMem_preserves_lossSum hm hfS hAcc]; exact hTS h⟩

private theorem netted_phase_preAcc {mData fBuyer fSeller execPrice : UInt64} {allowWide : UInt8}
    {markP feeBps maxMoveBps q : Nat} {fp w1 ar : Bool} {st0 st1 st2 : SvmState}
    (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hAcc : AccMemUnchanged st0 st1)
    (hP : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st1 st2 q fp w1 ar) :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st0 st2 q fp w1 ar := by
  rcases hP with ⟨hcl, hq0, hRedW, hImW, hClB, hClS, hRewM, lB, lS, fB, fS, spB, spS, hfB', hfS', hRew, hSp', hCB, hCS, hTB, hTS⟩
  have hRewEq : st1.readU64 (mData + MktOff.rewardAccrued) = st0.readU64 (mData + MktOff.rewardAccrued) :=
    memEqOutside_acc_readU64_eq hm (by decide) hAcc
  refine ⟨hcl, fun h0 => hAcc.trans (hq0 h0),
    fun hq hw => let ⟨rB, rS⟩ := hRedW hq hw; ⟨rB.acc_pre hm hfB hAcc, rS.acc_pre hm hfS hAcc⟩,
    fun hq hw => let ⟨rB, rS⟩ := hImW hq hw
      ⟨rB.elim Or.inl (fun ⟨ha, r⟩ => Or.inr ⟨ha, r.acc_pre hm hfB hAcc⟩),
       rS.elim Or.inl (fun ⟨ha, r⟩ => Or.inr ⟨ha, r.acc_pre hm hfS hAcc⟩)⟩,
    fun h => hClB (accMem_preserves_clean hfB hAcc h),
    fun h => hClS (accMem_preserves_clean hfS hAcc h), by rw [← hRewEq]; exact hRewM,
    lB, lS, fB, fS, spB, spS, hfB', hfS', by rw [← hRewEq]; exact hRew, hSp',
    by rw [← accMem_preserves_totalCap hfB hAcc]; exact hCB,
    by rw [← accMem_preserves_totalCap hfS hAcc]; exact hCS,
    fun h => by rw [← accMem_preserves_lossSum hm hfB hAcc]; exact hTB (accMem_preserves_clean hfB hAcc h),
    fun h => by rw [← accMem_preserves_lossSum hm hfS hAcc]; exact hTS (accMem_preserves_clean hfS hAcc h)⟩

private theorem netted_cap_to_phase {mData fBuyer fSeller execPrice : UInt64} {allowWide m aw : UInt8}
    {markP feeBps maxMoveBps q : Nat} {fp w1 ar : Bool} {st1 st2 : SvmState}
    (hCfg : m = 1 ∧ fp = false ∧ w1 = true ∧ ar = false ∧ aw = allowWide ∨
            m = 0 ∧ fp = true ∧ w1 = false ∧ ar = false ∨
            (m = 2 ∨ m = 3) ∧ fp = true ∧ w1 = false ∧ ar = true)
    (hMP : (st1.readU64 (mData + MktOff.markPrice)).toNat = markP)
    (hFB : (st1.readU64 (mData + MktOff.tradeFeeBps)).toNat = feeBps)
    (hMM : (svmMktOpenSpreadCapBps mData st1).toNat = maxMoveBps)
    (hRewM : (st1.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (st2.readU64 (mData + MktOff.rewardAccrued)).toNat)
    (hCap : TradeCoreCapPost mData fBuyer fSeller m q execPrice.toNat aw st1 st2) :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st1 st2 q fp w1 ar := by
  unfold TradeCoreCapPost at hCap; rw [hMP, hFB, hMM] at hCap
  rcases hCap with ⟨hq, _, hcl, himB, himS, hRed, hClB, hClS, lB, lS, fB, fS, spB, spS, hfB', hfS', hRew, hSp', hCB, hCS, _, _, hTB, hTS⟩
  have hMNot4 : m ≠ 4 := by rcases hCfg with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> decide
  unfold maxTradeSpreadNat at hSp'; simp only [hMNot4, ↓reduceIte] at hSp'
  refine ⟨fun _ hW hNe => ?_, fun h0 => absurd hq (by omega), fun _ hw => ?_, fun _ hw => ?_,
    hClB, hClS, hRewM, lB, lS, fB, fS, spB, spS, ?_, ?_, hRew, ?_, hCB, hCS, hTB, hTS⟩
  · rcases hCfg with ⟨rfl, _, rfl, _, rfl⟩ | ⟨rfl, _⟩ | ⟨h23, _⟩
    · rcases hW with hF | hAw0
      · cases hF
      · exact hcl (Or.inr (Or.inl ⟨Or.inl rfl, hAw0⟩)) hNe
    · exact hcl (Or.inl (Or.inl rfl)) hNe
    · exact hcl (Or.inl (h23.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))) hNe
  · rcases hCfg with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact hRed.1 rfl
    · cases hw
    · cases hw
  · rcases hCfg with ⟨_, _, rfl, _⟩ | ⟨rfl, _, _, _⟩ | ⟨h23, _, _, rfl⟩
    · cases hw
    · exact ⟨Or.inl (himB (Or.inl rfl)), Or.inl (himS (Or.inl rfl))⟩
    · have ⟨hL, hS⟩ := hRed.2 h23
      exact ⟨hL.elim Or.inl (fun r => Or.inr ⟨rfl, r⟩), hS.elim Or.inl (fun r => Or.inr ⟨rfl, r⟩)⟩
  · rcases hCfg with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨h23, rfl, _⟩
    · unfold maxTradeFeeNat at hfB'; simp only [↓reduceIte] at hfB' ⊢; exact hfB'
    · unfold maxTradeFeeNat at hfB'; simp only [show (0 : UInt8) ≠ 1 by decide, hMNot4, ↓reduceIte] at hfB' ⊢; exact hfB'
    · have hMNot1 : m ≠ 1 := by rcases h23 with rfl | rfl <;> decide
      unfold maxTradeFeeNat at hfB'; simp only [hMNot1, hMNot4, ↓reduceIte] at hfB' ⊢; exact hfB'
  · rcases hCfg with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨h23, rfl, _⟩
    · unfold maxTradeFeeNat at hfS'; simp only [↓reduceIte] at hfS' ⊢; exact hfS'
    · unfold maxTradeFeeNat at hfS'; simp only [show (0 : UInt8) ≠ 1 by decide, hMNot4, ↓reduceIte] at hfS' ⊢; exact hfS'
    · have hMNot1 : m ≠ 1 := by rcases h23 with rfl | rfl <;> decide
      unfold maxTradeFeeNat at hfS'; simp only [hMNot1, hMNot4, ↓reduceIte] at hfS' ⊢; exact hfS'
  · by_cases h0 : q = 0
    · omega
    · simp only [h0, false_or]; exact hSp'

private theorem netted_combine_imOrRed {mData fX : Ptr} {s sA sB s' : SvmState} {q1 q2 q3 : Nat}
    (hm : MktPtrValid mData) (hfX : PflPtrValid fX)
    (hq1_0 : q1 = 0 → AccMemUnchanged s sA)
    (hq2_0 : q2 = 0 → AccMemUnchanged sA sB)
    (hq3_0 : q3 = 0 → AccMemUnchanged sB s')
    (hRA : 0 < q1 → SvmMktPureReduce mData fX s sA)
    (hRB : 0 < q2 → (sB.readU64 (fX + PflOff.totalIm)).toNat ≤ svmPflTotalCap fX sB ∨ SvmMktPureReduce mData fX sA sB)
    (hIC : 0 < q3 → (s'.readU64 (fX + PflOff.totalIm)).toNat ≤ svmPflTotalCap fX s')
    (hPosSum : 0 < q1 + q2 + q3) :
    (s'.readU64 (fX + PflOff.totalIm)).toNat ≤ svmPflTotalCap fX s' ∨ SvmMktPureReduce mData fX s s' := by
  by_cases hq3 : 0 < q3
  · exact Or.inl (hIC hq3)
  · have hAcc3 : AccMemUnchanged sB s' := hq3_0 (by omega)
    by_cases hq2 : 0 < q2
    · rcases hRB hq2 with hIB | hR2'
      · refine Or.inl ?_
        rw [memEqOutside_acc_readU64_eq hfX (by decide) hAcc3, accMem_preserves_totalCap hfX hAcc3]
        exact hIB
      · refine Or.inr ?_
        have hSB : SvmMktPureReduce mData fX s sB := by
          by_cases hq1 : 0 < q1
          · exact (hRA hq1).trans hR2'
          · exact hR2'.acc_pre hm hfX (hq1_0 (by omega))
        exact hSB.acc_post hm hfX hAcc3
    · have hq1 : 0 < q1 := by omega
      exact Or.inr ((hRA hq1).acc_post hm hfX ((hq2_0 (by omega)).trans hAcc3))

private theorem netted_combine_fee_bnd {f1 f2 f3 q2 q3 qty mp bps : Nat}
    (hF1 : f1 ≤ 0) (hF2 : f2 ≤ marginReqNat q2 mp bps) (hF3 : f3 ≤ marginReqNat q3 mp bps)
    (hSum : q2 + q3 ≤ qty) :
    f1 + f2 + f3 ≤ maxTradeFeeNat 4 qty mp bps :=
  Nat.le_trans (by omega) (marginReqNat_add_le_mode4 (markPrice := mp) (bps := bps) hSum)

private theorem netted_combine_rew_tel {r0 rA rB r' fb1 fs1 fb2 fs2 fb3 fs3 : Nat}
    (hM1 : r0 ≤ rA) (hM2 : rA ≤ rB) (hM3 : rB ≤ r')
    (h1 : fb1 + fs1 = rA - r0) (h2 : fb2 + fs2 = rB - rA) (h3 : fb3 + fs3 = r' - rB) :
    fb1 + fb2 + fb3 + (fs1 + fs2 + fs3) = r' - r0 := by omega

private theorem netted_combine_spread_bnd {spB1 spS1 spB2 spS2 spB3 spS3 q1 q2 q3 qty ep mp : Nat}
    (hSum : q1 + q2 + q3 ≤ qty)
    (h1 : spB1 + spS1 ≤ if q1 = 0 ∨ ep = 0 ∨ ep = mp then 0 else mulDivCeilNat q1 (natAbsDiff ep mp) POS_SCALE.toNat)
    (h2 : spB2 + spS2 ≤ if q2 = 0 ∨ ep = 0 ∨ ep = mp then 0 else mulDivCeilNat q2 (natAbsDiff ep mp) POS_SCALE.toNat)
    (h3 : spB3 + spS3 ≤ if q3 = 0 ∨ ep = 0 ∨ ep = mp then 0 else mulDivCeilNat q3 (natAbsDiff ep mp) POS_SCALE.toNat) :
    (spB1 + spB2 + spB3) + (spS1 + spS2 + spS3) ≤ maxTradeSpreadNat 4 qty ep mp := by
  have hTri := maxTradeSpreadNat_tri_le (execPrice := ep) (markPrice := mp) hSum
  have hBnd : ∀ (m : UInt8) (q : Nat), m ≠ 4 →
      (if q = 0 ∨ ep = 0 ∨ ep = mp then 0 else mulDivCeilNat q (natAbsDiff ep mp) POS_SCALE.toNat) ≤
      maxTradeSpreadNat m q ep mp := fun m q hm4 => by
    unfold maxTradeSpreadNat; simp only [hm4, ↓reduceIte]
    by_cases hE : ep = 0 ∨ ep = mp
    · simp [hE]
    · by_cases hq : q = 0 <;> simp [hE, hq]
  have h1b := hBnd 1 q1 (by decide); have h2b := hBnd 2 q2 (by decide); have h3b := hBnd 0 q3 (by decide)
  omega

private theorem netted_combine_cap_tel {c0 cA cB c' l1 l2 l3 f1 f2 f3 sp1 sp2 sp3 : Nat}
    (h1 : c0 ≤ cA + l1 + f1 + sp1)
    (h2 : cA ≤ cB + l2 + f2 + sp2)
    (h3 : cB ≤ c' + l3 + f3 + sp3) :
    c0 ≤ c' + (l1 + l2 + l3) + (f1 + f2 + f3) + (sp1 + sp2 + sp3) := by omega

private theorem netted_combine_loss_tel {x0 xA xB x' y1 y2 y3 : Nat}
    (h1 : y1 + xA ≤ x0) (h2 : y2 + xB ≤ xA) (h3 : y3 + x' ≤ xB) :
    y1 + y2 + y3 + x' ≤ x0 := by omega

private theorem netted_combine_phases {mData fBuyer fSeller qty execPrice : UInt64} {allowWide : UInt8}
    {s s3 sA sB s' : SvmState} {q1 q2 q3 : Nat}
    (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hQtyPos : 0 < qty.toNat) (hA03 : AccMemUnchanged s s3)
    (hSum : q1 + q2 + q3 = qty.toNat)
    (h1 : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat (svmMktOpenSpreadCapBps mData s).toNat s3 sA q1 false true false)
    (h2 : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat (svmMktOpenSpreadCapBps mData s).toNat sA sB q2 true false true)
    (h3 : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat (svmMktOpenSpreadCapBps mData s).toNat sB s' q3 true false false) :
    TradeCoreCapPost mData fBuyer fSeller 4 qty.toNat execPrice.toNat allowWide s s' := by
  have h1' := netted_phase_preAcc hm hfB hfS hA03 h1
  rcases h1' with ⟨hcl1, hq1_0, hRed1, _, hClB1, hClS1, hRM1, lB1, lS1, fB1, fS1, spB1, spS1, hfB1, hfS1, hR1, hSp1, hCB1, hCS1, hTB1, hTS1⟩
  rcases h2 with ⟨hcl2, hq2_0, _, hIm2, hClB2, hClS2, hRM2, lB2, lS2, fB2, fS2, spB2, spS2, hfB2, hfS2, hR2, hSp2, hCB2, hCS2, hTB2, hTS2⟩
  rcases h3 with ⟨hcl3, hq3_0, _, hIm3, hClB3, hClS3, hRM3, lB3, lS3, fB3, fS3, spB3, spS3, hfB3, hfS3, hR3, hSp3, hCB3, hCS3, hTB3, hTS3⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hfB1 hfS1
  simp only [↓reduceIte] at hfB2 hfS2 hfB3 hfS3
  have hPosSum : 0 < q1 + q2 + q3 := Nat.lt_of_lt_of_eq hQtyPos hSum.symm
  have hImOrRedB := netted_combine_imOrRed hm hfB hq1_0 hq2_0 hq3_0 (fun hq1 => (hRed1 hq1 rfl).1)
    (fun hq2 => (hIm2 hq2 rfl).1.elim Or.inl (fun ⟨_, r⟩ => Or.inr r))
    (fun hq3 => (hIm3 hq3 rfl).1.elim id (fun ⟨hf, _⟩ => Bool.noConfusion hf)) hPosSum
  have hImOrRedS := netted_combine_imOrRed hm hfS hq1_0 hq2_0 hq3_0 (fun hq1 => (hRed1 hq1 rfl).2)
    (fun hq2 => (hIm2 hq2 rfl).2.elim Or.inl (fun ⟨_, r⟩ => Or.inr r))
    (fun hq3 => (hIm3 hq3 rfl).2.elim id (fun ⟨hf, _⟩ => Bool.noConfusion hf)) hPosSum
  refine ⟨hQtyPos, Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun hCond hNe => ?_,
    fun hCond => hCond.elim (fun h0 => absurd h0 (by decide))
      (fun ⟨_, hO⟩ => hImOrRedB.elim id (fun hR => absurd hO hR.not_netOpened)),
    fun hCond => hCond.elim (fun h0 => absurd h0 (by decide))
      (fun ⟨_, hO⟩ => hImOrRedS.elim id (fun hR => absurd hO hR.not_netOpened)),
    ⟨fun h1 => absurd h1 (by decide), fun h23 => h23.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩,
    fun h => hClB3 (hClB2 (hClB1 h)), fun h => hClS3 (hClS2 (hClS1 h)),
    lB1 + lB2 + lB3, lS1 + lS2 + lS3, fB1 + fB2 + fB3, fS1 + fS2 + fS3, spB1 + spB2 + spB3, spS1 + spS2 + spS3,
    netted_combine_fee_bnd hfB1 hfB2 hfB3 (by omega),
    netted_combine_fee_bnd hfS1 hfS2 hfS3 (by omega),
    netted_combine_rew_tel hRM1 hRM2 hRM3 hR1 hR2 hR3,
    netted_combine_spread_bnd (Nat.le_of_eq hSum) hSp1 hSp2 hSp3,
    netted_combine_cap_tel hCB1 hCB2 hCB3,
    netted_combine_cap_tel hCS1 hCS2 hCS3,
    fun h => by
      have hClean : SvmPflLegsClean fBuyer s := h.elim (fun hne => absurd rfl hne) id
      exact Nat.le_trans (Nat.le_add_right _ _) (netted_combine_loss_tel (hTB1 hClean) (hTB2 (hClB1 hClean)) (hTB3 (hClB2 (hClB1 hClean)))),
    fun h => by
      have hClean : SvmPflLegsClean fSeller s := h.elim (fun hne => absurd rfl hne) id
      exact Nat.le_trans (Nat.le_add_right _ _) (netted_combine_loss_tel (hTS1 hClean) (hTS2 (hClS1 hClean)) (hTS3 (hClS2 (hClS1 hClean)))),
    fun h => netted_combine_loss_tel (hTB1 h) (hTB2 (hClB1 h)) (hTB3 (hClB2 (hClB1 h))),
    fun h => netted_combine_loss_tel (hTS1 h) (hTS2 (hClS1 h)) (hTS3 (hClS2 (hClS1 h)))⟩
  rcases hCond with (h0 | h2 | h3) | ⟨_, hAw0⟩ | ⟨_, hOpen⟩
  · exact absurd h0 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)
  · by_cases hq1 : 0 < q1
    · exact hcl1 hq1 (Or.inr hAw0) hNe
    · by_cases hq2 : 0 < q2
      · exact hcl2 hq2 (Or.inl rfl) hNe
      · exact hcl3 (by omega) (Or.inl rfl) hNe
  · by_cases hq3 : 0 < q3
    · exact hcl3 hq3 (Or.inl rfl) hNe
    · by_cases hq2 : 0 < q2
      · exact hcl2 hq2 (Or.inl rfl) hNe
      · have hq1 : 0 < q1 := by omega
        have hAccAS : AccMemUnchanged sA s' := (hq2_0 (by omega)).trans (hq3_0 (by omega))
        have hRedB : SvmMktPureReduce mData fBuyer s s' := (hRed1 hq1 rfl).1.acc_post hm hfB hAccAS
        have hRedS : SvmMktPureReduce mData fSeller s s' := (hRed1 hq1 rfl).2.acc_post hm hfS hAccAS
        exact False.elim (hOpen.elim (fun h => hRedB.not_netOpened h) (fun h => hRedS.not_netOpened h))

/-- Mode 4 Phase 3 helper (`if rem2 > 0 then mode 0 tradeCore else pure ()`). -/
private theorem netted_phase3_cap
    {dData mData fBuyer fSeller subArgs execPrice rem2 : UInt64} {allowWide : UInt8} {s st s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSubBound : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hPst : TradeCoreCorePost dData mData fBuyer fSeller 1480 s st)
    (hSpSt : StackRoom st 736)
    (hExSt : st.readU64 (subArgs + 24) = execPrice)
    (hStep : (if rem2 > 0 then do
        storeU64 subArgs 8 0
        storeU64 subArgs 16 rem2
        Program.tradeCore dData mData fBuyer fSeller subArgs
      else pure ()) st = .ok () s') :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
      (svmMktOpenSpreadCapBps mData s).toNat st s' rem2.toNat true false false := by
  have hHi := STACK_MEM_HI.toNat_lt
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  by_cases hPos : rem2 > 0
  · simp only [hPos, ↓reduceIte] at hStep
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, hW1, hStep⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sb, hW2, hTC⟩; rw [storeU64_ok_iff] at hW2
    have hAw : AccMemUnchanged st sb := by
      have h1 : AccMemUnchanged st sa := by rw [hW1]; exact netted_stackStore64 subArgs 8 0 st hSubBound (by decide)
      have h2 : AccMemUnchanged sa sb := by rw [hW2]; exact netted_stackStore64 subArgs 16 rem2 sa hSubBound (by decide)
      exact h1.trans h2
    have hStW : StackStep st sb 0 := by
      have hSpEq : sb.stackSp = st.stackSp := by rw [hW2, hW1]; rfl
      unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hP0b := hPst.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAw hStW)
    have hAdd16 : (subArgs + 16).toNat = subArgs.toNat + 16 := u64_add_toNat_noWrap (by omega)
    have hAdd8 : (subArgs + 8).toNat = subArgs.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hM8 : sb.readU8 (subArgs + 8) = 0 := by
      have hOut : sb.readU8 (subArgs + 8) = sa.readU8 (subArgs + 8) := by
        rw [hW2]; exact mem_writeU64_outside_span sa _ _ _ (by omega) fun h => by unfold inSpan at h; omega
      rw [hOut, hW1, readU8_writeU64_same _ _ _ (by omega)]; rfl
    have hNeed0 : tradeCoreStackNeed (sb.readU8 (subArgs + 8)) = 736 := by unfold tradeCoreStackNeed; rw [hM8]; rfl
    have hCore := kernel_tradeCore_core_spec dData mData fBuyer fSeller subArgs sb s'
      hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (by rw [hNeed0]; exact hStW.room_after (need := 736) hSpSt) hTC
    have hCap := kernel_tradeCore_cap_spec dData mData fBuyer fSeller subArgs sb s'
      hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (by rw [hNeed0]; exact hStW.room_after (need := 736) hSpSt) hTC
    have hQ16 : sb.readU64 (subArgs + 16) = rem2 := by rw [hW2, SvmState.readU64_writeU64_same]
    have hE24 : sb.readU64 (subArgs + 24) = execPrice := by
      rw [hW2, netted_writeDisj24 subArgs hSubBound _ 16 rem2 (by decide), hW1, netted_writeDisj24 subArgs hSubBound _ 8 0 (by decide), hExSt]
    rw [hM8, hQ16, hE24] at hCap
    have hCfg := tradeCoreCorePost_preserves_mkt_cfg hd hm hfB hfS hDM hMFB hMFS hP0b
    exact netted_phase_preAcc hm hfB hfS hAw (netted_cap_to_phase (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      (by rw [hCfg.2.2.2.1]) (by rw [hCfg.2.2.2.2.1]) (by rw [hCfg.2.2.2.2.2]) hCore.rewMono hCap)
  · simp only [hPos, ↓reduceIte, pure_ok_iff] at hStep; rcases hStep with ⟨_, hs'⟩; subst s'
    have hR0 : rem2.toNat = 0 := by have : ¬ (0 < rem2.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
    rw [hR0]; exact netted_phase_zero mData fBuyer fSeller execPrice allowWide _ _ _ st true false false

/-- Mode 4 Phase 2 + Phase 3 helper (optional Mode 2/3 hand-off followed by optional Mode 0). -/
private theorem netted_phase23_cap
    {dData mData fBuyer fSeller subArgs execPrice rem1 : UInt64} {allowWide : UInt8} {s st s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSubBound : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hPst : TradeCoreCorePost dData mData fBuyer fSeller 760 s st)
    (hSpSt : StackRoom st 1472)
    (hSpLe : st.stackSp.toNat ≤ subArgs.toNat)
    (hExSt : st.readU64 (subArgs + 24) = execPrice)
    (hStep : (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
        let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 subArgs 8 2
          storeU64 subArgs 16 (if rem1 < remS then rem1 else remS)
          Program.tradeCore dData mData fSeller fBuyer subArgs
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
            storeU64 subArgs 8 0
            storeU64 subArgs 16 (rem1 - (if rem1 < remS then rem1 else remS))
            Program.tradeCore dData mData fBuyer fSeller subArgs
          else pure ()
        else if remB > 0 then do
          storeU64 subArgs 8 3
          storeU64 subArgs 16 (if rem1 < remB then rem1 else remB)
          Program.tradeCore dData mData fBuyer fSeller subArgs
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
            storeU64 subArgs 8 0
            storeU64 subArgs 16 (rem1 - (if rem1 < remB then rem1 else remB))
            Program.tradeCore dData mData fBuyer fSeller subArgs
          else pure ()
        else if rem1 > 0 then do
          storeU64 subArgs 8 0
          storeU64 subArgs 16 rem1
          Program.tradeCore dData mData fBuyer fSeller subArgs
        else pure ()
      else if rem1 > 0 then do
        storeU64 subArgs 8 0
        storeU64 subArgs 16 rem1
        Program.tradeCore dData mData fBuyer fSeller subArgs
      else pure ()) st = .ok () s') :
    ∃ sB q2 q3, q2 + q3 = rem1.toNat ∧
      NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
        (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
        (svmMktOpenSpreadCapBps mData s).toNat st sB q2 true false true ∧
      NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
        (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
        (svmMktOpenSpreadCapBps mData s).toNat sB s' q3 true false false := by
  have hHi := STACK_MEM_HI.toNat_lt
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd24 : (subArgs + 24).toNat = subArgs.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hAdd16 : (subArgs + 16).toNat = subArgs.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hAdd8 : (subArgs + 8).toNat = subArgs.toNat + 8 := u64_add_toNat_noWrap (by omega)
  by_cases hPos : rem1 > 0
  · simp only [hPos, ↓reduceIte] at hStep
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨remS, sa, hRS, hStep⟩
    have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sa (hSpSt.mono (by omega)) hRS
    have hCfa := cf_legCloseCapU64 (hSpSt.mono (by omega)) hRS
    have hPsa := hPst.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAa hSta)
    have hSpa : StackRoom sa 1464 := hSta.room_after (need := 1464) hSpSt
    have hExSa : sa.readU64 (subArgs + 24) = execPrice :=
      (hCfa.readU64_eq (by omega) (by omega)).trans hExSt
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨remB, sb, hRB, hStep⟩
    have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb (hSpa.mono (by omega)) hRB
    have hCfb := cf_legCloseCapU64 (hSpa.mono (by omega)) hRB
    have hPsb := hPsa.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAb hStb)
    have hSpb : StackRoom sb 1456 := hStb.room_after (need := 1456) hSpa
    have hSpLeB : sb.stackSp.toNat ≤ subArgs.toNat := Nat.le_trans hStb.2 (Nat.le_trans hSta.2 hSpLe)
    have hExSb : sb.readU64 (subArgs + 24) = execPrice :=
      (hCfb.readU64_eq (by have := hSta.2; omega) (by omega)).trans hExSa
    have hAstb : AccMemUnchanged st sb := hAa.trans hAb
    by_cases hS : remS > 0
    · simp only [hS, ↓reduceIte] at hStep
      let cHo := if rem1 < remS then rem1 else remS
      have hCHoLe : cHo.toNat ≤ rem1.toNat := by
        dsimp only [cHo]; by_cases h : rem1 < remS <;> simp only [h, ↓reduceIte]
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sc, hW1, hStep⟩; rw [storeU64_ok_iff] at hW1
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sd, hW2, hStep⟩; rw [storeU64_ok_iff] at hW2
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, se, hTC, hTail⟩
      have hAw : AccMemUnchanged sb sd := by
        have h1 : AccMemUnchanged sb sc := by rw [hW1]; exact netted_stackStore64 subArgs 8 2 sb hSubBound (by decide)
        have h2 : AccMemUnchanged sc sd := by rw [hW2]; exact netted_stackStore64 subArgs 16 cHo sc hSubBound (by decide)
        exact h1.trans h2
      have hStW : StackStep sb sd 0 := by
        have hSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
        unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      have hPsd := hPsb.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAw hStW)
      have hSpd : StackRoom sd 1456 := hStW.room_after (need := 1456) hSpb
      have hM8 : sd.readU8 (subArgs + 8) = 2 := by
        have hOut : sd.readU8 (subArgs + 8) = sc.readU8 (subArgs + 8) := by
          rw [hW2]; exact mem_writeU64_outside_span sc _ _ _ (by omega) fun h => by unfold inSpan at h; omega
        rw [hOut, hW1, readU8_writeU64_same _ _ _ (by omega)]; rfl
      have hNeed2 : tradeCoreStackNeed (sd.readU8 (subArgs + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hM8]; rfl
      have hCore := (kernel_tradeCore_core_spec dData mData fSeller fBuyer subArgs sd se
        hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (by rw [hNeed2]; exact hSpd.mono (by omega)) hTC).symm_pfl
      rw [hNeed2] at hCore
      have hCap := (kernel_tradeCore_cap_spec dData mData fSeller fBuyer subArgs sd se
        hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (by rw [hNeed2]; exact hSpd.mono (by omega)) hTC).symm_pfl
      have hCf := cf_tradeCore hd hm hfS hfB (by rw [hNeed2]; exact hSpd.mono (by omega)) hTC
      have hQ16 : sd.readU64 (subArgs + 16) = cHo := by rw [hW2, SvmState.readU64_writeU64_same]
      have hE24 : sd.readU64 (subArgs + 24) = execPrice := by
        rw [hW2, netted_writeDisj24 subArgs hSubBound _ 16 cHo (by decide), hW1, netted_writeDisj24 subArgs hSubBound _ 8 2 (by decide), hExSb]
      rw [hM8, hQ16, hE24] at hCap
      have hCfg := tradeCoreCorePost_preserves_mkt_cfg hd hm hfB hfS hDM hMFB hMFS hPsd
      have hPh2 := netted_phase_preAcc hm hfB hfS (hAstb.trans hAw) (netted_cap_to_phase (allowWide := allowWide) (Or.inr (Or.inr ⟨Or.inl rfl, rfl, rfl, rfl⟩))
        (by rw [hCfg.2.2.2.1]) (by rw [hCfg.2.2.2.2.1]) (by rw [hCfg.2.2.2.2.2]) hCore.rewMono hCap)
      have hPse : TradeCoreCorePost dData mData fBuyer fSeller 1480 s se := (hPsd.trans hCore).mono (by omega)
      have hExSe : se.readU64 (subArgs + 24) = execPrice :=
        (hCf.readU64_eq (by have := hStW.2; omega) (by omega)).trans hE24
      have hPh3 := netted_phase3_cap (allowWide := allowWide) hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound hPse (hCore.st.room_after (need := 736) (hSpd.mono (by omega))) hExSe hTail
      exact ⟨se, cHo.toNat, (rem1 - cHo).toNat, by rw [u64_sub_toNat_noWrap hCHoLe]; omega, hPh2, hPh3⟩
    · simp only [hS, ↓reduceIte] at hStep
      by_cases hB : remB > 0
      · simp only [hB, ↓reduceIte] at hStep
        let cHo := if rem1 < remB then rem1 else remB
        have hCHoLe : cHo.toNat ≤ rem1.toNat := by
          dsimp only [cHo]; by_cases h : rem1 < remB <;> simp only [h, ↓reduceIte]
          · exact Nat.le_refl _
          · exact Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sc, hW1, hStep⟩; rw [storeU64_ok_iff] at hW1
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sd, hW2, hStep⟩; rw [storeU64_ok_iff] at hW2
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, se, hTC, hTail⟩
        have hAw : AccMemUnchanged sb sd := by
          have h1 : AccMemUnchanged sb sc := by rw [hW1]; exact netted_stackStore64 subArgs 8 3 sb hSubBound (by decide)
          have h2 : AccMemUnchanged sc sd := by rw [hW2]; exact netted_stackStore64 subArgs 16 cHo sc hSubBound (by decide)
          exact h1.trans h2
        have hStW : StackStep sb sd 0 := by
          have hSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
          unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        have hPsd := hPsb.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAw hStW)
        have hSpd : StackRoom sd 1456 := hStW.room_after (need := 1456) hSpb
        have hM8 : sd.readU8 (subArgs + 8) = 3 := by
          have hOut : sd.readU8 (subArgs + 8) = sc.readU8 (subArgs + 8) := by
            rw [hW2]; exact mem_writeU64_outside_span sc _ _ _ (by omega) fun h => by unfold inSpan at h; omega
          rw [hOut, hW1, readU8_writeU64_same _ _ _ (by omega)]; rfl
        have hNeed3 : tradeCoreStackNeed (sd.readU8 (subArgs + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hM8]; rfl
        have hCore := kernel_tradeCore_core_spec dData mData fBuyer fSeller subArgs sd se
          hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (by rw [hNeed3]; exact hSpd.mono (by omega)) hTC
        rw [hNeed3] at hCore
        have hCap := kernel_tradeCore_cap_spec dData mData fBuyer fSeller subArgs sd se
          hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (by rw [hNeed3]; exact hSpd.mono (by omega)) hTC
        have hCf := cf_tradeCore hd hm hfB hfS (by rw [hNeed3]; exact hSpd.mono (by omega)) hTC
        have hQ16 : sd.readU64 (subArgs + 16) = cHo := by rw [hW2, SvmState.readU64_writeU64_same]
        have hE24 : sd.readU64 (subArgs + 24) = execPrice := by
          rw [hW2, netted_writeDisj24 subArgs hSubBound _ 16 cHo (by decide), hW1, netted_writeDisj24 subArgs hSubBound _ 8 3 (by decide), hExSb]
        rw [hM8, hQ16, hE24] at hCap
        have hCfg := tradeCoreCorePost_preserves_mkt_cfg hd hm hfB hfS hDM hMFB hMFS hPsd
        have hPh2 := netted_phase_preAcc hm hfB hfS (hAstb.trans hAw) (netted_cap_to_phase (allowWide := allowWide) (Or.inr (Or.inr ⟨Or.inr rfl, rfl, rfl, rfl⟩))
          (by rw [hCfg.2.2.2.1]) (by rw [hCfg.2.2.2.2.1]) (by rw [hCfg.2.2.2.2.2]) hCore.rewMono hCap)
        have hPse : TradeCoreCorePost dData mData fBuyer fSeller 1480 s se := (hPsd.trans hCore).mono (by omega)
        have hExSe : se.readU64 (subArgs + 24) = execPrice :=
          (hCf.readU64_eq (by have := hStW.2; omega) (by omega)).trans hE24
        have hPh3 := netted_phase3_cap (allowWide := allowWide) hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound hPse (hCore.st.room_after (need := 736) (hSpd.mono (by omega))) hExSe hTail
        exact ⟨se, cHo.toNat, (rem1 - cHo).toNat, by rw [u64_sub_toNat_noWrap hCHoLe]; omega, hPh2, hPh3⟩
      · simp only [hB, ↓reduceIte] at hStep
        have hPh3 := netted_phase3_cap (rem2 := rem1) (allowWide := allowWide) hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound
          (hPsb.mono (by omega)) (hSpb.mono (by omega)) hExSb (by simp only [hPos, ↓reduceIte]; exact hStep)
        exact ⟨sb, 0, rem1.toNat, by omega, netted_phase_acc hm hfB hfS hAstb (netted_phase_zero mData fBuyer fSeller execPrice allowWide _ _ _ st true false true), hPh3⟩
  · simp only [hPos, ↓reduceIte] at hStep
    have hPh3 := netted_phase3_cap (rem2 := rem1) (allowWide := allowWide) hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound
      (hPst.mono (by omega)) (hSpSt.mono (by omega)) hExSt (by simp only [hPos, ↓reduceIte]; exact hStep)
    exact ⟨st, 0, rem1.toNat, by omega, netted_phase_zero mData fBuyer fSeller execPrice allowWide _ _ _ st true false true, hPh3⟩

/-- **Item 2 Standalone Capital/Fee/Spread/Loss Spec for `Program.tradeNettedCore`** (`mode = 4`):
    composes Phase 1 (`mode 1`), Phase 2 (`mode 2/3`), and Phase 3 (`mode 0`) using
    `marginReqNat_add_le_mode4`, `maxTradeSpreadNat_tri_le`, `SvmPflLegsClean` telescoping,
    and `CallerFramePres` for stack-local `subArgs`. -/
theorem kernel_tradeNettedCore_cap_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCoreCapPost mData fBuyer fSeller 4
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' := by
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hQtyB, hok⟩ := bind_require_ok hok
  have hQtyPos : 0 < (s.readU64 (argsPtr + 16)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQtyB)
  have hok := bind_loadU64_ok hok
  let allowWide := s.readU8 (argsPtr + 9)
  let qty := s.readU64 (argsPtr + 16)
  let execPrice := s.readU64 (argsPtr + 24)
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hP01 := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hA1 hSt1
  have hSp1r : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1r.mono (by omega)) hCS
  have hP02 := hP01.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hA2 hSt2)
  have hSp2r : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1r
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  let subArgs := s2.stackSp - 40
  have hHi := STACK_MEM_HI.toNat_lt
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h9  : (9  : UInt64).toNat = 9  := rfl
  have h8  : (8  : UInt64).toNat = 8  := rfl
  have h1  : (1  : UInt64).toNat = 1  := rfl
  have hSubNat : subArgs.toNat = s2.stackSp.toNat - 40 := by
    dsimp only [subArgs]; rw [u64_sub_toNat_noWrap (by have := hSp2r.1; omega), h40]
  have hSubBound : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2r.1; have := hSp2r.2; omega
  have hSubOff : ∀ o : UInt64, o.toNat ≤ 40 → (subArgs + o).toNat = subArgs.toNat + o.toNat := fun o hf' =>
    u64_add_toNat_noWrap (by omega)
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA23 : AccMemUnchanged s2 s3 := by
    have h1 : AccMemUnchanged s2 s3b := by rw [hW1]; exact (AccMemUnchanged.refl s2).trans (netted_stackStore64 subArgs 0 _ _ hSubBound (by decide))
    have h2 : AccMemUnchanged s3b s3c := by rw [hW2]; exact netted_stackStore64 subArgs 24 _ s3b hSubBound (by decide)
    have h3 : AccMemUnchanged s3c s3 := by rw [hW3]; exact netted_stackStore64 subArgs 32 _ s3c hSubBound (by decide)
    exact (h1.trans h2).trans h3
  have hA03 : AccMemUnchanged s s3 := (hA1.trans hA2).trans hA23
  have hSp3Eq : s3.stackSp = subArgs := by rw [hW3, hW2, hW1]; rfl
  have hSt23 : StackStep s2 s3 40 := by unfold StackStep; rw [hSp3Eq, hSubNat]; have := hSp2r.1; omega
  have hP03 := hP02.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hA23 hSt23)
  have hSp3r : StackRoom s3 2176 := hSt23.room_after (need := 2176) hSp2r
  have hExec3 : s3.readU64 (subArgs + 24) = execPrice := by
    rw [hW3, hW2]
    rw [readU64_eq_of_memEqRange (by rw [hSubOff 24 (by decide)]; omega) fun x hx =>
          mem_writeU64_outside_span _ _ x _ (by rw [hSubOff 32 (by decide)]; omega) fun h => by
            unfold inSpan at hx h; rw [hSubOff 24 (by decide)] at hx; rw [hSubOff 32 (by decide)] at h; omega,
        SvmState.readU64_writeU64_same]
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  have hCBothLe : cBoth.toNat ≤ qty.toNat := by
    dsimp only [cBoth]; by_cases h : qty < minCS <;> simp only [h, ↓reduceIte]
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
  by_cases hBoth : cBoth > 0
  · have hBoth' := hBoth; dsimp only [cBoth, minCS, qty] at hBoth'
    simp only [hBoth', ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hW2, hok⟩; rw [storeU8_ok_iff] at hW2
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4c, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hTC1, hTail⟩
    have hAw : AccMemUnchanged s3 s4c := by
      have h1 : AccMemUnchanged s3 s4a := by rw [hW1]; exact netted_stackStore64 subArgs 8 1 s3 hSubBound (by decide)
      have h2 : AccMemUnchanged s4a s4b := by rw [hW2]; exact netted_stackStore8 subArgs 9 allowWide s4a hSubBound (by decide)
      have h3 : AccMemUnchanged s4b s4c := by rw [hW3]; exact netted_stackStore64 subArgs 16 cBoth s4b hSubBound (by decide)
      exact (h1.trans h2).trans h3
    have hStW : StackStep s3 s4c 0 := by
      have hSpEq : s4c.stackSp = s3.stackSp := by rw [hW3, hW2, hW1]; rfl
      unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hP04c := hP03.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hAw hStW)
    have hSp4c : StackRoom s4c 2176 := hStW.room_after (need := 2176) hSp3r
    have hM8 : s4c.readU8 (subArgs + 8) = 1 := by
      have hOut16 : s4c.readU8 (subArgs + 8) = s4b.readU8 (subArgs + 8) := by
        rw [hW3]; exact mem_writeU64_outside_span _ _ _ _ (by rw [hSubOff 16 (by decide)]; omega) fun h => by
          unfold inSpan at h; rw [hSubOff 16 (by decide), hSubOff 8 (by decide)] at h; omega
      have hOut9 : s4b.readU8 (subArgs + 8) = s4a.readU8 (subArgs + 8) := by
        rw [hW2]; exact mem_writeU8_outside _ _ _ _ fun h => by
          unfold inSpan at h; rw [hSubOff 9 (by decide), hSubOff 8 (by decide)] at h; omega
      rw [hOut16, hOut9, hW1, readU8_writeU64_same _ _ _ (by rw [hSubOff 8 (by decide)]; omega)]; rfl
    have hNeed1 : tradeCoreStackNeed (s4c.readU8 (subArgs + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hM8]; rfl
    have hCore1 := (kernel_tradeCore_core_spec dData mData fSeller fBuyer subArgs s4c s4
      hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1).symm_pfl
    rw [hNeed1] at hCore1
    have hCap1 := (kernel_tradeCore_cap_spec dData mData fSeller fBuyer subArgs s4c s4
      hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1).symm_pfl
    have hCf1 := cf_tradeCore hd hm hfS hfB (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1
    have hAw9 : s4c.readU8 (subArgs + 9) = allowWide := by
      have hOut16 : s4c.readU8 (subArgs + 9) = s4b.readU8 (subArgs + 9) := by
        rw [hW3]; exact mem_writeU64_outside_span _ _ _ _ (by rw [hSubOff 16 (by decide)]; omega) fun h => by
          unfold inSpan at h; rw [hSubOff 16 (by decide), hSubOff 9 (by decide)] at h; omega
      rw [hOut16, hW2]; exact mem_writeU8_same _ _ _
    have hQ16 : s4c.readU64 (subArgs + 16) = cBoth := by rw [hW3, SvmState.readU64_writeU64_same]
    have hE24 : s4c.readU64 (subArgs + 24) = execPrice := by
      rw [hW3, netted_writeDisj24 subArgs hSubBound _ 16 cBoth (by decide), hW2, netted_write8Disj24 subArgs hSubBound,
          hW1, netted_writeDisj24 subArgs hSubBound _ 8 1 (by decide), hExec3]
    rw [hM8, hAw9, hQ16, hE24] at hCap1
    have hCfg1 := tradeCoreCorePost_preserves_mkt_cfg hd hm hfB hfS hDM hMFB hMFS hP04c
    have hPh1 := netted_phase_preAcc hm hfB hfS hAw (netted_cap_to_phase (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [hCfg1.2.2.2.1]) (by rw [hCfg1.2.2.2.2.1]) (by rw [hCfg1.2.2.2.2.2]) hCore1.rewMono hCap1)
    have hSp4cEq : s4c.stackSp = subArgs := by rw [hW3, hW2, hW1]; exact hSp3Eq
    have hSpLe4 : s4.stackSp.toNat ≤ subArgs.toNat := by have := hCore1.st.2; rw [hSp4cEq] at this; exact this
    have hEx4 : s4.readU64 (subArgs + 24) = execPrice :=
      (hCf1.readU64_eq (by rw [hSp4cEq, hSubOff 24 (by decide)]; omega) (by rw [hSubOff 24 (by decide)]; omega)).trans hE24
    rcases netted_phase23_cap hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound
        ((hP04c.trans hCore1).mono (by omega)) (hCore1.st.room_after (need := 1472) hSp4c) hSpLe4 hEx4 hTail with
      ⟨sB, q2, q3, hSum23, hPh2, hPh3⟩
    exact netted_combine_phases hm hfB hfS hQtyPos hA03
      (by rw [u64_sub_toNat_noWrap hCBothLe] at hSum23; dsimp only [qty] at hCBothLe hSum23; omega) hPh1 hPh2 hPh3
  · have hBoth' := hBoth; dsimp only [cBoth, minCS, qty] at hBoth'
    simp only [hBoth', ↓reduceIte] at hok
    have hCB0 : cBoth.toNat = 0 := by have : ¬ (0 < cBoth.toNat) := fun h => hBoth (UInt64.lt_iff_toNat_lt.mpr h); omega
    have hSpLe3 : s3.stackSp.toNat ≤ subArgs.toNat := by rw [hSp3Eq]; exact Nat.le_refl _
    rcases netted_phase23_cap hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound
        (hP03.mono (by omega)) (hSp3r.mono (by omega)) hSpLe3 hExec3 hok with
      ⟨sB, q2, q3, hSum23, hPh2, hPh3⟩
    exact netted_combine_phases hm hfB hfS hQtyPos hA03
      (by rw [u64_sub_toNat_noWrap hCBothLe, hCB0] at hSum23; dsimp only [qty] at hSum23; omega)
      (netted_phase_zero mData fBuyer fSeller execPrice allowWide _ _ _ s3 false true false) hPh2 hPh3

/-- **Unified Kernel Spec of `Program.tradeCore`**: ONE unconditional proof consumed directly
    by BOTH Op 11 (`HandlerFramesB`) AND Op 23 (`HandlerFramesC`). Combines `TradeCoreCorePost`
    (4-bucket conservation, `SvmMktMaxFrontValid` + origination-cap disjunction, implication-form
    `SvmMktAdlProRataInv`, `SvmMktFrontCounterInv`, `bufUnchanged`, P4 value conservation, `OtherMktLegsPres`),
    `TradeCoreCapPost` (exact fee/spread/settlement-loss/`svmPflTotalCap`/`SvmPflLegsClean`), and
    `CallerFramePres` (caller stack preservation). -/
theorem kernel_tradeCore_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 736)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCorePost dData mData fLData fSData 736
      (s.readU8 (argsPtr + 8))
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' :=
  have hNeedLe : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) ≤ 736 := by
    unfold tradeCoreStackNeed; split <;> omega
  ⟨(kernel_tradeCore_core_spec dData mData fLData fSData argsPtr s s'
     hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (hSp.mono hNeedLe) hok).mono hNeedLe,
   kernel_tradeCore_cap_spec dData mData fLData fSData argsPtr s s'
     hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (hSp.mono hNeedLe) hok,
   (cf_tradeCore hd hm hfL hfS (hSp.mono hNeedLe) hok).mono hNeedLe,
   (kernel_tradeCore_effQtyPos_spec dData mData fLData fSData argsPtr s s'
     hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS (hSp.mono hNeedLe) hok).toSym⟩

/-- **Unified Kernel Spec of `Program.tradeNettedCore`** (Mode 4 atomic auto-netting + flip):
    ONE unconditional proof consumed directly by BOTH Op 11 (`HandlerFramesB`) AND Op 23
    (`HandlerFramesC`), bundling `TradeCoreCorePost`, `TradeCoreCapPost`, `CallerFramePres`, and
    `TradeCoreEffQtyPostSym`. -/
theorem kernel_tradeNettedCore_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCorePost dData mData fBuyer fSeller 2232 4
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' :=
  ⟨kernel_tradeNettedCore_core_spec dData mData fBuyer fSeller argsPtr s s'
     hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hok,
   kernel_tradeNettedCore_cap_spec dData mData fBuyer fSeller argsPtr s s'
     hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hok,
   cf_tradeNettedCore hd hm hfB hfS hSp hok,
   ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩⟩

end Percolator.Verify.KernelSpecs
