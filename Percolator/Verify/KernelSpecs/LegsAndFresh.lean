/-
  Percolator.Verify.KernelSpecs.LegsAndFresh
  Kernel specs 7-9, 11-12: syncLegMargins, freeLegIfEmpty, creditLegRaw, debitLegRaw, settleAndRefreshLeg, applyExecSpread, validateMatcher*, checkFundingCfg, checkAllLegsFreshLoop, requirePortfolioIm.
-/
import Percolator.Verify.KernelSpecs.Waterfall

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal

/-! ===========================================================================
    SECTION 3: KERNEL SPECS 7, 8, 9, 11, 12
               (`syncLegMargins`, `freeLegIfEmpty`, `settleAndRefreshLeg`,
                `applyExecSpread`, `validateMatcherLeg`, `checkFundingCfg`,
                `computeBuiltInFunding`, `checkAllLegsFreshLoop`)
    =========================================================================== -/

/-! #### Kernel 7a & 7b: `syncLegMargins` & `freeLegIfEmpty` -/

def SyncLegFootprint (fData slotIdx : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (fData + PflOff.capital) 8 x ∨
    inSpan (fData + PflOff.totalLockedMm) 8 x ∨
    inSpan (fData + PflOff.totalMm) 8 x ∨
    inSpan (fData + PflOff.totalIm) 8 x ∨
    inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x

theorem kernel_syncLegMargins_spec (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (SyncLegFootprint fData slotIdx)) ∧
    StackStep s s' 40 ∧
    -- Exact zero-sum internal rebalance: `freeCapital + totalLockedMm` is BIT-FOR-BIT INVARIANT!
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
    (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.syncLegMargins at hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
  have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
  have hSp1 := hSt1.room_after (need := 32) hSp
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
  have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
  have hSp2 := hSt2.room_after (need := 16) hSp1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
  have ⟨_, hAcc3, hSt3⟩ := computeMarginWithFloor_spec eff _ _ _ newIm0 s2 s3 hSp2 hIm
  have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
  have hSt03 : StackStep s s3 40 := (hSt1.trans hSt2).trans hSt3
  let newMm : UInt64 :=
    if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
        decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
        decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true
    then s1.readU64 (mData + MktOff.minMm) else newMm0
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newTotMm, _, hok⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newTotIm, _, hok⟩
  -- 7 fixed stores to header.{totalMm, totalIm} and lp.{cachedMm, cachedIm, lastRefreshSlot, bankruptMark, postOracle}
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hA, hok⟩; rw [storeU64_ok_iff] at hA; subst sa
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hB, hok⟩; rw [storeU64_ok_iff] at hB; subst sb
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hC, hok⟩; rw [storeU64_ok_iff] at hC; subst sc
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sd, hD, hok⟩; rw [storeU64_ok_iff] at hD; subst sd
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, se, hE, hok⟩; rw [storeU64_ok_iff] at hE; subst se
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sf1, hF, hok⟩; rw [storeU8_ok_iff] at hF; subst sf1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hG, hok⟩; rw [storeU8_ok_iff] at hG
  have hS4Out : memEqOutside s4.mem s3.mem (fun x =>
      inSpan (fData + PflOff.totalMm) 8 x ∨ inSpan (fData + PflOff.totalIm) 8 x ∨
      inSpan lp PflOff.legStride x) ∧ s4.stackSp = s3.stackSp := by
    subst s4
    refine ⟨fun x hx => ?_, rfl⟩
    have hInL : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat → ¬ inSpan (lp + off) w x :=
      fun off w hfit hin => hx (Or.inr (Or.inr (hLpV.inSpan_sub hfit hin)))
    rw [mem_writeU8_outside _ _ x _ (hInL LegOff.postOracle 1 (by decide)),
        mem_writeU8_outside _ _ x _ (hInL LegOff.bankruptMark 1 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (hInL LegOff.lastRefreshSlot 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (hInL LegOff.cachedIm 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (hInL LegOff.cachedMm 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inl h))]
  have hS4Cap : s4.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := by
    rw [readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => hS4Out.1 x (by
          rintro (h | h | h)
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx)),
        hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc03 (fun _ h => Or.inl h)) (fun _ _ h => h)]
  have hS4Lock : s4.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
    rw [readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => hS4Out.1 x (by
          rintro (h | h | h)
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx)),
        hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc03 (fun _ h => Or.inl h)) (fun _ _ h => h)]
  -- Rebalance branch on `oldLock` vs `newMm`
  have hok := bind_loadU64_ok hok
  have hTail : memEqOutside s'.mem s4.mem (fun x =>
      inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
      inSpan (lp + LegOff.lockedMm) 8 x) ∧ s'.stackSp = s4.stackSp ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s4.readU64 (fData + PflOff.capital)).toNat + (s4.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
    · have hGt' := hGt; dsimp only [newMm] at hGt'
      simp only [hGt', ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst s4a
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hSubL, hAddC⟩
      have ⟨hML, hSpL, hRL⟩ := subU64At_step hf (by decide) hSubL
      have ⟨hMC, hSpC, hRC⟩ := addU64At_step hf (by decide) hAddC
      have hReadL4a : (s4.writeU64 (lp + LegOff.lockedMm) newMm).readU64 (fData + PflOff.totalLockedMm) = s4.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
            not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
      have hReadC4b : s4b.readU64 (fData + PflOff.capital) = s4.readU64 (fData + PflOff.capital) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
          rw [hML x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
              mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)]
      have hReadL' : s'.readU64 (fData + PflOff.totalLockedMm) = s4b.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          hMC x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)
      rw [hReadL4a] at hRL; rw [hReadC4b] at hRC
      refine ⟨fun x hx => ?_, hSpC.trans hSpL, by rw [hReadL']; omega⟩
      rw [hMC x (fun h => hx (Or.inl h)), hML x (fun h => hx (Or.inr (Or.inl h))),
          mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h)))]
    · have hGt' := hGt; dsimp only [newMm] at hGt'
      simp only [hGt', ↓reduceIte] at hok
      by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
      · have hLt' := hLt; dsimp only [newMm] at hLt'
        simp only [hLt', ↓reduceIte] at hok
        have hok := bind_loadU64_ok hok
        let need := newMm - s4.readU64 (lp + LegOff.lockedMm)
        let topUp := if need < s4.readU64 (fData + PflOff.capital) then need else s4.readU64 (fData + PflOff.capital)
        have hTopLe : topUp.toNat ≤ (s4.readU64 (fData + PflOff.capital)).toNat := by
          change (if need < s4.readU64 (fData + PflOff.capital) then need else s4.readU64 (fData + PflOff.capital)).toNat ≤ _
          by_cases h : need < s4.readU64 (fData + PflOff.capital)
          · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
          · simp only [h, ↓reduceIte]; exact Nat.le_refl _
        change (if topUp > 0 then (storeU64 fData PflOff.capital (s4.readU64 (fData + PflOff.capital) - topUp) >>= fun _ => Program.addU64At fData PflOff.totalLockedMm topUp >>= fun _ => storeU64 lp LegOff.lockedMm (s4.readU64 (lp + LegOff.lockedMm) + topUp)) else pure ()) s4 = .ok () s' at hok
        by_cases hPos : topUp > 0
        · simp only [hPos, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst s4a
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; subst s'
          have ⟨hML, hSpL, hRL⟩ := addU64At_step hf (by decide) hAddL
          have hReadL4a : (s4.writeU64 (fData + PflOff.capital) (s4.readU64 (fData + PflOff.capital) - topUp)).readU64 (fData + PflOff.totalLockedMm) = s4.readU64 (fData + PflOff.totalLockedMm) :=
            readU64_writeU64_field_disj s4 fData PflOff.totalLockedMm PflOff.capital (s4.readU64 (fData + PflOff.capital) - topUp) (by decide)
              (by have := hf.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide); omega)
              (by have := hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide); omega)
          have hReadC' : (s4b.writeU64 (lp + LegOff.lockedMm) (s4.readU64 (lp + LegOff.lockedMm) + topUp)).readU64 (fData + PflOff.capital) = s4.readU64 (fData + PflOff.capital) - topUp := by
            have h1 : (s4b.writeU64 (lp + LegOff.lockedMm) (s4.readU64 (lp + LegOff.lockedMm) + topUp)).readU64 (fData + PflOff.capital) =
                (s4.writeU64 (fData + PflOff.capital) (s4.readU64 (fData + PflOff.capital) - topUp)).readU64 (fData + PflOff.capital) :=
              readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
                rw [mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                      not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx),
                    hML x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)]
            rw [h1, SvmState.readU64_writeU64_same]
          have hReadL' : (s4b.writeU64 (lp + LegOff.lockedMm) (s4.readU64 (lp + LegOff.lockedMm) + topUp)).readU64 (fData + PflOff.totalLockedMm) = s4b.readU64 (fData + PflOff.totalLockedMm) :=
            readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
              mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
          rw [hReadL4a] at hRL
          refine ⟨fun x hx => ?_, hSpL, by rw [hReadC', hReadL', u64_sub_toNat_noWrap hTopLe]; omega⟩
          rw [mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h))),
              hML x (fun h => hx (Or.inr (Or.inl h))),
              mem_writeU64_outside_span s4 _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inl h))]
        · simp only [hPos, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
          exact ⟨memEqOutside_refl _ _, rfl, rfl⟩
      · have hLt' := hLt; dsimp only [newMm] at hLt'
        simp only [hLt', ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
        exact ⟨memEqOutside_refl _ _, rfl, rfl⟩
  refine ⟨fun x hx => ?_, by unfold StackStep at hSt03 ⊢; rw [hTail.2.1, hS4Out.2]; exact hSt03,
    by rw [hTail.2.2, hS4Cap, hS4Lock]⟩
  rw [hTail.1 x (by rintro (h | h | h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h))))))),
      hS4Out.1 x (by rintro (h | h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))),
      hAcc03 x (fun h => hx (Or.inl h))]

/-- `Program.syncLegMargins` never mutates `active`, `side`, `marketId`, `rawBasis`, or `entryK`
    on `slotIdx` (it writes only `cachedMm`, `cachedIm`, `lastRefreshSlot`, `bankruptMark`,
    `postOracle`, `lockedMm`, and portfolio header totals). -/
private def SyncLegTightW (fData slotIdx : Ptr) (x : UInt64) : Prop :=
  let lp := Program.legPtrAt fData slotIdx
  x.toNat < STACK_MEM_HI.toNat ∨
  inSpan fData PflOff.headerSize x ∨
  inSpan (lp + LegOff.bankruptMark) 1 x ∨
  inSpan (lp + LegOff.postOracle) 1 x ∨
  inSpan (lp + LegOff.cachedMm) 8 x ∨
  inSpan (lp + LegOff.cachedIm) 8 x ∨
  inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨
  inSpan (lp + LegOff.lockedMm) 8 x

private theorem kernel_syncLegMargins_tight_footprint (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    memEqOutside s'.mem s.mem (SyncLegTightW fData slotIdx) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  let W := SyncLegTightW fData slotIdx
  change memEqOutside s'.mem s.mem W
  unfold Program.syncLegMargins at hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
  have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
  have hSp1 := hSt1.room_after (need := 32) hSp
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
  have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec _ _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
  have hSp2 := hSt2.room_after (need := 16) hSp1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
  have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec _ _ _ _ newIm0 s2 s3 hSp2 hIm
  have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
  let newMm : UInt64 :=
    if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
        decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
        decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true
    then s1.readU64 (mData + MktOff.minMm) else newMm0
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3a, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3d, hW4, hok⟩; rw [storeU64_ok_iff] at hW4
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3e, hW5, hok⟩; rw [storeU64_ok_iff] at hW5
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3f, hW6, hok⟩; rw [storeU8_ok_iff] at hW6
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hW7, hok⟩; rw [storeU8_ok_iff] at hW7
  have hM04 : memEqOutside s4.mem s.mem W := fun x hx => by
    rw [hW7, mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        hW6, mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        hW5, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
        hW4, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        hW3, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        hW2, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
        hW1, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
        hAcc03 x (fun h => hx (Or.inl h))]
  have hok := bind_loadU64_ok hok
  have hM4' : memEqOutside s'.mem s4.mem W := by
    by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
    · have hGt' := hGt; dsimp only [newMm] at hGt'
      simp only [hGt', ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst sa
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSubL, hAddC⟩
      have ⟨hML, _, _⟩ := subU64At_step hf (by decide) hSubL
      have ⟨hMC, _, _⟩ := addU64At_step hf (by decide) hAddC
      intro x hx
      rw [hMC x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
          hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
          mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))]
    · have hGt' := hGt; dsimp only [newMm] at hGt'
      simp only [hGt', ↓reduceIte] at hok
      by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
      · have hLt' := hLt; dsimp only [newMm] at hLt'
        simp only [hLt', ↓reduceIte] at hok
        have hok := bind_loadU64_ok hok
        by_cases hPos : (if newMm - s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) < s4.readU64 (fData + PflOff.capital)
            then newMm - s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) else s4.readU64 (fData + PflOff.capital)) > 0
        · have hPos' := hPos; dsimp only [newMm] at hPos'
          simp only [hPos', ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst sa
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; subst s'
          have ⟨hML, _, _⟩ := addU64At_step hf (by decide) hAddL
          intro x hx
          rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
              hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
              mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))]
        · have hPos' := hPos; dsimp only [newMm] at hPos'
          simp only [hPos', ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact memEqOutside_refl _ _
      · have hLt' := hLt; dsimp only [newMm] at hLt'
        simp only [hLt', ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact memEqOutside_refl _ _
  exact memEqOutside_trans hM4' hM04

private theorem syncLegTightW_disj {fData slotIdx : Ptr} (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (o w : UInt64) (hf' : o.toNat + w.toNat ≤ PflOff.legStride.toNat) (hw : 0 < w.toNat)
    (d1 : ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.bankruptMark, size := 1 } = true)
    (d2 : ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.postOracle, size := 1 } = true)
    (d3 : ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedMm, size := 8 } = true)
    (d4 : ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedIm, size := 8 } = true)
    (d5 : ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true)
    (d6 : ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true)
    (x : UInt64) (hx : inSpan (Program.legPtrAt fData slotIdx + o) w x) :
    ¬ SyncLegTightW fData slotIdx x := by
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  rintro (hSt | hH | h1 | h2 | h3 | h4 | h5 | h6)
  · have := (hLpV.off_noWrap hf' hw).2.2; unfold inSpan at hx; omega
  · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) hH
  · exact spanValid_field_disj hLpV hf' (by decide) d1 hx h1
  · exact spanValid_field_disj hLpV hf' (by decide) d2 hx h2
  · exact spanValid_field_disj hLpV hf' (by decide) d3 hx h3
  · exact spanValid_field_disj hLpV hf' (by decide) d4 hx h4
  · exact spanValid_field_disj hLpV hf' (by decide) d5 hx h5
  · exact spanValid_field_disj hLpV hf' (by decide) d6 hx h6

theorem kernel_syncLegMargins_preserves_leg_id (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
    s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hOutW := kernel_syncLegMargins_tight_footprint mData fData slotIdx curSlot s s' hf hIdx hSp hok
  have hNotW := syncLegTightW_disj hf hIdx
  have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o =>
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  exact ⟨DoStep.readU8_eq_of_mem_eq_outside hOutW (hNotW LegOff.active 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (hIn1 _)),
    DoStep.readU8_eq_of_mem_eq_outside hOutW (hNotW LegOff.side 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (hIn1 _)),
    DoStep.readU64_eq_of_mem_eq_outside (hNW_L LegOff.marketId (by decide)) hOutW (hNotW LegOff.marketId 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    DoStep.readU64_eq_of_mem_eq_outside (hNW_L LegOff.rawBasis (by decide)) hOutW (hNotW LegOff.rawBasis 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    DoStep.readU64_eq_of_mem_eq_outside (hNW_L LegOff.entryK (by decide)) hOutW (hNotW LegOff.entryK 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩

theorem kernel_syncLegMargins_preserves_posPnl (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) = s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) :=
  DoStep.readU64_eq_of_mem_eq_outside
    ((legPtrAt_spanValid hf hIdx).off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1
    (kernel_syncLegMargins_tight_footprint mData fData slotIdx curSlot s s' hf hIdx hSp hok)
    (syncLegTightW_disj hf hIdx LegOff.posPnl 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- **`ActiveLegMarginPositive` for `Program.syncLegMargins`**:
    For ANY active non-flat leg (`side ≠ SIDE_FLAT ∧ 0 < rawBasis`), `syncLegMargins` enforces
    `minMm ≤ cachedMm'`, `minMm ≤ cachedIm'`, AND exact locked-margin top-up
    (`lockedMm' = cachedMm' ∨ freeCapital' = 0`, so `minMm ≤ lockedMm'` whenever funded)! -/
theorem kernel_syncLegMargins_active_margin_spec (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    let minMm := (s.readU64 (mData + MktOff.minMm)).toNat
    (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
     0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
      minMm ≤ (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
      minMm ≤ (s'.readU64 (lp + LegOff.cachedIm)).toNat) ∧
    (s'.readU64 (lp + LegOff.lockedMm) = s'.readU64 (lp + LegOff.cachedMm) ∨
     s'.readU64 (fData + PflOff.capital) = 0) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.syncLegMargins at hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
  have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
  have hSp1 := hSt1.room_after (need := 32) hSp
  have hMinEq1 : s1.readU64 (mData + MktOff.minMm) = s.readU64 (mData + MktOff.minMm) :=
    hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
  have ⟨_, _, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
  have hSp2 := hSt2.room_after (need := 16) hSp1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
  have ⟨_, _, _⟩ := computeMarginWithFloor_spec eff _ _ _ newIm0 s2 s3 hSp2 hIm
  let newMm : UInt64 :=
    if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
        decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
        decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true
    then s1.readU64 (mData + MktOff.minMm) else newMm0
  let newIm : UInt64 :=
    if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
        decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
        decide (newIm0 < s1.readU64 (mData + MktOff.minMm))) = true
    then s1.readU64 (mData + MktOff.minMm) else newIm0
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newTotMm, _, hok⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newTotIm, _, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3a, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3d, hW4, hok⟩; rw [storeU64_ok_iff] at hW4
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3e, hW5, hok⟩; rw [storeU64_ok_iff] at hW5
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3f, hW6, hok⟩; rw [storeU8_ok_iff] at hW6
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hW7, hok⟩; rw [storeU8_ok_iff] at hW7
  have hS4Mm : s4.readU64 (lp + LegOff.cachedMm) = newMm := by
    have h4c : s4.readU64 (lp + LegOff.cachedMm) = s3c.readU64 (lp + LegOff.cachedMm) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.cachedMm (by decide)) fun x hx => by
        rw [hW7, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW6, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW5, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW4, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
    rw [h4c, hW3, SvmState.readU64_writeU64_same]
  have hS4Im : s4.readU64 (lp + LegOff.cachedIm) = newIm := by
    have h4d : s4.readU64 (lp + LegOff.cachedIm) = s3d.readU64 (lp + LegOff.cachedIm) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.cachedIm (by decide)) fun x hx => by
        rw [hW7, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW6, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW5, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
    rw [h4d, hW4, SvmState.readU64_writeU64_same]
  have hok := bind_loadU64_ok hok
  have hTail : s'.readU64 (lp + LegOff.cachedMm) = newMm ∧
      s'.readU64 (lp + LegOff.cachedIm) = newIm ∧
      (s'.readU64 (lp + LegOff.lockedMm) = newMm ∨ s'.readU64 (fData + PflOff.capital) = 0) := by
    have hPresMmIm : ∀ st : SvmState,
        memEqOutside st.mem s4.mem (fun x =>
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
          inSpan (lp + LegOff.lockedMm) 8 x) →
        st.readU64 (lp + LegOff.cachedMm) = newMm ∧ st.readU64 (lp + LegOff.cachedIm) = newIm := fun st hM => by
      refine ⟨?_, ?_⟩
      · rw [← hS4Mm]
        exact readU64_eq_of_memEqRange (hNW_L LegOff.cachedMm (by decide)) fun x hx => hM x (by
          rintro (h | h | h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h)
      · rw [← hS4Im]
        exact readU64_eq_of_memEqRange (hNW_L LegOff.cachedIm (by decide)) fun x hx => hM x (by
          rintro (h | h | h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h)
    by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
    · have hGt' := hGt; dsimp only [newMm] at hGt'
      simp only [hGt', ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst sa
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSubL, hAddC⟩
      have ⟨hML, _, _⟩ := subU64At_step hf (by decide) hSubL
      have ⟨hMC, _, _⟩ := addU64At_step hf (by decide) hAddC
      have hOut : memEqOutside s'.mem s4.mem (fun x =>
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
          inSpan (lp + LegOff.lockedMm) 8 x) := fun x hx => by
        rw [hMC x (fun h => hx (Or.inl h)), hML x (fun h => hx (Or.inr (Or.inl h))),
            mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h)))]
      have ⟨hMm', hIm'⟩ := hPresMmIm s' hOut
      have hLock' : s'.readU64 (lp + LegOff.lockedMm) = newMm := by
        have h1 : s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) =
            (s4.writeU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) newMm).readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) :=
          readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx => by
            rw [hMC x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)),
                hML x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h))]
        exact h1.trans (SvmState.readU64_writeU64_same _ _ _)
      exact ⟨hMm', hIm', Or.inl hLock'⟩
    · have hGt' := hGt; dsimp only [newMm] at hGt'
      simp only [hGt', ↓reduceIte] at hok
      by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
      · have hLt' := hLt; dsimp only [newMm] at hLt'
        simp only [hLt', ↓reduceIte] at hok
        have hok := bind_loadU64_ok hok
        let oldLock := s4.readU64 (lp + LegOff.lockedMm)
        let freeCap := s4.readU64 (fData + PflOff.capital)
        let need := newMm - oldLock
        let topUp := if need < freeCap then need else freeCap
        change (if topUp > 0 then (storeU64 fData PflOff.capital (freeCap - topUp) >>= fun _ => Program.addU64At fData PflOff.totalLockedMm topUp >>= fun _ => storeU64 lp LegOff.lockedMm (oldLock + topUp)) else pure ()) s4 = .ok () s' at hok
        by_cases hPos : topUp > 0
        · simp only [hPos, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst sa
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; subst s'
          have ⟨hML, _, _⟩ := addU64At_step hf (by decide) hAddL
          have hOut : memEqOutside (sb.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)).mem s4.mem (fun x =>
              inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
              inSpan (lp + LegOff.lockedMm) 8 x) := fun x hx => by
            rw [mem_writeU64_outside_span sb _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h))),
                hML x (fun h => hx (Or.inr (Or.inl h))),
                mem_writeU64_outside_span s4 _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inl h))]
          have ⟨hMm', hIm'⟩ := hPresMmIm _ hOut
          refine ⟨hMm', hIm', ?_⟩
          by_cases hNeedLt : need < freeCap
          · left
            have hTopEq : topUp = need := by dsimp only [topUp]; simp [hNeedLt]
            rw [SvmState.readU64_writeU64_same, hTopEq]
            have hLtN : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
            apply UInt64.toNat_inj.mp
            have hSubN : (newMm - oldLock).toNat = newMm.toNat - oldLock.toNat := u64_sub_toNat_noWrap (by omega)
            rw [u64_add_toNat_noWrap (by rw [hSubN]; have := newMm.toNat_lt; omega), hSubN]
            omega
          · right
            have hTopEq : topUp = freeCap := by dsimp only [topUp]; simp [hNeedLt]
            have hCap' : (sb.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)).readU64 (fData + PflOff.capital) = freeCap - topUp := by
              have h1 : (sb.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)).readU64 (fData + PflOff.capital) =
                  (s4.writeU64 (fData + PflOff.capital) (freeCap - topUp)).readU64 (fData + PflOff.capital) :=
                readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
                  rw [mem_writeU64_outside_span sb _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                        not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx),
                      hML x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)]
              exact h1.trans (SvmState.readU64_writeU64_same _ _ _)
            rw [hCap', hTopEq]
            exact UInt64.toNat_inj.mp (by rw [u64_sub_toNat_noWrap (Nat.le_refl _)]; change freeCap.toNat - freeCap.toNat = 0; omega)
        · simp only [hPos, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
          refine ⟨hS4Mm, hS4Im, Or.inr ?_⟩
          have hTop0 : topUp.toNat = 0 := by
            have : ¬ (0 < topUp.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
          have hLtN : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
          have hNeedPos : 0 < need.toNat := by
            dsimp only [need]; rw [u64_sub_toNat_noWrap (by omega)]; omega
          dsimp only [topUp] at hTop0
          by_cases hNeedLt : need < freeCap
          · simp only [hNeedLt, ↓reduceIte] at hTop0; omega
          · simp only [hNeedLt, ↓reduceIte] at hTop0; exact UInt64.toNat_inj.mp hTop0
      · have hLt' := hLt; dsimp only [newMm] at hLt'
        simp only [hLt', ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
        have hEqLock : s4.readU64 (lp + LegOff.lockedMm) = newMm := by
          apply UInt64.toNat_inj.mp
          have h1 : ¬ newMm.toNat < (s4.readU64 (lp + LegOff.lockedMm)).toNat := fun h => hGt (UInt64.lt_iff_toNat_lt.mpr h)
          have h2 : ¬ (s4.readU64 (lp + LegOff.lockedMm)).toNat < newMm.toNat := fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
          omega
        exact ⟨hS4Mm, hS4Im, Or.inl hEqLock⟩
  refine ⟨fun hSide hRaw => ?_, by rw [hTail.1]; exact hTail.2.2⟩
  have hSideB : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT) = true := bne_iff_ne.mpr hSide
  have hRawB : decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hRaw)
  rw [hTail.1, hTail.2.1]
  constructor
  · dsimp only [newMm]; rw [hSideB, hRawB, Bool.true_and, Bool.true_and]
    by_cases hlt : newMm0 < s1.readU64 (mData + MktOff.minMm)
    · have hD : decide (newMm0 < s1.readU64 (mData + MktOff.minMm)) = true := decide_eq_true hlt
      rw [hD]; simp only [↓reduceIte, hMinEq1]; exact Nat.le_refl _
    · have hD : decide (newMm0 < s1.readU64 (mData + MktOff.minMm)) = false := decide_eq_false hlt
      rw [hD]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hge : (s1.readU64 (mData + MktOff.minMm)).toNat ≤ newMm0.toNat :=
        Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      rw [hMinEq1] at hge; exact hge
  · dsimp only [newIm]; rw [hSideB, hRawB, Bool.true_and, Bool.true_and]
    by_cases hlt : newIm0 < s1.readU64 (mData + MktOff.minMm)
    · have hD : decide (newIm0 < s1.readU64 (mData + MktOff.minMm)) = true := decide_eq_true hlt
      rw [hD]; simp only [↓reduceIte, hMinEq1]; exact Nat.le_refl _
    · have hD : decide (newIm0 < s1.readU64 (mData + MktOff.minMm)) = false := decide_eq_false hlt
      rw [hD]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hge : (s1.readU64 (mData + MktOff.minMm)).toNat ≤ newIm0.toNat :=
        Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      rw [hMinEq1] at hge; exact hge

/-- Exact `cachedMm`, `lockedMm`, and zero-sum `lockedMm + freeCapital` rebalance spec
    for `Program.syncLegMargins` (shared by `Op 12` liquidation & `Op 13` clearDeadLeg). -/
theorem kernel_syncLegMargins_liq_spec (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let adl := s.readU64 (mData + (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort))
    let eff := mulDivNat rawB.toNat adl.toNat ADL_ONE.toNat
    (side = SIDE_FLAT ∨ rawB = 0 → s'.readU64 (lp + LegOff.lockedMm) = 0) ∧
    (side ≠ SIDE_FLAT → 0 < rawB.toNat →
      (s'.readU64 (lp + LegOff.cachedMm)).toNat =
        marginWithFloorActiveNat side rawB.toNat eff
          (s.readU64 (mData + MktOff.markPrice)).toNat
          (s.readU64 (mData + MktOff.mmBps)).toNat
          (s.readU64 (mData + MktOff.minMm)).toNat) ∧
    (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
    (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.capital)).toNat =
      (s.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.capital)).toNat := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.syncLegMargins at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
  have hEffEq : AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
      ((s.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ s.readU64 (lp + LegOff.rawBasis) = 0) → eff = 0) ∧
      (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
        eff.toNat = mulDivNat (s.readU64 (lp + LegOff.rawBasis)).toNat
          (s.readU64 (mData + (if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort))).toNat ADL_ONE.toNat) := by
    unfold Program.legEffectiveQty at hEff
    have hEff := bind_loadU64_ok (bind_loadU8_ok hEff)
    split at hEff
    · next hC =>
      rw [pure_ok_iff] at hEff; rcases hEff with ⟨rfl, hs1⟩; subst s1
      have hC' : s.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ s.readU64 (lp + LegOff.rawBasis) = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hC; exact hC
      refine ⟨AccMemUnchanged.refl _, StackStep.refl _ _, fun _ => rfl, fun hS hR => ?_⟩
      rcases hC' with h1 | h2
      · exact absurd h1 hS
      · have h0 : (0 : UInt64).toNat = 0 := rfl
        exact absurd (congrArg UInt64.toNat h2) (by omega)
    · next hC =>
      have ⟨_, hEqM, _, _, hSt, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE eff s s1 (hSp.mono (by omega)) (bind_loadU64_ok hEff)
      have hNotC : ¬ (s.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ s.readU64 (lp + LegOff.rawBasis) = 0) := by
        intro hOr; apply hC; simp only [Bool.or_eq_true, beq_iff_eq]; exact hOr
      refine ⟨hMem, hSt, fun hOr => absurd hOr hNotC, fun _ _ => ?_⟩
      unfold mulDivNat; exact hEqM
  rcases hEffEq with ⟨hAcc1, hSt1, hEffZero, hEffPos⟩
  have hSp1 := hSt1.room_after (need := 32) hSp
  have hEqM1 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
  have ⟨hMmNat, hAcc2, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
  have hSp2 := hSt2.room_after (need := 16) hSp1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
  have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec eff _ _ _ newIm0 s2 s3 hSp2 hIm
  have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
  let newMm : UInt64 :=
    if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
        decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
        decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true
    then s1.readU64 (mData + MktOff.minMm) else newMm0
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3a, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3d, hW4, hok⟩; rw [storeU64_ok_iff] at hW4
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3e, hW5, hok⟩; rw [storeU64_ok_iff] at hW5
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3f, hW6, hok⟩; rw [storeU8_ok_iff] at hW6
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hW7, hok⟩; rw [storeU8_ok_iff] at hW7
  have hS4Out : memEqOutside s4.mem s3.mem (fun x =>
      inSpan (fData + PflOff.totalMm) 8 x ∨ inSpan (fData + PflOff.totalIm) 8 x ∨ inSpan lp PflOff.legStride x) := fun x hx => by
    have hInL : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat → ¬ inSpan (lp + off) w x :=
      fun off w hfit hin => hx (Or.inr (Or.inr (hLpV.inSpan_sub hfit hin)))
    rw [hW7, mem_writeU8_outside _ _ x _ (hInL LegOff.postOracle 1 (by decide)),
        hW6, mem_writeU8_outside _ _ x _ (hInL LegOff.bankruptMark 1 (by decide)),
        hW5, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (hInL LegOff.lastRefreshSlot 8 (by decide)),
        hW4, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (hInL LegOff.cachedIm 8 (by decide)),
        hW3, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (hInL LegOff.cachedMm 8 (by decide)),
        hW2, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        hW1, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inl h))]
  have hS4Cap : s4.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := by
    rw [readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => hS4Out x (by
      rintro (h | h | h)
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx))]
    exact hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc03 (fun _ h => Or.inl h)) (fun _ _ h => h)
  have hS4Lock : s4.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    have hL43 : s4.readU64 (lp + LegOff.lockedMm) = s3.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx => by
        rw [hW7, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW6, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW5, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW4, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW3, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW2, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun hF => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hF)),
            hW1, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun hF => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hF))]
    rw [hL43]
    exact hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc03.to_memStackOr (fun _ _ h => h)
  have hS4Mm : s4.readU64 (lp + LegOff.cachedMm) = newMm := by
    have hM43 : s4.readU64 (lp + LegOff.cachedMm) = (s3b.writeU64 (lp + LegOff.cachedMm) newMm).readU64 (lp + LegOff.cachedMm) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.cachedMm (by decide)) fun x hx => by
        rw [hW7, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW6, mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW5, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW4, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hW3]
    rw [hM43, SvmState.readU64_writeU64_same]
  have hok := bind_loadU64_ok hok
  have hTail : s'.readU64 (lp + LegOff.cachedMm) = newMm ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ newMm.toNat ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.capital)).toNat =
        (s4.readU64 (lp + LegOff.lockedMm)).toNat + (s4.readU64 (fData + PflOff.capital)).toNat := by
    have hPresMm : ∀ st : SvmState,
        memEqOutside st.mem s4.mem (fun x =>
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x) →
        st.readU64 (lp + LegOff.cachedMm) = newMm := fun st hM => by
      rw [← hS4Mm]
      exact readU64_eq_of_memEqRange (hNW_L LegOff.cachedMm (by decide)) fun x hx => hM x (by
        rintro (h | h | h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
        · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h)
    by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
    · have hGt' := hGt; dsimp only [newMm] at hGt'
      simp only [hGt', ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst sa
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSubL, hAddC⟩
      have ⟨hML, _, _⟩ := subU64At_step hf (by decide) hSubL
      have ⟨hMC, _, hRC⟩ := addU64At_step hf (by decide) hAddC
      have hOut : memEqOutside s'.mem s4.mem (fun x =>
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x) := fun x hx => by
        rw [hMC x (fun h => hx (Or.inl h)), hML x (fun h => hx (Or.inr (Or.inl h))),
            mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h)))]
      have hLock' : s'.readU64 (lp + LegOff.lockedMm) = newMm := by
        have h1 : s'.readU64 (lp + LegOff.lockedMm) = (s4.writeU64 (lp + LegOff.lockedMm) newMm).readU64 (lp + LegOff.lockedMm) :=
          readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx => by
            rw [hMC x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)),
                hML x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h))]
        exact h1.trans (SvmState.readU64_writeU64_same _ _ _)
      have hCapSub : sb.readU64 (fData + PflOff.capital) = s4.readU64 (fData + PflOff.capital) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
          rw [hML x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
              mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)]
      rw [hCapSub] at hRC
      have hGtN : newMm.toNat < (s4.readU64 (lp + LegOff.lockedMm)).toNat := UInt64.lt_iff_toNat_lt.mp hGt
      have hRelN : (s4.readU64 (lp + LegOff.lockedMm) - newMm).toNat = (s4.readU64 (lp + LegOff.lockedMm)).toNat - newMm.toNat :=
        u64_sub_toNat_noWrap (Nat.le_of_lt hGtN)
      exact ⟨hPresMm s' hOut, by rw [hLock']; exact Nat.le_refl _, by rw [hLock', hRC, hRelN]; omega⟩
    · have hGt' := hGt; dsimp only [newMm] at hGt'
      simp only [hGt', ↓reduceIte] at hok
      by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
      · have hLt' := hLt; dsimp only [newMm] at hLt'
        simp only [hLt', ↓reduceIte] at hok
        have hok := bind_loadU64_ok hok
        let oldLock := s4.readU64 (lp + LegOff.lockedMm); let freeCap := s4.readU64 (fData + PflOff.capital)
        let need := newMm - oldLock; let topUp := if need < freeCap then need else freeCap
        change (if topUp > 0 then (storeU64 fData PflOff.capital (freeCap - topUp) >>= fun _ => Program.addU64At fData PflOff.totalLockedMm topUp >>= fun _ => storeU64 lp LegOff.lockedMm (oldLock + topUp)) else pure ()) s4 = .ok () s' at hok
        by_cases hPos : topUp > 0
        · simp only [hPos, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst sa
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; subst s'
          have ⟨hML, _, _⟩ := addU64At_step hf (by decide) hAddL
          have hOut : memEqOutside (sb.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)).mem s4.mem (fun x =>
              inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x) := fun x hx => by
            rw [mem_writeU64_outside_span sb _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h))),
                hML x (fun h => hx (Or.inr (Or.inl h))),
                mem_writeU64_outside_span s4 _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inl h))]
          have hCap' : (sb.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)).readU64 (fData + PflOff.capital) = freeCap - topUp := by
            have h1 : (sb.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)).readU64 (fData + PflOff.capital) =
                (s4.writeU64 (fData + PflOff.capital) (freeCap - topUp)).readU64 (fData + PflOff.capital) :=
              readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
                rw [mem_writeU64_outside_span sb _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                      not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx),
                    hML x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)]
            exact h1.trans (SvmState.readU64_writeU64_same _ _ _)
          have hLtN : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
          have hTopLeNeed : topUp.toNat ≤ newMm.toNat - oldLock.toNat := by
            dsimp only [topUp, need]; rw [← u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)]
            by_cases hC : newMm - oldLock < freeCap
            · simp only [hC, ↓reduceIte]; exact Nat.le_refl _
            · simp only [hC, ↓reduceIte]
              exact Nat.le_of_not_lt fun h => hC (UInt64.lt_iff_toNat_lt.mpr h)
          have hTopLeFree : topUp.toNat ≤ freeCap.toNat := by
            dsimp only [topUp]
            by_cases hC : need < freeCap
            · simp only [hC, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hC)
            · simp only [hC, ↓reduceIte]; exact Nat.le_refl _
          have hAddN : (oldLock + topUp).toNat = oldLock.toNat + topUp.toNat :=
            u64_add_toNat_noWrap (by have := newMm.toNat_lt; omega)
          have hSubN : (freeCap - topUp).toNat = freeCap.toNat - topUp.toNat := u64_sub_toNat_noWrap hTopLeFree
          have hCapN : freeCap.toNat = (s4.readU64 (fData + PflOff.capital)).toNat := rfl
          have hLockN : oldLock.toNat = (s4.readU64 (lp + LegOff.lockedMm)).toNat := rfl
          refine ⟨hPresMm _ hOut, by rw [SvmState.readU64_writeU64_same, hAddN]; omega,
            by rw [SvmState.readU64_writeU64_same, hCap', hAddN, hSubN]; omega⟩
        · simp only [hPos, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
          have hLtN : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
          exact ⟨hS4Mm, Nat.le_of_lt hLtN, rfl⟩
      · have hLt' := hLt; dsimp only [newMm] at hLt'
        simp only [hLt', ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
        have h1 : ¬ newMm.toNat < (s4.readU64 (lp + LegOff.lockedMm)).toNat := fun h => hGt (UInt64.lt_iff_toNat_lt.mpr h)
        exact ⟨hS4Mm, by omega, rfl⟩
  refine ⟨fun hInact => ?_, fun hSide hRaw => ?_, by rw [hTail.1]; exact hTail.2.1,
    by rw [hTail.2.2, hS4Lock, hS4Cap]⟩
  · have hEff0 : eff = 0 := hEffZero hInact
    have hMm0 : newMm0.toNat = 0 := by rw [hMmNat, hEff0]; simp [marginWithFloorNat]
    have hNotActive : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
        decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
        decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = false := by
      rcases hInact with h1 | h2
      · simp [h1]
      · simp [h2]
    have hNewMm0 : newMm.toNat = 0 := by dsimp only [newMm]; rw [hNotActive]; simp [hMm0]
    have hLockLe := hTail.2.1; dsimp only [lp] at hLockLe
    exact UInt64.toNat_inj.mp (Nat.le_zero.mp (by omega))
  · have hSideB : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT) = true := bne_iff_ne.mpr hSide
    have hRawB : decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hRaw)
    rw [hTail.1]; dsimp only [newMm]; rw [hSideB, hRawB, Bool.true_and, Bool.true_and]
    unfold marginWithFloorActiveNat
    simp only [hSide, ne_eq, not_false_eq_true, hRaw, and_self, ↓reduceIte]
    rw [← hEffPos hSide hRaw, ← hEqM1 MktOff.markPrice (by decide), ← hEqM1 MktOff.mmBps (by decide),
        ← hEqM1 MktOff.minMm (by decide), ← hMmNat]
    by_cases hlt : newMm0 < s1.readU64 (mData + MktOff.minMm)
    · have hD : decide (newMm0 < s1.readU64 (mData + MktOff.minMm)) = true := decide_eq_true hlt
      have hltN : newMm0.toNat < (s1.readU64 (mData + MktOff.minMm)).toNat := UInt64.lt_iff_toNat_lt.mp hlt
      rw [hD]; simp only [↓reduceIte]; omega
    · have hD : decide (newMm0 < s1.readU64 (mData + MktOff.minMm)) = false := decide_eq_false hlt
      have hgeN : (s1.readU64 (mData + MktOff.minMm)).toNat ≤ newMm0.toNat := Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      rw [hD]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! #### Kernel 7c & 7d: Factored `creditLegRaw` & `debitLegRaw` (Refactor #2) -/

/-- Exact write footprint shared by `Program.creditLegRaw` and `Program.debitLegRaw`:
    `mData.activeLegs` + `SyncLegFootprint fData slotIdx` (which includes `legPtrAt fData slotIdx`
    and `fData.{capital, totalMm, totalIm, totalLockedMm}`). -/
def LegRawFootprint (mData fData slotIdx : Ptr) : UInt64 → Prop :=
  fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ SyncLegFootprint fData slotIdx x

/-- **Factored Leg Credit Spec (`kernel_creditLegRaw_spec` — Refactor #2)**:
    Single reusable spec for `Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot`
    shared by `tradeCore` (`mode = 0`, `mode = 2/3`) AND `handleLiquidate` (`Op 12`, `mode = 1`). -/
theorem kernel_creditLegRaw_spec (mData fData slotIdx : UInt64) (targetSide : UInt8)
    (rawAdd curSlot : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 40)
    (hok : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    let curSide := s.readU8 (lp + LegOff.side)
    memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx)) ∧
    StackStep s s' 40 ∧
    (s'.readU64 (lp + LegOff.rawBasis)).toNat = (s.readU64 (lp + LegOff.rawBasis)).toNat + rawAdd.toNat ∧
    s'.readU8 (lp + LegOff.side) = (if curSide == SIDE_FLAT then targetSide else curSide) ∧
    s'.readU64 (lp + LegOff.entryK) =
      (if curSide == SIDE_FLAT then
        s.readU64 (mData + if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort)
       else s.readU64 (lp + LegOff.entryK)) ∧
    (s'.readU64 (mData + MktOff.activeLegs)).toNat =
      (s.readU64 (mData + MktOff.activeLegs)).toNat + (if curSide == SIDE_FLAT then 1 else 0) ∧
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    (s'.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → 0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat →
      (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
      (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (lp + LegOff.cachedIm)).toNat) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.creditLegRaw at hok
  have hok := bind_loadU8_ok hok
  -- Phase 1: optional flat-leg initialization (`side`, `entryK`, `activeLegs += 1`)
  let kOff := if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort
  have hKOffFit : kOff.toNat + 8 ≤ MktOff.size.toNat := by
    dsimp only [kOff]; split <;> decide
  have hKOffDisjAct : ({ off := kOff, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true := by
    dsimp only [kOff]; split <;> decide
  have hS1 : ∃ s1, memEqOutside s1.mem s.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan lp PflOff.legStride x) ∧
      s1.stackSp = s.stackSp ∧
      s1.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s1.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s1.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s1.readU8 (lp + LegOff.side) = (if s.readU8 (lp + LegOff.side) == SIDE_FLAT then targetSide else s.readU8 (lp + LegOff.side)) ∧
      s1.readU64 (lp + LegOff.entryK) = (if s.readU8 (lp + LegOff.side) == SIDE_FLAT then s.readU64 (mData + kOff) else s.readU64 (lp + LegOff.entryK)) ∧
      (s1.readU64 (mData + MktOff.activeLegs)).toNat = (s.readU64 (mData + MktOff.activeLegs)).toNat + (if s.readU8 (lp + LegOff.side) == SIDE_FLAT then 1 else 0) ∧
      (do Program.addU64At lp LegOff.rawBasis rawAdd; Program.syncLegMargins mData fData slotIdx curSlot) s1 = .ok () s' := by
    by_cases hFl : (s.readU8 (lp + LegOff.side) == SIDE_FLAT) = true
    · have hFl' : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT) = true := hFl
      simp only [hFl', ↓reduceIte] at hok
      simp only [hFl, ↓reduceIte]
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStS, hok⟩
      rw [storeU8_ok_iff] at hStS; subst sa
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hStK, hok⟩
      rw [storeU64_ok_iff] at hStK; subst sc
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hAddA, hRest⟩
      have ⟨hMA, hSpA, hRA⟩ := addU64At_step hm (by decide) hAddA
      have hKValEq : (s.writeU8 (lp + LegOff.side) targetSide).readU64 (mData + kOff) = s.readU64 (mData + kOff) :=
        readU64_eq_of_memEqRange (hNW_M kOff hKOffFit) fun x hx =>
          mem_writeU8_outside s _ x _ fun h1 =>
            not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h1)) (hm.inSpan_sub hKOffFit hx)
      have hActPre : ((s.writeU8 (lp + LegOff.side) targetSide).writeU64 (lp + LegOff.entryK)
            ((s.writeU8 (lp + LegOff.side) targetSide).readU64 (mData + kOff))).readU64 (mData + MktOff.activeLegs) =
          s.readU64 (mData + MktOff.activeLegs) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.activeLegs (by decide)) fun x hx => by
          rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) fun h1 =>
                not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h1)) (hm.inSpan_sub (by decide) hx),
              mem_writeU8_outside s _ x _ fun h1 =>
                not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h1)) (hm.inSpan_sub (by decide) hx)]
      have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o => ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      have hM01 : memEqOutside s1.mem s.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan lp PflOff.legStride x) := fun x hx => by
        rw [hMA x (fun h => hx (Or.inl h)),
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
            mem_writeU8_outside s _ x _ (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h)))]
      have hReadLpA : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
          s1.readU64 (lp + o) = ((s.writeU8 (lp + LegOff.side) targetSide).writeU64 (lp + LegOff.entryK) _).readU64 (lp + o) := fun o hf' =>
        readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
          hMA x (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub hf' hx)) (hm.inSpan_sub (by decide) h))
      refine ⟨s1, hM01, hSpA, ?_, ?_, ?_, ?_, ?_, ?_, hRest⟩
      · change s1.mem (lp + LegOff.active) = s.mem (lp + LegOff.active)
        rw [hMA _ (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) (hIn1 LegOff.active))) (hm.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.active)),
            mem_writeU8_outside s _ _ _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.active))]
      · rw [hReadLpA LegOff.marketId (by decide)]
        exact readU64_eq_of_memEqRange (hNW_L LegOff.marketId (by decide)) fun x hx => by
          rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
              mem_writeU8_outside s _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
      · rw [hReadLpA LegOff.rawBasis (by decide)]
        exact readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx => by
          rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
              mem_writeU8_outside s _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
      · change s1.mem (lp + LegOff.side) = targetSide
        rw [hMA _ (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) (hIn1 LegOff.side))) (hm.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.side))]
        exact mem_writeU8_same s _ targetSide
      · rw [hReadLpA LegOff.entryK (by decide), SvmState.readU64_writeU64_same, hKValEq]
      · change (s1.readU64 (mData + MktOff.activeLegs)).toNat = (s.readU64 (mData + MktOff.activeLegs)).toNat + 1
        rw [hActPre] at hRA; exact hRA
    · have hFlF : (s.readU8 (lp + LegOff.side) == SIDE_FLAT) = false := Bool.eq_false_iff.mpr hFl
      have hFlF' : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT) = false := hFlF
      simp only [hFlF', Bool.false_eq_true, ↓reduceIte] at hok
      simp only [hFlF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s, memEqOutside_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, by omega, hok⟩
  rcases hS1 with ⟨s1, hM01, hSp01, hAct1, hMid1, hRaw1, hSide1, hEK1, hActLegs1, hRest⟩
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s2, hAddRaw, hSync⟩
  -- Phase 2: `addU64At lp LegOff.rawBasis rawAdd`
  have ⟨hM12, hSp12, hRaw2⟩ := addU64At_step hLpV (by decide) hAddRaw
  rw [hRaw1] at hRaw2
  have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o => ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  have hAct2 : s2.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) :=
    (hM12 _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.active))).trans hAct1
  have hSide2 : s2.readU8 (lp + LegOff.side) = (if s.readU8 (lp + LegOff.side) == SIDE_FLAT then targetSide else s.readU8 (lp + LegOff.side)) :=
    (hM12 _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.side))).trans hSide1
  have hMid2 : s2.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) :=
    (readU64_eq_of_memEqRange (hNW_L LegOff.marketId (by decide)) fun x hx =>
      hM12 x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)).trans hMid1
  have hEK2 : s2.readU64 (lp + LegOff.entryK) = (if s.readU8 (lp + LegOff.side) == SIDE_FLAT then s.readU64 (mData + kOff) else s.readU64 (lp + LegOff.entryK)) :=
    (readU64_eq_of_memEqRange (hNW_L LegOff.entryK (by decide)) fun x hx =>
      hM12 x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)).trans hEK1
  have hActLegs2 : (s2.readU64 (mData + MktOff.activeLegs)).toNat =
      (s.readU64 (mData + MktOff.activeLegs)).toNat + (if s.readU8 (lp + LegOff.side) == SIDE_FLAT then 1 else 0) := by
    rw [readU64_eq_of_memEqRange (hNW_M MktOff.activeLegs (by decide)) fun x hx =>
          hM12 x (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h)) (hm.inSpan_sub (by decide) hx))]
    exact hActLegs1
  have hM02 : memEqOutside s2.mem s.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan lp PflOff.legStride x) := fun x hx => by
    rw [hM12 x (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))), hM01 x hx]
  have hCap2 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.headerSize.toNat → s2.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
    readU64_eq_of_memEqRange (hNW_F o (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)) fun x hx =>
      hM02 x (by rintro (h | h)
                 · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx) (hm.inSpan_sub (by decide) h)
                 · exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub hf' hx))
  have hMin2 : s2.readU64 (mData + MktOff.minMm) = s.readU64 (mData + MktOff.minMm) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.minMm (by decide)) fun x hx =>
      hM02 x (by rintro (h | h)
                 · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                 · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx))
  -- Phase 3: `syncLegMargins mData fData slotIdx curSlot`
  have hSp2 : StackRoom s2 40 := by unfold StackRoom at hSp ⊢; rw [hSp12, hSp01]; exact hSp
  have ⟨hMSy, hStSy, hCapSy⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot s2 s' hf hIdx hSp2 hSync
  have ⟨hAct3, hSide3, hMid3, hRaw3, hEK3⟩ := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot s2 s' hf hIdx hSp2 hSync
  have hMarg3 := kernel_syncLegMargins_active_margin_spec mData fData slotIdx curSlot s2 s' hm hf hIdx hSp2 hSync
  have hActLegs3 : s'.readU64 (mData + MktOff.activeLegs) = s2.readU64 (mData + MktOff.activeLegs) :=
    hm.memEqOutside_readU64 (by decide) hMSy fun x hx hr => by
      rcases hr with h | h | h | h | h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx)
  refine ⟨fun x hx => by
      rw [hMSy x (fun h => hx (h.elim Or.inl (fun hs => Or.inr (Or.inr hs)))),
          hM02 x (fun h => hx (Or.inr (h.elim Or.inl (fun hl => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl))))))))],
    by unfold StackStep at hStSy ⊢; rw [hSp12, hSp01] at hStSy; exact hStSy,
    by rw [hRaw3]; exact hRaw2, hSide3.trans hSide2, hEK3.trans hEK2,
    by rw [hActLegs3]; exact hActLegs2, hAct3.trans hAct2, hMid3.trans hMid2,
    by rw [hCap2 PflOff.capital (by decide), hCap2 PflOff.totalLockedMm (by decide)] at hCapSy; exact hCapSy,
    fun hS hR => by
      rw [← hMin2]
      exact hMarg3.1 (by rw [← hSide3]; exact hS) (by rw [← hRaw3]; exact hR)⟩

/-- **Factored Leg Debit Spec (`kernel_debitLegRaw_spec` — Refactor #2)**:
    Single reusable spec for `Program.debitLegRaw mData fData slotIdx rawSub curSlot`
    shared by `bilateralReduceCore`, `tradeCore` (`mode = 2/3`), AND `handleLiquidate` (`Op 12`). -/
theorem kernel_debitLegRaw_spec (mData fData slotIdx rawSub curSlot : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 40)
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    let rRem := s.readU64 (lp + LegOff.rawBasis) - rawSub
    memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx)) ∧
    StackStep s s' 40 ∧
    s'.readU64 (lp + LegOff.rawBasis) = rRem ∧
    s'.readU8 (lp + LegOff.side) = (if rRem == 0 then SIDE_FLAT else s.readU8 (lp + LegOff.side)) ∧
    s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) ∧
    (s'.readU64 (mData + MktOff.activeLegs)).toNat + (if rRem == 0 then 1 else 0) =
      (s.readU64 (mData + MktOff.activeLegs)).toNat ∧
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    (s'.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → 0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat →
      (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
      (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (lp + LegOff.cachedIm)).toNat) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o => ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  unfold Program.debitLegRaw at hok
  have hok := bind_loadU64_ok hok
  let rRem := s.readU64 (lp + LegOff.rawBasis) - rawSub
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hStR, hok⟩
  rw [storeU64_ok_iff] at hStR; subst s1
  rcases do_if2_jp_ok hok with ⟨s2, hFlat, hSync⟩
  have hS2 : memEqOutside s2.mem s.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan lp PflOff.legStride x) ∧
      s2.stackSp = s.stackSp ∧
      s2.readU64 (lp + LegOff.rawBasis) = rRem ∧
      s2.readU8 (lp + LegOff.side) = (if rRem == 0 then SIDE_FLAT else s.readU8 (lp + LegOff.side)) ∧
      s2.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) ∧
      s2.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s2.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      (s2.readU64 (mData + MktOff.activeLegs)).toNat + (if rRem == 0 then 1 else 0) =
        (s.readU64 (mData + MktOff.activeLegs)).toNat := by
    by_cases hz : (rRem == 0) = true
    · have hz' : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub == 0) = true := hz
      simp only [hz', ↓reduceIte] at hFlat
      simp only [hz, ↓reduceIte]
      rw [bind_ok_iff] at hFlat; rcases hFlat with ⟨_, sa, hStS, hSubA⟩
      rw [storeU8_ok_iff] at hStS; subst sa
      have ⟨hMA, hSpA, hRA⟩ := subU64At_step hm (by decide) hSubA
      have hActPre : ((s.writeU64 (lp + LegOff.rawBasis) rRem).writeU8 (lp + LegOff.side) SIDE_FLAT).readU64 (mData + MktOff.activeLegs) =
          s.readU64 (mData + MktOff.activeLegs) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.activeLegs (by decide)) fun x hx => by
          rw [mem_writeU8_outside _ _ x _ fun h1 =>
                not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h1)) (hm.inSpan_sub (by decide) hx),
              mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) fun h1 =>
                not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h1)) (hm.inSpan_sub (by decide) hx)]
      have hReadLpA : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
          s2.readU64 (lp + o) = ((s.writeU64 (lp + LegOff.rawBasis) rRem).writeU8 (lp + LegOff.side) SIDE_FLAT).readU64 (lp + o) := fun o hf' =>
        readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
          hMA x (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub hf' hx)) (hm.inSpan_sub (by decide) h))
      refine ⟨fun x hx => by
          rw [hMA x (fun h => hx (Or.inl h)),
              mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
              mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h)))],
        hSpA, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hReadLpA LegOff.rawBasis (by decide)]
        exact (readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
          mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)).trans (SvmState.readU64_writeU64_same _ _ _)
      · change s2.mem (lp + LegOff.side) = SIDE_FLAT
        rw [hMA _ (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) (hIn1 LegOff.side))) (hm.inSpan_sub (by decide) h))]
        exact mem_writeU8_same _ _ SIDE_FLAT
      · rw [hReadLpA LegOff.entryK (by decide)]
        exact readU64_eq_of_memEqRange (hNW_L LegOff.entryK (by decide)) fun x hx => by
          rw [mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
              mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
      · change s2.mem (lp + LegOff.active) = s.mem (lp + LegOff.active)
        rw [hMA _ (fun h => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) (hIn1 LegOff.active))) (hm.inSpan_sub (by decide) h)),
            mem_writeU8_outside _ _ _ _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.active)),
            mem_writeU64_outside_span s _ _ _ (hNW_L LegOff.rawBasis (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.active))]
      · rw [hReadLpA LegOff.marketId (by decide)]
        exact readU64_eq_of_memEqRange (hNW_L LegOff.marketId (by decide)) fun x hx => by
          rw [mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
              mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
      · rw [hActPre] at hRA; exact hRA
    · have hzF : (rRem == 0) = false := Bool.eq_false_iff.mpr hz
      have hzF' : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub == 0) = false := hzF
      simp only [hzF', Bool.false_eq_true, ↓reduceIte] at hFlat
      simp only [hzF, Bool.false_eq_true, ↓reduceIte]
      rw [pure_ok_iff] at hFlat; rcases hFlat with ⟨_, hs2⟩; subst s2
      refine ⟨fun x hx => mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) (fun h => hx (Or.inr (hLpV.inSpan_sub (by decide) h))),
        rfl, SvmState.readU64_writeU64_same _ _ _,
        mem_writeU64_outside_span s _ _ _ (hNW_L LegOff.rawBasis (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.side)),
        readU64_eq_of_memEqRange (hNW_L LegOff.entryK (by decide)) fun x hx =>
          mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
        mem_writeU64_outside_span s _ _ _ (hNW_L LegOff.rawBasis (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.active)),
        readU64_eq_of_memEqRange (hNW_L LegOff.marketId (by decide)) fun x hx =>
          mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx), ?_⟩
      rw [readU64_eq_of_memEqRange (hNW_M MktOff.activeLegs (by decide)) fun x hx =>
            mem_writeU64_outside_span s _ x _ (hNW_L LegOff.rawBasis (by decide)) fun h =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h)) (hm.inSpan_sub (by decide) hx)]
      omega
  rcases hS2 with ⟨hM02, hSp02, hRaw2, hSide2, hEK2, hAct2, hMid2, hActLegs2⟩
  have hCap2 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.headerSize.toNat → s2.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
    readU64_eq_of_memEqRange (hNW_F o (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)) fun x hx =>
      hM02 x (by rintro (h | h)
                 · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx) (hm.inSpan_sub (by decide) h)
                 · exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub hf' hx))
  have hMin2 : s2.readU64 (mData + MktOff.minMm) = s.readU64 (mData + MktOff.minMm) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.minMm (by decide)) fun x hx =>
      hM02 x (by rintro (h | h)
                 · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                 · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx))
  have hSp2 : StackRoom s2 40 := by unfold StackRoom at hSp ⊢; rw [hSp02]; exact hSp
  have ⟨hMSy, hStSy, hCapSy⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot s2 s' hf hIdx hSp2 hSync
  have ⟨hAct3, hSide3, hMid3, hRaw3, hEK3⟩ := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot s2 s' hf hIdx hSp2 hSync
  have hMarg3 := kernel_syncLegMargins_active_margin_spec mData fData slotIdx curSlot s2 s' hm hf hIdx hSp2 hSync
  have hActLegs3 : s'.readU64 (mData + MktOff.activeLegs) = s2.readU64 (mData + MktOff.activeLegs) :=
    hm.memEqOutside_readU64 (by decide) hMSy fun x hx hr => by
      rcases hr with h | h | h | h | h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx)
  refine ⟨fun x hx => by
      rw [hMSy x (fun h => hx (h.elim Or.inl (fun hs => Or.inr (Or.inr hs)))),
          hM02 x (fun h => hx (Or.inr (h.elim Or.inl (fun hl => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl))))))))],
    by unfold StackStep at hStSy ⊢; rw [hSp02] at hStSy; exact hStSy,
    hRaw3.trans hRaw2, hSide3.trans hSide2, hEK3.trans hEK2,
    by rw [hActLegs3]; exact hActLegs2, hAct3.trans hAct2, hMid3.trans hMid2,
    by rw [hCap2 PflOff.capital (by decide), hCap2 PflOff.totalLockedMm (by decide)] at hCapSy; exact hCapSy,
    fun hS hR => by
      rw [← hMin2]
      exact hMarg3.1 (by rw [← hSide3]; exact hS) (by rw [← hRaw3]; exact hR)⟩

def FreeLegFootprint (fData slotIdx : Ptr) : UInt64 → Prop :=
  fun x => inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x

theorem kernel_freeLegIfEmpty_spec (fData slotIdx : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    memEqOutside s'.mem s.mem (FreeLegFootprint fData slotIdx) ∧ s'.stackSp = s.stackSp ∧
    s'.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
    s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hFrame : memEqOutside s'.mem s.mem (FreeLegFootprint fData slotIdx) →
      s'.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
      s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := fun hM =>
    ⟨readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
      hM x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx)),
     readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
      hM x (fun h => not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx))⟩
  unfold Program.freeLegIfEmpty at hok
  have hok := bind_loadU8_ok hok
  by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
  · simp only [hAct, ↓reduceIte] at hok
    have hok := bind_loadU8_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    by_cases hEmp : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
    · simp only [hEmp, ↓reduceIte] at hok
      have hNWz : (Program.legPtrAt fData slotIdx + 0).toNat + (PflOff.legStride >>> 3).toNat * 8 ≤ 2 ^ 64 := by
        rw [u64_add_0]; have : (PflOff.legStride >>> 3).toNat = 13 := by decide
        have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega
      have hWZero := zeroWordsLoop_writesWithin (Program.legPtrAt fData slotIdx) 0 (PflOff.legStride >>> 3) hNWz (by decide) s () s' hok
      have hSpZero := zeroWordsLoop_stackSp (Program.legPtrAt fData slotIdx) 0 (PflOff.legStride >>> 3) s s' hok
      have hMem : memEqOutside s'.mem s.mem (FreeLegFootprint fData slotIdx) := fun x hx =>
        hWZero x (fun hin => hx (by
          unfold inSpanNat at hin; rw [u64_add_0] at hin
          have : (PflOff.legStride >>> 3).toNat = 13 := by decide
          have : PflOff.legStride.toNat = 104 := rfl
          unfold FreeLegFootprint; unfold inSpan; omega))
      exact ⟨hMem, hSpZero, hFrame hMem⟩
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl⟩
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl⟩

/-- `Program.freeLegIfEmpty` either leaves `s' = s`, OR zeroes an already-flat (`side = SIDE_FLAT`,
    `rawBasis = 0`) leg slot so `s'.readU8 (lp + LegOff.active) = 0`. -/
theorem kernel_freeLegIfEmpty_state (fData slotIdx : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    s' = s ∨ (s.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      s.readU64 (lp + LegOff.rawBasis) = 0 ∧
      s'.readU8 (lp + LegOff.active) = 0) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.freeLegIfEmpty at hok
  have hok := bind_loadU8_ok hok
  by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
  · simp only [hAct, ↓reduceIte] at hok
    have hok := bind_loadU8_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    by_cases hEmp : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
    · simp only [hEmp, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
      right; refine ⟨hEmp.1.1.1, hEmp.1.1.2, ?_⟩
      unfold Program.zeroWordsLoop at hok
      split at hok
      · rename_i h0; exact absurd h0 (by decide)
      · rw [bind_ok_iff] at hok; rcases hok with ⟨_, s0, hSt0, hRest⟩
        rw [storeU64_ok_iff] at hSt0; subst s0
        have hNWrest : (lp + (0 + 8)).toNat + ((PflOff.legStride >>> 3) - 1).toNat * 8 ≤ 2 ^ 64 := by
          have h2 : ((PflOff.legStride >>> 3) - 1 : UInt64).toNat = 12 := by decide
          have h3 : (lp + 8).toNat = lp.toNat + 8 := (hLpV.off_noWrap (off := 8) (w := 8) (by decide) (by decide)).1
          have hL2 : lp.toNat + PflOff.legStride.toNat < 2 ^ 64 := hLpV.2
          have : PflOff.legStride.toNat = 104 := rfl; rw [show (0 + 8 : UInt64) = 8 from rfl, h3, h2]; omega
        have hOutRest := zeroWordsLoop_writesWithin lp (0 + 8) ((PflOff.legStride >>> 3) - 1) hNWrest (by decide) _ () s' hRest
        have hNotIn : ¬ inSpanNat (lp + (0 + 8)) (((PflOff.legStride >>> 3) - 1).toNat * 8) (lp + LegOff.active) := by
          unfold inSpanNat
          have h3 : (lp + 8).toNat = lp.toNat + 8 := (hLpV.off_noWrap (off := 8) (w := 8) (by decide) (by decide)).1
          have hAct0 : lp + LegOff.active = lp := by change lp + 0 = lp; exact u64_add_0 lp
          rw [show (0 + 8 : UInt64) = 8 from rfl, h3, hAct0]; omega
        have hEq1 : s'.readU8 (lp + LegOff.active) = (s.writeU64 (lp + 0) 0).readU8 (lp + LegOff.active) :=
          hOutRest (lp + LegOff.active) hNotIn
        rw [hEq1]
        change (s.writeU64 (lp + 0) 0).mem (lp + 0) = 0
        unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
        simp
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      exact Or.inl rfl
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact Or.inl rfl

/-! #### Kernel 8: `settleAndRefreshLeg` (Unified P1 + P4 + 5-Bucket + Buffer Charge + Fronting + Other-7-Legs Frozen) -/

def SettleRefreshFootprint (dData mData fData slotIdx : Ptr) (allowBankrupt : Bool := true) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (mData + MktOff.cumFronted) 8 x ∨
    inSpan (mData + MktOff.cumRepaid) 8 x ∨
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    (allowBankrupt = true ∧
      (inSpan (dData + DexOff.totalBuffer) 8 x ∨
       inSpan (mData + MktOff.buffer) 8 x ∨
       inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨
       inSpan (mData + MktOff.status) 1 x)) ∨
    SyncLegFootprint fData slotIdx x

theorem SettleRefreshFootprint.weaken_true {dData mData fData slotIdx x : Ptr} {ab : Bool}
    (h : SettleRefreshFootprint dData mData fData slotIdx ab x) :
    SettleRefreshFootprint dData mData fData slotIdx true x := by
  rcases h with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))

theorem kernel_settleAndRefreshLeg_spec (dData mData fData slotIdx curSlot sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let totLock1 := (s.readU64 (fData + PflOff.totalLockedMm)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let freeCap2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let totLock2 := (s'.readU64 (fData + PflOff.totalLockedMm)).toNat
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dB1 := (s.readU64 (dData + DexOff.totalBuffer)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let dB2 := (s'.readU64 (dData + DexOff.totalBuffer)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mB1 := (s.readU64 (mData + MktOff.buffer)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let mB2 := (s'.readU64 (mData + MktOff.buffer)).toNat
    let bufCharge := min sf.toNat mB1
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0
    memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) ∧
    StackStep s s' 56 ∧
    -- Exact 5-bucket conservation (`Δ(C + I + R + B) = 0`, `F` untouched) & insurance/counter laws
    dC2 + dI2 + dR2 + dB2 = dC1 + dI1 + dR1 + dB1 ∧
    (mI2 + mF2 = mI1 + mF1 ∧ dI2 + mF2 = dI1 + mF1 ∧
      (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
      (mI1 ≤ mI2 ∨
        mF2 * BPS_DEN.toNat ≤ (mI2 + mF2) * (s.readU16 (mData + MktOff.maxFrontBps)).toNat) ∧
      (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
      (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s')) ∧
    -- P1 firewall bound (`freeCap` disappears from shortfall; other legs' `lockedMm` untouched!)
    sf.toNat ≤ loss - posPnl1 - legLock1 ∧
    (freeCap1 + totLock1) - (freeCap1 + legLock1) ≤ freeCap2 + totLock2 ∧
    -- Bad-debt buffer charge & immediate buffer-death wind-down law
    mB2 + bufCharge = mB1 ∧ dB2 + bufCharge = dB1 ∧
    (sf ≠ 0 → allowBankrupt = true) ∧
    (allowBankrupt = false → sf = 0) ∧
    (s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∨
      (sf ≠ 0 ∧ s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧ mB2 = 0 ∧
       s'.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)) ∧
    (sf ≠ 0 → s.readU8 (mData + MktOff.status) = STATUS_ACTIVE → mB2 = 0 →
      s'.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) ∧
    -- P4 pure-Nat value conservation: ∃ gain haircut, haircut + P⁺₂ + R₁ + F₂ + loss + bufCharge = P⁺₁ + R₂ + F₁ + gain + sf
    (∃ gain haircut : Nat,
      gain ≤ (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ entryK.toNat < kSide.toNat
        then mulDivSatNat rawB.toNat (kSide.toNat - entryK.toNat) (POS_SCALE * K_SCALE).toNat else 0) ∧
      haircut + mP2 + mR1 + mF2 + loss + bufCharge = mP1 + mR2 + mF1 + gain + sf.toNat) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  -- Phase 2 helper (from after the `if side != SIDE_FLAT && rawB > 0` block through `realizeWinnerPnl`, `storeU64 posPnl`, `syncLegMargins`, `return sf`)
  have hPhase2 : ∀ (s1 : SvmState) (posPnl1' sf1 : UInt64) (gain loss1 : Nat),
      StackRoom s1 48 →
      memEqOutside s1.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) →
      StackStep s s1 8 →
      (s1.readU64 (dData + DexOff.totalCapital)).toNat + (s1.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s1.readU64 (dData + DexOff.totalResidual)).toNat + (s1.readU64 (dData + DexOff.totalBuffer)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat →
      (s1.readU64 (mData + MktOff.insurance)).toNat + (s1.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat →
      (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat →
      (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s1.readU64 (mData + MktOff.insurance)).toNat →
      (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s1) →
      (SvmMktPotMutex mData s → SvmMktPotMutex mData s1) →
      (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s1) →
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (s1.readU64 (fData + PflOff.capital)).toNat + (s1.readU64 (fData + PflOff.totalLockedMm)).toNat →
      (s1.readU64 (mData + MktOff.buffer)).toNat + min sf1.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (mData + MktOff.buffer)).toNat →
      (s1.readU64 (dData + DexOff.totalBuffer)).toNat + min sf1.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (dData + DexOff.totalBuffer)).toNat →
      (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
        (s1.readU64 (mData + MktOff.insFronted)).toNat + loss1 + min sf1.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s1.readU64 (mData + MktOff.realizedPool)).toNat +
        (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf1.toNat →
      sf1.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat →
      (sf1 ≠ 0 → allowBankrupt = true) →
      (allowBankrupt = false → sf1 = 0) →
      (s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∨
        (sf1 ≠ 0 ∧ s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
         (s1.readU64 (mData + MktOff.buffer)).toNat = 0 ∧
         s1.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)) →
      (sf1 ≠ 0 → s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
        (s1.readU64 (mData + MktOff.buffer)).toNat = 0 →
        s1.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) →
      (do
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnl1'
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) s1 = .ok sf s' →
      memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) ∧
      StackStep s s' 56 ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
       ((s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∨
         (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
           ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat) *
             (s.readU16 (mData + MktOff.maxFrontBps)).toNat) ∧
       (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
       (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s')) ∧
      sf.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (mData + MktOff.buffer)).toNat + min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (mData + MktOff.buffer)).toNat ∧
      (s'.readU64 (dData + DexOff.totalBuffer)).toNat + min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (sf ≠ 0 → allowBankrupt = true) ∧
      (allowBankrupt = false → sf = 0) ∧
      (s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∨
        (sf ≠ 0 ∧ s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
         (s'.readU64 (mData + MktOff.buffer)).toNat = 0 ∧
         s'.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)) ∧
      (sf ≠ 0 → s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
        (s'.readU64 (mData + MktOff.buffer)).toNat = 0 →
        s'.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) ∧
      (∃ haircut : Nat,
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
          (s'.readU64 (mData + MktOff.insFronted)).toNat + loss1 + min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat +
          (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf.toNat) := by
    intro s1 posPnl1' sf1 gain loss1 hSp1 hM1 hSt1 h5b1 hNav1 hDNav1 hMI1 hFr1 hPm1 hFC1 hFw1 hMB1 hDB1 hP4_1 hSf1 hLat1 hAb1 hStDisj1 hStDeath1 hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp2, s2, hReal, hTail⟩
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hStPp, hTail⟩
    rw [storeU64_ok_iff] at hStPp; subst s3
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s4, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    have hR := kernel_realizeWinnerPnl_spec dData mData fData posPnl1' pp2 s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    rcases hR with ⟨hM2, hSt2, _, hFC2ge, _, h3b2, hNav2, hDNav2, _, hP4_2, _, hFr2, hInsCap2, hPm2, hFC2⟩
    have hSp2 : StackRoom (s2.writeU64 (lp + LegOff.posPnl) pp2) 40 := hSt2.room_after (need := 40) hSp1
    have ⟨hM4, hSt4, hCapSync⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot _ s4 hf hIdx hSp2 hSync
    have hEqD4 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s4.readU64 (dData + o) = s2.readU64 (dData + o) := fun o hf' => by
      rw [hd.memEqOutside_readU64 hf' hM4 (fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
            · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
            · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
            · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx h) (hd.inSpan_sub hf' hx)),
          readU64_eq_of_memEqRange (hNW_D o hf') fun x hx =>
            mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hd.inSpan_sub hf' hx)]
    have hEqM4 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s4.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' => by
      rw [hm.memEqOutside_readU64 hf' hM4 (fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub hf' hx)),
          readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
            mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub hf' hx)]
    have hEqMax4 : s4.readU16 (mData + MktOff.maxFrontBps) = s2.readU16 (mData + MktOff.maxFrontBps) := by
      rw [hm.memEqOutside_readU16 (by decide) hM4 (fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx)),
          DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
            (fun x hx => mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) hx)
            (fun x hx hxL => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hx))]
    have hEqSt4 : s4.readU8 (mData + MktOff.status) = s2.readU8 (mData + MktOff.status) := by
      rw [hm.memEqOutside_readU8 (by decide) hM4 (fun hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hInSt))]
      unfold SvmState.readU8
      exact mem_writeU64_outside_span s2 _ _ _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
        not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hInSt)
    have hRealNotB : s2.readU64 (mData + MktOff.buffer) = s1.readU64 (mData + MktOff.buffer) ∧
        s2.readU64 (dData + DexOff.totalBuffer) = s1.readU64 (dData + DexOff.totalBuffer) ∧
        s2.readU8 (mData + MktOff.status) = s1.readU8 (mData + MktOff.status) :=
      ⟨hm.memEqOutside_readU64 (by decide) hM2 fun x hx hr => by
         rcases hr with h | h | h | h | h | h | h | h | h
         · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
         · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
         · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
         · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h,
       hd.memEqOutside_readU64 (by decide) hM2 fun x hx hr => by
         rcases hr with h | h | h | h | h | h | h | h | h
         · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
         · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
         · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
         · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
         · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
         · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
         · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
         · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
         · exact spanValid_disj_other_acct hd hf (by decide) (by decide) hDF hx h,
       hm.memEqOutside_readU8 (by decide) hM2 fun hr => by
         rcases hr with h | h | h | h | h | h | h | h | h
         · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
         · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
         · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
         · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
         · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h⟩
    have hLock21 : s2.readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) :=
      hf.memEqOutside_readU64 (by decide) hM2 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
    have hCap3 : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
    have hLock3 : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
    rw [hCap3, hLock3, hLock21] at hCapSync
    have hMOut4 : memEqOutside s4.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) := fun x hx => by
      have hNotSync : ¬ SyncLegFootprint fData slotIdx x :=
        fun hr => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))))))
      have hNotPosPnl : ¬ inSpan (lp + LegOff.posPnl) 8 x :=
        fun hin => hNotSync (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hin)))))
      have hNotReal : ¬ MemStackOr (RealizeWinnerFootprint dData mData fData) x := by
        intro h
        rcases h with h | hr
        · exact hx (Or.inl h)
        · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
          · exact hx (Or.inr (Or.inl hr))
          · exact hx (Or.inr (Or.inr (Or.inl hr)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl hr))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))))))
          · exact hNotSync (Or.inl hr)
      rw [hM4 x (fun h => h.elim (fun hs => hx (Or.inl hs)) hNotSync),
          mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) hNotPosPnl,
          hM2 x hNotReal, hM1 x hx]
    have hMax10 : s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
      hm.memEqOutside_readU16 (by decide) hM1 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · rcases h with h | h | h | h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · rcases h with h | h | h | h | h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx)
    have hInsCap2' :
        (s1.readU64 (mData + MktOff.insurance)).toNat ≤ (s4.readU64 (mData + MktOff.insurance)).toNat ∨
        (s4.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
          ((s4.readU64 (mData + MktOff.insurance)).toNat + (s4.readU64 (mData + MktOff.insFronted)).toNat) *
            (s.readU16 (mData + MktOff.maxFrontBps)).toNat := by
      rw [hEqM4 MktOff.insurance (by decide), hEqM4 MktOff.insFronted (by decide), ← hMax10]
      exact hInsCap2
    have ⟨hNav4, hInsCap4⟩ := mktInsStepLaw_settle_trans hNav1
      (by rw [hEqM4 MktOff.insurance (by decide), hEqM4 MktOff.insFronted (by decide)]; exact hNav2)
      (Or.inl hMI1) hInsCap2'
    have hDNav4 : (s4.readU64 (dData + DexOff.totalInsurance)).toNat + (s4.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by
      rw [hEqD4 DexOff.totalInsurance (by decide), hEqM4 MktOff.insFronted (by decide)]; omega
    have hFr4 : SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s4 := fun hFr =>
      svmMktMaxFrontValid_of_fields_eq hEqMax4 (hEqM4 MktOff.insFronted (by decide)) (hFr2 (hFr1 hFr))
    have hPm4 : SvmMktPotMutex mData s → SvmMktPotMutex mData s4 := fun hPm =>
      svmMktPotMutex_of_fields_eq (hEqM4 MktOff.realizedPool (by decide)) (hEqM4 MktOff.insFronted (by decide)) (hPm2 (hPm1 hPm))
    have hFC4 : SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s4 := fun hFC =>
      svmMktFrontCounterInv_of_fields_eq hEqSt4 (hEqM4 MktOff.insFronted (by decide))
        (hEqM4 MktOff.cumRepaid (by decide)) (hEqM4 MktOff.cumFronted (by decide)) (hFC2 (hFC1 hFC))
    have hMB4 : s4.readU64 (mData + MktOff.buffer) = s1.readU64 (mData + MktOff.buffer) :=
      (hEqM4 MktOff.buffer (by decide)).trans hRealNotB.1
    have hDB4 : s4.readU64 (dData + DexOff.totalBuffer) = s1.readU64 (dData + DexOff.totalBuffer) :=
      (hEqD4 DexOff.totalBuffer (by decide)).trans hRealNotB.2.1
    have hSt41 : s4.readU8 (mData + MktOff.status) = s1.readU8 (mData + MktOff.status) :=
      hEqSt4.trans hRealNotB.2.2
    refine ⟨hMOut4, (hSt1.trans hSt2).trans hSt4,
      by rw [hEqD4 DexOff.totalCapital (by decide), hEqD4 DexOff.totalInsurance (by decide),
             hEqD4 DexOff.totalResidual (by decide), hDB4]; omega,
      ⟨hNav4, hDNav4, hFr4, hInsCap4, hPm4, hFC4⟩,
      hSf1, by omega,
      by rw [hMB4]; exact hMB1, by rw [hDB4]; exact hDB1,
      hLat1, hAb1,
      by rw [hSt41, hMB4]; exact hStDisj1,
      fun hne hAct hB0 => by rw [hSt41]; exact hStDeath1 hne hAct (by rw [← hMB4]; exact hB0),
      ⟨(posPnl1'.toNat - pp2.toNat) - ((s2.readU64 (fData + PflOff.capital)).toNat - (s1.readU64 (fData + PflOff.capital)).toNat), ?_⟩⟩
    rw [hEqM4 MktOff.totalPosPnl (by decide), hEqM4 MktOff.realizedPool (by decide), hEqM4 MktOff.insFronted (by decide)]; omega
  -- Main dispatch on `side != SIDE_FLAT && rawB > 0`
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  -- Abstract the `storeU64 lp entryK kSide >> phase2` continuation
  have hAfterEK : ∀ (kSide : UInt64) (sMid : SvmState) (posPnl1' sf1 : UInt64) (gain loss1 : Nat),
      StackRoom sMid 48 →
      memEqOutside sMid.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) →
      StackStep s sMid 8 →
      (sMid.readU64 (dData + DexOff.totalCapital)).toNat + (sMid.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sMid.readU64 (dData + DexOff.totalResidual)).toNat + (sMid.readU64 (dData + DexOff.totalBuffer)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat →
      (sMid.readU64 (mData + MktOff.insurance)).toNat + (sMid.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat →
      (sMid.readU64 (dData + DexOff.totalInsurance)).toNat + (sMid.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat →
      (s.readU64 (mData + MktOff.insurance)).toNat ≤ (sMid.readU64 (mData + MktOff.insurance)).toNat →
      (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData sMid) →
      (SvmMktPotMutex mData s → SvmMktPotMutex mData sMid) →
      (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData sMid) →
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat →
      (sMid.readU64 (mData + MktOff.buffer)).toNat + min sf1.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (mData + MktOff.buffer)).toNat →
      (sMid.readU64 (dData + DexOff.totalBuffer)).toNat + min sf1.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (dData + DexOff.totalBuffer)).toNat →
      (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
        (sMid.readU64 (mData + MktOff.insFronted)).toNat + loss1 + min sf1.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (sMid.readU64 (mData + MktOff.realizedPool)).toNat +
        (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf1.toNat →
      sf1.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat →
      (sf1 ≠ 0 → allowBankrupt = true) →
      (allowBankrupt = false → sf1 = 0) →
      (sMid.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∨
        (sf1 ≠ 0 ∧ s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
         (sMid.readU64 (mData + MktOff.buffer)).toNat = 0 ∧
         sMid.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)) →
      (sf1 ≠ 0 → s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
        (sMid.readU64 (mData + MktOff.buffer)).toNat = 0 →
        sMid.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) →
      (do
        storeU64 lp LegOff.entryK kSide
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnl1'
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) sMid = .ok sf s' →
      memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) ∧
      StackStep s s' 56 ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
       ((s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∨
         (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
           ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat) *
             (s.readU16 (mData + MktOff.maxFrontBps)).toNat) ∧
       (SvmMktPotMutex mData s → SvmMktPotMutex mData s') ∧
       (SvmMktFrontCounterInv mData s → SvmMktFrontCounterInv mData s')) ∧
      sf.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (mData + MktOff.buffer)).toNat + min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (mData + MktOff.buffer)).toNat ∧
      (s'.readU64 (dData + DexOff.totalBuffer)).toNat + min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (sf ≠ 0 → allowBankrupt = true) ∧
      (allowBankrupt = false → sf = 0) ∧
      (s'.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) ∨
        (sf ≠ 0 ∧ s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
         (s'.readU64 (mData + MktOff.buffer)).toNat = 0 ∧
         s'.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)) ∧
      (sf ≠ 0 → s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
        (s'.readU64 (mData + MktOff.buffer)).toNat = 0 →
        s'.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) ∧
      (∃ haircut : Nat,
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
          (s'.readU64 (mData + MktOff.insFronted)).toNat + loss1 + min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat +
          (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf.toNat) := by
    intro kSide sMid posPnl1' sf1 gain loss1 hSpM hMM hStM h5bM hNavM hDNavM hMIM hFrM hPmM hFCM hFwM hMBM hDBM hP4M hSfM hLatM hAbM hStDisjM hStDeathM hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sEK, hWek, hTail⟩
    rw [storeU64_ok_iff] at hWek; subst sEK
    have hOutEK : memEqOutside (sMid.writeU64 (lp + LegOff.entryK) kSide).mem sMid.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) :=
      fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hin))))))))))))))))
    have hEqEK_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (dData + o) = sMid.readU64 (dData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hd.inSpan_sub hf' hx)
    have hEqEK_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + o) = sMid.readU64 (mData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub hf' hx)
    have hEqEK_Max : (sMid.writeU64 (lp + LegOff.entryK) kSide).readU16 (mData + MktOff.maxFrontBps) = sMid.readU16 (mData + MktOff.maxFrontBps) :=
      DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
        (fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) hx)
        (fun x hx hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub (by decide) hx))
    have hEqEK_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.headerSize.toNat → (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (fData + o) = sMid.readU64 (fData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_F o (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)) fun x hx =>
        mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub hf' hx)
    have hEqEK_St : (sMid.writeU64 (lp + LegOff.entryK) kSide).readU8 (mData + MktOff.status) = sMid.readU8 (mData + MktOff.status) := by
      unfold SvmState.readU8
      exact mem_writeU64_outside_span sMid _ _ _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub (by decide) hInSt)
    exact hPhase2 (sMid.writeU64 (lp + LegOff.entryK) kSide) posPnl1' sf1 gain loss1
      hSpM (fun x hx => by rw [hOutEK x hx, hMM x hx]) hStM
      (by rw [hEqEK_D DexOff.totalCapital (by decide), hEqEK_D DexOff.totalInsurance (by decide),
              hEqEK_D DexOff.totalResidual (by decide), hEqEK_D DexOff.totalBuffer (by decide)]; exact h5bM)
      (by rw [hEqEK_M MktOff.insurance (by decide), hEqEK_M MktOff.insFronted (by decide)]; exact hNavM)
      (by rw [hEqEK_D DexOff.totalInsurance (by decide), hEqEK_M MktOff.insFronted (by decide)]; exact hDNavM)
      (by rw [hEqEK_M MktOff.insurance (by decide)]; exact hMIM)
      (fun hFr => svmMktMaxFrontValid_of_fields_eq hEqEK_Max (hEqEK_M MktOff.insFronted (by decide)) (hFrM hFr))
      (fun hPm => svmMktPotMutex_of_fields_eq (hEqEK_M MktOff.realizedPool (by decide)) (hEqEK_M MktOff.insFronted (by decide)) (hPmM hPm))
      (fun hFC => svmMktFrontCounterInv_of_fields_eq hEqEK_St (hEqEK_M MktOff.insFronted (by decide))
        (hEqEK_M MktOff.cumRepaid (by decide)) (hEqEK_M MktOff.cumFronted (by decide)) (hFCM hFC))
      (by rw [hEqEK_F PflOff.capital (by decide), hEqEK_F PflOff.totalLockedMm (by decide)]; exact hFwM)
      (by rw [hEqEK_M MktOff.buffer (by decide)]; exact hMBM)
      (by rw [hEqEK_D DexOff.totalBuffer (by decide)]; exact hDBM)
      (by rw [hEqEK_M MktOff.totalPosPnl (by decide), hEqEK_M MktOff.realizedPool (by decide), hEqEK_M MktOff.insFronted (by decide)]; exact hP4M)
      hSfM hLatM hAbM
      (by rw [hEqEK_St, hEqEK_M MktOff.buffer (by decide)]; exact hStDisjM)
      (fun hne hAct hB0 => by rw [hEqEK_St]; exact hStDeathM hne hAct (by rw [← hEqEK_M MktOff.buffer (by decide)]; exact hB0))
      hTail
  by_cases hOpen : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true
  · have hOpenP : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hOpen
      exact ⟨hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2⟩
    simp only [hOpen, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    let kSide := s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))
    let entryK := s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    by_cases hGt : s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)) > s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    · have hGtN : entryK.toNat < kSide.toNat := UInt64.lt_iff_toNat_lt.mp hGt
      simp only [hGt, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok
      rcases hok with ⟨rawGain, sA, hMul, hCred⟩
      rw [bind_ok_iff] at hCred; rcases hCred with ⟨ppA, sB, hCG, hTail⟩
      have ⟨hGainNat, hAccA, hStA⟩ := mulDiv64Sat_spec (s.readU64 (lp + LegOff.rawBasis)) (kSide - entryK) (POS_SCALE * K_SCALE) rawGain s sA (hSp.mono (by omega)) (by decide) hMul
      have ⟨hGainLe, _, hMPB, hSpB, hMB⟩ := creditSatGain_spec mData (s.readU64 (lp + LegOff.posPnl)) rawGain ppA sA sB hm hCG
      have hDiffNat : (kSide - entryK).toNat = kSide.toNat - entryK.toNat := u64_sub_toNat_noWrap (by omega)
      rw [hDiffNat] at hGainNat
      have hAcc0B : memEqOutside sB.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) := fun x hx => by
        rw [hMB x (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin))))))))))), hAccA x (fun hin => hx (Or.inl hin))]
      have hEqD_B : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sB.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' => by
        rw [readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMB x (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx),
            hd.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqF_B : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sB.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' => by
        rw [readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hMB x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx),
            hf.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqM_B : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
          sB.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' hdj => by
        rw [readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMB x (spanValid_field_disj hm hf' (by decide) hdj hx),
            hm.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqMax_B : sB.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
        rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMB
              (fun x hx => spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
            hm.memEqOutside_readU16 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqMP_A : sA.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
      have hEqSt_B : sB.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
        rw [show sB.readU8 (mData + MktOff.status) = sA.readU8 (mData + MktOff.status) from
              hMB _ (spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt),
            hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun h => h)]
      let gainReal := (Program.satAddGain rawGain (s.readU64 (lp + LegOff.posPnl)) (sA.readU64 (mData + MktOff.totalPosPnl))).toNat
      have hSt0B : StackStep s sB 8 := by
        unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA
      have h0N : (0 : UInt64).toNat = 0 := rfl
      have hRes := hAfterEK kSide sB ppA 0 gainReal 0
        (hSt0B.room_after (need := 48) hSp) hAcc0B hSt0B
        (by rw [hEqD_B DexOff.totalCapital (by decide), hEqD_B DexOff.totalInsurance (by decide),
                hEqD_B DexOff.totalResidual (by decide), hEqD_B DexOff.totalBuffer (by decide)])
        (by rw [hEqM_B MktOff.insurance (by decide) (by decide), hEqM_B MktOff.insFronted (by decide) (by decide)])
        (by rw [hEqD_B DexOff.totalInsurance (by decide), hEqM_B MktOff.insFronted (by decide) (by decide)])
        (by rw [hEqM_B MktOff.insurance (by decide) (by decide)]; exact Nat.le_refl _)
        (svmMktMaxFrontValid_of_fields_eq hEqMax_B (hEqM_B MktOff.insFronted (by decide) (by decide)))
        (svmMktPotMutex_of_fields_eq (hEqM_B MktOff.realizedPool (by decide) (by decide)) (hEqM_B MktOff.insFronted (by decide) (by decide)))
        (svmMktFrontCounterInv_of_fields_eq hEqSt_B (hEqM_B MktOff.insFronted (by decide) (by decide))
          (hEqM_B MktOff.cumRepaid (by decide) (by decide)) (hEqM_B MktOff.cumFronted (by decide) (by decide)))
        (by rw [hEqF_B PflOff.capital (by decide), hEqF_B PflOff.totalLockedMm (by decide)]; omega)
        (by rw [hEqM_B MktOff.buffer (by decide) (by decide), h0N, Nat.zero_min]; omega)
        (by rw [hEqD_B DexOff.totalBuffer (by decide), h0N, Nat.zero_min]; omega)
        (by dsimp only [gainReal]; rw [hEqM_B MktOff.realizedPool (by decide) (by decide), hEqM_B MktOff.insFronted (by decide) (by decide), hMPB, hEqMP_A, h0N, Nat.zero_min]; omega)
        (by rw [h0N]; omega)
        (fun h => absurd rfl h) (fun _ => rfl)
        (Or.inl hEqSt_B) (fun h => absurd rfl h) hTail
      rcases hRes with ⟨r1, r2, r3, rFr, r4, r5, rB1, rB2, r6, r7, r8, r9, hc, hP4⟩
      have hLossZero : ¬ (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
          kSide.toNat < entryK.toNat) := by omega
      have hGainCond : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
          entryK.toNat < kSide.toNat := ⟨hOpenP.1, hOpenP.2, hGtN⟩
      have hGainLe' : gainReal ≤ mulDivSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat (kSide.toNat - entryK.toNat) (POS_SCALE * K_SCALE).toNat := by
        rw [← hGainNat]; exact hGainLe
      have hEqLoss0 : (if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
          (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat <
            (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat
          then mulDivCeilSatNat (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat
            ((s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat -
              (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat)
            (POS_SCALE * K_SCALE).toNat else 0) = 0 := by
        change (if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧ kSide.toNat < entryK.toNat then _ else 0) = 0
        simp only [hLossZero, ↓reduceIte]
      have hEqGain : (if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
          (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat <
            (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat
          then mulDivSatNat (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat
            ((s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat -
              (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat)
            (POS_SCALE * K_SCALE).toNat else 0) =
          mulDivSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat (kSide.toNat - entryK.toNat) (POS_SCALE * K_SCALE).toNat := by
        change (if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧ entryK.toNat < kSide.toNat then _ else 0) = _
        split
        · rfl
        · rename_i hnc; exact absurd hGainCond hnc
      dsimp only
      rw [hEqLoss0, hEqGain]
      exact ⟨r1, r2, r3, rFr, r4, r5, rB1, rB2, r6, r7, r8, r9, ⟨gainReal, hc, hGainLe', hP4⟩⟩
    · simp only [hGt, ↓reduceIte] at hok
      by_cases hLt : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) > s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))
      · have hLtN : kSide.toNat < entryK.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        simp only [hLt, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok
        rcases hok with ⟨lossU, sA, hMul, hok2⟩
        rw [bind_ok_iff] at hok2; rcases hok2 with ⟨⟨ppA, sfA⟩, sB, hFire, hAfterFire⟩
        have ⟨hLossNat, hAccA, hStA⟩ := mulDiv64CeilSat_spec (s.readU64 (lp + LegOff.rawBasis)) (entryK - kSide) (POS_SCALE * K_SCALE) lossU s sA (hSp.mono (by omega)) (by decide) hMul
        have hDiffNat : (entryK - kSide).toNat = entryK.toNat - kSide.toNat := u64_sub_toNat_noWrap (by omega)
        rw [hDiffNat] at hLossNat
        have hFireSpec := kernel_settleFirewallLoss_spec dData mData fData lp (s.readU64 (lp + LegOff.posPnl)) lossU ppA sfA allowBankrupt sA sB hd hm hf slotIdx hIdx rfl hDM hDF hMF hFire
        rcases hFireSpec with ⟨hMB, hSpB, _, hDBB, hMBB, _, h5bB, hNavB, hDNavB, hSfB, _, _, _, hFwB, hP4B, _, hLatB, hILeB, hFrB, hPmB, hFCB⟩
        have hAbB : allowBankrupt = false → sfA = 0 := fun hF =>
          Classical.byContradiction fun hne => by have := hLatB hne; rw [hF] at this; exact Bool.noConfusion this
        have hEqA_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sA.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
          hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sA.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
          hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_Max : sA.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
          hm.memEqOutside_readU16 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sA.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
          hf.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_L : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → sA.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' =>
          hLpV.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_St : sA.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) :=
          hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun h => h)
        have hEqB_St : sB.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
          rw [show sB.readU8 (mData + MktOff.status) = sA.readU8 (mData + MktOff.status) from
            hMB _ (by
              rintro (h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩)
              · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
              · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h
              · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInSt h
              · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h)) (hm.inSpan_sub (by decide) hInSt)
              · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
              · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h
              · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h
              · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h), hEqA_St]
        rw [hEqA_D DexOff.totalCapital (by decide), hEqA_D DexOff.totalInsurance (by decide),
            hEqA_D DexOff.totalResidual (by decide), hEqA_D DexOff.totalBuffer (by decide)] at h5bB
        rw [hEqA_D DexOff.totalBuffer (by decide), hEqA_M MktOff.buffer (by decide)] at hDBB
        rw [hEqA_M MktOff.buffer (by decide)] at hMBB hP4B
        rw [hEqA_M MktOff.insurance (by decide), hEqA_M MktOff.insFronted (by decide)] at hNavB
        rw [hEqA_D DexOff.totalInsurance (by decide), hEqA_M MktOff.insFronted (by decide)] at hDNavB
        rw [hEqA_F PflOff.capital (by decide), hEqA_F PflOff.totalLockedMm (by decide), hEqA_L LegOff.lockedMm (by decide)] at hFwB
        rw [hEqA_L LegOff.lockedMm (by decide)] at hSfB
        rw [hEqA_M MktOff.totalPosPnl (by decide), hEqA_M MktOff.realizedPool (by decide), hEqA_M MktOff.insFronted (by decide)] at hP4B
        dsimp only at hAfterFire
        -- Buffer-death wind-down transition `sB → sC`: flips `ACTIVE → WINDDOWN` when `sfA > 0 ∧ status = ACTIVE ∧ buffer == 0`
        have hWindAndTail : ∃ sC,
            memEqOutside sC.mem sB.mem (fun x => allowBankrupt = true ∧ inSpan (mData + MktOff.status) 1 x) ∧
            sC.stackSp = sB.stackSp ∧
            (sC.readU8 (mData + MktOff.status) = sB.readU8 (mData + MktOff.status) ∨
              (sfA ≠ 0 ∧ sB.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
               (sB.readU64 (mData + MktOff.buffer)).toNat = 0 ∧
               sC.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)) ∧
            (sfA ≠ 0 → sB.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
              (sB.readU64 (mData + MktOff.buffer)).toNat = 0 →
              sC.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) ∧
            (do
              storeU64 lp LegOff.entryK kSide
              let posPnl2 ← Program.realizeWinnerPnl dData mData fData ppA
              storeU64 lp LegOff.posPnl posPnl2
              Program.syncLegMargins mData fData slotIdx curSlot
              return sfA) sC = .ok sf s' := by
          by_cases hsfp : sfA > 0
          · simp only [hsfp, ↓reduceIte] at hAfterFire
            have hsfNe : sfA ≠ 0 := fun h0 => by rw [h0] at hsfp; exact absurd hsfp (by decide)
            have hAbT : allowBankrupt = true := hLatB hsfNe
            have hAfterFire := bind_loadU8_ok hAfterFire
            have hAfterFire := bind_loadU64_ok hAfterFire
            by_cases hAct : (sB.readU8 (mData + MktOff.status) == STATUS_ACTIVE) = true
            · have hActEq : sB.readU8 (mData + MktOff.status) = STATUS_ACTIVE := beq_iff_eq.mp hAct
              by_cases hBuf0 : (sB.readU64 (mData + MktOff.buffer) == 0) = true
              · have hBuf0Eq : sB.readU64 (mData + MktOff.buffer) = 0 := beq_iff_eq.mp hBuf0
                simp only [hAct, hBuf0, Bool.and_self, ↓reduceIte] at hAfterFire
                rw [bind_ok_iff] at hAfterFire; rcases hAfterFire with ⟨_, sC, hSt1, hTail⟩
                rw [storeU8_ok_iff] at hSt1
                have hStWD : sC.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
                  rw [hSt1]; unfold SvmState.readU8; exact mem_writeU8_same _ _ _
                refine ⟨sC, fun x hx => ?_, by rw [hSt1]; rfl,
                  Or.inr ⟨hsfNe, hActEq, by rw [hBuf0Eq]; rfl, hStWD⟩,
                  fun _ _ _ => hStWD, hTail⟩
                rw [hSt1, mem_writeU8_outside sB _ x STATUS_WINDDOWN (fun h => hx ⟨hAbT, h⟩)]
              · have hBuf0F : (sB.readU64 (mData + MktOff.buffer) == 0) = false := Bool.eq_false_iff.mpr hBuf0
                simp only [hAct, hBuf0F, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hAfterFire
                have hBufNe0 : (sB.readU64 (mData + MktOff.buffer)).toNat ≠ 0 := fun h0 =>
                  hBuf0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp h0))
                exact ⟨sB, memEqOutside_refl _ _, rfl, Or.inl rfl, fun _ _ h0 => absurd h0 hBufNe0, hAfterFire⟩
            · have hActF : (sB.readU8 (mData + MktOff.status) == STATUS_ACTIVE) = false := Bool.eq_false_iff.mpr hAct
              simp only [hActF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hAfterFire
              have hActNe : sB.readU8 (mData + MktOff.status) ≠ STATUS_ACTIVE := fun h => hAct (beq_iff_eq.mpr h)
              exact ⟨sB, memEqOutside_refl _ _, rfl, Or.inl rfl, fun _ hA _ => absurd hA hActNe, hAfterFire⟩
          · simp only [hsfp, ↓reduceIte] at hAfterFire
            have hsf0 : sfA = 0 := UInt64.toNat_inj.mp (by
              have : ¬ 0 < sfA.toNat := fun h => hsfp (UInt64.lt_iff_toNat_lt.mpr h)
              have : (0 : UInt64).toNat = 0 := rfl; omega)
            exact ⟨sB, memEqOutside_refl _ _, rfl, Or.inl rfl, fun hne _ _ => absurd hsf0 hne, hAfterFire⟩
        rcases hWindAndTail with ⟨sC, hWindM, hWindSp, hWindDisj, hWindDeath, hTail⟩
        have hEqC_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sC.readU64 (dData + o) = sB.readU64 (dData + o) := fun o hf' =>
          readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hWindM x (fun ⟨_, hr⟩ =>
            spanValid_disj_other_acct hd hm hf' (by decide) hDM hx hr)
        have hEqC_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sC.readU64 (fData + o) = sB.readU64 (fData + o) := fun o hf' =>
          readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hWindM x (fun ⟨_, hr⟩ =>
            spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx hr)
        have hEqC_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.status, size := 1 } = true →
            sC.readU64 (mData + o) = sB.readU64 (mData + o) := fun o hf' d1 =>
          readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hWindM x (fun ⟨_, hr⟩ =>
            spanValid_field_disj hm hf' (by decide) d1 hx hr)
        have hEqC_Max : sC.readU16 (mData + MktOff.maxFrontBps) = sB.readU16 (mData + MktOff.maxFrontBps) :=
          DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hWindM
            (fun x hx ⟨_, hr⟩ => spanValid_field_disj hm (by decide) (by decide) (by decide) hx hr)
        have hStImpCB : (sC.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sC.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) →
            (sB.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨ sB.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) := fun hAct => by
          rcases hWindDisj with hEq | ⟨_, hActB, _, _⟩
          · rw [← hEq]; exact hAct
          · exact Or.inl hActB
        have hSt0C : StackStep s sC 8 := by
          unfold StackStep at hStA ⊢; rw [hWindSp, hSpB]; exact hStA
        have hM0C : memEqOutside sC.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt)) := fun x hx => by
          rw [hWindM x (fun ⟨hAb, hr⟩ => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hAb, Or.inr (Or.inr (Or.inr hr))⟩)))))))))))),
              hMB x (fun hin => hx (Or.inr (by
                rcases hin with h | h | h | h | h | h | h | h | h | h | h | ⟨hAb, h | h | h⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h))))))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hAb, Or.inr (Or.inl h)⟩)))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hAb, Or.inl h⟩)))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hAb, Or.inr (Or.inr (Or.inl h))⟩)))))))))))),
              hAccA x (fun hin => hx (Or.inl hin))]
        have hRes := hAfterEK kSide sC ppA sfA 0 lossU.toNat
          (hSt0C.room_after (need := 48) hSp) hM0C hSt0C
          (by rw [hEqC_D DexOff.totalCapital (by decide), hEqC_D DexOff.totalInsurance (by decide),
                  hEqC_D DexOff.totalResidual (by decide), hEqC_D DexOff.totalBuffer (by decide)]; exact h5bB)
          (by rw [hEqC_M MktOff.insurance (by decide) (by decide), hEqC_M MktOff.insFronted (by decide) (by decide)]; exact hNavB)
          (by rw [hEqC_D DexOff.totalInsurance (by decide), hEqC_M MktOff.insFronted (by decide) (by decide)]; exact hDNavB)
          (by rw [hEqC_M MktOff.insurance (by decide) (by decide), ← hEqA_M MktOff.insurance (by decide)]; exact hILeB)
          (fun hFr => svmMktMaxFrontValid_of_fields_eq hEqC_Max (hEqC_M MktOff.insFronted (by decide) (by decide))
            (hFrB (svmMktMaxFrontValid_of_fields_eq hEqA_Max (hEqA_M MktOff.insFronted (by decide)) hFr)))
          (fun hPm => svmMktPotMutex_of_fields_eq (hEqC_M MktOff.realizedPool (by decide) (by decide)) (hEqC_M MktOff.insFronted (by decide) (by decide))
            (hPmB (svmMktPotMutex_of_fields_eq (hEqA_M MktOff.realizedPool (by decide)) (hEqA_M MktOff.insFronted (by decide)) hPm)))
          (fun hFC => svmMktFrontCounterInv_of_status_imp hStImpCB
            (hEqC_M MktOff.insFronted (by decide) (by decide))
            (hEqC_M MktOff.cumRepaid (by decide) (by decide))
            (hEqC_M MktOff.cumFronted (by decide) (by decide))
            (hFCB (svmMktFrontCounterInv_of_fields_eq hEqA_St (hEqA_M MktOff.insFronted (by decide))
              (hEqA_M MktOff.cumRepaid (by decide)) (hEqA_M MktOff.cumFronted (by decide)) hFC)))
          (by rw [hEqC_F PflOff.capital (by decide), hEqC_F PflOff.totalLockedMm (by decide)]; exact hFwB)
          (by rw [hEqC_M MktOff.buffer (by decide) (by decide)]; exact hMBB)
          (by rw [hEqC_D DexOff.totalBuffer (by decide)]; exact hDBB)
          (by rw [hEqC_M MktOff.totalPosPnl (by decide) (by decide), hEqC_M MktOff.realizedPool (by decide) (by decide),
                  hEqC_M MktOff.insFronted (by decide) (by decide)]; omega)
          hSfB hLatB hAbB
          (by rw [hEqC_M MktOff.buffer (by decide) (by decide), ← hEqB_St]; exact hWindDisj)
          (fun hne hAct hB0 => hWindDeath hne (hEqB_St.trans hAct) (by rw [← hEqC_M MktOff.buffer (by decide) (by decide)]; exact hB0))
          hTail
        rcases hRes with ⟨r1, r2, r3, rFr, r4, r5, rB1, rB2, r6, r7, r8, r9, hc, hP4⟩
        have hLossCond : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧
            0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
            kSide.toNat < entryK.toNat := ⟨hOpenP.1, hOpenP.2, hLtN⟩
        have hEqLoss : (if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧ kSide.toNat < entryK.toNat
            then mulDivCeilSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0) = lossU.toNat := by
          split
          · exact hLossNat.symm
          · rename_i hnc; exact absurd hLossCond hnc
        dsimp only
        have hEqLoss' : (if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
            0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
            (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat <
              (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat
            then mulDivCeilSatNat (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat
              ((s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat -
                (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat)
              (POS_SCALE * K_SCALE).toNat else 0) = lossU.toNat := hEqLoss
        rw [hEqLoss']
        exact ⟨r1, r2, r3, rFr, r4, r5, rB1, rB2, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩
      · simp only [hLt, ↓reduceIte] at hok
        have hNotLt : ¬ (kSide.toNat < entryK.toNat) := fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
        have hLossZero : ¬ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
            0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
            (s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))).toNat <
              (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat) := by
          dsimp only [kSide, entryK] at hNotLt; omega
        have h0N : (0 : UInt64).toNat = 0 := rfl
        have hRes := hAfterEK kSide s (s.readU64 (lp + LegOff.posPnl)) 0 0 0
          (hSp.mono (by omega)) (memEqOutside_refl _ _) (StackStep.refl s 8)
          rfl rfl rfl (Nat.le_refl _) id id id (by omega)
          (by rw [h0N, Nat.zero_min]; omega) (by rw [h0N, Nat.zero_min]; omega)
          (by rw [h0N, Nat.zero_min]) (by rw [h0N]; exact Nat.zero_le _)
          (fun h => absurd rfl h) (fun _ => rfl) (Or.inl rfl) (fun h => absurd rfl h) hok
        rcases hRes with ⟨r1, r2, r3, rFr, r4, r5, rB1, rB2, r6, r7, r8, r9, hc, hP4⟩
        dsimp only; simp only [hLossZero, ↓reduceIte]
        exact ⟨r1, r2, r3, rFr, r4, r5, rB1, rB2, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at hok
    have hNotOpen : ¬ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
        0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat) := fun ⟨h1, h2⟩ =>
      hOpen (by
        have h2u : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0 :=
          UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < _ from h2)
        simp [h1, h2u])
    have hLossZero : ¬ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
        0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
        (s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))).toNat <
          (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat) :=
      fun ⟨h1, h2, _⟩ => hNotOpen ⟨h1, h2⟩
    have h0N : (0 : UInt64).toNat = 0 := rfl
    have hRes := hPhase2 s (s.readU64 (lp + LegOff.posPnl)) 0 0 0
      (hSp.mono (by omega)) (memEqOutside_refl _ _) (StackStep.refl s 8)
      rfl rfl rfl (Nat.le_refl _) id id id (by omega)
      (by rw [h0N, Nat.zero_min]; omega) (by rw [h0N, Nat.zero_min]; omega)
      (by rw [h0N, Nat.zero_min]) (by rw [h0N]; exact Nat.zero_le _)
      (fun h => absurd rfl h) (fun _ => rfl) (Or.inl rfl) (fun h => absurd rfl h) hok
    rcases hRes with ⟨r1, r2, r3, rFr, r4, r5, rB1, rB2, r6, r7, r8, r9, hc, hP4⟩
    dsimp only; simp only [hLossZero, ↓reduceIte]
    exact ⟨r1, r2, r3, rFr, r4, r5, rB1, rB2, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩

/-- **Item 1 & Item 2 Companion for `settleAndRefreshLeg`**:
    Proves:
    1. Exact capital lower bound `freeCap1 + totLock1 ≤ freeCap2 + totLock2 + loss` (zero-sum
       `syncLegMargins`, monotone `realizeWinnerPnl`, and `capDeb ≤ loss` in `settleFirewallLoss`),
    2. Exact post-settlement `entryK` update: whenever `side ≠ SIDE_FLAT ∧ 0 < rawB`,
       `s'.readU64 (lp + LegOff.entryK) = kSide`,
    3. Exact preservation of `lp.{active, side, marketId, rawBasis}`. -/
theorem kernel_settleAndRefreshLeg_cap_and_entryK (dData mData fData slotIdx curSlot sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0
    (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + loss ∧
    (side ≠ SIDE_FLAT → 0 < rawB.toNat → s'.readU64 (lp + LegOff.entryK) = kSide) ∧
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = side ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    s'.readU64 (lp + LegOff.rawBasis) = rawB := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have hStr : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h
    · left; omega
    · right; omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have hStr : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h
    · left; omega
    · right; omega
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o =>
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  -- Phase 2 helper: `realizeWinnerPnl` + `storeU64 posPnl` + `syncLegMargins` + `return sf`
  have hP2 : ∀ (st : SvmState) (pp1 sf1 : UInt64), StackRoom st 48 →
      (do
        let posPnl ← Program.realizeWinnerPnl dData mData fData pp1
        storeU64 lp LegOff.posPnl posPnl
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) st = .ok sf s' →
      (st.readU64 (fData + PflOff.capital)).toNat + (st.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      s'.readU64 (lp + LegOff.entryK) = st.readU64 (lp + LegOff.entryK) ∧
      s'.readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = st.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = st.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = st.readU64 (lp + LegOff.rawBasis) := fun st pp1 sf1 hSpSt hTail => by
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp2, s1, hReal, hTail⟩
    have hR := kernel_realizeWinnerPnl_spec dData mData fData pp1 pp2 st s1
      hd hm hf hDM hDF hMF (hSpSt.mono (by omega)) hReal
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hStP, hTail⟩; rw [storeU64_ok_iff] at hStP; subst s2
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
    have hSp2 : StackRoom (s1.writeU64 (lp + LegOff.posPnl) pp2) 40 := by
      have h1 := hR.2.1.room_after (need := 40) hSpSt
      unfold StackRoom at h1 ⊢; exact h1
    have hSy := kernel_syncLegMargins_spec mData fData slotIdx curSlot _ s3 hf hIdx hSp2 hSync
    have hSyId := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot _ s3 hf hIdx hSp2 hSync
    have hRDisjLp : ∀ x, inSpan lp PflOff.legStride x → ¬ RealizeWinnerFootprint dData mData fData x := fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp hx (hHdrV.inSpan_sub (by decide) h)
    have hRDisjLock : ∀ x, inSpan (fData + PflOff.totalLockedMm) 8 x → ¬ RealizeWinnerFootprint dData mData fData x := fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
    have hLock1 : s1.readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) :=
      hf.memEqOutside_readU64 (by decide) hR.1 hRDisjLock
    have hCap2 : (s1.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.capital) = s1.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxP =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxP) (hHdrV.inSpan_sub (by decide) hx)
    have hLock2 : (s1.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxP =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxP) (hHdrV.inSpan_sub (by decide) hx)
    have hLpU64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        (s1.writeU64 (lp + LegOff.posPnl) pp2).readU64 (lp + o) = st.readU64 (lp + o) := fun o hf' hd' => by
      rw [readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
            mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.posPnl (by decide))
              (spanValid_field_disj hLpV hf' (by decide) hd' hx),
          hLpV.memEqOutside_readU64 hf' hR.1 fun x hx => hRDisjLp x (hLpV.inSpan_sub hf' hx)]
    have hLpU8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat →
        ({ off := o, size := 1 } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        (s1.writeU64 (lp + LegOff.posPnl) pp2).readU8 (lp + o) = st.readU8 (lp + o) := fun o hf' hd' => by
      have h1 : (s1.writeU64 (lp + LegOff.posPnl) pp2).readU8 (lp + o) = s1.readU8 (lp + o) :=
        mem_writeU64_outside_span s1 _ _ _ (hNW_L LegOff.posPnl (by decide))
          (spanValid_field_disj hLpV hf' (by decide) hd' (hIn1 o))
      rw [h1, hLpV.memEqOutside_readU8 hf' hR.1 (hRDisjLp _ (hLpV.inSpan_sub (w := 1) hf' (hIn1 o)))]
    exact ⟨by have hF := hR.2.2.2.1; rw [hSy.2.2, hCap2, hLock2, hLock1]; omega,
      hSyId.2.2.2.2.trans (hLpU64 LegOff.entryK (by decide) (by decide)),
      hSyId.1.trans (hLpU8 LegOff.active (by decide) (by decide)),
      hSyId.2.1.trans (hLpU8 LegOff.side (by decide) (by decide)),
      hSyId.2.2.1.trans (hLpU64 LegOff.marketId (by decide) (by decide)),
      hSyId.2.2.2.1.trans (hLpU64 LegOff.rawBasis (by decide) (by decide))⟩
  -- After writing `entryK := kSide`: preserves `capital`, `totalLockedMm`, `active`, `side`, `marketId`, `rawBasis`
  have hAfterEK : ∀ (kVal : UInt64) (st : SvmState) (pp1 sf1 : UInt64), StackRoom st 48 →
      (do
        storeU64 lp LegOff.entryK kVal
        let posPnl ← Program.realizeWinnerPnl dData mData fData pp1
        storeU64 lp LegOff.posPnl posPnl
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) st = .ok sf s' →
      (st.readU64 (fData + PflOff.capital)).toNat + (st.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      s'.readU64 (lp + LegOff.entryK) = kVal ∧
      s'.readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = st.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = st.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = st.readU64 (lp + LegOff.rawBasis) := fun kVal st pp1 sf1 hSpSt hTail => by
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s1, hStE, hTail⟩; rw [storeU64_ok_iff] at hStE; subst s1
    have h2 := hP2 (st.writeU64 (lp + LegOff.entryK) kVal) pp1 sf1 hSpSt hTail
    have hCap : (st.writeU64 (lp + LegOff.entryK) kVal).readU64 (fData + PflOff.capital) = st.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) fun hxE =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxE) (hHdrV.inSpan_sub (by decide) hx)
    have hLock : (st.writeU64 (lp + LegOff.entryK) kVal).readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) fun hxE =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxE) (hHdrV.inSpan_sub (by decide) hx)
    have hAct : (st.writeU64 (lp + LegOff.entryK) kVal).readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) :=
      mem_writeU64_outside_span st _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
    have hSide : (st.writeU64 (lp + LegOff.entryK) kVal).readU8 (lp + LegOff.side) = st.readU8 (lp + LegOff.side) :=
      mem_writeU64_outside_span st _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
    have hMid : (st.writeU64 (lp + LegOff.entryK) kVal).readU64 (lp + LegOff.marketId) = st.readU64 (lp + LegOff.marketId) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.marketId (by decide)) fun x hx =>
        mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
    have hRaw : (st.writeU64 (lp + LegOff.entryK) kVal).readU64 (lp + LegOff.rawBasis) = st.readU64 (lp + LegOff.rawBasis) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
        mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
    rw [hCap, hLock, SvmState.readU64_writeU64_same, hAct, hSide, hMid, hRaw] at h2
    exact h2
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  let side := s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side)
  let rawB := s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)
  let entryK := s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
  let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
  by_cases hOpen : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) = true
  · simp only [hOpen, ↓reduceIte] at hok
    have hOpenN : side ≠ SIDE_FLAT ∧ 0 < rawB.toNat := by
      rw [Bool.and_eq_true] at hOpen
      exact ⟨bne_iff_ne.mp hOpen.1, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOpen.2)⟩
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    by_cases hWin : s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)) >
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    · simp only [hWin, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨rawG, s1, hMd, hok⟩
      have ⟨_, hAcc1, hSt1⟩ := mulDiv64Sat_spec _ _ (POS_SCALE * K_SCALE) rawG s s1 (hSp.mono (by omega)) (by decide) hMd
      rw [bind_ok_iff] at hok; rcases hok with ⟨pp1, s2, hCred, hok⟩
      have hC := creditSatGain_spec mData _ rawG pp1 s1 s2 hm hCred
      have hSp2 : StackRoom s2 48 := by
        have h1 := hSt1.room_after (need := 48) hSp; unfold StackRoom at h1 ⊢; rw [hC.2.2.2.1]; exact h1
      have hRes := hAfterEK kSide s2 pp1 0 hSp2 hok
      have hEqF : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s2.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
        (readU64_eq_of_memEqRange (hNW_F o hf') fun x hx =>
          hC.2.2.2.2 x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx)).trans
          (hf.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h))
      have hEqLU64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → s2.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' =>
        (readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
          hC.2.2.2.2 x (spanValid_disj_other_acct hLpV hm hf' (by decide) (spansDisjoint_symm hDisjMLp) hx)).trans
          (hLpV.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h))
      have hEqLU8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat → s2.readU8 (lp + o) = s.readU8 (lp + o) := fun o hf' =>
        (hC.2.2.2.2 _ (spanValid_disj_other_acct hLpV hm (w1 := 1) hf' (by decide) (spansDisjoint_symm hDisjMLp) (hIn1 o))).trans
          (hLpV.memEqOutside_readU8 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun h => h))
      rw [hEqF PflOff.capital (by decide), hEqF PflOff.totalLockedMm (by decide),
          hEqLU8 LegOff.active (by decide), hEqLU8 LegOff.side (by decide),
          hEqLU64 LegOff.marketId (by decide), hEqLU64 LegOff.rawBasis (by decide)] at hRes
      exact ⟨by omega, fun _ _ => hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩
    · simp only [hWin, ↓reduceIte] at hok
      by_cases hLoss : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) >
          s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))
      · simp only [hLoss, ↓reduceIte] at hok
        have hLtN : kSide.toNat < entryK.toNat := UInt64.lt_iff_toNat_lt.mp hLoss
        rw [bind_ok_iff] at hok; rcases hok with ⟨lossU, s1, hMd, hok⟩
        have ⟨hLossNat, hAcc1, hSt1⟩ := mulDiv64CeilSat_spec rawB (entryK - kSide) (POS_SCALE * K_SCALE) lossU s s1 (hSp.mono (by omega)) (by decide) hMd
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)] at hLossNat
        rw [bind_ok_iff] at hok; rcases hok with ⟨⟨pp1, sf1⟩, s2, hFw, hok⟩
        have hF := kernel_settleFirewallLoss_spec dData mData fData lp _ lossU pp1 sf1 allowBankrupt s1 s2
          hd hm hf slotIdx hIdx rfl hDM hDF hMF hFw
        rcases hF with ⟨hFMem, hFSp, _, _, _, _, _, _, _, _, _, hCapDebLe, hCapEq, _, _, _, _, _, _, _, _⟩
        have hWindTail : ∃ s3, memEqOutside s3.mem s2.mem (inSpan (mData + MktOff.status) 1) ∧
            s3.stackSp = s2.stackSp ∧
            (do
              storeU64 lp LegOff.entryK kSide
              let posPnl ← Program.realizeWinnerPnl dData mData fData pp1
              storeU64 lp LegOff.posPnl posPnl
              Program.syncLegMargins mData fData slotIdx curSlot
              return sf1) s3 = .ok sf s' := by
          dsimp only at hok
          by_cases hSfPos : sf1 > 0
          · simp only [hSfPos, ↓reduceIte] at hok
            have hok := bind_loadU8_ok hok
            have hok := bind_loadU64_ok hok
            rcases ite_sol_cases hok with hWD | hNoWD
            · rw [bind_ok_iff] at hWD; rcases hWD with ⟨_, s3, hSt1, hTail⟩; rw [storeU8_ok_iff] at hSt1
              refine ⟨s3, fun x hx => ?_, by rw [hSt1]; rfl, hTail⟩
              rw [hSt1, mem_writeU8_outside s2 _ x STATUS_WINDDOWN hx]
            · exact ⟨s2, memEqOutside_refl _ _, rfl, hNoWD⟩
          · simp only [hSfPos, ↓reduceIte] at hok
            exact ⟨s2, memEqOutside_refl _ _, rfl, hok⟩
        rcases hWindTail with ⟨s3, hR3Mem, hR3Sp, hok⟩
        have hSp3 : StackRoom s3 48 := by
          have h1 := hSt1.room_after (need := 48) hSp; unfold StackRoom at h1 ⊢; rw [hR3Sp, hFSp]; exact h1
        have hRes := hAfterEK kSide s3 pp1 sf1 hSp3 hok
        have hEq3F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s3.readU64 (fData + o) = s2.readU64 (fData + o) := fun o hf' =>
          readU64_eq_of_memEqRange (hNW_F o hf') fun x hx =>
            hR3Mem x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx)
        have hEq1F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s1.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
          hf.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)
        have hFwDisjLp : ∀ o w : UInt64, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
            ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
            ∀ x, inSpan (lp + o) w x → ¬ SettleFirewallFootprint dData mData fData lp allowBankrupt x := fun o w hf' hd' x hx hr => by
          rcases hr with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
          · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
          · exact spanValid_field_disj hLpV hf' (by decide) hd' hx h
          · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
        have hEq3LU64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
            s3.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' hd' => by
          rw [readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
                hR3Mem x (spanValid_disj_other_acct hLpV hm hf' (by decide) (spansDisjoint_symm hDisjMLp) hx),
              readU64_eq_of_memEqRange (hNW_L o hf') fun x hx => hFMem x (hFwDisjLp o 8 hf' hd' x hx),
              hLpV.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)]
        have hEq3LU8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat →
            ({ off := o, size := 1 } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
            s3.readU8 (lp + o) = s.readU8 (lp + o) := fun o hf' hd' => by
          have h1 : s3.readU8 (lp + o) = s2.readU8 (lp + o) :=
            hR3Mem _ (spanValid_disj_other_acct hLpV hm (w1 := 1) hf' (by decide) (spansDisjoint_symm hDisjMLp) (hIn1 o))
          have h2 : s2.readU8 (lp + o) = s1.readU8 (lp + o) :=
            hFMem _ (hFwDisjLp o 1 hf' hd' _ (hIn1 o))
          rw [h1, h2, hLpV.memEqOutside_readU8 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun h => h)]
        rw [hEq1F PflOff.capital (by decide), hEq1F PflOff.totalLockedMm (by decide)] at hCapEq hCapDebLe
        rw [hEq3F PflOff.capital (by decide), hEq3F PflOff.totalLockedMm (by decide),
            hEq3LU8 LegOff.active (by decide) (by decide), hEq3LU8 LegOff.side (by decide) (by decide),
            hEq3LU64 LegOff.marketId (by decide) (by decide), hEq3LU64 LegOff.rawBasis (by decide) (by decide)] at hRes
        have hLossCond : side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat :=
          ⟨hOpenN.1, hOpenN.2, hLtN⟩
        dsimp only
        have hCapBound : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
            (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat +
              (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
               then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0) := by
          split
          · rw [← hLossNat]; omega
          · rename_i hn; exact absurd hLossCond hn
        exact ⟨hCapBound, fun _ _ => hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩
      · simp only [hLoss, ↓reduceIte] at hok
        have hRes := hAfterEK kSide s (s.readU64 (lp + LegOff.posPnl)) 0 (hSp.mono (by omega)) hok
        exact ⟨by omega, fun _ _ => hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at hok
    have hNotOpen : ¬ (side ≠ SIDE_FLAT ∧ 0 < rawB.toNat) := fun ⟨h1, h2⟩ =>
      hOpen (by
        have h2u : rawB > 0 := UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < _ from h2)
        have h1b : (side != SIDE_FLAT) = true := bne_iff_ne.mpr h1
        have h2b : decide (rawB > 0) = true := decide_eq_true h2u
        exact Bool.and_eq_true _ _ |>.mpr ⟨h1b, h2b⟩)
    have hRes := hP2 s (s.readU64 (lp + LegOff.posPnl)) 0 (hSp.mono (by omega)) hok
    exact ⟨by omega, fun h1 h2 => absurd ⟨h1, h2⟩ hNotOpen, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩

/-- **Issue #38 Free-Capital-Inclusive Shortfall Firewall Bound**:
    Proves `sf.toNat ≤ loss - posPnl1 - freeCap1 - legLock1` directly from
    `Program.settleAndRefreshLeg` (`settleFirewallLoss` debits `freeCap` before `lockedMm`). -/
theorem kernel_settleAndRefreshLeg_sf_le_freeCap
    (dData mData fData slotIdx curSlot sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0
    sf.toNat ≤ loss - posPnl1 - freeCap1 - legLock1 := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hTail0 : ∀ (s1 : SvmState) (kSet pp1 sf1 : UInt64),
      (do
        storeU64 lp LegOff.entryK kSet
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData pp1
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) s1 = .ok sf s' → sf = sf1 := fun s1 kSet pp1 sf1 h => by
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, _, h⟩
    rw [pure_ok_iff] at h; exact h.1
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  by_cases hOpen : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true
  · simp only [hOpen, ↓reduceIte] at hok
    have hSideNe : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hOpen).1
    have hRawPos : 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat :=
      UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hOpen).2)
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    by_cases hWin : s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true
        then MktOff.kLong else MktOff.kShort)) > s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    · simp only [hWin, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, _, hok⟩
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, _, hok⟩
      have h0 := hTail0 _ _ _ _ hok; subst h0; exact Nat.zero_le _
    · simp only [hWin, ↓reduceIte] at hok
      by_cases hLoss : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) >
          s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true
            then MktOff.kLong else MktOff.kShort))
      · simp only [hLoss, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨lossU, s1, hMd, hok⟩
        have ⟨hLNat, hAcc1, _⟩ := mulDiv64CeilSat_spec (s.readU64 (lp + LegOff.rawBasis)) _
          (POS_SCALE * K_SCALE) lossU s s1 (hSp.mono (by omega)) (by decide) hMd
        have hLtN : (s.readU64 (mData + (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true
            then MktOff.kLong else MktOff.kShort))).toNat < (s.readU64 (lp + LegOff.entryK)).toNat :=
          UInt64.lt_iff_toNat_lt.mp hLoss
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)] at hLNat
        rw [bind_ok_iff] at hok; rcases hok with ⟨⟨pp1, sf1⟩, s2, hFw, hok⟩
        have hFL := kernel_settleFirewallLoss_legLock_spec dData mData fData (Program.legPtrAt fData slotIdx) _
          lossU pp1 sf1 allowBankrupt s1 s2 hd hm hf slotIdx hIdx rfl hDM hDF hMF hFw
        have hEqF : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
          hf.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h)
        have hEqL : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h)
        have hSfEq : sf = sf1 := by
          dsimp only at hok
          by_cases hp : sf1 > 0
          · simp only [hp, ↓reduceIte] at hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
            rcases ite_sol_cases hok with hWD | hNoWD
            · rw [bind_ok_iff] at hWD; rcases hWD with ⟨_, _, _, hT⟩; exact hTail0 _ _ _ _ hT
            · exact hTail0 _ _ _ _ hNoWD
          · simp only [hp, ↓reduceIte] at hok; exact hTail0 _ _ _ _ hok
        change sf.toNat ≤ (if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
            (s.readU64 (mData + if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat <
              (s.readU64 (lp + LegOff.entryK)).toNat
          then mulDivCeilSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat
            ((s.readU64 (lp + LegOff.entryK)).toNat -
              (s.readU64 (mData + if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat)
            (POS_SCALE * K_SCALE).toNat
          else 0) - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hSideNe, hRawPos, hLtN⟩)]
        dsimp only [lp] at hFL hEqL hLNat ⊢
        rw [hEqF, hEqL] at hFL
        rw [hSfEq, ← hLNat]
        rcases (by omega : sf1.toNat = 0 ∨ 0 < sf1.toNat) with hZ | hP
        · omega
        · have h1 := hFL.1; have h2 := hFL.2.2 hP
          rw [h2.1, h2.2.1, h2.2.2] at h1
          exact Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by omega)))
      · simp only [hLoss, ↓reduceIte] at hok; have h0 := hTail0 _ _ _ _ hok; subst h0; exact Nat.zero_le _
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, _, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, _, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, _, hok⟩
    rw [pure_ok_iff] at hok; rw [hok.1]; exact Nat.zero_le _

/-- **Item 1 Byte-Linked `SettleRecord` Constructor from `settleAndRefreshLeg`**:
    Directly packages `kernel_settleAndRefreshLeg_spec` into a `SettleRecord` with `r.valid`,
    exact `r.shortfall = sf.toNat`, exact `r.loss`, `bufCharge`, and exact pre-state SVM field
    equalities ready for `SettleRecord.linkedToChain` in `HandlerFramesB`! -/
theorem kernel_settleAndRefreshLeg_record_spec
    (pflKey mktKey : Pubkey) (dData mData fData slotIdx curSlot sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let bufCharge := min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat
    ∃ r : SettleRecord,
      r.pflKey = pflKey ∧ r.mktKey = mktKey ∧ r.slotIdx = slotIdx.toNat ∧
      r.side = side ∧ r.rawB = rawB.toNat ∧ r.entryK = entryK.toNat ∧
      r.kSide = kSide.toNat ∧ r.posPnl = posPnl1 ∧ r.freeCap = freeCap1 ∧ r.lockedMm = legLock1 ∧
      r.shortfall = sf.toNat ∧ r.valid ∧
      ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
       ((s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∨
         (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
           ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat) *
             (s.readU16 (mData + MktOff.maxFrontBps)).toNat)) ∧
      (∃ haircut : Nat,
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat +
          (s.readU64 (mData + MktOff.realizedPool)).toNat +
          (s'.readU64 (mData + MktOff.insFronted)).toNat + r.loss + bufCharge =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat +
          (s'.readU64 (mData + MktOff.realizedPool)).toNat +
          (s.readU64 (mData + MktOff.insFronted)).toNat + r.gain + r.shortfall) := by
  have hS := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf allowBankrupt s s'
    hd hm hf hIdx hDM hDF hMF hSp hok
  have hSfFree := kernel_settleAndRefreshLeg_sf_le_freeCap dData mData fData slotIdx curSlot sf allowBankrupt s s'
    hd hm hf hIdx hDM hDF hMF hSp hok
  rcases hS with ⟨_, _, _, ⟨hNav, _, hFr, hInsCap, _, _⟩, _, _, _, _, _, _, _, _, ⟨gain, haircut, hGainLe, hP4⟩⟩
  let lp := Program.legPtrAt fData slotIdx
  let side := s.readU8 (lp + LegOff.side)
  let rawB := s.readU64 (lp + LegOff.rawBasis)
  let entryK := s.readU64 (lp + LegOff.entryK)
  let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
  let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
  let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
  let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
  let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
    then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0
  refine ⟨⟨pflKey, mktKey, slotIdx.toNat, side, rawB.toNat, entryK.toNat, kSide.toNat,
      posPnl1, freeCap1, legLock1, loss, gain, sf.toNat⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, hGainLe, hSfFree⟩,
    ⟨hNav, hFr, hInsCap⟩,
    ⟨haircut, hP4⟩⟩

/-- When `side = SIDE_FLAT ∨ rawBasis = 0`, `Program.settleAndRefreshLeg` leaves `lp + LegOff.entryK`
    unchanged (used for Issue #26 `.refreshLeg` post-state leg byte constraints). -/
theorem kernel_settleAndRefreshLeg_entryK_inactive (dData mData fData slotIdx curSlot sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hInact : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨
      s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  have hNW_L := (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
  have hNW_Lp := (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  split at hok
  · next hOp =>
    exfalso
    rcases hInact with h1 | h2
    · simp [h1] at hOp
    · simp [h2] at hOp
  rw [bind_ok_iff] at hok; rcases hok with ⟨pp2, s1, hReal, hok⟩
  have hR := kernel_realizeWinnerPnl_spec dData mData fData _ pp2 s s1 hd hm hf hDM hDF hMF (hSp.mono (by omega)) hReal
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hStP, hok⟩; rw [storeU64_ok_iff] at hStP; subst s2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hSync, hRet⟩; rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
  have hSp2 : StackRoom (s1.writeU64 (lp + LegOff.posPnl) pp2) 40 := by
    have h1 := hR.2.1.room_after (need := 40) (hSp.mono (by omega)); unfold StackRoom at h1 ⊢; exact h1
  have hSyId := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot _ s3 hf hIdx hSp2 hSync
  have hEK1 : (s1.writeU64 (lp + LegOff.posPnl) pp2).readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := by
    rw [readU64_eq_of_memEqRange hNW_L fun x hx =>
          mem_writeU64_outside_span s1 _ x _ hNW_Lp (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
    exact hLpV.memEqOutside_readU64 (R := RealizeWinnerFootprint dData mData fData) (by decide) hR.1 fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub (by decide) hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub (by decide) hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub (by decide) hx) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hx) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
  exact hSyId.2.2.2.2.trans hEK1

/-- **`ActiveLegMarginPositive` for `Program.settleAndRefreshLeg`**:
    Whenever the refreshed leg is active and non-flat (`side ≠ SIDE_FLAT ∧ 0 < rawBasis`),
    post-state satisfies `minMm ≤ cachedMm'`, `minMm ≤ cachedIm'`, AND
    `lockedMm' = cachedMm' ∨ freeCapital' = 0`! -/
theorem kernel_settleAndRefreshLeg_active_margin_spec (dData mData fData slotIdx curSlot sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let minMm := (s.readU64 (mData + MktOff.minMm)).toNat
    (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
     0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
      minMm ≤ (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
      minMm ≤ (s'.readU64 (lp + LegOff.cachedIm)).toNat) ∧
    (s'.readU64 (lp + LegOff.lockedMm) = s'.readU64 (lp + LegOff.cachedMm) ∨
     s'.readU64 (fData + PflOff.capital) = 0) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hPhase2 : ∀ (pp sfVal : UInt64) (s1 : SvmState),
      StackRoom s1 48 →
      s1.readU64 (mData + MktOff.minMm) = s.readU64 (mData + MktOff.minMm) →
      s1.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) →
      s1.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) →
      (do
        let pp' ← Program.realizeWinnerPnl dData mData fData pp
        storeU64 lp LegOff.posPnl pp'
        Program.syncLegMargins mData fData slotIdx curSlot
        return sfVal) s1 = .ok sf s' →
      (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
       0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
        (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
        (s.readU64 (mData + MktOff.minMm)).toNat ≤ (s'.readU64 (lp + LegOff.cachedIm)).toNat) ∧
      (s'.readU64 (lp + LegOff.lockedMm) = s'.readU64 (lp + LegOff.cachedMm) ∨
       s'.readU64 (fData + PflOff.capital) = 0) := by
    intro pp sfVal s1 hSp1 hMin1 hSide1 hRaw1 hP2
    rw [bind_ok_iff] at hP2; rcases hP2 with ⟨pp', s2, hReal, hP2⟩
    have hReal' := kernel_realizeWinnerPnl_spec dData mData fData pp pp' s1 s2
      hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    have hSp2 : StackRoom s2 40 := hReal'.2.1.room_after (need := 40) hSp1
    rw [bind_ok_iff] at hP2; rcases hP2 with ⟨_, s3, hStPP, hP2⟩; rw [storeU64_ok_iff] at hStPP; subst s3
    rw [bind_ok_iff] at hP2; rcases hP2 with ⟨_, s4, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
    have hMin2 : s2.readU64 (mData + MktOff.minMm) = s1.readU64 (mData + MktOff.minMm) :=
      hm.memEqOutside_readU64 (by decide) hReal'.1 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
    have hMin3 : (s2.writeU64 (lp + LegOff.posPnl) pp').readU64 (mData + MktOff.minMm) = s.readU64 (mData + MktOff.minMm) := by
      rw [readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.minMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
            mem_writeU64_outside_span s2 _ x pp' (hNW_L LegOff.posPnl (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hx),
          hMin2, hMin1]
    have hInSide : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    have hSide2 : s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) :=
      hLpV.memEqOutside_readU8 (by decide) hReal'.1 fun hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hInSide) (hHdrV.inSpan_sub (by decide) h)
    have hSide3 : (s2.writeU64 (lp + LegOff.posPnl) pp').readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) := by
      unfold SvmState.readU8
      rw [mem_writeU64_outside_span s2 _ _ pp' (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hInSide)]
      exact hSide2.trans hSide1
    have hRaw2 : s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) :=
      hLpV.memEqOutside_readU64 (by decide) hReal'.1 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
    have hRaw3 : (s2.writeU64 (lp + LegOff.posPnl) pp').readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := by
      rw [readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
            mem_writeU64_outside_span s2 _ x pp' (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
          hRaw2, hRaw1]
    have hSp3 : StackRoom (s2.writeU64 (lp + LegOff.posPnl) pp') 40 := by
      unfold StackRoom at hSp2 ⊢; exact hSp2
    have hSy := kernel_syncLegMargins_active_margin_spec mData fData slotIdx curSlot _ s4 hm hf hIdx hSp3 hSync
    dsimp only at hSy
    dsimp only [lp] at hMin3 hSide3 hRaw3 ⊢
    rw [hMin3, hSide3, hRaw3] at hSy
    exact hSy
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT && decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true
  · simp only [hAct, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hInSide : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    by_cases hGt : s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort) > s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    · simp only [hGt, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨rawGain, s1, hSat, hok⟩
      have ⟨_, hAcc1, hSt1⟩ := mulDiv64Sat_spec _ _ (POS_SCALE * K_SCALE) rawGain s s1 (hSp.mono (by omega)) (by decide) hSat
      have hSp1 : StackRoom s1 48 := hSt1.room_after (need := 48) hSp
      rw [bind_ok_iff] at hok; rcases hok with ⟨pp1, s2, hCred, hok⟩
      have ⟨_, _, _, hSp2Eq, hM12⟩ := creditSatGain_spec mData _ rawGain pp1 s1 s2 hm hCred
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStEK, hok⟩; rw [storeU64_ok_iff] at hStEK
      apply hPhase2 pp1 0 s3 (by unfold StackRoom at hSp1 ⊢; rw [hStEK, writeU64_stackSp, hSp2Eq]; exact hSp1)
      · rw [hStEK, readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.minMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
              mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.entryK (by decide)) fun hxL =>
                not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hx),
            hm.memEqOutside_readU64 (by decide) (memEqOutside_weaken hM12 (fun _ h => Or.inr h)) (fun x hx h => spanValid_field_disj hm (by decide) (by decide) (by decide) hx h),
            hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)]
      · rw [hStEK]; unfold SvmState.readU8
        rw [mem_writeU64_outside_span s2 _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hInSide)]
        exact (hLpV.memEqOutside_readU8 (by decide) (memEqOutside_weaken hM12 (fun _ h => Or.inr h)) fun h =>
            not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)).trans
          (hLpV.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun h => h))
      · rw [hStEK, readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
              mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
            hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hM12 (fun _ h => Or.inr h)) fun x hx h =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h),
            hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)]
      · exact hok
    · simp only [hGt, ↓reduceIte] at hok
      by_cases hLt : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) > s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)
      · simp only [hLt, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨loss, s1, hLoss, hok⟩
        have ⟨_, hAcc1, hSt1⟩ := mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) loss s s1 (hSp.mono (by omega)) (by decide) hLoss
        have hSp1 : StackRoom s1 48 := hSt1.room_after (need := 48) hSp
        rw [bind_ok_iff] at hok; rcases hok with ⟨⟨pp1, sf1⟩, s2, hFw, hok⟩
        have hFw' := kernel_settleFirewallLoss_spec dData mData fData lp _ loss pp1 sf1 allowBankrupt s1 s2
          hd hm hf slotIdx hIdx rfl hDM hDF hMF hFw
        have hAfterWind : ∃ s2b, memEqOutside s2b.mem s2.mem (inSpan (mData + MktOff.status) 1) ∧
            s2b.stackSp = s2.stackSp ∧
            (do
              storeU64 lp LegOff.entryK (s.readU64 (mData + if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))
              let pp' ← Program.realizeWinnerPnl dData mData fData pp1
              storeU64 lp LegOff.posPnl pp'
              Program.syncLegMargins mData fData slotIdx curSlot
              return sf1) s2b = .ok sf s' := by
          dsimp only at hok
          by_cases hSfPos : sf1 > 0
          · simp only [hSfPos, ↓reduceIte] at hok
            have hok := bind_loadU8_ok hok
            have hok := bind_loadU64_ok hok
            rcases ite_sol_cases hok with hWD | hNoWD
            · rw [bind_ok_iff] at hWD; rcases hWD with ⟨_, s2b, hSt1, hTail⟩; rw [storeU8_ok_iff] at hSt1
              refine ⟨s2b, fun x hx => ?_, by rw [hSt1]; rfl, hTail⟩
              rw [hSt1, mem_writeU8_outside s2 _ x STATUS_WINDDOWN hx]
            · exact ⟨s2, memEqOutside_refl _ _, rfl, hNoWD⟩
          · simp only [hSfPos, ↓reduceIte] at hok
            exact ⟨s2, memEqOutside_refl _ _, rfl, hok⟩
        rcases hAfterWind with ⟨s2b, hMWind, hSpWind, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStEK, hok⟩; rw [storeU64_ok_iff] at hStEK
        have hMinFw : s2.readU64 (mData + MktOff.minMm) = s1.readU64 (mData + MktOff.minMm) :=
          hm.memEqOutside_readU64 (by decide) (memEqOutside_weaken hFw'.1 (fun _ h => Or.inr h)) fun x hx hr => by
            rcases hr with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) h)) (hm.inSpan_sub (by decide) hx)
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        have hSideFw : s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) :=
          hLpV.memEqOutside_readU8 (by decide) (memEqOutside_weaken hFw'.1 (fun _ h => Or.inr h)) fun hr => by
            rcases hr with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hInSide) (hHdrV.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hInSide) (hHdrV.inSpan_sub (by decide) h)
            · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hInSide h
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) h)
        have hRawFw : s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) :=
          hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hFw'.1 (fun _ h => Or.inr h)) fun x hx hr => by
            rcases hr with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
            · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        apply hPhase2 pp1 sf1 s3 (by unfold StackRoom at hSp1 ⊢; rw [hStEK, writeU64_stackSp, hSpWind, hFw'.2.1]; exact hSp1)
        · rw [hStEK, readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.minMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
                mem_writeU64_outside_span s2b _ x _ (hNW_L LegOff.entryK (by decide)) fun hxL =>
                  not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hx),
              hm.memEqOutside_readU64 (by decide) (memEqOutside_weaken hMWind (fun _ h => Or.inr h)) (fun x hx hr => spanValid_field_disj hm (by decide) (by decide) (by decide) hx hr),
              hMinFw, hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)]
        · rw [hStEK]; unfold SvmState.readU8
          rw [mem_writeU64_outside_span s2b _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hInSide)]
          exact (hLpV.memEqOutside_readU8 (by decide) (memEqOutside_weaken hMWind (fun _ h => Or.inr h)) fun hr =>
                not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hInSide)) (hm.inSpan_sub (by decide) hr)).trans
            (hSideFw.trans (hLpV.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun h => h)))
        · rw [hStEK, readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
                mem_writeU64_outside_span s2b _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
              hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken hMWind (fun _ h => Or.inr h)) fun x hx hr =>
                not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) hr),
              hRawFw, hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)]
        · exact hok
      · simp only [hLt, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStEK, hok⟩; rw [storeU64_ok_iff] at hStEK
        apply hPhase2 _ 0 s3 (by unfold StackRoom at hSp ⊢; rw [hStEK, writeU64_stackSp]; exact ⟨by omega, hSp.2⟩)
        · rw [hStEK]; exact readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.minMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
            mem_writeU64_outside_span s _ x _ (hNW_L LegOff.entryK (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hx)
        · rw [hStEK]; unfold SvmState.readU8
          exact mem_writeU64_outside_span s _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hInSide)
        · rw [hStEK]; exact readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
            mem_writeU64_outside_span s _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
        · exact hok
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hok
    exact hPhase2 _ 0 s (hSp.mono (by omega)) rfl rfl rfl hok

/-- **Issue #26 Liquidation Byte-Linked `SettleRecord` + `CompiledLiqTriggerAndFee` Spec**:
    Produces the exact `SettleRecord` `r` together with all post-settlement liquidation
    witness bounds (`cachedMm`, `lockedMm ≤ cachedMm`, `posPnl'`, `freeCap'`, and bankruptcy
    zeroing `0 < sf → freeCap' = 0 ∧ lockedMm = 0 ∧ posPnl' = 0`) against the same `r.gain`. -/
theorem kernel_settleAndRefreshLeg_liq_record_spec
    (pflKey mktKey : Pubkey) (dData mData fData slotIdx curSlot sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hSideNe : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let bufCharge := min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat
    let adlSide := (s.readU64 (mData + (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort))).toNat
    let markP := (s.readU64 (mData + MktOff.markPrice)).toNat
    let mmBps := (s.readU64 (mData + MktOff.mmBps)).toNat
    let minMm := (s.readU64 (mData + MktOff.minMm)).toNat
    let freeCap2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let legLock2 := (s'.readU64 (lp + LegOff.lockedMm)).toNat
    let posPnl2 := (s'.readU64 (lp + LegOff.posPnl)).toNat
    let legMm2 := (s'.readU64 (lp + LegOff.cachedMm)).toNat
    ∃ r : SettleRecord,
      r.pflKey = pflKey ∧ r.mktKey = mktKey ∧ r.slotIdx = slotIdx.toNat ∧
      r.side = side ∧ r.rawB = rawB.toNat ∧ r.entryK = entryK.toNat ∧
      r.kSide = kSide.toNat ∧ r.posPnl = posPnl1 ∧ r.freeCap = freeCap1 ∧ r.lockedMm = legLock1 ∧
      r.shortfall = sf.toNat ∧ r.valid ∧
      ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
       ((s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∨
         (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
           ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat) *
             (s.readU16 (mData + MktOff.maxFrontBps)).toNat)) ∧
      (∃ haircut : Nat,
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat +
          (s.readU64 (mData + MktOff.realizedPool)).toNat +
          (s'.readU64 (mData + MktOff.insFronted)).toNat + r.loss + bufCharge =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat +
          (s'.readU64 (mData + MktOff.realizedPool)).toNat +
          (s.readU64 (mData + MktOff.insFronted)).toNat + r.gain + r.shortfall) ∧
      legMm2 = marginWithFloorActiveNat side rawB.toNat (mulDivNat rawB.toNat adlSide ADL_ONE.toNat) markP mmBps minMm ∧
      legLock2 ≤ legMm2 ∧ (legLock2 = legMm2 ∨ freeCap2 = 0) ∧
      (0 < sf.toNat → freeCap2 = 0 ∧ legLock2 = 0 ∧ posPnl2 = 0) ∧
      posPnl2 ≤ r.posPnl + r.gain ∧
      freeCap1 + legLock1 ≤ freeCap2 + legLock2 + r.loss ∧
      freeCap2 + legLock2 + posPnl2 + r.loss ≤ freeCap1 + legLock1 + r.posPnl + r.gain + sf.toNat := by
  have hSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf allowBankrupt s s'
    hd hm hf hIdx hDM hDF hMF hSp hok
  have hActive := kernel_settleAndRefreshLeg_active_margin_spec dData mData fData slotIdx curSlot sf allowBankrupt s s'
    hd hm hf hIdx hDM hDF hMF hSp hok
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o => ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  let side := s.readU8 (lp + LegOff.side); let rawB := s.readU64 (lp + LegOff.rawBasis)
  let entryK := s.readU64 (lp + LegOff.entryK)
  let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
  let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
  let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
  let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
  let bufCharge := min sf.toNat (s.readU64 (mData + MktOff.buffer)).toNat
  let adlOff : UInt64 := if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort
  have hAdlFit : adlOff.toNat + 8 ≤ MktOff.size.toNat := by dsimp only [adlOff]; split <;> decide
  have hTailLiq : ∀ (sMid : SvmState) (pp1 sf1 : UInt64) (gain loss1 : Nat),
      StackRoom sMid 48 →
      sMid.readU8 (lp + LegOff.side) = side →
      sMid.readU64 (lp + LegOff.rawBasis) = rawB →
      sMid.readU64 (mData + adlOff) = s.readU64 (mData + adlOff) →
      sMid.readU64 (mData + MktOff.markPrice) = s.readU64 (mData + MktOff.markPrice) →
      sMid.readU64 (mData + MktOff.mmBps) = s.readU64 (mData + MktOff.mmBps) →
      sMid.readU64 (mData + MktOff.minMm) = s.readU64 (mData + MktOff.minMm) →
      (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
        (sMid.readU64 (mData + MktOff.insFronted)).toNat + loss1 + min sf1.toNat (s.readU64 (mData + MktOff.buffer)).toNat =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (sMid.readU64 (mData + MktOff.realizedPool)).toNat +
        (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf1.toNat →
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (lp + LegOff.lockedMm)).toNat + pp1.toNat + loss1 =
        freeCap1 + legLock1 + posPnl1 + gain + sf1.toNat →
      freeCap1 + legLock1 ≤ (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (lp + LegOff.lockedMm)).toNat + loss1 →
      (0 < sf1.toNat → (sMid.readU64 (fData + PflOff.capital)).toNat = 0 ∧ (sMid.readU64 (lp + LegOff.lockedMm)).toNat = 0 ∧ pp1.toNat = 0) →
      pp1.toNat ≤ posPnl1 + gain →
      sf1.toNat ≤ loss1 - posPnl1 - freeCap1 - legLock1 →
      loss1 = (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
        then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0) →
      gain ≤ (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ entryK.toNat < kSide.toNat
        then mulDivSatNat rawB.toNat (kSide.toNat - entryK.toNat) (POS_SCALE * K_SCALE).toNat else 0) →
      (do
        storeU64 lp LegOff.entryK kSide
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData pp1
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) sMid = .ok sf s' →
      ∃ r : SettleRecord,
        r.pflKey = pflKey ∧ r.mktKey = mktKey ∧ r.slotIdx = slotIdx.toNat ∧
        r.side = side ∧ r.rawB = rawB.toNat ∧ r.entryK = entryK.toNat ∧
        r.kSide = kSide.toNat ∧ r.posPnl = posPnl1 ∧ r.freeCap = freeCap1 ∧ r.lockedMm = legLock1 ∧
        r.shortfall = sf.toNat ∧ r.valid ∧
        ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
           (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
         (SvmMktMaxFrontValid mData s → SvmMktMaxFrontValid mData s') ∧
         ((s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∨
           (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
             ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat) *
               (s.readU16 (mData + MktOff.maxFrontBps)).toNat)) ∧
        (∃ haircut : Nat,
          haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat +
            (s.readU64 (mData + MktOff.realizedPool)).toNat +
            (s'.readU64 (mData + MktOff.insFronted)).toNat + r.loss + bufCharge =
          (s.readU64 (mData + MktOff.totalPosPnl)).toNat +
            (s'.readU64 (mData + MktOff.realizedPool)).toNat +
            (s.readU64 (mData + MktOff.insFronted)).toNat + r.gain + r.shortfall) ∧
        (s'.readU64 (lp + LegOff.cachedMm)).toNat = marginWithFloorActiveNat side rawB.toNat
          (mulDivNat rawB.toNat (s.readU64 (mData + adlOff)).toNat ADL_ONE.toNat)
          (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.mmBps)).toNat
          (s.readU64 (mData + MktOff.minMm)).toNat ∧
        (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
        ((s'.readU64 (lp + LegOff.lockedMm)).toNat = (s'.readU64 (lp + LegOff.cachedMm)).toNat ∨ (s'.readU64 (fData + PflOff.capital)).toNat = 0) ∧
        (0 < sf.toNat → (s'.readU64 (fData + PflOff.capital)).toNat = 0 ∧ (s'.readU64 (lp + LegOff.lockedMm)).toNat = 0 ∧ (s'.readU64 (lp + LegOff.posPnl)).toNat = 0) ∧
        (s'.readU64 (lp + LegOff.posPnl)).toNat ≤ r.posPnl + r.gain ∧
        freeCap1 + legLock1 ≤ (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (lp + LegOff.lockedMm)).toNat + r.loss ∧
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (lp + LegOff.posPnl)).toNat + r.loss ≤
          freeCap1 + legLock1 + r.posPnl + r.gain + sf.toNat := by
    intro sMid pp1 sf1 gain loss1 hSpM hSideM hRawM hAdlM hMpM hMmM hMinM hP4M hBalM hLbM hZeroM hPpLe hSfLe hLossEq hGainLe hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s1, hEK, hTail⟩; rw [storeU64_ok_iff] at hEK; subst s1
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp2, s2, hReal, hTail⟩
    have hSp1 : StackRoom (sMid.writeU64 (lp + LegOff.entryK) kSide) 48 := by unfold StackRoom; exact hSpM
    have hR := kernel_realizeWinnerPnl_spec dData mData fData pp1 pp2 (sMid.writeU64 (lp + LegOff.entryK) kSide) s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hStP, hTail⟩; rw [storeU64_ok_iff] at hStP; subst s3
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s4, hSy, hRet⟩; rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    have hSp2 : StackRoom (s2.writeU64 (lp + LegOff.posPnl) pp2) 40 := by
      have h1 := hR.2.1.room_after (need := 40) hSpM; unfold StackRoom at h1 ⊢; exact h1
    have hSyL := kernel_syncLegMargins_liq_spec mData fData slotIdx curSlot _ s4 hm hf hIdx hSp2 hSy
    have hSyOut := (kernel_syncLegMargins_spec mData fData slotIdx curSlot _ s4 hf hIdx hSp2 hSy).1
    have hEqEK_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + o) = sMid.readU64 (mData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
        mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hin) (hm.inSpan_sub hf' hx)
    have hEqEK_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.headerSize.toNat →
        (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (fData + o) = sMid.readU64 (fData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_F o (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)) fun x hx =>
        mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub hf' hx)
    have hEqEK_L64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.entryK, size := 8 } = true →
        (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (lp + o) = sMid.readU64 (lp + o) := fun o hf' hd' =>
      readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
        mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV hf' (by decide) hd' hx)
    have hEqEK_L8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat →
        ({ off := o, size := 1 } : FieldSpan).disjoint { off := LegOff.entryK, size := 8 } = true →
        (sMid.writeU64 (lp + LegOff.entryK) kSide).readU8 (lp + o) = sMid.readU8 (lp + o) := fun o hf' hd' =>
      mem_writeU64_outside_span sMid _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV hf' (by decide) hd' (hIn1 o))
    have hRDisjLp : ∀ x, inSpan lp PflOff.legStride x → ¬ RealizeWinnerFootprint dData mData fData x := fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp hx (hHdrV.inSpan_sub (by decide) h)
    have hEq2_L64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → s2.readU64 (lp + o) = (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (lp + o) := fun o hf' =>
      hLpV.memEqOutside_readU64 hf' hR.1 fun x hx => hRDisjLp x (hLpV.inSpan_sub hf' hx)
    have hEq2_L8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat → s2.readU8 (lp + o) = (sMid.writeU64 (lp + LegOff.entryK) kSide).readU8 (lp + o) := fun o hf' =>
      hLpV.memEqOutside_readU8 hf' hR.1 (hRDisjLp _ (hLpV.inSpan_sub (w := 1) hf' (hIn1 o)))
    have hEq2_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true →
        s2.readU64 (mData + o) = (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 =>
      hm.memEqOutside_readU64 hf' hR.1 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d3 hx h
        · exact spanValid_field_disj hm hf' (by decide) d4 hx h
        · exact spanValid_field_disj hm hf' (by decide) d5 hx h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d2 hx h
        · exact spanValid_field_disj hm hf' (by decide) d1 hx h
        · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
    have hEq4_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s4.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' => by
      rw [hm.memEqOutside_readU64 hf' hSyOut fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub hf' hx),
          readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
            mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
              not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hin) (hm.inSpan_sub hf' hx)]
    have hEq3_F : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
    have hEq3_L : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
    have hEq3_Side : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU8 (lp + LegOff.side) = side := by
      have hW : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU8 (lp + LegOff.side) = s2.readU8 (lp + LegOff.side) :=
        mem_writeU64_outside_span s2 _ _ _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 LegOff.side))
      rw [hW, hEq2_L8 LegOff.side (by decide), hEqEK_L8 LegOff.side (by decide) (by decide), hSideM]
    have hEq3_Raw : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU64 (lp + LegOff.rawBasis) = rawB := by
      rw [readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
            mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
          hEq2_L64 LegOff.rawBasis (by decide), hEqEK_L64 LegOff.rawBasis (by decide) (by decide), hRawM]
    have hSyPp : s4.readU64 (lp + LegOff.posPnl) = pp2 :=
      (kernel_syncLegMargins_preserves_posPnl mData fData slotIdx curSlot _ s4 hf hIdx hSp2 hSy).trans
        (SvmState.readU64_writeU64_same _ _ _)
    have hEq2_Lock : s2.readU64 (lp + LegOff.lockedMm) = sMid.readU64 (lp + LegOff.lockedMm) := by
      rw [hEq2_L64 LegOff.lockedMm (by decide), hEqEK_L64 LegOff.lockedMm (by decide) (by decide)]
    have hEq3_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true →
        (s2.writeU64 (lp + LegOff.posPnl) pp2).readU64 (mData + o) = sMid.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 => by
      rw [readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
            mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
              not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) hin) (hm.inSpan_sub hf' hx),
          hEq2_M o hf' d1 d2 d3 d4 d5, hEqEK_M o hf']
    have hAdlD1 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true := by dsimp [adlOff]; split <;> decide
    have hAdlD2 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true := by dsimp [adlOff]; split <;> decide
    have hAdlD3 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true := by dsimp [adlOff]; split <;> decide
    have hAdlD4 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true := by dsimp [adlOff]; split <;> decide
    have hAdlD5 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.cumFronted, size := 8 } = true := by dsimp [adlOff]; split <;> decide
    have hSyM_Eq := hSyL.2.1 (by rw [hEq3_Side]; exact hSideNe) (by rw [hEq3_Raw]; exact hRawPos)
    rw [hEq3_Side, hEq3_Raw, hEq3_M adlOff hAdlFit hAdlD1 hAdlD2 hAdlD3 hAdlD4 hAdlD5, hAdlM,
        hEq3_M MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMpM,
        hEq3_M MktOff.mmBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMmM,
        hEq3_M MktOff.minMm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMinM] at hSyM_Eq
    have hSyBal := hSyL.2.2.2
    rw [hEq3_L, hEq3_F, hEq2_Lock] at hSyBal
    have hSyCapLock : (s4.readU64 (fData + PflOff.capital)).toNat + (s4.readU64 (lp + LegOff.lockedMm)).toNat =
        (s2.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (lp + LegOff.lockedMm)).toNat := by
      dsimp only [lp] at hSyBal ⊢; omega
    rcases hR with ⟨_, _, hR_pp, hR_fC, _, _, _, _, _, hR_hair, hR_ppEq, _⟩
    have hPayEq := kernel_realizeWinnerPnl_pay_eq dData mData fData pp1 pp2
      (sMid.writeU64 (lp + LegOff.entryK) kSide) s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    rw [hEqEK_F PflOff.capital (by decide)] at hR_fC hPayEq hR_ppEq
    have hRZero : pp1 = 0 → pp2 = 0 ∧ (s2.readU64 (fData + PflOff.capital)).toNat = (sMid.readU64 (fData + PflOff.capital)).toNat := fun hPp0 => by
      subst hPp0
      have h0N : (0 : UInt64).toNat = 0 := rfl
      rcases hR_pp with h | h <;> exact ⟨h, by rw [h, h0N] at hPayEq; omega⟩
    have hCap2Mon : (sMid.readU64 (fData + PflOff.capital)).toNat ≤ (s2.readU64 (fData + PflOff.capital)).toNat := hR_fC
    have hPp2Le : pp2.toNat ≤ pp1.toNat := by
      rcases hR_pp with h | h
      · rw [h]; exact Nat.zero_le _
      · rw [h]; exact Nat.le_refl _
    have hPpPay : pp2.toNat + ((s2.readU64 (fData + PflOff.capital)).toNat - (sMid.readU64 (fData + PflOff.capital)).toNat) ≤ pp1.toNat := by
      omega
    have hLockEqAct : (s4.readU64 (lp + LegOff.lockedMm)).toNat = (s4.readU64 (lp + LegOff.cachedMm)).toNat ∨
        (s4.readU64 (fData + PflOff.capital)).toNat = 0 := by
      rcases hActive.2 with h | h
      · left; exact congrArg UInt64.toNat h
      · right; exact congrArg UInt64.toNat h
    rw [hEqEK_F PflOff.capital (by decide),
        hEqEK_M MktOff.totalPosPnl (by decide), hEqEK_M MktOff.realizedPool (by decide),
        hEqEK_M MktOff.insFronted (by decide), ← hEq4_M MktOff.totalPosPnl (by decide),
        ← hEq4_M MktOff.realizedPool (by decide), ← hEq4_M MktOff.insFronted (by decide)] at hR_hair
    let hcR := (pp1.toNat - pp2.toNat) - ((s2.readU64 (fData + PflOff.capital)).toNat - (sMid.readU64 (fData + PflOff.capital)).toNat)
    refine ⟨⟨pflKey, mktKey, slotIdx.toNat, side, rawB.toNat, entryK.toNat, kSide.toNat,
        posPnl1, freeCap1, legLock1, loss1, gain, sf.toNat⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨hLossEq, hGainLe, hSfLe⟩,
      ⟨hSpec.2.2.2.1.1, hSpec.2.2.2.1.2.2.1, hSpec.2.2.2.1.2.2.2.1⟩,
      ⟨hcR, by dsimp only [hcR, bufCharge]; omega⟩,
      hSyM_Eq, hSyL.2.2.1, hLockEqAct, fun hSf => ?_,
      by rw [hSyPp]; dsimp only; omega, by dsimp only; omega, by rw [hSyPp]; dsimp only; omega⟩
    have ⟨hFC0, hLL0, hP0⟩ := hZeroM hSf
    have ⟨hPp2_0, hCap2_0⟩ := hRZero (UInt64.toNat_inj.mp hP0)
    refine ⟨by omega, by omega, by rw [hSyPp, hPp2_0]; rfl⟩
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hOpen : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true :=
    Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hSideNe, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hRawPos)⟩
  simp only [hOpen, ↓reduceIte] at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  by_cases hWin : s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)) >
      s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
  · have hGtN : entryK.toNat < kSide.toNat := UInt64.lt_iff_toNat_lt.mp hWin
    simp only [hWin, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨rawG, s1, hMd, hok⟩
    have ⟨hGNat, hAcc1, hSt1⟩ := mulDiv64Sat_spec rawB (kSide - entryK) (POS_SCALE * K_SCALE) rawG s s1 (hSp.mono (by omega)) (by decide) hMd
    rw [u64_sub_toNat_noWrap (Nat.le_of_lt hGtN)] at hGNat
    rw [bind_ok_iff] at hok; rcases hok with ⟨pp1, s2, hCred, hok⟩
    have ⟨hGLe, hPp1, hMP2, hSp2, hMB2⟩ := creditSatGain_spec mData (s.readU64 (lp + LegOff.posPnl)) rawG pp1 s1 s2 hm hCred
    have hSpRoom2 : StackRoom s2 48 := by
      have h1 := hSt1.room_after (need := 48) hSp; unfold StackRoom at h1 ⊢; rw [hSp2]; exact h1
    have hEqM2 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' hdj => by
      rw [readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMB2 x (spanValid_field_disj hm hf' (by decide) hdj hx),
          hm.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)]
    have hEqF2 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s2.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' => by
      rw [readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hMB2 x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx),
          hf.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)]
    have hEqL64_2 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → s2.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' => by
      rw [readU64_eq_of_memEqRange (hNW_L o hf') fun x hx => hMB2 x (spanValid_disj_other_acct hLpV hm hf' (by decide) (spansDisjoint_symm hDisjMLp) hx),
          hLpV.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)]
    have hEqL8_2 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat → s2.readU8 (lp + o) = s.readU8 (lp + o) := fun o hf' =>
      (hMB2 _ (spanValid_disj_other_acct hLpV hm (w1 := 1) hf' (by decide) (spansDisjoint_symm hDisjMLp) (hIn1 o))).trans
        (hLpV.memEqOutside_readU8 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun h => h))
    have hEqMP_A : s1.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
      hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h)
    let gainReal := (Program.satAddGain rawG (s.readU64 (lp + LegOff.posPnl)) (s1.readU64 (mData + MktOff.totalPosPnl))).toNat
    have hAdlDj : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true := by dsimp [adlOff]; split <;> decide
    have h0N : (0 : UInt64).toNat = 0 := rfl
    exact hTailLiq s2 pp1 0 gainReal 0 hSpRoom2 (hEqL8_2 LegOff.side (by decide)) (hEqL64_2 LegOff.rawBasis (by decide))
      (hEqM2 adlOff hAdlFit hAdlDj) (hEqM2 MktOff.markPrice (by decide) (by decide))
      (hEqM2 MktOff.mmBps (by decide) (by decide)) (hEqM2 MktOff.minMm (by decide) (by decide))
      (by dsimp only [gainReal]; rw [hMP2, hEqMP_A, hEqM2 MktOff.realizedPool (by decide) (by decide), hEqM2 MktOff.insFronted (by decide) (by decide), h0N, Nat.zero_min]; omega)
      (by rw [hEqF2 PflOff.capital (by decide), hEqL64_2 LegOff.lockedMm (by decide), hPp1, h0N]; dsimp only [gainReal]; omega)
      (by rw [hEqF2 PflOff.capital (by decide), hEqL64_2 LegOff.lockedMm (by decide)]; exact Nat.le_refl _)
      (fun h => absurd h (by omega))
      (by rw [hPp1]; exact Nat.le_refl _) (by rw [h0N]; exact Nat.zero_le _)
      (by split; { rename_i hC; omega }; { rfl })
      (by split; { exact Nat.le_trans hGLe (by rw [hGNat]; exact Nat.le_refl _) }; { rename_i hC; exact absurd ⟨hSideNe, hRawPos, hGtN⟩ hC }) hok
  · simp only [hWin, ↓reduceIte] at hok
    by_cases hLoss : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) >
        s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))
    · have hLtN : kSide.toNat < entryK.toNat := UInt64.lt_iff_toNat_lt.mp hLoss
      simp only [hLoss, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨lossU, s1, hMd, hok⟩
      have ⟨hLNat, hAcc1, hSt1⟩ := mulDiv64CeilSat_spec rawB (entryK - kSide) (POS_SCALE * K_SCALE) lossU s s1 (hSp.mono (by omega)) (by decide) hMd
      rw [u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)] at hLNat
      rw [bind_ok_iff] at hok; rcases hok with ⟨⟨pp1, sf1⟩, s2, hFw, hok⟩
      have hF := kernel_settleFirewallLoss_spec dData mData fData lp _ lossU pp1 sf1 allowBankrupt s1 s2 hd hm hf slotIdx hIdx rfl hDM hDF hMF hFw
      have hFL := kernel_settleFirewallLoss_legLock_spec dData mData fData lp _ lossU pp1 sf1 allowBankrupt s1 s2 hd hm hf slotIdx hIdx rfl hDM hDF hMF hFw
      rcases hF with ⟨hFMem, hFSp, _, _, _, _, _, _, _, hSfLe, _, _, _, _, hP4B, hPos2Eq, _, _, _, _, _⟩
      have hWindTail : ∃ s3, memEqOutside s3.mem s2.mem (inSpan (mData + MktOff.status) 1) ∧
          s3.stackSp = s2.stackSp ∧
          (do
            storeU64 lp LegOff.entryK kSide
            let posPnl2 ← Program.realizeWinnerPnl dData mData fData pp1
            storeU64 lp LegOff.posPnl posPnl2
            Program.syncLegMargins mData fData slotIdx curSlot
            return sf1) s3 = .ok sf s' := by
        dsimp only at hok
        by_cases hSfPos : sf1 > 0
        · simp only [hSfPos, ↓reduceIte] at hok
          have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
          rcases ite_sol_cases hok with hWD | hNoWD
          · rw [bind_ok_iff] at hWD; rcases hWD with ⟨_, s3, hSt1, hTail⟩; rw [storeU8_ok_iff] at hSt1
            exact ⟨s3, fun x hx => by rw [hSt1, mem_writeU8_outside s2 _ x STATUS_WINDDOWN hx], by rw [hSt1]; rfl, hTail⟩
          · exact ⟨s2, memEqOutside_refl _ _, rfl, hNoWD⟩
        · simp only [hSfPos, ↓reduceIte] at hok
          exact ⟨s2, memEqOutside_refl _ _, rfl, hok⟩
      rcases hWindTail with ⟨s3, hR3Mem, hR3Sp, hok⟩
      have hSp3 : StackRoom s3 48 := by
        have h1 := hSt1.room_after (need := 48) hSp; unfold StackRoom at h1 ⊢; rw [hR3Sp, hFSp]; exact h1
      have hEq1F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s1.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
        hf.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)
      have hEq1M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
        hm.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)
      have hEq1L64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → s1.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' =>
        hLpV.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)
      have hEq1L8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat → s1.readU8 (lp + o) = s.readU8 (lp + o) := fun o hf' =>
        hLpV.memEqOutside_readU8 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun h => h)
      have hEq3F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s3.readU64 (fData + o) = s2.readU64 (fData + o) := fun o hf' =>
        readU64_eq_of_memEqRange (hNW_F o hf') fun x hx =>
          hR3Mem x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx)
      have hEq3L64_2 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → s3.readU64 (lp + o) = s2.readU64 (lp + o) := fun o hf' =>
        readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
          hR3Mem x (spanValid_disj_other_acct hLpV hm hf' (by decide) (spansDisjoint_symm hDisjMLp) hx)
      have hEq3L8_2 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat → s3.readU8 (lp + o) = s2.readU8 (lp + o) := fun o hf' =>
        hR3Mem _ (spanValid_disj_other_acct hLpV hm (w1 := 1) hf' (by decide) (spansDisjoint_symm hDisjMLp) (hIn1 o))
      have hEq3M_2 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.status, size := 1 } = true →
          s3.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' hdj =>
        readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hR3Mem x (spanValid_field_disj hm hf' (by decide) hdj hx)
      have hFwDisjLp : ∀ o w : UInt64, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
          ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
          ∀ x, inSpan (lp + o) w x → ¬ SettleFirewallFootprint dData mData fData lp allowBankrupt x := fun o w hf' hd' x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
        · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
        · exact spanValid_field_disj hLpV hf' (by decide) hd' hx h
        · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
      have hFwDisjM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.buffer, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumRepaid, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumBadDebtPaid, size := 8 } = true →
          ∀ x, inSpan (mData + o) 8 x → ¬ SettleFirewallFootprint dData mData fData lp allowBankrupt x := fun o hf' d1 d2 d3 d4 d5 d6 d7 x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h | h | h⟩
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d4 hx h
        · exact spanValid_field_disj hm hf' (by decide) d5 hx h
        · exact spanValid_field_disj hm hf' (by decide) d6 hx h
        · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
        · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
        · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d3 hx h
        · exact spanValid_field_disj hm hf' (by decide) d1 hx h
        · exact spanValid_field_disj hm hf' (by decide) d2 hx h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d7 hx h
      have hEq3M_0 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.status, size := 1 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.buffer, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumRepaid, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.cumBadDebtPaid, size := 8 } = true →
          s3.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d0 d1 d2 d3 d4 d5 d6 d7 => by
        rw [hEq3M_2 o hf' d0, readU64_eq_of_memEqRange (hNW_M o hf') (fun x hx => hFMem x (hFwDisjM o hf' d1 d2 d3 d4 d5 d6 d7 x hx)), hEq1M o hf']
      have hEq3L64_0 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
          s3.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' hd' => by
        rw [hEq3L64_2 o hf', readU64_eq_of_memEqRange (hNW_L o hf') (fun x hx => hFMem x (hFwDisjLp o 8 hf' hd' x hx)), hEq1L64 o hf']
      have hEq3L8_0 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat →
          ({ off := o, size := 1 } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
          s3.readU8 (lp + o) = s.readU8 (lp + o) := fun o hf' hd' =>
        (hEq3L8_2 o hf').trans ((hFMem _ (hFwDisjLp o 1 hf' hd' _ (hIn1 o))).trans (hEq1L8 o hf'))
      have hAdlDjS : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.status, size := 1 } = true := by dsimp [adlOff]; split <;> decide
      have hAdlDj1 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true := by dsimp [adlOff]; split <;> decide
      have hAdlDj2 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.buffer, size := 8 } = true := by dsimp [adlOff]; split <;> decide
      have hAdlDj3 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true := by dsimp [adlOff]; split <;> decide
      have hAdlDj4 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true := by dsimp [adlOff]; split <;> decide
      have hAdlDj5 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true := by dsimp [adlOff]; split <;> decide
      have hAdlDj6 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.cumRepaid, size := 8 } = true := by dsimp [adlOff]; split <;> decide
      have hAdlDj7 : ({ off := adlOff, size := 8 } : FieldSpan).disjoint { off := MktOff.cumBadDebtPaid, size := 8 } = true := by dsimp [adlOff]; split <;> decide
      rw [hEq1F PflOff.capital (by decide), hEq1L64 LegOff.lockedMm (by decide)] at hFL
      rw [hEq1L64 LegOff.lockedMm (by decide)] at hSfLe
      rw [hEq1M MktOff.totalPosPnl (by decide), hEq1M MktOff.realizedPool (by decide), hEq1M MktOff.insFronted (by decide), hEq1M MktOff.buffer (by decide)] at hP4B
      have hPp1Le : pp1.toNat ≤ posPnl1 := by dsimp only [posPnl1, lp]; omega
      have hLossC : (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
          then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0) = lossU.toNat := by
        split
        · exact hLNat.symm
        · rename_i hn; exact absurd ⟨hSideNe, hRawPos, hLtN⟩ hn
      exact hTailLiq s3 pp1 sf1 0 lossU.toNat hSp3
        (hEq3L8_0 LegOff.side (by decide) (by decide)) (hEq3L64_0 LegOff.rawBasis (by decide) (by decide))
        (hEq3M_0 adlOff hAdlFit hAdlDjS hAdlDj1 hAdlDj2 hAdlDj3 hAdlDj4 hAdlDj5 hAdlDj6 hAdlDj7)
        (hEq3M_0 MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hEq3M_0 MktOff.mmBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hEq3M_0 MktOff.minMm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by rw [hEq3M_2 MktOff.totalPosPnl (by decide) (by decide), hEq3M_2 MktOff.realizedPool (by decide) (by decide),
                hEq3M_2 MktOff.insFronted (by decide) (by decide)]; omega)
        (by rw [hEq3F PflOff.capital (by decide), hEq3L64_2 LegOff.lockedMm (by decide)]; dsimp only [posPnl1, legLock1, lp] at hFL ⊢; omega)
        (by rw [hEq3F PflOff.capital (by decide), hEq3L64_2 LegOff.lockedMm (by decide)]; dsimp only [legLock1, lp] at hFL ⊢; omega)
        (fun hSf => by
          have ⟨h1, h2, h3⟩ := hFL.2.2 hSf
          rw [hEq3F PflOff.capital (by decide), hEq3L64_2 LegOff.lockedMm (by decide)]; exact ⟨h1, h2, h3⟩)
        (by omega) (by
          dsimp only [posPnl1, freeCap1, legLock1, lp] at hFL ⊢
          rcases (by omega : sf1.toNat = 0 ∨ 0 < sf1.toNat) with hZ | hP
          · omega
          · have := hFL.2.2 hP; omega) hLossC.symm (by omega) hok
    · simp only [hLoss, ↓reduceIte] at hok
      have h0N : (0 : UInt64).toNat = 0 := rfl
      have hLeE : kSide.toNat ≥ entryK.toNat :=
        Nat.le_of_not_lt fun hlt => hLoss (UInt64.lt_iff_toNat_lt.mpr hlt)
      have hLeK : entryK.toNat ≥ kSide.toNat :=
        Nat.le_of_not_lt fun hlt => hWin (UInt64.lt_iff_toNat_lt.mpr hlt)
      exact hTailLiq s (s.readU64 (lp + LegOff.posPnl)) 0 0 0 (hSp.mono (by omega))
        rfl rfl rfl rfl rfl rfl
        (by rw [h0N, Nat.zero_min]) (by rw [h0N]) (by omega)
        (fun h => absurd h (by omega)) (by omega) (by rw [h0N]; exact Nat.zero_le _)
        (by split; { rename_i hC; omega }; { rfl })
        (by split; { rename_i hC; omega }; { exact Nat.le_refl _ }) hok

/-! #### Kernel 9: `applyExecSpread`, `validateMatcherHeader`, `validateMatcherLeg` (M1–M3) -/

def ApplySpreadFootprint (fLData fSData : Ptr) : UInt64 → Prop :=
  fun x => inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x

/-- SVM-state reader for `Program.applyExecSpread`'s opening spread cap (`imBps - mmBps`). -/
def svmMktOpenSpreadCapBps (mData : Ptr) (s : SvmState) : UInt64 :=
  s.readU64 (mData + MktOff.imBps) - s.readU64 (mData + MktOff.mmBps)

theorem kernel_applyExecSpread_spec (mData fLData fSData qty execPrice : UInt64)
    (clampSpread : Bool) (s s' : SvmState)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 16)
    (hok : Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (ApplySpreadFootprint fLData fSData)) ∧
    StackStep s s' 16 ∧
    (s'.readU64 (fLData + PflOff.capital)).toNat + (s'.readU64 (fSData + PflOff.capital)).toNat =
      (s.readU64 (fLData + PflOff.capital)).toNat + (s.readU64 (fSData + PflOff.capital)).toNat ∧
    (clampSpread = true → execPrice ≠ 0 →
      natAbsDiff execPrice.toNat (s.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (s.readU64 (mData + MktOff.markPrice)).toNat
          (svmMktOpenSpreadCapBps mData s).toNat BPS_DEN.toNat) ∧
    (∃ spreadLPaid spreadSPaid : Nat,
      spreadLPaid + spreadSPaid ≤
        (if execPrice.toNat = 0 ∨ execPrice.toNat = (s.readU64 (mData + MktOff.markPrice)).toNat then 0
         else mulDivCeilNat qty.toNat
           (natAbsDiff execPrice.toNat (s.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat) ∧
      (s'.readU64 (fLData + PflOff.capital)).toNat + spreadLPaid =
        (s.readU64 (fLData + PflOff.capital)).toNat + spreadSPaid ∧
      (s'.readU64 (fSData + PflOff.capital)).toNat + spreadSPaid =
        (s.readU64 (fSData + PflOff.capital)).toNat + spreadLPaid) := by
  have hNWL := (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have hNWS := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  unfold Program.applyExecSpread at hok
  by_cases hE0 : execPrice = 0
  · simp only [hE0, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, StackStep.refl s 16, rfl, fun _ hne => absurd hE0 hne,
      ⟨0, 0, Nat.zero_le _, by omega, by omega⟩⟩
  · have hE0f : (execPrice == 0) = false := beq_false_of_ne hE0
    simp only [hE0f, Bool.false_eq_true, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    let markP := s.readU64 (mData + MktOff.markPrice)
    by_cases hEqM : execPrice = markP
    · have hEqMt : (execPrice == s.readU64 (mData + MktOff.markPrice)) = true := beq_iff_eq.mpr hEqM
      simp only [hEqMt, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, StackStep.refl s 16, rfl, fun _ _ => by
        dsimp only [markP] at hEqM; rw [hEqM]; unfold natAbsDiff; simp,
        ⟨0, 0, Nat.zero_le _, by omega, by omega⟩⟩
    · have hEqMf : (execPrice == s.readU64 (mData + MktOff.markPrice)) = false := beq_false_of_ne hEqM
      simp only [hEqMf, Bool.false_eq_true, ↓reduceIte] at hok
      have hNotZeroOrEq : ¬ (execPrice.toNat = 0 ∨ execPrice.toNat = markP.toNat) := by
        rintro (h0 | heq)
        · exact hE0 (UInt64.toNat_inj.mp h0)
        · exact hEqM (UInt64.toNat_inj.mp heq)
      let diff := if execPrice > markP then execPrice - markP else markP - execPrice
      have hDiffNat : diff.toNat = natAbsDiff execPrice.toNat markP.toNat := by
        dsimp only [diff]; unfold natAbsDiff
        by_cases hgt : execPrice > markP
        · have hlt := UInt64.lt_iff_toNat_lt.mp hgt
          simp only [hgt, ↓reduceIte, u64_sub_toNat_noWrap (Nat.le_of_lt hlt)]
          split <;> omega
        · have hle : execPrice.toNat ≤ markP.toNat := Nat.le_of_not_lt fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
          simp only [hgt, ↓reduceIte, u64_sub_toNat_noWrap hle]
          split <;> omega
      -- Step 1: optional `if clampSpread` check
      have hStep1 : ∃ s1, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
          (clampSpread = true →
            natAbsDiff execPrice.toNat markP.toNat ≤
              mulDivNat markP.toNat (svmMktOpenSpreadCapBps mData s).toNat BPS_DEN.toNat) ∧
          (do
            let spread ← Math.mulDiv64Ceil qty diff POS_SCALE
            if spread > 0 then
              if execPrice > markP then do
                let cL ← loadU64 fLData PflOff.capital
                SolanaM.require (cL ≥ spread) PErr.insufficientFunds
                storeU64 fLData PflOff.capital (cL - spread)
                Program.addU64At fSData PflOff.capital spread
              else do
                let cS ← loadU64 fSData PflOff.capital
                SolanaM.require (cS ≥ spread) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cS - spread)
                Program.addU64At fLData PflOff.capital spread
            else pure ()) s1 = .ok () s' := by
        cases clampSpread
        · simp only [Bool.false_eq_true, ↓reduceIte] at hok
          exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 8, fun h => Bool.noConfusion h, hok⟩
        · simp only [↓reduceIte] at hok
          have hok := bind_loadU64_ok hok
          have hok := bind_loadU64_ok hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨maxSlip, s1, hMul, hok⟩
          have ⟨hReq, hTail⟩ := bind_require_ok hok
          have ⟨_, hSlipNat, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec markP _ BPS_DEN maxSlip s s1 (hSp.mono (by omega)) hMul
          have hLe : diff.toNat ≤ maxSlip.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq)
          exact ⟨s1, hAcc1, hSt1, fun _ => by
            unfold svmMktOpenSpreadCapBps
            rw [← MathSpecs.floorMulDiv_eq_mulDivNat, ← hDiffNat, ← hSlipNat]; exact hLe, hTail⟩
      rcases hStep1 with ⟨s1, hAcc1, hSt1, hClamp, hTail⟩
      have hSp1 : StackRoom s1 8 := hSt1.room_after (need := 8) hSp
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨spread, s2, hCeil, hTail⟩
      have ⟨hPosScale, hSprEq, _, _, _, hSt2, hAcc2, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec qty diff POS_SCALE spread s1 s2 hSp1 hCeil
      have hSprNat : spread.toNat = mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat markP.toNat) POS_SCALE.toNat := by
        rw [hSprEq, MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hPosScale, hDiffNat]
      have hAcc02 : AccMemUnchanged s s2 := fun x hx => (hAcc2 x hx).trans (hAcc1 x hx)
      have hSt02 : StackStep s s2 16 := hSt1.trans hSt2
      have hCL2 : s2.readU64 (fLData + PflOff.capital) = s.readU64 (fLData + PflOff.capital) :=
        hfL.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc02 (fun _ h => Or.inl h)) (fun _ _ h => h)
      have hCS2 : s2.readU64 (fSData + PflOff.capital) = s.readU64 (fSData + PflOff.capital) :=
        hfS.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc02 (fun _ h => Or.inl h)) (fun _ _ h => h)
      by_cases hPos : spread > 0
      · simp only [hPos, ↓reduceIte] at hTail
        by_cases hGt : execPrice > markP
        · simp only [hGt, ↓reduceIte] at hTail
          have hTail := bind_loadU64_ok hTail
          have ⟨hGe, hTail⟩ := bind_require_ok hTail
          have hGeN : spread.toNat ≤ (s2.readU64 (fLData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
          rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hStL, hAddS⟩
          rw [storeU64_ok_iff] at hStL; subst s3
          have ⟨hMS, hSpS, hRS⟩ := addU64At_step hfS (by decide) hAddS
          have hCS3 : (s2.writeU64 (fLData + PflOff.capital) (s2.readU64 (fLData + PflOff.capital) - spread)).readU64 (fSData + PflOff.capital) = s2.readU64 (fSData + PflOff.capital) :=
            readU64_eq_of_memEqRange hNWS fun x hx => mem_writeU64_outside_span s2 _ x _ hNWL fun hin =>
              spanValid_disj_other_acct hfL hfS (by decide) (by decide) hLS hin hx
          have hCL' : s'.readU64 (fLData + PflOff.capital) = s2.readU64 (fLData + PflOff.capital) - spread := by
            have h1 : s'.readU64 (fLData + PflOff.capital) = (s2.writeU64 (fLData + PflOff.capital) (s2.readU64 (fLData + PflOff.capital) - spread)).readU64 (fLData + PflOff.capital) :=
              readU64_eq_of_memEqRange hNWL fun x hx => hMS x (spanValid_disj_other_acct hfL hfS (by decide) (by decide) hLS hx)
            rw [h1, SvmState.readU64_writeU64_same]
          rw [hCS3] at hRS
          refine ⟨fun x hx => ?_, by unfold StackStep at hSt02 ⊢; rw [hSpS]; exact hSt02,
            by rw [hCL', u64_sub_toNat_noWrap hGeN, hRS]; rw [hCL2] at hGeN ⊢; rw [hCS2]; omega,
            fun hc _ => hClamp hc,
            ⟨spread.toNat, 0, by dsimp only [markP] at hNotZeroOrEq; simp only [hNotZeroOrEq, ↓reduceIte, Nat.add_zero, hSprNat]; exact Nat.le_refl _,
              by rw [hCL', u64_sub_toNat_noWrap hGeN, hCL2] at *; omega,
              by rw [hRS, hCS2]; omega⟩⟩
          rw [hMS x (fun h => hx (Or.inr (Or.inr h))),
              mem_writeU64_outside_span s2 _ x _ hNWL (fun h => hx (Or.inr (Or.inl h))),
              hAcc02 x (fun h => hx (Or.inl h))]
        · simp only [hGt, ↓reduceIte] at hTail
          have hTail := bind_loadU64_ok hTail
          have ⟨hGe, hTail⟩ := bind_require_ok hTail
          have hGeN : spread.toNat ≤ (s2.readU64 (fSData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
          rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hStS, hAddL⟩
          rw [storeU64_ok_iff] at hStS; subst s3
          have ⟨hML, hSpL, hRL⟩ := addU64At_step hfL (by decide) hAddL
          have hCL3 : (s2.writeU64 (fSData + PflOff.capital) (s2.readU64 (fSData + PflOff.capital) - spread)).readU64 (fLData + PflOff.capital) = s2.readU64 (fLData + PflOff.capital) :=
            readU64_eq_of_memEqRange hNWL fun x hx => mem_writeU64_outside_span s2 _ x _ hNWS fun hin =>
              spanValid_disj_other_acct hfL hfS (by decide) (by decide) hLS hx hin
          have hCS' : s'.readU64 (fSData + PflOff.capital) = s2.readU64 (fSData + PflOff.capital) - spread := by
            have h1 : s'.readU64 (fSData + PflOff.capital) = (s2.writeU64 (fSData + PflOff.capital) (s2.readU64 (fSData + PflOff.capital) - spread)).readU64 (fSData + PflOff.capital) :=
              readU64_eq_of_memEqRange hNWS fun x hx => hML x (spanValid_disj_other_acct hfS hfL (by decide) (by decide) (spansDisjoint_symm hLS) hx)
            rw [h1, SvmState.readU64_writeU64_same]
          rw [hCL3] at hRL
          refine ⟨fun x hx => ?_, by unfold StackStep at hSt02 ⊢; rw [hSpL]; exact hSt02,
            by rw [hCS', u64_sub_toNat_noWrap hGeN, hRL]; rw [hCS2] at hGeN ⊢; rw [hCL2]; omega,
            fun hc _ => hClamp hc,
            ⟨0, spread.toNat, by dsimp only [markP] at hNotZeroOrEq; simp only [hNotZeroOrEq, ↓reduceIte, Nat.zero_add, hSprNat]; exact Nat.le_refl _,
              by rw [hRL, hCL2]; omega,
              by rw [hCS', u64_sub_toNat_noWrap hGeN, hCS2] at *; omega⟩⟩
          rw [hML x (fun h => hx (Or.inr (Or.inl h))),
              mem_writeU64_outside_span s2 _ x _ hNWS (fun h => hx (Or.inr (Or.inr h))),
              hAcc02 x (fun h => hx (Or.inl h))]
      · simp only [hPos, ↓reduceIte, pure_ok_iff] at hTail; rcases hTail with ⟨_, hs'⟩; subst s'
        exact ⟨memEqOutside_weaken hAcc02 (fun _ h => Or.inl h), hSt02, by rw [hCL2, hCS2],
          fun hc _ => hClamp hc, ⟨0, 0, Nat.zero_le _, by rw [hCL2], by rw [hCS2]⟩⟩

theorem kernel_validateMatcherHeader_spec (mcData reqSeq : UInt64) (s s' : SvmState)
    (hok : Program.validateMatcherHeader mcData reqSeq s = .ok () s') :
    s' = s ∧ s.readU32 (mcData + 0) = MAGIC_MRET ∧ s.readU32 (mcData + 4) = 0 ∧ s.readU64 (mcData + 8) = reqSeq := by
  unfold Program.validateMatcherHeader at hok
  have hok := bind_loadU32_ok hok; have hok := bind_loadU32_ok hok; have hok := bind_loadU64_ok hok
  rw [require_ok_iff] at hok; rcases hok with ⟨hc, hs'⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hs', hc.1.1, hc.1.2, hc.2⟩

theorem kernel_validateMatcherLeg_spec (legRetPtr maxQty limitPrice execPrice fillQty : UInt64)
    (takerIsBuying : UInt8) (s s' : SvmState)
    (hok : Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying s = .ok (execPrice, fillQty) s') :
    s' = s ∧ execPrice = s.readU64 (legRetPtr + 0) ∧ fillQty = s.readU64 (legRetPtr + 8) ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
    (limitPrice ≠ 0 →
      (takerIsBuying ≠ 0 → execPrice.toNat ≤ limitPrice.toNat) ∧
      (takerIsBuying = 0 → limitPrice.toNat ≤ execPrice.toNat)) := by
  unfold Program.validateMatcherLeg at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hRng, hok⟩ := bind_require_ok hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
  have hLim : s' = s ∧ execPrice = s.readU64 (legRetPtr + 0) ∧ fillQty = s.readU64 (legRetPtr + 8) ∧
      (limitPrice ≠ 0 →
        (takerIsBuying ≠ 0 → (s.readU64 (legRetPtr + 0)).toNat ≤ limitPrice.toNat) ∧
        (takerIsBuying = 0 → limitPrice.toNat ≤ (s.readU64 (legRetPtr + 0)).toNat)) := by
    by_cases hL0 : limitPrice = 0
    · have hf : (limitPrice != 0) = false := by simp [hL0]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok
      rcases hok with ⟨hP, hs'⟩
      exact ⟨hs', (Prod.mk.inj hP).1, (Prod.mk.inj hP).2, fun h => absurd hL0 h⟩
    · have ht : (limitPrice != 0) = true := bne_iff_ne.mpr hL0
      simp only [ht, ↓reduceIte] at hok
      by_cases hB : takerIsBuying = 0
      · have hbf : (takerIsBuying != 0) = false := by simp [hB]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok
        have ⟨hGe, hRet⟩ := bind_require_ok hok
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨hP, hs'⟩
        exact ⟨hs', (Prod.mk.inj hP).1, (Prod.mk.inj hP).2,
          fun _ => ⟨fun h => absurd hB h, fun _ => UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)⟩⟩
      · have hbt : (takerIsBuying != 0) = true := bne_iff_ne.mpr hB
        simp only [hbt, ↓reduceIte] at hok
        have ⟨hLe, hRet⟩ := bind_require_ok hok
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨hP, hs'⟩
        exact ⟨hs', (Prod.mk.inj hP).1, (Prod.mk.inj hP).2,
          fun _ => ⟨fun _ => UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLe), fun h => absurd h hB⟩⟩
  rcases hLim with ⟨hs', rfl, rfl, hLim⟩
  exact ⟨hs', rfl, rfl, UInt64.lt_iff_toNat_lt.mp hRng.1.1.1, UInt64.le_iff_toNat_le.mp hRng.1.1.2,
    UInt64.lt_iff_toNat_lt.mp hRng.1.2, UInt64.le_iff_toNat_le.mp hRng.2, hLim⟩

/-! #### Kernel 11: `checkFundingCfg` (Birth-Frozen External-Oracle Funding Cap) -/

theorem kernel_checkFundingCfg_spec (fundingCfg : UInt64)
    (s s' : SvmState)
    (hok : Program.checkFundingCfg fundingCfg s = .ok () s') :
    s' = s ∧
    (fundingCfg ≠ 0 →
      let maxFundBps := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
      1 ≤ maxFundBps ∧ maxFundBps ≤ MAX_FUND_8H_BPS.toNat) := by
  unfold Program.checkFundingCfg at hok
  by_cases h0 : fundingCfg = 0
  · have hf : (fundingCfg != 0) = false := by simp [h0]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩
    exact ⟨hs', fun h => absurd h0 h⟩
  · have ht : (fundingCfg != 0) = true := bne_iff_ne.mpr h0
    simp only [ht, ↓reduceIte, require_ok_iff] at hok
    rcases hok with ⟨hc, hs'⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hs', fun _ => ⟨UInt64.le_iff_toNat_le.mp hc.1, UInt64.le_iff_toNat_le.mp hc.2⟩⟩

/-- Pure helper: `mulDivNat adl d ADL_ONE ≤ d` when `adl ≤ ADL_ONE`, and
    `(if r = 0 then d else mulDivCeilNat oi d r) ≤ d` when `oi ≤ r`. -/
private theorem oracle_dk_le_step {oi r adl d : Nat}
    (hOiLe : oi ≤ r) (hAdlLe : adl ≤ ADL_ONE.toNat) :
    mulDivNat adl d ADL_ONE.toNat ≤ d ∧
    (if r = 0 then d else mulDivCeilNat oi d r) ≤ d := by
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  constructor
  · apply mulDivNat_le_of_mul_le hOnePos
    calc adl * d ≤ ADL_ONE.toNat * d := Nat.mul_le_mul_right d hAdlLe
      _ = d * ADL_ONE.toNat := Nat.mul_comm _ _
  · split
    · exact Nat.le_refl _
    · next hne =>
      have hPos : 0 < r := Nat.pos_of_ne_zero hne
      unfold mulDivCeilNat
      have h1 : oi * d + (r - 1) ≤ r * d + (r - 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right d hOiLe) _
      have h2 : (r * d + (r - 1)) / r = d := by
        rw [Nat.mul_add_div hPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      exact Nat.le_trans (Nat.div_le_div_right h1) (Nat.le_of_eq h2)

/-- Write footprint of `Program.applySidePay`: strictly `mData.{kLong, kShort}` (+ stack). -/
def ApplySidePayFootprint (mData : Ptr) : UInt64 → Prop :=
  fun x => inSpan (mData + MktOff.kLong) 8 x ∨ inSpan (mData + MktOff.kShort) 8 x

/-- **Factored Asymmetric-ADL Zero-Sum Transfer Spec (`kernel_applySidePay_spec` — Refactor #1)**:
    Single reusable spec for `Program.applySidePay mData winLong delta` proving exact `kLong'` &
    `kShort'` updates (scaled by `K_SCALE = 10_000`), exact write footprint, `StackStep 16`, and
    `|ΔkLong|, |ΔkShort| ≤ delta * K_SCALE` whenever `oiLose ≤ rLose` and `adlWin ≤ ADL_ONE`. -/
theorem kernel_applySidePay_spec (mData : Ptr) (winLong : Bool) (delta : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hSp : StackRoom s 16)
    (hok : Program.applySidePay mData winLong delta s = .ok () s') :
    let adlW := s.readU64 (mData + if winLong then MktOff.adlLong else MktOff.adlShort)
    let oiL  := s.readU64 (mData + if winLong then MktOff.oiShort else MktOff.oiLong)
    let rL   := s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong)
    let deltaK := delta.toNat * K_SCALE.toNat
    let dkW  := if delta = 0 then 0 else mulDivNat adlW.toNat deltaK ADL_ONE.toNat
    let dkL  := if delta = 0 then 0 else if rL = 0 then deltaK else mulDivCeilNat oiL.toNat deltaK rL.toNat
    memEqOutside s'.mem s.mem (MemStackOr (ApplySidePayFootprint mData)) ∧
    StackStep s s' 16 ∧
    (winLong = true →
      (s'.readU64 (mData + MktOff.kLong)).toNat = (s.readU64 (mData + MktOff.kLong)).toNat + dkW ∧
      (s'.readU64 (mData + MktOff.kShort)).toNat + dkL = (s.readU64 (mData + MktOff.kShort)).toNat) ∧
    (winLong = false →
      (s'.readU64 (mData + MktOff.kShort)).toNat = (s.readU64 (mData + MktOff.kShort)).toNat + dkW ∧
      (s'.readU64 (mData + MktOff.kLong)).toNat + dkL = (s.readU64 (mData + MktOff.kLong)).toNat) ∧
    (oiL.toNat ≤ rL.toNat → adlW.toNat ≤ ADL_ONE.toNat →
      natAbsDiff (s'.readU64 (mData + MktOff.kLong)).toNat (s.readU64 (mData + MktOff.kLong)).toNat ≤ delta.toNat * K_SCALE.toNat ∧
      natAbsDiff (s'.readU64 (mData + MktOff.kShort)).toNat (s.readU64 (mData + MktOff.kShort)).toNat ≤ delta.toNat * K_SCALE.toNat) := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.applySidePay at hok
  by_cases hd0 : delta = 0
  · subst hd0
    simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, StackStep.refl s 16,
      fun _ => ⟨by simp, by simp⟩, fun _ => ⟨by simp, by simp⟩,
      fun _ _ => ⟨by rw [natAbsDiff_self]; exact Nat.zero_le _, by rw [natAbsDiff_self]; exact Nat.zero_le _⟩⟩
  · have hd0f : (delta == 0) = false := beq_false_of_ne hd0
    simp only [hd0f, Bool.false_eq_true, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨deltaK, s0, hMulK, hok⟩
    rcases (checkedMul64_ok_iff delta K_SCALE deltaK s s0).mp hMulK with ⟨_, hDkEq, hDkK, hs0Eq⟩
    subst s0; subst deltaK
    let winKOff := if winLong then MktOff.kLong else MktOff.kShort
    let loseKOff := if winLong then MktOff.kShort else MktOff.kLong
    let adlW := s.readU64 (mData + if winLong then MktOff.adlLong else MktOff.adlShort)
    let oiL := s.readU64 (mData + if winLong then MktOff.oiShort else MktOff.oiLong)
    let rL := s.readU64 (mData + if winLong then MktOff.rawBasisShort else MktOff.rawBasisLong)
    rw [bind_ok_iff] at hok; rcases hok with ⟨vW, sa, hMul, hok⟩
    have ⟨_, hvWNat, _, _, hStA, hAccA, _, _⟩ := MathSpecs.mulDiv64_full_spec adlW (delta * K_SCALE) ADL_ONE vW s sa (hSp.mono (by omega)) hMul
    rw [MathSpecs.floorMulDiv_eq_mulDivNat, hDkK] at hvWNat
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hAddW, hok⟩
    have hWinFit : winKOff.toNat + 8 ≤ MktOff.size.toNat := by cases winLong <;> decide
    have hLoseFit : loseKOff.toNat + 8 ≤ MktOff.size.toNat := by cases winLong <;> decide
    have hWLDisj : ({ off := winKOff, size := 8 } : FieldSpan).disjoint { off := loseKOff, size := 8 } = true := by
      cases winLong <;> decide
    have hLWDisj : ({ off := loseKOff, size := 8 } : FieldSpan).disjoint { off := winKOff, size := 8 } = true := by
      cases winLong <;> decide
    have ⟨hMB, hSpB, hRW⟩ := addU64At_step hm hWinFit hAddW
    rcases do_if_val_jp_ok hok with ⟨dkL, sc, hDk, hSubL⟩
    have hSpB_r : StackRoom sb 8 := by
      have h1 := hStA.room_after (need := 8) hSp; unfold StackRoom at h1 ⊢; rw [hSpB]; exact h1
    have hDkSpec : AccMemUnchanged sb sc ∧ StackStep sb sc 8 ∧
        dkL.toNat = (if rL = 0 then delta.toNat * K_SCALE.toNat else mulDivCeilNat oiL.toNat (delta.toNat * K_SCALE.toNat) rL.toNat) := by
      by_cases hr0 : rL = 0
      · have hrt : (s.readU64 (mData + if winLong = true then MktOff.rawBasisShort else MktOff.rawBasisLong) == 0) = true := beq_iff_eq.mpr hr0
        simp only [hrt, ↓reduceIte, pure_ok_iff] at hDk; rcases hDk with ⟨rfl, hs⟩; subst sc
        exact ⟨AccMemUnchanged.refl _, StackStep.refl _ 8, by simp only [hr0, ↓reduceIte, hDkK]⟩
      · have hrf : (s.readU64 (mData + if winLong = true then MktOff.rawBasisShort else MktOff.rawBasisLong) == 0) = false := beq_false_of_ne hr0
        simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hDk
        have ⟨hRpos, hEq, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec oiL (delta * K_SCALE) rL dkL sb sc hSpB_r hDk
        rw [MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hRpos, hDkK] at hEq
        exact ⟨hAcc, hSt, by simp only [hr0, ↓reduceIte]; exact hEq⟩
    rcases hDkSpec with ⟨hAccC, hStC, hdkLNat⟩
    have ⟨hM2, hSp2, hRL⟩ := subU64At_step hm hLoseFit hSubL
    have hWinIn : ∀ x, inSpan (mData + winKOff) 8 x → ApplySidePayFootprint mData x := fun x hx => by
      cases winLong; · exact Or.inr hx
      · exact Or.inl hx
    have hLoseIn : ∀ x, inSpan (mData + loseKOff) 8 x → ApplySidePayFootprint mData x := fun x hx => by
      cases winLong; · exact Or.inl hx
      · exact Or.inr hx
    have hMOut : memEqOutside s'.mem s.mem (MemStackOr (ApplySidePayFootprint mData)) := fun x hx => by
      rw [hM2 x (fun h => hx (Or.inr (hLoseIn x h))),
          hAccC x (fun h => hx (Or.inl h)),
          hMB x (fun h => hx (Or.inr (hWinIn x h))),
          hAccA x (fun h => hx (Or.inl h))]
    have hSt02 : StackStep s s' 16 :=
      (show StackStep s sb 8 by unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA).trans
      (show StackStep sb s' 8 by unfold StackStep at hStC ⊢; rw [hSp2]; exact hStC)
    have hWinA : sa.readU64 (mData + winKOff) = s.readU64 (mData + winKOff) :=
      hm.memEqOutside_readU64 (R := fun _ => False) hWinFit (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hLoseA : sa.readU64 (mData + loseKOff) = s.readU64 (mData + loseKOff) :=
      hm.memEqOutside_readU64 (R := fun _ => False) hLoseFit (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hLoseB : sb.readU64 (mData + loseKOff) = sa.readU64 (mData + loseKOff) :=
      readU64_eq_of_memEqRange (hNW_M loseKOff hLoseFit) fun x hx =>
        hMB x (spanValid_field_disj hm hLoseFit hWinFit hLWDisj hx)
    have hWinC : sc.readU64 (mData + winKOff) = sb.readU64 (mData + winKOff) :=
      hm.memEqOutside_readU64 (R := fun _ => False) hWinFit hAccC.to_memStackOr (fun _ _ h => h)
    have hLoseC : sc.readU64 (mData + loseKOff) = sb.readU64 (mData + loseKOff) :=
      hm.memEqOutside_readU64 (R := fun _ => False) hLoseFit hAccC.to_memStackOr (fun _ _ h => h)
    have hWin2 : s'.readU64 (mData + winKOff) = sc.readU64 (mData + winKOff) :=
      readU64_eq_of_memEqRange (hNW_M winKOff hWinFit) fun x hx =>
        hM2 x (spanValid_field_disj hm hWinFit hLoseFit hWLDisj hx)
    have hWinEq : (s'.readU64 (mData + winKOff)).toNat = (s.readU64 (mData + winKOff)).toNat + mulDivNat adlW.toNat (delta.toNat * K_SCALE.toNat) ADL_ONE.toNat := by
      rw [hWin2, hWinC, hRW, hWinA, hvWNat]
    have hLoseEq : (s'.readU64 (mData + loseKOff)).toNat + (if rL = 0 then delta.toNat * K_SCALE.toNat else mulDivCeilNat oiL.toNat (delta.toNat * K_SCALE.toNat) rL.toNat) =
        (s.readU64 (mData + loseKOff)).toNat := by
      rw [← hdkLNat, hRL, hLoseC, hLoseB, hLoseA]
    refine ⟨hMOut, hSt02, fun hT => ?_, fun hF => ?_, fun hOiLe hAdlLe => ?_⟩
    · subst hT; simp only [hd0, ↓reduceIte]
      exact ⟨hWinEq, hLoseEq⟩
    · subst hF; simp only [hd0, ↓reduceIte]
      exact ⟨hWinEq, hLoseEq⟩
    · have ⟨hB1, hB2⟩ := oracle_dk_le_step (d := delta.toNat * K_SCALE.toNat) hOiLe hAdlLe
      have hB2' : (if rL = 0 then delta.toNat * K_SCALE.toNat else mulDivCeilNat oiL.toNat (delta.toNat * K_SCALE.toNat) rL.toNat) ≤ delta.toNat * K_SCALE.toNat := by
        by_cases hr0 : rL = 0
        · simp only [hr0, ↓reduceIte]; exact Nat.le_refl _
        · have hrN : rL.toNat ≠ 0 := fun h => hr0 (UInt64.toNat_inj.mp h)
          simp only [hr0, ↓reduceIte]
          dsimp only [rL] at hrN; simp only [hrN, ↓reduceIte] at hB2; exact hB2
      dsimp only [winKOff, loseKOff, adlW, oiL, rL] at hWinEq hLoseEq hB1 hB2'
      cases winLong
      · simp only [Bool.false_eq_true, ↓reduceIte] at hWinEq hLoseEq hB1 hB2'
        exact ⟨natAbsDiff_le_of_le (by omega) (by omega), natAbsDiff_le_of_le (by omega) (by omega)⟩
      · simp only [↓reduceIte] at hWinEq hLoseEq hB1 hB2'
        exact ⟨natAbsDiff_le_of_le (by omega) (by omega), natAbsDiff_le_of_le (by omega) (by omega)⟩

/-- **Item 1 Oracle Mark-Price & `k`-Accumulator Clamp Spec (`kernel_updateOracle_tail_clamp_spec`)**:
    For the tail of `Program.handleUpdateOracle` (factored via `Program.applySidePay`) under
    pro-rata ADL bounds (`oiL ≤ rL`, `oiS ≤ rS`, `adlL ≤ ADL_ONE`, `adlS ≤ ADL_ONE`), proves
    exact post-state `markPrice`, `lastOracleSlot`, and tight `natAbsDiff` bounds:
      `|ΔmarkPrice| = diff`, `|ΔkLong| ≤ (diff + effFundE6) * K_SCALE`, `|ΔkShort| ≤ (diff + effFundE6) * K_SCALE`! -/
theorem kernel_updateOracle_tail_clamp_spec
    (mData oldPrice newPrice diff oiL oiS curSlot effFundE6 : UInt64) (effFundSign : UInt8)
    (s s' : SvmState)
    (hm : MktPtrValid mData) (hSp : StackRoom s 64)
    (hOiLLe : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hOiSLe : (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hAdlLLe0 : (s.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe0 : (s.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hok : (do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      if newPrice > oldPrice then
        Program.applySidePay mData true diff
      else if oldPrice > newPrice then
        Program.applySidePay mData false diff
      if effFundE6 > 0 then
        Program.applySidePay mData (effFundSign != 0) effFundE6
      storeU64 mData MktOff.markPrice newPrice
      storeU64 mData MktOff.lastOracleSlot curSlot
      log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s = .ok () s') :
    s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
    s'.readU64 (mData + MktOff.lastOracleSlot) = curSlot ∧
    natAbsDiff (s'.readU64 (mData + MktOff.kLong)).toNat (s.readU64 (mData + MktOff.kLong)).toNat ≤
      (diff.toNat + effFundE6.toNat) * K_SCALE.toNat ∧
    natAbsDiff (s'.readU64 (mData + MktOff.kShort)).toNat (s.readU64 (mData + MktOff.kShort)).toNat ≤
      (diff.toNat + effFundE6.toNat) * K_SCALE.toNat := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hTri : ∀ a b c k1 k2 : Nat, natAbsDiff b a ≤ k1 → natAbsDiff c b ≤ k2 → natAbsDiff c a ≤ k1 + k2 := by
    intro a b c k1 k2 h1 h2; unfold natAbsDiff at h1 h2 ⊢; split at h1 <;> split at h2 <;> split <;> omega
  -- Step 1: optional notional check (`AccMemUnchanged`, `StackStep 8`)
  dsimp only at hok
  have hS1 : ∃ s1, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
      (do
        if newPrice > oldPrice then Program.applySidePay mData true diff
        else if oldPrice > newPrice then Program.applySidePay mData false diff
        else pure ()
        if effFundE6 > 0 then Program.applySidePay mData (effFundSign != 0) effFundE6 else pure ()
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        let __do_lift ← loadU64 mData MktOff.marketId
        log64 EvtTag.oracle __do_lift newPrice effFundSign.toUInt64 effFundE6) s1 = .ok () s' := by
    by_cases hMaxPos : (if oiL > oiS then oiL else oiS) > 0
    · simp only [hMaxPos, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨curNot, sa, hCeil, hok⟩
      have ⟨_, _, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ newPrice POS_SCALE curNot s sa (hSp.mono (by omega)) hCeil
      have ⟨_, hRest⟩ := bind_require_ok hok
      exact ⟨sa, hAcc, hSt, hRest⟩
    · simp only [hMaxPos, ↓reduceIte] at hok
      exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 8, hok⟩
  rcases hS1 with ⟨s1, hS1_acc, hS1_st, hok⟩
  have hS1 : AccMemUnchanged s s1 ∧ StackStep s s1 8 := ⟨hS1_acc, hS1_st⟩
  have hEq1 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 (R := fun _ => False) hf' hS1.1.to_memStackOr (fun _ _ h => h)
  -- Step 2: optional price-move `applySidePay` (`StackStep 16`)
  have hSp1 : StackRoom s1 56 := hS1.2.room_after (need := 56) hSp
  have hS2 : ∃ s2, memEqOutside s2.mem s1.mem (MemStackOr (ApplySidePayFootprint mData)) ∧ StackStep s1 s2 16 ∧
      natAbsDiff (s2.readU64 (mData + MktOff.kLong)).toNat (s1.readU64 (mData + MktOff.kLong)).toNat ≤ diff.toNat * K_SCALE.toNat ∧
      natAbsDiff (s2.readU64 (mData + MktOff.kShort)).toNat (s1.readU64 (mData + MktOff.kShort)).toNat ≤ diff.toNat * K_SCALE.toNat ∧
      (do
        if effFundE6 > 0 then Program.applySidePay mData (effFundSign != 0) effFundE6 else pure ()
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        let __do_lift ← loadU64 mData MktOff.marketId
        log64 EvtTag.oracle __do_lift newPrice effFundSign.toUInt64 effFundE6) s2 = .ok () s' := by
    by_cases hGt : newPrice > oldPrice
    · simp only [hGt, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hPrice, hRest⟩
      have ⟨hM, hSt, _, _, hBd⟩ := kernel_applySidePay_spec mData true diff s1 s2 hm (hSp1.mono (by omega)) hPrice
      have ⟨hKL, hKS⟩ := hBd (by rw [hEq1 _ (by decide), hEq1 _ (by decide)]; exact hOiSLe) (by rw [hEq1 _ (by decide)]; exact hAdlLLe0)
      exact ⟨s2, hM, hSt, hKL, hKS, hRest⟩
    · simp only [hGt, ↓reduceIte] at hok
      by_cases hLt : oldPrice > newPrice
      · simp only [hLt, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hPrice, hRest⟩
        have ⟨hM, hSt, _, _, hBd⟩ := kernel_applySidePay_spec mData false diff s1 s2 hm (hSp1.mono (by omega)) hPrice
        have ⟨hKL, hKS⟩ := hBd (by rw [hEq1 _ (by decide), hEq1 _ (by decide)]; exact hOiLLe) (by rw [hEq1 _ (by decide)]; exact hAdlSLe0)
        exact ⟨s2, hM, hSt, hKL, hKS, hRest⟩
      · simp only [hLt, ↓reduceIte] at hok
        exact ⟨s1, memEqOutside_refl _ _, StackStep.refl _ 16,
          by rw [natAbsDiff_self]; exact Nat.zero_le _, by rw [natAbsDiff_self]; exact Nat.zero_le _, hok⟩
  rcases hS2 with ⟨s2, hS2_m, hS2_st, hS2_kl, hS2_ks, hok⟩
  have hS2 : memEqOutside s2.mem s1.mem (MemStackOr (ApplySidePayFootprint mData)) ∧ StackStep s1 s2 16 ∧
      natAbsDiff (s2.readU64 (mData + MktOff.kLong)).toNat (s1.readU64 (mData + MktOff.kLong)).toNat ≤ diff.toNat * K_SCALE.toNat ∧
      natAbsDiff (s2.readU64 (mData + MktOff.kShort)).toNat (s1.readU64 (mData + MktOff.kShort)).toNat ≤ diff.toNat * K_SCALE.toNat :=
    ⟨hS2_m, hS2_st, hS2_kl, hS2_ks⟩
  have hEq2 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.kLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.kShort, size := 8 } = true →
      s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 => by
    rw [hm.memEqOutside_readU64 hf' hS2.1 (fun x hx hr =>
          hr.elim (spanValid_field_disj hm hf' (by decide) d1 hx) (spanValid_field_disj hm hf' (by decide) d2 hx)), hEq1 o hf']
  -- Step 3: optional funding `applySidePay` (`StackStep 16`)
  have hSp2 : StackRoom s2 40 := hS2.2.1.room_after (need := 40) hSp1
  have hS3 : ∃ s3, natAbsDiff (s3.readU64 (mData + MktOff.kLong)).toNat (s2.readU64 (mData + MktOff.kLong)).toNat ≤ effFundE6.toNat * K_SCALE.toNat ∧
      natAbsDiff (s3.readU64 (mData + MktOff.kShort)).toNat (s2.readU64 (mData + MktOff.kShort)).toNat ≤ effFundE6.toNat * K_SCALE.toNat ∧
      (do storeU64 mData MktOff.markPrice newPrice
          storeU64 mData MktOff.lastOracleSlot curSlot
          let __do_lift ← loadU64 mData MktOff.marketId
          log64 EvtTag.oracle __do_lift newPrice effFundSign.toUInt64 effFundE6) s3 = .ok () s' := by
    by_cases hPos : effFundE6 > 0
    · simp only [hPos, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hFund, hTail⟩
      have ⟨_, _, _, _, hBd⟩ := kernel_applySidePay_spec mData (effFundSign != 0) effFundE6 s2 s3 hm (hSp2.mono (by omega)) hFund
      cases hSign : (effFundSign != 0)
      · simp only [hSign, Bool.false_eq_true, ↓reduceIte] at hBd
        have hB := hBd (by rw [hEq2 MktOff.oiLong (by decide) (by decide) (by decide), hEq2 MktOff.rawBasisLong (by decide) (by decide) (by decide)]; exact hOiLLe)
                       (by rw [hEq2 MktOff.adlShort (by decide) (by decide) (by decide)]; exact hAdlSLe0)
        exact ⟨s3, hB.1, hB.2, hTail⟩
      · simp only [hSign, ↓reduceIte] at hBd
        have hB := hBd (by rw [hEq2 MktOff.oiShort (by decide) (by decide) (by decide), hEq2 MktOff.rawBasisShort (by decide) (by decide) (by decide)]; exact hOiSLe)
                       (by rw [hEq2 MktOff.adlLong (by decide) (by decide) (by decide)]; exact hAdlLLe0)
        exact ⟨s3, hB.1, hB.2, hTail⟩
    · simp only [hPos, ↓reduceIte] at hok
      exact ⟨s2, by rw [natAbsDiff_self]; exact Nat.zero_le _, by rw [natAbsDiff_self]; exact Nat.zero_le _, hok⟩
  rcases hS3 with ⟨s3, hS3_kl, hS3_ks, hTail⟩
  have hS3 : natAbsDiff (s3.readU64 (mData + MktOff.kLong)).toNat (s2.readU64 (mData + MktOff.kLong)).toNat ≤ effFundE6.toNat * K_SCALE.toNat ∧
      natAbsDiff (s3.readU64 (mData + MktOff.kShort)).toNat (s2.readU64 (mData + MktOff.kShort)).toNat ≤ effFundE6.toNat * K_SCALE.toNat :=
    ⟨hS3_kl, hS3_ks⟩
  -- Step 4: store `markPrice`, store `lastOracleSlot`, `log64`
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s4, hStP, hTail⟩; rw [storeU64_ok_iff] at hStP; subst s4
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s5, hStS, hTail⟩; rw [storeU64_ok_iff] at hStS; subst s5
  have hTail := bind_loadU64_ok hTail
  have hLogMem : s'.mem = ((s3.writeU64 (mData + MktOff.markPrice) newPrice).writeU64 (mData + MktOff.lastOracleSlot) curSlot).mem := by
    unfold log64 sysLog64 at hTail; cases hTail; rfl
  have hRdLog : ∀ p : UInt64, s'.readU64 p = ((s3.writeU64 (mData + MktOff.markPrice) newPrice).writeU64 (mData + MktOff.lastOracleSlot) curSlot).readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32; simp [hLogMem]
  have hKL3' : s'.readU64 (mData + MktOff.kLong) = s3.readU64 (mData + MktOff.kLong) := by
    rw [hRdLog]
    exact readU64_eq_of_memEqRange (hNW_M MktOff.kLong (by decide)) fun x hx => by
      rw [mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.lastOracleSlot (by decide)) (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
          mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.markPrice (by decide)) (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
  have hKS3' : s'.readU64 (mData + MktOff.kShort) = s3.readU64 (mData + MktOff.kShort) := by
    rw [hRdLog]
    exact readU64_eq_of_memEqRange (hNW_M MktOff.kShort (by decide)) fun x hx => by
      rw [mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.lastOracleSlot (by decide)) (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
          mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.markPrice (by decide)) (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
  refine ⟨by rw [hRdLog, readU64_eq_of_memEqRange (hNW_M MktOff.markPrice (by decide)) fun x hx =>
              mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.lastOracleSlot (by decide))
                (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
            SvmState.readU64_writeU64_same],
    by rw [hRdLog, SvmState.readU64_writeU64_same],
    by rw [hKL3', ← hEq1 MktOff.kLong (by decide), Nat.add_mul]; exact hTri _ _ _ _ _ hS2.2.2.1 hS3.1,
    by rw [hKS3', ← hEq1 MktOff.kShort (by decide), Nat.add_mul]; exact hTri _ _ _ _ _ hS2.2.2.2 hS3.2⟩

/-! #### Kernel 12: `checkAllLegsFreshLoop` (+ U9 Idle Fast Path) & `requirePortfolioIm` -/

theorem verifyLegFreshAgainstMkt_spec (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold Program.verifyLegFreshAgainstMkt at hok
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.dataLen _) hok with ⟨_, _, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU32_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  by_cases hNorm : (s.readU8 (lp + LegOff.bankruptMark) == 0 || requireLocked) = true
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
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨effRaw, s1, hMul, hok⟩
    have ⟨_, _, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE effRaw s s1 (hSp.mono (by omega)) hMul
    rw [bind_ok_iff] at hok; rcases hok with ⟨expMm, s2, hMm, hok⟩
    have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec effRaw _ _ _ expMm s1 s2 (hSt1.room_after (need := 16) hSp) hMm
    have hok := bind_loadU64_ok hok
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_trans hAcc2 hAcc1, hSt1.trans hSt2⟩
  · simp only [hNorm, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨loss, s1, hCeil, hok⟩
    have ⟨_, hAcc1, hSt1⟩ := mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) loss s s1 (hSp.mono (by omega)) (by decide) hCeil
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨hAcc1, stackStep_mono hSt1 (by omega)⟩

/-- **`ActiveLegMarginPositive` for `Program.verifyLegFreshAgainstMkt`**:
    Whenever `verifyLegFreshAgainstMkt` passes in normal/locked mode (`bankruptMark = 0 ∨ requireLocked = true`)
    and `0 < rawBasis`, the leg's `cachedMm` is guaranteed `≥ minMm` (closing any post-ADL zero-margin
    dust bypass on stale-leg freshness checks). -/
theorem verifyLegFreshAgainstMkt_active_margin_spec (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState)
    (hlp : SpanValid lp PflOff.legStride)
    (hSp : StackRoom s 24)
    (hok : Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s')
    (hNorm : s.readU8 (lp + LegOff.bankruptMark) = 0 ∨ requireLocked = true)
    (hRawPos : 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat) :
    (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat ≤ (s.readU64 (lp + LegOff.cachedMm)).toNat := by
  unfold Program.verifyLegFreshAgainstMkt at hok
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.dataLen _) hok with ⟨_, _, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU32_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  have hNormT : (s.readU8 (lp + LegOff.bankruptMark) == 0 || requireLocked) = true := by
    rw [Bool.or_eq_true, beq_iff_eq]; exact hNorm
  simp only [hNormT, ↓reduceIte] at hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨effRaw, s1, hMul, hok⟩
  have ⟨_, _, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE effRaw s s1 (hSp.mono (by omega)) hMul
  rw [bind_ok_iff] at hok; rcases hok with ⟨expMm0, s2, hMm, hok⟩
  have ⟨_, hAcc2, _⟩ := computeMarginWithFloor_spec effRaw _ _ _ expMm0 s1 s2 (hSt1.room_after (need := 16) hSp) hMm
  have hok := bind_loadU64_ok hok
  rw [require_ok_iff] at hok; rcases hok with ⟨hEqB, _⟩
  have hEq := beq_iff_eq.mp hEqB
  have hAcc02 : AccMemUnchanged s s2 := fun x hx => (hAcc2 x hx).trans (hAcc1 x hx)
  have hCmEq : s2.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) :=
    hlp.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc02 (fun _ h => Or.inl h)) (fun _ _ h => h)
  rw [hCmEq] at hEq
  have hRawT : decide (s.readU64 (lp + LegOff.rawBasis) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hRawPos)
  rw [hEq, hRawT, Bool.true_and]
  by_cases hlt : expMm0 < s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)
  · have hD : decide (expMm0 < s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) = true := decide_eq_true hlt
    rw [hD]; simp only [↓reduceIte]; exact Nat.le_refl _
  · have hD : decide (expMm0 < s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) = false := decide_eq_false hlt
    rw [hD]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)

theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (Program.findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' hok
  unfold Program.findMktInArrLoop at hok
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

theorem findMktInTrailLoop_pure (cur lpKey rem : UInt64) :
    PureM (Program.findMktInTrailLoop cur lpKey rem) := by
  intro s r s' hok
  unfold Program.findMktInTrailLoop at hok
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

theorem verifyLegMktFresh_spec (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : Program.verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold Program.verifyLegMktFresh at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases do_if_val_jp_ok hok with ⟨m1, s1, hM1, hok⟩
  have hs1 : s1 = s := by
    by_cases hna : s.readU64 (freshCtx + 16) > 0
    · simp only [hna, ↓reduceIte] at hM1; exact findMktInArrLoop_pure _ _ _ _ s m1 s1 hM1
    · simp only [hna, ↓reduceIte, pure_ok_iff] at hM1; exact hM1.2
  subst s1
  dsimp only at hok
  have hTail : ∃ mFound,
      (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked) s = .ok () s' := by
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
  exact verifyLegFreshAgainstMkt_spec pflData lp mFound _ curSlot requireLocked s s' hSp hok

theorem kernel_checkAllLegsFreshLoop_spec (pflData freshCtx curSlot idx : UInt64)
    (requireLocked : Bool) (s s' : SvmState)
    (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (hok : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' ((MAX_LEGS - idx).toNat * 24) := by
  unfold Program.checkAllLegsFreshLoop at hok
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s _⟩
  · simp only [hge, ↓reduceDIte] at hok
    have hltN : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
    have hSub : (MAX_LEGS - idx).toNat = 8 - idx.toNat := by
      have : MAX_LEGS.toNat = 8 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), this]
    have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hSubNxt : (MAX_LEGS - (idx + 1)).toNat = 8 - (idx.toNat + 1) := by
      have : MAX_LEGS.toNat = 8 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), this, hAdd]
    have hok := bind_loadU8_ok hok
    -- Dispatch single leg check into `∃ s1, AccMemUnchanged s s1 ∧ StackStep s s1 24 ∧ checkAllLegsFreshLoop ... (idx+1) ... s1 = .ok () s'`
    have hOne : ∃ s1, AccMemUnchanged s s1 ∧ StackStep s s1 24 ∧
        Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) requireLocked s1 = .ok () s' := by
      by_cases hAct : (s.readU8 (Program.legPtrAt pflData idx + LegOff.active) != 0) = true
      · simp only [hAct, ↓reduceIte] at hok
        have hok := bind_loadU8_ok hok
        by_cases hSide : (s.readU8 (Program.legPtrAt pflData idx + LegOff.side) != SIDE_FLAT) = true
        · simp only [hSide, ↓reduceIte] at hok
          have hok := bind_loadU64_ok hok
          have ⟨_, hok⟩ := bind_require_ok hok
          have hAfterLock : (do
              if (freshCtx != 0) = true then
                Program.verifyLegMktFresh pflData (Program.legPtrAt pflData idx) freshCtx curSlot requireLocked
              else pure ()
              Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) requireLocked) s = .ok () s' := by
            cases requireLocked
            · simp only [Bool.false_eq_true, ↓reduceIte] at hok; exact hok
            · simp only [↓reduceIte] at hok
              have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
              have ⟨_, hTail⟩ := bind_require_ok hok; exact hTail
          by_cases hFC : (freshCtx != 0) = true
          · simp only [hFC, ↓reduceIte] at hAfterLock
            rw [bind_ok_iff] at hAfterLock; rcases hAfterLock with ⟨_, s1, hVer, hRec⟩
            have ⟨hA1, hS1⟩ := verifyLegMktFresh_spec pflData _ freshCtx curSlot requireLocked s s1 (hSp.mono (by omega)) hVer
            exact ⟨s1, hA1, hS1, hRec⟩
          · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at hAfterLock
            exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, hAfterLock⟩
        · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at hok
          exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, hok⟩
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hok
        exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, hok⟩
    rcases hOne with ⟨s1, hA1, hS1, hRec⟩
    have hSp1 : StackRoom s1 ((MAX_LEGS - (idx + 1)).toNat * 24) :=
      (hS1.room_after (need := (MAX_LEGS - (idx + 1)).toNat * 24) (hSp.mono (by omega)))
    have ⟨hA2, hS2⟩ := kernel_checkAllLegsFreshLoop_spec pflData freshCtx curSlot (idx + 1) requireLocked s1 s' hSp1 hRec
    exact ⟨hA1.trans hA2, stackStep_mono (hS1.trans hS2) (by omega)⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have _ : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

/-- U9 Zero-Market-Read Idle Fast Path: when all legs `j ∈ [idx, 8)` are inactive (`active = 0`),
    `checkAllLegsFreshLoop` succeeds with ZERO market reads and `s' = s`! -/
theorem kernel_checkAllLegsFreshLoop_idle_pure (pflData freshCtx curSlot idx : UInt64)
    (requireLocked : Bool) (s : SvmState)
    (hIdle : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      s.readU8 (Program.legPtrAt pflData j + LegOff.active) = 0) :
    Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx requireLocked s = .ok () s := by
  unfold Program.checkAllLegsFreshLoop
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte]; rfl
  · simp only [hge, ↓reduceDIte]
    have hltN : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
    have hAct0 : s.readU8 (Program.legPtrAt pflData idx + LegOff.active) = 0 := hIdle idx (Nat.le_refl _) hltN
    have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rw [bind_ok_iff]; refine ⟨0, s, ?_, ?_⟩
    · rw [loadU8_ok_iff]; exact ⟨hAct0.symm, rfl⟩
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact kernel_checkAllLegsFreshLoop_idle_pure pflData freshCtx curSlot (idx + 1) requireLocked s
        (fun j hj1 hj2 => hIdle j (by omega) hj2)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have _ : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

theorem kernel_requirePortfolioIm_spec (pflData freshCtx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid pflData) (hSp : StackRoom s 192)
    (hok : Program.requirePortfolioIm pflData freshCtx curSlot s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 192 ∧
    (s.readU64 (pflData + PflOff.totalIm)).toNat ≤
      (s.readU64 (pflData + PflOff.capital)).toNat + (s.readU64 (pflData + PflOff.totalLockedMm)).toNat := by
  unfold Program.requirePortfolioIm at hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hLoop, hok⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have ⟨hAcc, hSt⟩ := kernel_checkAllLegsFreshLoop_spec pflData freshCtx curSlot 0 true s s1 (by rw [h192]; exact hSp) hLoop
  rw [h192] at hSt
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨totCap, hAdd, hok⟩
  have hok := bind_loadU64_ok hok
  rw [require_ok_iff] at hok; rcases hok with ⟨hGe, hs'⟩; subst s'
  have hEqF : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s1.readU64 (pflData + o) = s.readU64 (pflData + o) := fun o hf' =>
    hf.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)
  rw [checkedAdd64_ok_iff] at hAdd
  have hGeN := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
  rw [hAdd.2.2.1, hEqF PflOff.capital (by decide), hEqF PflOff.totalLockedMm (by decide), hEqF PflOff.totalIm (by decide)] at hGeN
  exact ⟨hAcc, hSt, hGeN⟩

end Percolator.Verify.KernelSpecs
