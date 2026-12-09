/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds.Mode23
  Modes 2/3 (tradeCore hand-off) capital, fee, spread, loss, and effQty spec.
-/
import Percolator.Verify.KernelSpecs.TradeCoreBounds.Common

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal
open TradeCoreBoundsInternal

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


private theorem mode23_capL_tel {c0 c1 c2 c3 c5 c6 c7 c8 c9 c10 c12 cB l spL spS : Nat}
    (h1 : c1 = c0) (h2 : c1 ≤ c2 + l) (h3 : c3 = c2) (h4 : c5 = c3)
    (h5 : c6 = c5) (h6 : c7 + spL = c6 + spS) (h7 : c8 = c7) (h8 : c9 = c8)
    (h9 : c10 = c9) (h10 : c12 = c10) (h11 : cB = c12) :
    c0 ≤ cB + l + 0 + spL := by omega

private theorem mode23_capS_tel {c0 c1 c2 c3 c5 c6 c7 c8 c9 c10 c12 cB l fee spL spS : Nat}
    (h1 : c1 = c0) (h2 : c2 = c1) (h3 : c2 ≤ c3 + l) (h4 : c5 = c3)
    (h5 : c6 = c5) (h6 : c7 + spS = c6 + spL) (h7 : c8 = c7) (h8 : c9 + fee = c8)
    (h9 : c10 = c9) (h10 : c12 = c10) (h11 : cB = c12) :
    c0 ≤ cB + l + fee + spS := by omega

namespace TradeCoreBoundsInternal
/-- Mode 2 / 3 (`tradeCore` hand-off) exact capital/fee/spread/loss + positive-effQty proof
    (factored via `sideCapAndRedU64`, `debitLegRaw`, and `creditLegRaw`). -/
theorem tradeCore_mode23_cap_spec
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
  have hCapL67 : svmPflTotalCap fLData s7 + spL = svmPflTotalCap fLData s6 + spS := by
    unfold svmPflTotalCap; rw [hLockL67, Nat.add_right_comm _ _ spL, hCL7, Nat.add_right_comm _ _ spS]
  have hCapS67 : svmPflTotalCap fSData s7 + spS = svmPflTotalCap fSData s6 + spL := by
    unfold svmPflTotalCap; rw [hLockS67, Nat.add_right_comm _ _ spS, hCS7, Nat.add_right_comm _ _ spL]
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
    fun h => absurd h (by rintro (h0 | ⟨_, hO⟩); exact hModeEq.elim (fun h2 => absurd (h2.symm.trans h0) (by decide)) (fun h3 => absurd (h3.symm.trans h0) (by decide)); exact svmMktPureReduce_not_netOpened hPureRedSell hO),
    fun _ => hImSPost,
    ⟨fun h1 => absurd h1 (hModeEq.elim (fun h2 => by rw [h2]; decide) (fun h3 => by rw [h3]; decide)),
     fun _ => ⟨Or.inr hPureRedSell, Or.inl hImSPost⟩⟩,
    fun hCl => ?_, fun hCl => ?_,
    lossL, lossS, 0, fee.toNat, spL, spS, Nat.zero_le _, hFeeLe,
    by rw [hRewB, Nat.zero_add, Nat.add_sub_cancel_left],
    by rw [← hMkt03_mp, ← hMkt3_6 MktOff.markPrice (by decide) (by decide)]
       exact spread_le_maxTradeSpreadNat hSpLe,
    mode23_capL_tel pL01.1 pSetL.1 pL23.1 (accMem_preserves_totalCap hfL hA35)
      hCapL56 hCapL67 (accMem_preserves_totalCap hfL hA78) hCapL89 pL9_10.1
      (accMem_preserves_totalCap hfL hA10_12) hCapL12_B,
    mode23_capS_tel pFS.2.2.2.1 pS12.1 pSetS.1 (accMem_preserves_totalCap hfS hA35)
      pS56.1 hCapS67 (accMem_preserves_totalCap hfS hA78) hCapS89 hCapS9_10
      (accMem_preserves_totalCap hfS hA10_12) pS12_B.1,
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
    rw [pL01.2.2.1] at hEq; exact Nat.le_of_eq hEq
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
    rw [pS12.2.2.1, pFS.2.2.2.2.2.1] at hEq; exact Nat.le_of_eq hEq


end TradeCoreBoundsInternal

end Percolator.Verify.KernelSpecs
