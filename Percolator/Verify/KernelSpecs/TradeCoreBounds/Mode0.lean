/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds.Mode0
  Mode 0 (tradeCore fresh open) capital, fee, spread, loss, and effQty spec.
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

private theorem mode0_cap_tel {c0 c1 c2 c3 c4 cB l f spL spS : Nat}
    (h1 : c1 = c0) (h2 : c2 = c1) (h3 : c2 ≤ c3 + l) (h4 : c4 = c3) (h5 : cB + f + spL = c4 + spS) :
    c0 ≤ cB + l + f + spL := by omega

private theorem mode0_capS_tel {c0 c1 c2 c3 c4 cB l f spL spS : Nat}
    (h1 : c1 = c0) (h2 : c2 = c1) (h3 : c3 = c2) (h4 : c3 ≤ c4 + l) (h5 : cB + f + spS = c4 + spL) :
    c0 ≤ cB + l + f + spS := by omega

/-- Phase A summary (`sClk → s5`): slot allocation, settle/refresh, and execution spread. -/
private structure Mode0PreSummary (mData fLData fSData : Ptr) (qty execPrice : UInt64)
    (sClk s5 : SvmState) (slotL slotS : UInt64) (lossL lossS spL spS : Nat) : Prop where
  hSp5 : StackRoom s5 568
  hIdxL : slotL.toNat < 8
  hIdxS : slotS.toNat < 8
  hMid05 : s5.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId)
  hKL05 : s5.readU64 (mData + MktOff.kLong) = sClk.readU64 (mData + MktOff.kLong)
  hKS05 : s5.readU64 (mData + MktOff.kShort) = sClk.readU64 (mData + MktOff.kShort)
  hMP05 : s5.readU64 (mData + MktOff.markPrice) = sClk.readU64 (mData + MktOff.markPrice)
  hBps05 : s5.readU64 (mData + MktOff.tradeFeeBps) = sClk.readU64 (mData + MktOff.tradeFeeBps)
  hRew05 : s5.readU64 (mData + MktOff.rewardAccrued) = sClk.readU64 (mData + MktOff.rewardAccrued)
  hClamp : execPrice ≠ 0 →
    natAbsDiff execPrice.toNat (sClk.readU64 (mData + MktOff.markPrice)).toNat ≤
    mulDivNat (sClk.readU64 (mData + MktOff.markPrice)).toNat (svmMktOpenSpreadCapBps mData sClk).toNat BPS_DEN.toNat
  hSpLe : spL + spS ≤
    if execPrice.toNat = 0 ∨ execPrice.toNat = (sClk.readU64 (mData + MktOff.markPrice)).toNat then 0
    else mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat (sClk.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat
  hCapL05 : ∀ {cB f : Nat}, cB + f = svmPflTotalCap fLData s5 → svmPflTotalCap fLData sClk ≤ cB + lossL + f + spL
  hCapS05 : ∀ {cB f : Nat}, cB + f = svmPflTotalCap fSData s5 → svmPflTotalCap fSData sClk ≤ cB + lossS + f + spS
  hLossLeL : lossL ≤ svmPflMktLossSum mData fLData sClk
  hLossLeS : lossS ≤ svmPflMktLossSum mData fSData sClk
  hOthL05 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
    let lp := Program.legPtrAt fLData j
    s5.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
    s5.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
    s5.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
    s5.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
    s5.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK)
  hOthS05 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
    let lp := Program.legPtrAt fSData j
    s5.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
    s5.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
    s5.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
    s5.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
    s5.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK)
  hSideL5_opt : let lp := Program.legPtrAt fLData slotL
    s5.readU8 (lp + LegOff.side) = SIDE_FLAT ∨
    (s5.readU8 (lp + LegOff.side) = SIDE_LONG ∧
      (SvmPflLegsClean fLData sClk → s5.readU64 (lp + LegOff.entryK) = sClk.readU64 (mData + MktOff.kLong)))
  hSideS5_opt : let lp := Program.legPtrAt fSData slotS
    s5.readU8 (lp + LegOff.side) = SIDE_FLAT ∨
    (s5.readU8 (lp + LegOff.side) = SIDE_SHORT ∧
      (SvmPflLegsClean fSData sClk → s5.readU64 (lp + LegOff.entryK) = sClk.readU64 (mData + MktOff.kShort)))
  hCleanL5 : ∀ sOut' : SvmState, SvmPflLegsClean fLData sClk →
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      sOut'.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      sOut'.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      sOut'.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis)) →
    (sOut'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 →
      sOut'.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = 0 →
      sOut'.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT) →
    SvmPflLegsClean fLData sOut'
  hCleanS5 : ∀ sOut' : SvmState, SvmPflLegsClean fSData sClk →
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      sOut'.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      sOut'.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      sOut'.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis)) →
    (sOut'.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 →
      sOut'.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) = 0 →
      sOut'.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT) →
    SvmPflLegsClean fSData sOut'
  hTelL5 : ∀ sOut' : SvmState,
    sOut'.readU64 (mData + MktOff.marketId) = s5.readU64 (mData + MktOff.marketId) →
    sOut'.readU64 (mData + MktOff.kLong) = s5.readU64 (mData + MktOff.kLong) →
    sOut'.readU64 (mData + MktOff.kShort) = s5.readU64 (mData + MktOff.kShort) →
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      sOut'.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      sOut'.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      sOut'.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      sOut'.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      sOut'.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK)) →
    svmLegLossAt mData fLData slotL sOut' = 0 →
    lossL + svmPflMktLossSum mData fLData sOut' ≤ svmPflMktLossSum mData fLData sClk
  hTelS5 : ∀ sOut' : SvmState,
    sOut'.readU64 (mData + MktOff.marketId) = s5.readU64 (mData + MktOff.marketId) →
    sOut'.readU64 (mData + MktOff.kLong) = s5.readU64 (mData + MktOff.kLong) →
    sOut'.readU64 (mData + MktOff.kShort) = s5.readU64 (mData + MktOff.kShort) →
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      sOut'.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      sOut'.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      sOut'.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      sOut'.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      sOut'.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK)) →
    svmLegLossAt mData fSData slotS sOut' = 0 →
    lossS + svmPflMktLossSum mData fSData sOut' ≤ svmPflMktLossSum mData fSData sClk

private theorem mode0_pre_spread
    {dData mData fLData fSData mktKeyPtr qty execPrice curSlot : UInt64} {sClk sOut : SvmState}
    {jp : UInt64 → UInt64 → PUnit → SolanaM Unit}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 696)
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
      let __r ← Program.applyExecSpread mData fLData fSData qty execPrice
      jp slotL slotS __r) sClk = .ok () sOut) :
    ∃ s5 slotL slotS lossL lossS spL spS,
      Mode0PreSummary mData fLData fSData qty execPrice sClk s5 slotL slotS lossL lossS spL spS ∧
      jp slotL slotS () s5 = .ok () sOut := by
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
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s5, hSpr, hTail⟩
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
    unfold svmPflTotalCap; rw [hL, Nat.add_right_comm _ _ spL, hCL5, Nat.add_right_comm _ _ spS]
  have hCapS45 : svmPflTotalCap fSData s5 + spS = svmPflTotalCap fSData s4 + spL := by
    have hL : s5.readU64 (fSData + PflOff.totalLockedMm) = s4.readU64 (fSData + PflOff.totalLockedMm) :=
      hfS.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
        hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
          (spanValid_field_disj hfS (by decide) (by decide) (by decide) hx)
    unfold svmPflTotalCap; rw [hL, Nat.add_right_comm _ _ spS, hCS5, Nat.add_right_comm _ _ spL]
  have hMkt04_mid : s4.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId) := by
    rw [pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1, hMkt02 MktOff.marketId (by decide)]
  have hMkt04_kl : s4.readU64 (mData + MktOff.kLong) = sClk.readU64 (mData + MktOff.kLong) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1, hMkt02 MktOff.kLong (by decide)]
  have hMkt04_ks : s4.readU64 (mData + MktOff.kShort) = sClk.readU64 (mData + MktOff.kShort) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.1, hMkt02 MktOff.kShort (by decide)]
  have hMkt04_mp : s4.readU64 (mData + MktOff.markPrice) = sClk.readU64 (mData + MktOff.markPrice) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.1, hMkt02 MktOff.markPrice (by decide)]
  have hMkt04_bps : s4.readU64 (mData + MktOff.tradeFeeBps) = sClk.readU64 (mData + MktOff.tradeFeeBps) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.1, hMkt02 MktOff.tradeFeeBps (by decide)]
  have hMkt04_rew : s4.readU64 (mData + MktOff.rewardAccrued) = sClk.readU64 (mData + MktOff.rewardAccrued) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.2, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.2, hMkt02 MktOff.rewardAccrued (by decide)]
  have hMmb04 : svmMktOpenSpreadCapBps mData s4 = svmMktOpenSpreadCapBps mData sClk := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.1]
    unfold svmMktOpenSpreadCapBps; rw [hMkt02 MktOff.imBps (by decide), hMkt02 MktOff.mmBps (by decide)]
  have hOthL2_5 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      s5.readU8 (lp + LegOff.active) = s2.readU8 (lp + LegOff.active) ∧
      s5.readU8 (lp + LegOff.side) = s2.readU8 (lp + LegOff.side) ∧
      s5.readU64 (lp + LegOff.marketId) = s2.readU64 (lp + LegOff.marketId) ∧
      s5.readU64 (lp + LegOff.rawBasis) = s2.readU64 (lp + LegOff.rawBasis) ∧
      s5.readU64 (lp + LegOff.entryK) = s2.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetL.2.2.2.2.2.2.1 j hj hne; have p2 := pL34.2.2.2 j hj; have p3 := hLegL45 j hj
    exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
      p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
      p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩
  have hOthS3_5 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      s5.readU8 (lp + LegOff.active) = s3.readU8 (lp + LegOff.active) ∧
      s5.readU8 (lp + LegOff.side) = s3.readU8 (lp + LegOff.side) ∧
      s5.readU64 (lp + LegOff.marketId) = s3.readU64 (lp + LegOff.marketId) ∧
      s5.readU64 (lp + LegOff.rawBasis) = s3.readU64 (lp + LegOff.rawBasis) ∧
      s5.readU64 (lp + LegOff.entryK) = s3.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetS.2.2.2.2.2.2.1 j hj hne; have p2 := hLegS45 j hj
    exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.1.trans p1.2.2.2.1, p2.2.2.2.2.trans p1.2.2.2.2⟩
  let lossL := svmLegLossAt mData fLData slotL s2
  let lossS := svmLegLossAt mData fSData slotS s3
  refine ⟨s5, slotL, slotS, lossL, lossS, spL, spS, {
    hSp5 := hSp5, hIdxL := pFL.1, hIdxS := pFS.1,
    hMid05 := (hMkt45 MktOff.marketId (by decide)).trans hMkt04_mid,
    hKL05 := (hMkt45 MktOff.kLong (by decide)).trans hMkt04_kl,
    hKS05 := (hMkt45 MktOff.kShort (by decide)).trans hMkt04_ks,
    hMP05 := (hMkt45 MktOff.markPrice (by decide)).trans hMkt04_mp,
    hBps05 := (hMkt45 MktOff.tradeFeeBps (by decide)).trans hMkt04_bps,
    hRew05 := (hMkt45 MktOff.rewardAccrued (by decide)).trans hMkt04_rew,
    hClamp := fun hNe => by have hC := hClamp rfl hNe; rw [hMkt04_mp, hMmb04] at hC; exact hC,
    hSpLe := by rw [← hMkt04_mp]; exact hSpLe,
    hCapL05 := fun {cB f} hEq => by
      have h45' : cB + f + spL = svmPflTotalCap fLData s4 + spS := by rw [hEq]; exact hCapL45
      exact mode0_cap_tel pFL.2.2.2.1 pL12.1 pSetL.1 pL34.1 h45',
    hCapS05 := fun {cB f} hEq => by
      have h45' : cB + f + spS = svmPflTotalCap fSData s4 + spL := by rw [hEq]; exact hCapS45
      exact mode0_capS_tel pS01.1 pFS.2.2.2.1 pS23.1 pSetS.1 h45',
    hLossLeL := by rw [← pFL.2.2.2.2.2.1, ← pL12.2.2.1]; exact svmLegLossAt_le_sum pFL.1,
    hLossLeS := by rw [← pS01.2.2.1, ← pFS.2.2.2.2.2.1, ← pS23.2.2.1]; exact svmLegLossAt_le_sum pFS.1,
    hOthL05 := fun j hj hne => by
      have p0 := pFL.2.2.2.2.2.2.1 j hj hne; have p1 := pL12.2.2.2 j hj; have p2 := hOthL2_5 j hj hne
      exact ⟨p2.1.trans (p1.1.trans p0.1), p2.2.1.trans (p1.2.1.trans p0.2.1),
        p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1), p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1),
        p2.2.2.2.2.trans (p1.2.2.2.2.trans p0.2.2.2.2)⟩,
    hOthS05 := fun j hj hne => by
      have p0 := pS01.2.2.2 j hj; have p1 := pFS.2.2.2.2.2.2.1 j hj hne; have p2 := pS23.2.2.2 j hj; have p3 := hOthS3_5 j hj hne
      exact ⟨p3.1.trans (p2.1.trans (p1.1.trans p0.1)), p3.2.1.trans (p2.2.1.trans (p1.2.1.trans p0.2.1)),
        p3.2.2.1.trans (p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1)),
        p3.2.2.2.1.trans (p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1)),
        p3.2.2.2.2.trans (p2.2.2.2.2.trans (p1.2.2.2.2.trans p0.2.2.2.2))⟩,
    hSideL5_opt := by
      have hSd5 : s5.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) := by
        rw [(hLegL45 slotL pFL.1).2.1, (pL34.2.2.2 slotL pFL.1).2.1, pSetL.2.2.2.1]
      rcases hReqSL with hFl | hL
      · exact Or.inl (hSd5.trans hFl)
      · refine Or.inr ⟨hSd5.trans hL, fun hCl => ?_⟩
        have hNeFl : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ≠ SIDE_FLAT := by rw [hL]; decide
        have hRPos2 : 0 < (s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat := by
          by_cases h0 : (s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat = 0
          · exact absurd (pL12.2.1 (pFL.2.2.2.2.1 hCl) slotL pFL.1 (by rw [(pL12.2.2.2 slotL pFL.1).1]; exact pFL.2.1) (UInt64.toNat_inj.mp h0)) hNeFl
          · exact Nat.pos_of_ne_zero h0
        have hEK3 := pSetL.2.1 hNeFl hRPos2
        rw [(hLegL45 slotL pFL.1).2.2.2.2, (pL34.2.2.2 slotL pFL.1).2.2.2.2, hEK3, hL]
        simp only [beq_self_eq_true, ↓reduceIte, hMkt02 MktOff.kLong (by decide)],
    hSideS5_opt := by
      have hSd5 : s5.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) := by
        rw [(hLegS45 slotS pFS.1).2.1, pSetS.2.2.2.1, (pS23.2.2.2 slotS pFS.1).2.1]
      rcases hReqSS with hFl | hS
      · exact Or.inl (hSd5.trans hFl)
      · refine Or.inr ⟨hSd5.trans hS, fun hCl => ?_⟩
        have hNeFl2 : s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ≠ SIDE_FLAT := by rw [hS]; decide
        have hIsS3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT :=
          (pS23.2.2.2 slotS pFS.1).2.1.trans hS
        have hNeFl3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ≠ SIDE_FLAT := by rw [hIsS3]; decide
        have hRPos3 : 0 < (s3.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat := by
          by_cases h0 : (s3.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat = 0
          · exact absurd (pS23.2.1 (pFS.2.2.2.2.1 (pS01.2.1 hCl)) slotS pFS.1 (by rw [(pS23.2.2.2 slotS pFS.1).1]; exact pFS.2.1) (UInt64.toNat_inj.mp h0)) hNeFl3
          · exact Nat.pos_of_ne_zero h0
        have hEK4 := pSetS.2.1 hNeFl3 hRPos3
        have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
        rw [(hLegS45 slotS pFS.1).2.2.2.2, hEK4, hIsS3]
        simp only [hSNeL, Bool.false_eq_true, ↓reduceIte, pSetL.2.2.2.2.2.2.2.1.2.2.1, hMkt02 MktOff.kShort (by decide)],
    hCleanL5 := fun sOut' hCl hOth hSlot =>
      svmPflLegsClean_of_single_slot (pL12.2.1 (pFL.2.2.2.2.1 hCl))
        (fun j hj hne => by
          have p1 := hOthL2_5 j hj hne; have p2 := hOth j hj hne
          exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.trans p1.2.2.2.1⟩)
        hSlot,
    hCleanS5 := fun sOut' hCl hOth hSlot =>
      svmPflLegsClean_of_single_slot (pS23.2.1 (pFS.2.2.2.2.1 (pS01.2.1 hCl)))
        (fun j hj hne => by
          have p1 := hOthS3_5 j hj hne; have p2 := hOth j hj hne
          exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.trans p1.2.2.2.1⟩)
        hSlot,
    hTelL5 := fun sOut' hMid' hKL' hKS' hOth hZ => by
      have hEq := svmPflMktLossSum_single_slot_zero pFL.1 (fun j hj hne => by
        have p1 := hOthL2_5 j hj hne; have p2 := hOth j hj hne
        exact svmLegLossAt_eq_of_fields
          (by rw [hMid', hMkt45 MktOff.marketId (by decide), pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1])
          (by rw [hKL', hMkt45 MktOff.kLong (by decide), pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1])
          (by rw [hKS', hMkt45 MktOff.kShort (by decide), pSetS.2.2.2.2.2.2.2.1.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.1])
          (p2.1.trans p1.1) (p2.2.1.trans p1.2.1) (p2.2.2.1.trans p1.2.2.1)
          (p2.2.2.2.1.trans p1.2.2.2.1) (p2.2.2.2.2.trans p1.2.2.2.2)) hZ
      rw [pL12.2.2.1, pFL.2.2.2.2.2.1] at hEq; exact Nat.le_of_eq hEq,
    hTelS5 := fun sOut' hMid' hKL' hKS' hOth hZ => by
      have hEq := svmPflMktLossSum_single_slot_zero pFS.1 (fun j hj hne => by
        have p1 := hOthS3_5 j hj hne; have p2 := hOth j hj hne
        exact svmLegLossAt_eq_of_fields
          (by rw [hMid', hMkt45 MktOff.marketId (by decide), pSetS.2.2.2.2.2.2.2.1.1])
          (by rw [hKL', hMkt45 MktOff.kLong (by decide), pSetS.2.2.2.2.2.2.2.1.2.1])
          (by rw [hKS', hMkt45 MktOff.kShort (by decide), pSetS.2.2.2.2.2.2.2.1.2.2.1])
          (p2.1.trans p1.1) (p2.2.1.trans p1.2.1) (p2.2.2.1.trans p1.2.2.1)
          (p2.2.2.2.1.trans p1.2.2.2.1) (p2.2.2.2.2.trans p1.2.2.2.2)) hZ
      rw [pS23.2.2.1, pFS.2.2.2.2.2.1, pS01.2.2.1] at hEq; exact Nat.le_of_eq hEq }, hTail⟩

/-- Phase B summary (`s5 → s11`): pure math bounds, fee debit, and 6 market OI/rawBasis/ADL stores. -/
private structure Mode0MidSummary (mData fLData fSData : Ptr) (qty : UInt64) (slotL slotS : UInt64)
    (s5 s11 : SvmState) (rawAddL rawAddS newRawL newRawS adlL' adlS' fee : UInt64) : Prop where
  hSp11 : StackRoom s11 464
  hNewRawLPos : 0 < newRawL.toNat
  hNewRawSPos : 0 < newRawS.toNat
  hEffLPos : 0 < mulDivNat newRawL.toNat adlL'.toNat ADL_ONE.toNat
  hEffSPos : 0 < mulDivNat newRawS.toNat adlS'.toNat ADL_ONE.toNat
  hRawAddL : (s11.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat + rawAddL.toNat = newRawL.toNat
  hRawAddS : (s11.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat + rawAddS.toNat = newRawS.toNat
  hAdlL11 : s11.readU64 (mData + MktOff.adlLong) = adlL'
  hAdlS11 : s11.readU64 (mData + MktOff.adlShort) = adlS'
  hFeeLe : fee.toNat ≤ maxTradeFeeNat 0 qty.toNat
    (s5.readU64 (mData + MktOff.markPrice)).toNat (s5.readU64 (mData + MktOff.tradeFeeBps)).toNat
  hRew5_11 : (s11.readU64 (mData + MktOff.rewardAccrued)).toNat =
    (s5.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat + fee.toNat
  hCapL5_11 : svmPflTotalCap fLData s11 + fee.toNat = svmPflTotalCap fLData s5
  hCapS5_11 : svmPflTotalCap fSData s11 + fee.toNat = svmPflTotalCap fSData s5
  hMkt5_11 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
    ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
    ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
    ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
    ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
    ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
    ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
    ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
    s11.readU64 (mData + o) = s5.readU64 (mData + o)
  hLegL5_11 : ∀ j : UInt64, j.toNat < 8 →
    let lp := Program.legPtrAt fLData j
    s11.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
    s11.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
    s11.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
    s11.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
    s11.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK)
  hLegS5_11 : ∀ j : UInt64, j.toNat < 8 →
    let lp := Program.legPtrAt fSData j
    s11.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
    s11.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
    s11.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
    s11.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
    s11.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK)

private theorem mode0_mid_trace
    {dData mData fLData fSData qty slotL slotS : UInt64} {s5 sOut : SvmState}
    {jp : UInt64 → UInt64 → PUnit → SolanaM Unit}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hSp5 : StackRoom s5 568)
    (hStep : (do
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
      let __r ← storeU64 mData MktOff.adlShort adlS'
      jp rawAddL rawAddS __r) s5 = .ok () sOut) :
    ∃ s11 rawAddL rawAddS newRawL newRawS adlL' adlS' fee,
      Mode0MidSummary mData fLData fSData qty slotL slotS s5 s11 rawAddL rawAddS newRawL newRawS adlL' adlS' fee ∧
      jp rawAddL rawAddS () s11 = .ok () sOut := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hStep := bind_loadU64_ok hStep; have hStep := bind_loadU64_ok hStep; have hStep := bind_loadU64_ok hStep
  have hStep := bind_loadU64_ok hStep; have hStep := bind_loadU64_ok hStep
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hStep with ⟨oiL', _, hStep⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hStep with ⟨oiS', _, hStep⟩
  have ⟨_, hStep⟩ := bind_require_ok hStep; have hStep := bind_loadU64_ok hStep
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s6, hON, hStep⟩
  have ⟨_, _, _, _, _, hSt56, hA56, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ POS_SCALE _ s5 s6 (hSp5.mono (by omega)) hON
  have ⟨_, hStep⟩ := bind_require_ok hStep
  have hSp6 : StackRoom s6 560 := hSt56.room_after (need := 560) hSp5
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨rawAddL, s7, hRAL, hStep⟩
  have ⟨hA67, hSt67, _, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddL s6 s7 (hSp6.mono (by omega)) hRAL
  have hSp7 : StackRoom s7 552 := hSt67.room_after (need := 552) hSp6
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨rawAddS, s8, hRAS, hStep⟩
  have ⟨hA78, hSt78, _, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddS s7 s8 (hSp7.mono (by omega)) hRAS
  have hSp8 : StackRoom s8 544 := hSt78.room_after (need := 544) hSp7
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hStep with ⟨rL', _, hStep⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hStep with ⟨rS', _, hStep⟩
  have ⟨_, hStep⟩ := bind_require_ok hStep
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨adlL', s8a, hDL, hStep⟩
  have ⟨_, hADL, hStDL⟩ := deriveAdlU64_spec oiL' rL' adlL' s8 s8a (hSp8.mono (by omega)) hDL
  have hSp8a : StackRoom s8a 536 := hStDL.room_after (need := 536) hSp8
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨adlS', s8b, hDS, hStep⟩
  have ⟨_, hADS, hStDS⟩ := deriveAdlU64_spec oiS' rS' adlS' s8a s8b (hSp8a.mono (by omega)) hDS
  have hSp8b : StackRoom s8b 528 := hStDS.room_after (need := 528) hSp8a
  have hStep := bind_loadU64_ok hStep
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hStep with ⟨newRawL, hAddRL, hStep⟩
  have hStep := bind_loadU64_ok hStep
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hStep with ⟨newRawS, hAddRS, hStep⟩
  rw [checkedAdd64_ok_iff] at hAddRL hAddRS
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨effL, s8c, hEL, hStep⟩
  have ⟨_, hELVal, _, _, hStEL, hAEL, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawL adlL' ADL_ONE effL s8b s8c (hSp8b.mono (by omega)) hEL
  rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hELVal
  have hSp8c : StackRoom s8c 520 := hStEL.room_after (need := 520) hSp8b
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨effS, s8d, hES, hStep⟩
  have ⟨_, hESVal, _, _, hStES, hAES, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawS adlS' ADL_ONE effS s8c s8d (hSp8c.mono (by omega)) hES
  rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hESVal
  have hSp8d : StackRoom s8d 512 := hStES.room_after (need := 512) hSp8c
  have ⟨hEffPosB, hStep⟩ := bind_require_ok hStep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEffPosB
  have hEffLPos : 0 < mulDivNat newRawL.toNat adlL'.toNat ADL_ONE.toNat := by
    rw [← hELVal]; exact UInt64.lt_iff_toNat_lt.mp hEffPosB.1
  have hEffSPos : 0 < mulDivNat newRawS.toNat adlS'.toNat ADL_ONE.toNat := by
    rw [← hESVal]; exact UInt64.lt_iff_toNat_lt.mp hEffPosB.2
  have hNewRawLPos : 0 < newRawL.toNat := by
    by_cases h0 : newRawL.toNat = 0
    · rw [h0] at hEffLPos; unfold mulDivNat at hEffLPos; simp at hEffLPos
    · exact Nat.pos_of_ne_zero h0
  have hNewRawSPos : 0 < newRawS.toNat := by
    by_cases h0 : newRawS.toNat = 0
    · rw [h0] at hEffSPos; unfold mulDivNat at hEffSPos; simp at hEffSPos
    · exact Nat.pos_of_ne_zero h0
  have hStep := bind_loadU64_ok hStep
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨fee, s9, hFee, hStep⟩
  have ⟨hFeeEq, hA89, hSt89⟩ := computeMarginReq_spec qty _ _ fee s8d s9 (hSp8d.mono (by omega)) hFee
  have hSp9 : StackRoom s9 496 := hSt89.room_after (need := 496) hSp8d
  have hA56' : AccMemUnchanged s5 s6 := hA56
  have hAEL' : AccMemUnchanged s8b s8c := hAEL
  have hAES' : AccMemUnchanged s8c s8d := hAES
  have hA58b : AccMemUnchanged s5 s8b := (((hA56'.trans hA67).trans hA78).trans hADL).trans hADS
  have hA58d : AccMemUnchanged s5 s8d := (hA58b.trans hAEL').trans hAES'
  have hA59 : AccMemUnchanged s5 s9 := hA58d.trans hA89
  have hFeeLe : fee.toNat ≤ maxTradeFeeNat 0 qty.toNat (s5.readU64 (mData + MktOff.markPrice)).toNat
      (s5.readU64 (mData + MktOff.tradeFeeBps)).toNat := by
    unfold maxTradeFeeNat
    simp only [show (0 : UInt8) ≠ 1 by decide, show (0 : UInt8) ≠ 4 by decide, ↓reduceIte]
    rw [hFeeEq, memEqOutside_acc_readU64_eq hm (o := MktOff.tradeFeeBps) (by decide) hA58d]
    exact Nat.le_refl _
  rcases tradeCore_mode0_fee_helper hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp9 hStep with
    ⟨s10, hSp10, hCapL9_10, hCapS9_10, hRew9_10, hMkt9_10, hLegL9_10, hLegS9_10, hStep⟩
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, st1, w1, hStep⟩; rw [storeU64_ok_iff] at w1
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, st2, w2, hStep⟩; rw [storeU64_ok_iff] at w2
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, st3, w3, hStep⟩; rw [storeU64_ok_iff] at w3
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, st4, w4, hStep⟩; rw [storeU64_ok_iff] at w4
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, st5, w5, hStep⟩; rw [storeU64_ok_iff] at w5
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s11, w6, hTail⟩; rw [storeU64_ok_iff] at w6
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
  have hLegL5_11 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fLData j
      s11.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      s11.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      s11.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      s11.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      s11.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK) := fun j hj => by
    have p1 := accMem_preserves_leg_fields hfL hj hA59
    have p2 := hLegL9_10 j hj; have p3 := pL10_11.2.2.2 j hj
    exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
      p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
      p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩
  have hLegS5_11 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fSData j
      s11.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      s11.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      s11.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      s11.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      s11.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK) := fun j hj => by
    have p1 := accMem_preserves_leg_fields hfS hj hA59
    have p2 := hLegS9_10 j hj; have p3 := pS10_11.2.2.2 j hj
    exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
      p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
      p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩
  refine ⟨s11, rawAddL, rawAddS, newRawL, newRawS, adlL', adlS', fee, {
    hSp11 := hSp11, hNewRawLPos := hNewRawLPos, hNewRawSPos := hNewRawSPos,
    hEffLPos := hEffLPos, hEffSPos := hEffSPos,
    hRawAddL := by
      rw [(hLegL5_11 slotL hIdxL).2.2.2.1, ← (accMem_preserves_leg_fields hfL hIdxL hA58b).2.2.2.1, hAddRL.2.2.1],
    hRawAddS := by
      rw [(hLegS5_11 slotS hIdxS).2.2.2.1, ← (accMem_preserves_leg_fields hfS hIdxS hA58b).2.2.2.1, hAddRS.2.2.1],
    hAdlL11 := hAdlL11, hAdlS11 := hAdlS11, hFeeLe := hFeeLe,
    hRew5_11 := by
      rw [hMkt10_11 MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hRew9_10, memEqOutside_acc_readU64_eq hm (by decide) hA59],
    hCapL5_11 := by rw [pL10_11.1, hCapL9_10, accMem_preserves_totalCap hfL hA59],
    hCapS5_11 := by rw [pS10_11.1, hCapS9_10, accMem_preserves_totalCap hfS hA59],
    hMkt5_11 := fun o hf' dr d1 d2 d3 d4 d5 d6 => by
      rw [hMkt10_11 o hf' d1 d2 d3 d4 d5 d6, hMkt9_10 o hf' dr, memEqOutside_acc_readU64_eq hm hf' hA59],
    hLegL5_11 := hLegL5_11, hLegS5_11 := hLegS5_11 }, hTail⟩

/-- Intermediate summary of a successful Mode 0 `tradeCore` execution, isolating `do`-block
    decomposition from the postcondition assembly. -/
private structure Mode0Summary (mData fLData fSData : Ptr) (qty execPrice : UInt64)
    (sClk sOut : SvmState) (slotL slotS newRawL newRawS adlL' adlS' fee : UInt64)
    (lossL lossS spL spS : Nat) : Prop where
  hIdxL : slotL.toNat < 8
  hIdxS : slotS.toNat < 8
  hNewRawLPos : 0 < newRawL.toNat
  hNewRawSPos : 0 < newRawS.toNat
  hEffLPos : 0 < mulDivNat newRawL.toNat adlL'.toNat ADL_ONE.toNat
  hEffSPos : 0 < mulDivNat newRawS.toNat adlS'.toNat ADL_ONE.toNat
  hRawLBNat : (sOut.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat = newRawL.toNat
  hRawSBNat : (sOut.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat = newRawS.toNat
  hAdlLB : sOut.readU64 (mData + MktOff.adlLong) = adlL'
  hAdlSB : sOut.readU64 (mData + MktOff.adlShort) = adlS'
  hSideLOut : sOut.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG
  hSideSOut : sOut.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT
  hMid0B : sOut.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId)
  hOthL0B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
    let lp := Program.legPtrAt fLData j
    sOut.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
    sOut.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
    sOut.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
    sOut.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
    sOut.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK)
  hOthS0B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
    let lp := Program.legPtrAt fSData j
    sOut.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
    sOut.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
    sOut.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
    sOut.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
    sOut.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK)
  hImLPost : (sOut.readU64 (fLData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fLData sOut
  hImSPost : (sOut.readU64 (fSData + PflOff.totalIm)).toNat ≤ svmPflTotalCap fSData sOut
  hClamp : execPrice ≠ 0 →
    natAbsDiff execPrice.toNat (sClk.readU64 (mData + MktOff.markPrice)).toNat ≤
    mulDivNat (sClk.readU64 (mData + MktOff.markPrice)).toNat (svmMktOpenSpreadCapBps mData sClk).toNat BPS_DEN.toNat
  hFeeLe : fee.toNat ≤ maxTradeFeeNat 0 qty.toNat
    (sClk.readU64 (mData + MktOff.markPrice)).toNat (sClk.readU64 (mData + MktOff.tradeFeeBps)).toNat
  hRewB : (sOut.readU64 (mData + MktOff.rewardAccrued)).toNat =
    (sClk.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat + fee.toNat
  hSpLe : spL + spS ≤
    if execPrice.toNat = 0 ∨ execPrice.toNat = (sClk.readU64 (mData + MktOff.markPrice)).toNat then 0
    else mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat (sClk.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat
  hCapL : svmPflTotalCap fLData sClk ≤ svmPflTotalCap fLData sOut + lossL + fee.toNat + spL
  hCapS : svmPflTotalCap fSData sClk ≤ svmPflTotalCap fSData sOut + lossS + fee.toNat + spS
  hLossLeL : lossL ≤ svmPflMktLossSum mData fLData sClk
  hLossLeS : lossS ≤ svmPflMktLossSum mData fSData sClk
  hCleanL : SvmPflLegsClean fLData sClk → SvmPflLegsClean fLData sOut
  hCleanS : SvmPflLegsClean fSData sClk → SvmPflLegsClean fSData sOut
  hTelL : SvmPflLegsClean fLData sClk → lossL + svmPflMktLossSum mData fLData sOut ≤ svmPflMktLossSum mData fLData sClk
  hTelS : SvmPflLegsClean fSData sClk → lossS + svmPflMktLossSum mData fSData sOut ≤ svmPflMktLossSum mData fSData sClk

private theorem mode0_trace
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {sClk sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 696)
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
    ∃ slotL slotS newRawL newRawS adlL' adlS' fee lossL lossS spL spS,
      Mode0Summary mData fLData fSData qty execPrice sClk sOut
        slotL slotS newRawL newRawS adlL' adlS' fee lossL lossS spL spS := by
  rcases mode0_pre_spread hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hMode0 with
    ⟨s5, slotL, slotS, lossL, lossS, spL, spS, pre, hPost5⟩
  rcases mode0_mid_trace hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS pre.hIdxL pre.hIdxS pre.hSp5 hPost5 with
    ⟨s11, rawAddL, rawAddS, newRawL, newRawS, adlL', adlS', fee, mid, hPost11⟩
  clear hMode0 hPost5
  -- Factored `creditLegRaw` × 2 (`s11 → s12 → s13`)
  rw [bind_ok_iff] at hPost11; rcases hPost11 with ⟨_, s12, hCrL, hPost11⟩
  have ⟨hMCrL, hStCrL, hRawL12, hSideL12, hEKL12, _, _, _, hCapL12, _⟩ :=
    kernel_creditLegRaw_spec mData fLData slotL SIDE_LONG rawAddL curSlot s11 s12 hm hfL pre.hIdxL hMFL (mid.hSp11.mono (by omega)) hCrL
  have ⟨hMkt11_12, hOthL11_12, hMCrLW⟩ := legRawFootprint_preserves hm hfL pre.hIdxL hMFL hMCrL
  have hSp12 : StackRoom s12 424 := hStCrL.room_after (need := 424) mid.hSp11
  have pS11_12 := disj_pfl_preserves_all hfS hMCrLW (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFS h hx) (fun h => spansDisj_contra hLS h hx))
    (hMkt11_12 MktOff.marketId (by decide) (by decide)) (hMkt11_12 MktOff.kLong (by decide) (by decide)) (hMkt11_12 MktOff.kShort (by decide) (by decide))
  rw [bind_ok_iff] at hPost11; rcases hPost11 with ⟨_, s13, hCrS, hPost11⟩
  have ⟨hMCrS, hStCrS, hRawS13, hSideS13, hEKS13, _, _, _, hCapS13, _⟩ :=
    kernel_creditLegRaw_spec mData fSData slotS SIDE_SHORT rawAddS curSlot s12 s13 hm hfS pre.hIdxS hMFS (hSp12.mono (by omega)) hCrS
  have ⟨hMkt12_13, hOthS12_13, hMCrSW⟩ := legRawFootprint_preserves hm hfS pre.hIdxS hMFS hMCrS
  have hSp13 : StackRoom s13 384 := hStCrS.room_after (need := 384) hSp12
  have pL12_13 := disj_pfl_preserves_all hfL hMCrSW (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFL h hx) (fun h => spansDisj_contra hLS hx h))
    (hMkt12_13 MktOff.marketId (by decide) (by decide)) (hMkt12_13 MktOff.kLong (by decide) (by decide)) (hMkt12_13 MktOff.kShort (by decide) (by decide))
  -- `requirePortfolioIm` × 2 (`s13 → sOut`)
  rw [bind_ok_iff] at hPost11; rcases hPost11 with ⟨_, s14, hImL, hImS⟩
  have ⟨hA13_14, hSt13_14, hImL13⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13.mono (by omega)) hImL
  have hSp14 : StackRoom s14 192 := hSt13_14.room_after (need := 192) hSp13
  have ⟨hA14_B, _, hImS14⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s14 sOut hfS hSp14 hImS
  have hA13_B : AccMemUnchanged s13 sOut := hA13_14.trans hA14_B
  have hMkt5_B : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      sOut.readU64 (mData + o) = s5.readU64 (mData + o) := fun o hf' dr d1 d2 d3 d4 d5 d6 da => by
    rw [memEqOutside_acc_readU64_eq hm hf' hA13_B, hMkt12_13 o hf' da, hMkt11_12 o hf' da,
        mid.hMkt5_11 o hf' dr d1 d2 d3 d4 d5 d6]
  have hSlotL12_B := accMem_preserves_leg_fields hfL pre.hIdxL hA13_B
  have hSlotS13_B := accMem_preserves_leg_fields hfS pre.hIdxS hA13_B
  have hOthL5_B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      sOut.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      sOut.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      sOut.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      sOut.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      sOut.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := mid.hLegL5_11 j hj; have p2 := hOthL11_12 j hj hne; have p3 := pL12_13.2.2.2 j hj
    have p4 := accMem_preserves_leg_fields hfL hj hA13_B
    exact ⟨p4.1.trans (p3.1.trans (p2.1.trans p1.1)), p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)),
      p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)),
      p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)),
      p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))⟩
  have hOthS5_B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      sOut.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      sOut.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      sOut.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      sOut.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      sOut.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := mid.hLegS5_11 j hj; have p2 := pS11_12.2.2.2 j hj; have p3 := hOthS12_13 j hj hne
    have p4 := accMem_preserves_leg_fields hfS hj hA13_B
    exact ⟨p4.1.trans (p3.1.trans (p2.1.trans p1.1)), p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)),
      p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)),
      p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)),
      p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))⟩
  have hRawLBNat : (sOut.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat = newRawL.toNat := by
    rw [hSlotL12_B.2.2.2.1, (pL12_13.2.2.2 slotL pre.hIdxL).2.2.2.1, hRawL12, mid.hRawAddL]
  have hRawSBNat : (sOut.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat = newRawS.toNat := by
    rw [hSlotS13_B.2.2.2.1, hRawS13, (pS11_12.2.2.2 slotS pre.hIdxS).2.2.2.1, mid.hRawAddS]
  have hSideL11 : s11.readU8 (Program.legPtrAt fLData slotL + LegOff.side) =
      s5.readU8 (Program.legPtrAt fLData slotL + LegOff.side) := (mid.hLegL5_11 slotL pre.hIdxL).2.1
  have hSideS12 : s12.readU8 (Program.legPtrAt fSData slotS + LegOff.side) =
      s5.readU8 (Program.legPtrAt fSData slotS + LegOff.side) :=
    (pS11_12.2.2.2 slotS pre.hIdxS).2.1.trans (mid.hLegS5_11 slotS pre.hIdxS).2.1
  have hSideLOut : sOut.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
    rw [hSlotL12_B.2.1, (pL12_13.2.2.2 slotL pre.hIdxL).2.1, hSideL12, hSideL11]
    rcases pre.hSideL5_opt with h | ⟨h, _⟩ <;> simp [h]
  have hSideSOut : sOut.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
    rw [hSlotS13_B.2.1, hSideS13, hSideS12]
    rcases pre.hSideS5_opt with h | ⟨h, _⟩ <;> simp [h]
  have hMid5B : sOut.readU64 (mData + MktOff.marketId) = s5.readU64 (mData + MktOff.marketId) :=
    hMkt5_B MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hKL5B : sOut.readU64 (mData + MktOff.kLong) = s5.readU64 (mData + MktOff.kLong) :=
    hMkt5_B MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hKS5B : sOut.readU64 (mData + MktOff.kShort) = s5.readU64 (mData + MktOff.kShort) :=
    hMkt5_B MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨slotL, slotS, newRawL, newRawS, adlL', adlS', fee, lossL, lossS, spL, spS, {
    hIdxL := pre.hIdxL, hIdxS := pre.hIdxS,
    hNewRawLPos := mid.hNewRawLPos, hNewRawSPos := mid.hNewRawSPos,
    hEffLPos := mid.hEffLPos, hEffSPos := mid.hEffSPos,
    hRawLBNat := hRawLBNat, hRawSBNat := hRawSBNat,
    hAdlLB := by rw [memEqOutside_acc_readU64_eq hm (by decide) hA13_B, hMkt12_13 MktOff.adlLong (by decide) (by decide),
      hMkt11_12 MktOff.adlLong (by decide) (by decide), mid.hAdlL11],
    hAdlSB := by rw [memEqOutside_acc_readU64_eq hm (by decide) hA13_B, hMkt12_13 MktOff.adlShort (by decide) (by decide),
      hMkt11_12 MktOff.adlShort (by decide) (by decide), mid.hAdlS11],
    hSideLOut := hSideLOut, hSideSOut := hSideSOut,
    hMid0B := hMid5B.trans pre.hMid05,
    hOthL0B := fun j hj hne => by
      have p0 := pre.hOthL05 j hj hne; have p1 := hOthL5_B j hj hne
      exact ⟨p1.1.trans p0.1, p1.2.1.trans p0.2.1, p1.2.2.1.trans p0.2.2.1, p1.2.2.2.1.trans p0.2.2.2.1, p1.2.2.2.2.trans p0.2.2.2.2⟩,
    hOthS0B := fun j hj hne => by
      have p0 := pre.hOthS05 j hj hne; have p1 := hOthS5_B j hj hne
      exact ⟨p1.1.trans p0.1, p1.2.1.trans p0.2.1, p1.2.2.1.trans p0.2.2.1, p1.2.2.2.1.trans p0.2.2.2.1, p1.2.2.2.2.trans p0.2.2.2.2⟩,
    hImLPost := by
      rw [memEqOutside_acc_readU64_eq hfL (by decide) hA13_B, accMem_preserves_totalCap hfL hA13_B]; exact hImL13,
    hImSPost := by
      rw [memEqOutside_acc_readU64_eq hfS (by decide) hA14_B, accMem_preserves_totalCap hfS hA14_B]; exact hImS14,
    hClamp := pre.hClamp,
    hFeeLe := by have hF := mid.hFeeLe; rw [pre.hMP05, pre.hBps05] at hF; exact hF,
    hRewB := by
      rw [memEqOutside_acc_readU64_eq hm (by decide) hA13_B, hMkt12_13 MktOff.rewardAccrued (by decide) (by decide),
          hMkt11_12 MktOff.rewardAccrued (by decide) (by decide), mid.hRew5_11, pre.hRew05],
    hSpLe := pre.hSpLe,
    hCapL := pre.hCapL05 (by
      have h1 := accMem_preserves_totalCap hfL hA13_B
      have h2 := pL12_13.1; have hc := mid.hCapL5_11
      unfold svmPflTotalCap at h1 h2 hc ⊢; rw [h1, h2, hCapL12]; exact hc),
    hCapS := pre.hCapS05 (by
      have h1 := accMem_preserves_totalCap hfS hA13_B
      have h2 := pS11_12.1; have hc := mid.hCapS5_11
      unfold svmPflTotalCap at h1 h2 hc ⊢; rw [h1, hCapS13, h2]; exact hc),
    hLossLeL := pre.hLossLeL, hLossLeS := pre.hLossLeS,
    hCleanL := fun hCl => pre.hCleanL5 sOut hCl
      (fun j hj hne => by have p := hOthL5_B j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => absurd (by rw [← hRawLBNat, hR]; rfl) (Nat.ne_of_gt mid.hNewRawLPos)),
    hCleanS := fun hCl => pre.hCleanS5 sOut hCl
      (fun j hj hne => by have p := hOthS5_B j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => absurd (by rw [← hRawSBNat, hR]; rfl) (Nat.ne_of_gt mid.hNewRawSPos)),
    hTelL := fun hCl => pre.hTelL5 sOut hMid5B hKL5B hKS5B hOthL5_B (by
      apply svmLegLossAt_zero_of_entryK_eq
      rw [hSideLOut, hSlotL12_B.2.2.2.2, (pL12_13.2.2.2 slotL pre.hIdxL).2.2.2.2, hEKL12, hSideL11]
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases pre.hSideL5_opt with hFl | ⟨hL, hEK⟩
      · simp only [hFl, beq_self_eq_true, ↓reduceIte]
        rw [hKL5B, mid.hMkt5_11 MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      · have hNeFl : (s5.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_FLAT) = false := by
          rw [hL]; decide
        simp only [hNeFl, Bool.false_eq_true, ↓reduceIte]
        rw [(mid.hLegL5_11 slotL pre.hIdxL).2.2.2.2, hEK hCl, hKL5B, pre.hKL05]),
    hTelS := fun hCl => pre.hTelS5 sOut hMid5B hKL5B hKS5B hOthS5_B (by
      have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
      apply svmLegLossAt_zero_of_entryK_eq
      rw [hSideSOut, hSlotS13_B.2.2.2.2, hEKS13, hSideS12]
      simp only [hSNeL, Bool.false_eq_true, ↓reduceIte]
      rcases pre.hSideS5_opt with hFl | ⟨hS, hEK⟩
      · simp only [hFl, beq_self_eq_true, ↓reduceIte]
        rw [hKS5B, hMkt11_12 MktOff.kShort (by decide) (by decide),
            mid.hMkt5_11 MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      · have hNeFl : (s5.readU8 (Program.legPtrAt fSData slotS + LegOff.side) == SIDE_FLAT) = false := by
          rw [hS]; decide
        simp only [hNeFl, Bool.false_eq_true, ↓reduceIte]
        rw [(pS11_12.2.2.2 slotS pre.hIdxS).2.2.2.2, (mid.hLegS5_11 slotS pre.hIdxS).2.2.2.2, hEK hCl,
            hKS5B, pre.hKS05]) }⟩

private theorem mode0_eff
    {mData fLData fSData : Ptr} {qty execPrice : UInt64} {sClk sOut : SvmState}
    {slotL slotS newRawL newRawS adlL' adlS' fee : UInt64} {lossL lossS spL spS : Nat}
    (t : Mode0Summary mData fLData fSData qty execPrice sClk sOut
      slotL slotS newRawL newRawS adlL' adlS' fee lossL lossS spL spS) :
    TradeCoreEffQtyPost mData fLData fSData 0 sClk sOut := by
  have hSNeL : SIDE_SHORT ≠ SIDE_LONG := by decide
  refine ⟨fun _ => ⟨⟨slotL, slotS, t.hIdxL, t.hIdxS, t.hSideLOut, t.hSideSOut,
    by rw [t.hRawLBNat]; exact t.hNewRawLPos, by rw [t.hRawLBNat, t.hAdlLB]; exact t.hEffLPos,
    by rw [t.hRawSBNat]; exact t.hNewRawSPos, by rw [t.hRawSBNat, t.hAdlSB]; exact t.hEffSPos⟩,
    fun hMono => ⟨?_, ?_⟩⟩,
    fun h => absurd h (by decide),
    fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
  · exact svmPflMktEffQtyPos_of_single_slot t.hMid0B hMono.1 hMono.2
      (fun j hj hne => by have p := t.hOthL0B j hj hne; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      (fun _ _ _ => by rw [t.hSideLOut, t.hRawLBNat, t.hAdlLB]; simp only [↓reduceIte]; exact t.hEffLPos)
  · exact svmPflMktEffQtyPos_of_single_slot t.hMid0B hMono.1 hMono.2
      (fun j hj hne => by have p := t.hOthS0B j hj hne; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      (fun _ _ _ => by rw [t.hSideSOut, t.hRawSBNat, t.hAdlSB]; simp only [hSNeL, ↓reduceIte]; exact t.hEffSPos)

namespace TradeCoreBoundsInternal
/-- Mode 0 (`tradeCore`) exact capital/fee/spread/loss + positive-effQty proof (factored via `creditLegRaw`). -/
theorem tradeCore_mode0_cap_spec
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
  rcases mode0_trace hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hMode0 with
    ⟨slotL, slotS, newRawL, newRawS, adlL', adlS', fee, lossL, lossS, spL, spS, t⟩
  clear hMode0 hDM hDFL hDFS hMFL hMFS hLS hSpClk hd hm hfL hfS
  have hEffPost := mode0_eff t
  refine ⟨sOut, rfl, ⟨hQtyPos, Or.inl rfl, fun _ hNe => t.hClamp fun h => hNe (by rw [h]; rfl),
    fun _ => t.hImLPost, fun _ => t.hImSPost,
    ⟨fun h => absurd h (by decide), fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩,
    t.hCleanL, t.hCleanS,
    lossL, lossS, fee.toNat, fee.toNat, spL, spS,
    t.hFeeLe, t.hFeeLe,
    by rw [t.hRewB, Nat.add_assoc, Nat.add_sub_cancel_left],
    spread_le_maxTradeSpreadNat t.hSpLe,
    t.hCapL, t.hCapS,
    fun _ => t.hLossLeL, fun _ => t.hLossLeS,
    t.hTelL, t.hTelS⟩, hEffPost⟩

end TradeCoreBoundsInternal

end Percolator.Verify.KernelSpecs
