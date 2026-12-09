/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds.Mode1
  Mode 1 (tradeCore bilateral reduce) capital, fee, spread, loss, and effQty spec.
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

private theorem mode1_cap_tel {c0 c1 c2 c4 c5 c6 c7 c8 cB l spL spS : Nat}
    (h1 : c0 ≤ c1 + l) (h2 : c2 = c1) (h3 : c4 = c2) (h4 : c5 = c4)
    (h5 : c6 + spL = c5 + spS) (h6 : c7 = c6) (h7 : c8 = c7) (h8 : cB = c8) :
    c0 ≤ cB + l + 0 + spL := by omega

private theorem mode1_cap_telS {c0 c1 c2 c4 c5 c6 c7 c8 cB l spL spS : Nat}
    (h1 : c1 = c0) (h2 : c1 ≤ c2 + l) (h3 : c4 = c2) (h4 : c5 = c4)
    (h5 : c6 + spS = c5 + spL) (h6 : c7 = c6) (h7 : c8 = c7) (h8 : cB = c8) :
    c0 ≤ cB + l + 0 + spS := by omega

/-- Intermediate summary of a successful Mode 1 `tradeCore` execution, isolating the
    20-step `do`-block decomposition from the postcondition assembly. -/
private structure Mode1Summary (mData fLData fSData : Ptr) (qty execPrice : UInt64)
    (allowWideClose : UInt8) (sClk sOut : SvmState)
    (slotL slotS : UInt64) (s1 s4 s5 s7 s8 : SvmState) (redL redS : UInt64) (spL spS : Nat) : Prop where
  hIdxL : slotL.toNat < 8
  hIdxS : slotS.toNat < 8
  hActL0 : sClk.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0
  hMidL0 : sClk.readU64 (Program.legPtrAt fLData slotL + LegOff.marketId) = sClk.readU64 (mData + MktOff.marketId)
  hMinL0 : ∀ k : UInt64, k.toNat < slotL.toNat →
    sClk.readU8 (Program.legPtrAt fLData k + LegOff.active) ≠ 0 →
    sClk.readU64 (Program.legPtrAt fLData k + LegOff.marketId) ≠ sClk.readU64 (mData + MktOff.marketId)
  hActS0 : sClk.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0
  hMidS0 : sClk.readU64 (Program.legPtrAt fSData slotS + LegOff.marketId) = sClk.readU64 (mData + MktOff.marketId)
  hMinS0 : ∀ k : UInt64, k.toNat < slotS.toNat →
    sClk.readU8 (Program.legPtrAt fSData k + LegOff.active) ≠ 0 →
    sClk.readU64 (Program.legPtrAt fSData k + LegOff.marketId) ≠ sClk.readU64 (mData + MktOff.marketId)
  hSideL0 : sClk.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG
  hSideS0 : sClk.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT
  hRLPos : 0 < (sClk.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
  hRSPos : 0 < (s1.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
  hEKL4 : s4.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = sClk.readU64 (mData + MktOff.kLong)
  hEKS4 : s4.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s1.readU64 (mData + MktOff.kShort)
  hSideL4 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG
  hSideS4 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT
  hRawL4 : s4.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = sClk.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)
  hRawS4 : s4.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) = sClk.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)
  hBRP : BilateralReducePost mData fLData fSData slotL slotS qty redL redS true s4 s5
  hClamp : (allowWideClose == 0) = true → execPrice ≠ 0 →
    natAbsDiff execPrice.toNat (s5.readU64 (mData + MktOff.markPrice)).toNat ≤
    mulDivNat (s5.readU64 (mData + MktOff.markPrice)).toNat (svmMktOpenSpreadCapBps mData s5).toNat BPS_DEN.toNat
  hSpLe : spS + spL ≤ if execPrice.toNat = 0 ∨ execPrice.toNat = (s5.readU64 (mData + MktOff.markPrice)).toNat then 0
    else mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat (s5.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat
  hCapL : svmPflTotalCap fLData sClk ≤ svmPflTotalCap fLData sOut + svmLegLossAt mData fLData slotL sClk + 0 + spL
  hCapS : svmPflTotalCap fSData sClk ≤ svmPflTotalCap fSData sOut + svmLegLossAt mData fSData slotS s1 + 0 + spS
  hLegLossS01 : svmLegLossAt mData fSData slotS s1 = svmLegLossAt mData fSData slotS sClk
  hLossS01 : svmPflMktLossSum mData fSData s1 = svmPflMktLossSum mData fSData sClk
  hCleanS01 : SvmPflLegsClean fSData sClk → SvmPflLegsClean fSData s1
  hClL78 : SvmPflLegsClean fLData s7 → SvmPflLegsClean fLData s8
  hClL8B : SvmPflLegsClean fLData s8 → SvmPflLegsClean fLData sOut
  hClS8B : SvmPflLegsClean fSData s8 → SvmPflLegsClean fSData sOut
  hZL78 : svmLegLossAt mData fLData slotL s7 = 0 → svmLegLossAt mData fLData slotL s8 = 0
  hZS8B : svmLegLossAt mData fSData slotS s8 = 0 → svmLegLossAt mData fSData slotS sOut = 0
  hStFrL : let lp := Program.legPtrAt fLData slotL
    s8 = s7 ∨ (s7.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      s7.readU64 (lp + LegOff.rawBasis) = 0 ∧ s8.readU8 (lp + LegOff.active) = 0)
  hStFrS : let lp := Program.legPtrAt fSData slotS
    sOut = s8 ∨ (s8.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      s8.readU64 (lp + LegOff.rawBasis) = 0 ∧ sOut.readU8 (lp + LegOff.active) = 0)
  hSlotL7 : let lp := Program.legPtrAt fLData slotL
    s7.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
    s7.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
    s7.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK)
  hSlotL8B : let lp := Program.legPtrAt fLData slotL
    sOut.readU8 (lp + LegOff.active) = s8.readU8 (lp + LegOff.active) ∧
    sOut.readU8 (lp + LegOff.side) = s8.readU8 (lp + LegOff.side) ∧
    sOut.readU64 (lp + LegOff.marketId) = s8.readU64 (lp + LegOff.marketId) ∧
    sOut.readU64 (lp + LegOff.rawBasis) = s8.readU64 (lp + LegOff.rawBasis) ∧
    sOut.readU64 (lp + LegOff.entryK) = s8.readU64 (lp + LegOff.entryK)
  hSlotS58 : let lp := Program.legPtrAt fSData slotS
    s8.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
    s8.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
    s8.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
    s8.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
    s8.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK)
  hOthL0B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
    let lp := Program.legPtrAt fLData j
    sOut.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
    sOut.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
    sOut.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
    sOut.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
    sOut.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK)
  hOthL07 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
    let lp := Program.legPtrAt fLData j
    s7.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
    s7.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
    s7.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
    s7.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
    s7.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK)
  hOthS0B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
    let lp := Program.legPtrAt fSData j
    sOut.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
    sOut.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
    sOut.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
    sOut.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
    sOut.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK)
  hOthS18 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
    let lp := Program.legPtrAt fSData j
    s8.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
    s8.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
    s8.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
    s8.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
    s8.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK)
  hMkt05_mp : s5.readU64 (mData + MktOff.markPrice) = sClk.readU64 (mData + MktOff.markPrice)
  hMkt05_mmb : svmMktOpenSpreadCapBps mData s5 = svmMktOpenSpreadCapBps mData sClk
  hMid0B : sOut.readU64 (mData + MktOff.marketId) = sClk.readU64 (mData + MktOff.marketId)
  hKL0B : sOut.readU64 (mData + MktOff.kLong) = sClk.readU64 (mData + MktOff.kLong)
  hKS0B : sOut.readU64 (mData + MktOff.kShort) = sClk.readU64 (mData + MktOff.kShort)
  hMid8B : sOut.readU64 (mData + MktOff.marketId) = s8.readU64 (mData + MktOff.marketId)
  hKL8B : sOut.readU64 (mData + MktOff.kLong) = s8.readU64 (mData + MktOff.kLong)
  hKS8B : sOut.readU64 (mData + MktOff.kShort) = s8.readU64 (mData + MktOff.kShort)
  hKL07 : s7.readU64 (mData + MktOff.kLong) = sClk.readU64 (mData + MktOff.kLong)
  hKS18 : s8.readU64 (mData + MktOff.kShort) = s1.readU64 (mData + MktOff.kShort)
  hRew0B : sOut.readU64 (mData + MktOff.rewardAccrued) = sClk.readU64 (mData + MktOff.rewardAccrued)
  hAdlL5B : sOut.readU64 (mData + MktOff.adlLong) = s5.readU64 (mData + MktOff.adlLong)
  hAdlS5B : sOut.readU64 (mData + MktOff.adlShort) = s5.readU64 (mData + MktOff.adlShort)

private theorem mode1_trace
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {allowWideClose : UInt8} {sClk sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 664)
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
    ∃ slotL slotS s1 s4 s5 s7 s8 redL redS spL spS,
      Mode1Summary mData fLData fSData qty execPrice allowWideClose sClk sOut slotL slotS s1 s4 s5 s7 s8 redL redS spL spS := by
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
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s1, hSetL, hMode1⟩
  rcases settleAndRefreshLeg_cap_helper hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hActL0 hMidL0 hSetL with
    ⟨hCapL01, hEKL01, hActL01, hSideL01, hMidL01, hRawL01, hOthL01, ⟨hMidM01, hKL01, hKS01, hMP01, _, hMmb01, hRew01⟩, hMemL01, hStL01⟩
  have hSp1 : StackRoom s1 608 := hStL01.room_after (need := 608) hSpClk
  rcases disj_pfl_preserves_all hfS hMemL01 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFS h hx
      · exact spansDisj_contra hMFS h hx
      · exact spansDisj_contra hLS h hx) hMidM01 hKL01 hKS01 with
    ⟨hCapS01, hCleanS01, hLossS01, hLegS01⟩
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s2, hSetS, hMode1⟩
  rcases settleAndRefreshLeg_cap_helper hd hm hfS hIdxS hDM hDFS hMFS (hSp1.mono (by omega))
      (by rw [(hLegS01 slotS hIdxS).1]; exact hActS0)
      (by rw [(hLegS01 slotS hIdxS).2.2.1, hMidS0, hMidM01]) hSetS with
    ⟨hCapS12, hEKS12, hActS12, hSideS12, hMidS12, hRawS12, hOthS12, ⟨hMidM12, hKL12, hKS12, hMP12, _, hMmb12, hRew12⟩, hMemS12, hStS12⟩
  have hSp2 : StackRoom s2 552 := hStS12.room_after (need := 552) hSp1
  rcases disj_pfl_preserves_all hfL hMemS12 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFL h hx
      · exact spansDisj_contra hMFL h hx
      · exact spansDisj_contra hLS hx h) hMidM12 hKL12 hKS12 with
    ⟨hCapL12, _, _, hLegL12⟩
  have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s3, hSCL, hMode1⟩
  have ⟨hA23, hSt23, _, hRLPos2, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redL s2 s3 (hSp2.mono (by omega)) hSCL
  have hSp3 : StackRoom s3 536 := hSt23.room_after (need := 536) hSp2
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s4, hSCS, hMode1⟩
  have ⟨hA34, hSt34, _, hRSPos2, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redS s3 s4 (hSp3.mono (by omega)) hSCS
  have hSp4 : StackRoom s4 520 := hSt34.room_after (need := 520) hSp3
  have hA24 := hA23.trans hA34
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s5, hBR, hMode1⟩
  have hBRP := kernel_bilateralReduceCore_spec mData fLData fSData slotL slotS qty redL redS curSlot true
    s4 s5 hm hfL hfS hIdxL hIdxS hMFL hMFS hLS (hSp4.mono (by omega)) hBR
  have ⟨hMkt45, hOthL45, hOthS45⟩ := bilateralReduce_preserves hm hfL hfS hIdxL hIdxS hMFL hMFS hLS hBRP.memOut
  have hSp5 : StackRoom s5 408 := hBRP.st.room_after (need := 408) hSp4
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
    unfold svmPflTotalCap; rw [hL, Nat.add_right_comm _ _ spL, hCL6, Nat.add_right_comm _ _ spS]
  have hCapS56 : svmPflTotalCap fSData s6 + spS = svmPflTotalCap fSData s5 + spL := by
    have hL : s6.readU64 (fSData + PflOff.totalLockedMm) = s5.readU64 (fSData + PflOff.totalLockedMm) :=
      hfS.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
        hr.elim (spanValid_field_disj hfS (by decide) (by decide) (by decide) hx)
          (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
    unfold svmPflTotalCap; rw [hL, Nat.add_right_comm _ _ spS, hCS6, Nat.add_right_comm _ _ spL]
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
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s8, hFrL, hFrS⟩
  have ⟨hCapL78, hClL78, hZL78, hOthL78, hMkt78, hMemF78⟩ := freeLegIfEmpty_cap_helper hm hfL hIdxL hMFL hFrL
  have hStFrL := kernel_freeLegIfEmpty_state fLData slotL s7 s8 hfL hIdxL hFrL
  rcases disj_pfl_preserves_all hfS hMemF78 (fun x hx hr => spansDisj_contra hLS hr hx)
      (hMkt78 MktOff.marketId (by decide)) (hMkt78 MktOff.kLong (by decide)) (hMkt78 MktOff.kShort (by decide)) with
    ⟨hCapS78, _, _, hLegS78⟩
  have ⟨hCapS8B, hClS8B, hZS8B, hOthS8B, hMkt8B, hMemF8B⟩ := freeLegIfEmpty_cap_helper hm hfS hIdxS hMFS hFrS
  have hStFrS := kernel_freeLegIfEmpty_state fSData slotS s8 sOut hfS hIdxS hFrS
  rcases disj_pfl_preserves_all hfL hMemF8B (fun x hx hr => spansDisj_contra hLS hx hr)
      (hMkt8B MktOff.marketId (by decide)) (hMkt8B MktOff.kLong (by decide)) (hMkt8B MktOff.kShort (by decide)) with
    ⟨hCapL8B, hClL8B, _, hLegL8B⟩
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
  have hOthL07 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      s7.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
      s7.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
      s7.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
      s7.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
      s7.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := hOthL01 j hj hne; have p2 := hLegL12 j hj
    have p3 := accMem_preserves_leg_fields hfL hj hA24; have p4 := hOthL45 j hj hne
    have p5 := hLegL56 j hj; have p6 := accMem_preserves_leg_fields hfL hj hA67
    exact ⟨p6.1.trans (p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1)))),
      p6.2.1.trans (p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)))),
      p6.2.2.1.trans (p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)))),
      p6.2.2.2.1.trans (p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)))),
      p6.2.2.2.2.trans (p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))))⟩
  have hOthS18 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      s8.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s8.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s8.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s8.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s8.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := hOthS12 j hj hne; have p2 := accMem_preserves_leg_fields hfS hj hA24
    have p3 := hOthS45 j hj hne; have p4 := hLegS56 j hj; have p5 := accMem_preserves_leg_fields hfS hj hA67
    have p6 := hLegS78 j hj
    exact ⟨p6.1.trans (p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1)))),
      p6.2.1.trans (p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)))),
      p6.2.2.1.trans (p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)))),
      p6.2.2.2.1.trans (p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)))),
      p6.2.2.2.2.trans (p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))))⟩
  have hRLPos : 0 < (sClk.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat := by
    rw [← hRawL01, ← (hLegL12 slotL hIdxL).2.2.2.1]; exact hRLPos2
  have hRSPos : 0 < (s1.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat := by
    rw [← hRawS12]; exact hRSPos2
  exact ⟨slotL, slotS, s1, s4, s5, s7, s8, redL, redS, spL, spS, {
    hIdxL := hIdxL, hIdxS := hIdxS,
    hActL0 := hActL0, hMidL0 := hMidL0, hMinL0 := hMinL0,
    hActS0 := hActS0, hMidS0 := hMidS0, hMinS0 := hMinS0,
    hSideL0 := hSideL0, hSideS0 := hSideS0, hRLPos := hRLPos, hRSPos := hRSPos,
    hEKL4 := by rw [(accMem_preserves_leg_fields hfL hIdxL hA24).2.2.2.2, (hLegL12 slotL hIdxL).2.2.2.2,
      hEKL01 (by rw [hSideL0]; decide) hRLPos, hSideL0]; rfl,
    hEKS4 := by rw [(accMem_preserves_leg_fields hfS hIdxS hA24).2.2.2.2,
      hEKS12 (by rw [(hLegS01 slotS hIdxS).2.1, hSideS0]; decide) hRSPos,
      (hLegS01 slotS hIdxS).2.1, hSideS0]; rfl,
    hSideL4 := by rw [(accMem_preserves_leg_fields hfL hIdxL hA24).2.1, (hLegL12 slotL hIdxL).2.1, hSideL01, hSideL0],
    hSideS4 := by rw [(accMem_preserves_leg_fields hfS hIdxS hA24).2.1, hSideS12, (hLegS01 slotS hIdxS).2.1, hSideS0],
    hRawL4 := by rw [(accMem_preserves_leg_fields hfL hIdxL hA24).2.2.2.1, (hLegL12 slotL hIdxL).2.2.2.1, hRawL01],
    hRawS4 := by rw [(accMem_preserves_leg_fields hfS hIdxS hA24).2.2.2.1, hRawS12, (hLegS01 slotS hIdxS).2.2.2.1],
    hBRP := hBRP, hClamp := hClamp, hSpLe := hSpLe,
    hCapL := mode1_cap_tel hCapL01 hCapL12 (accMem_preserves_totalCap hfL hA24) hBRP.capL' hCapL56
      (accMem_preserves_totalCap hfL hA67) hCapL78 hCapL8B,
    hCapS := mode1_cap_telS hCapS01 hCapS12 (accMem_preserves_totalCap hfS hA24) hBRP.capS' hCapS56
      (accMem_preserves_totalCap hfS hA67) hCapS78 hCapS8B,
    hLegLossS01 := by
      have p := hLegS01 slotS hIdxS
      exact svmLegLossAt_eq_of_fields hMidM01 hKL01 hKS01 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
    hLossS01 := hLossS01, hCleanS01 := hCleanS01,
    hClL78 := hClL78, hClL8B := hClL8B, hClS8B := hClS8B,
    hZL78 := hZL78, hZS8B := hZS8B, hStFrL := hStFrL, hStFrS := hStFrS,
    hSlotL7 := by
      have p1 := hLegL56 slotL hIdxL; have p2 := accMem_preserves_leg_fields hfL hIdxL hA67
      exact ⟨p2.2.1.trans p1.2.1, p2.2.2.2.1.trans p1.2.2.2.1, p2.2.2.2.2.trans p1.2.2.2.2⟩,
    hSlotL8B := hLegL8B slotL hIdxL,
    hSlotS58 := by
      have p1 := hLegS56 slotS hIdxS; have p2 := accMem_preserves_leg_fields hfS hIdxS hA67
      have p3 := hLegS78 slotS hIdxS
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
        p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
        p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩,
    hOthL0B := fun j hj hne => by
      have p1 := hOthL07 j hj hne; have p2 := hOthL78 j hj hne; have p3 := hLegL8B j hj
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
        p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
        p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩,
    hOthL07 := hOthL07,
    hOthS0B := fun j hj hne => by
      have p0 := hLegS01 j hj; have p1 := hOthS18 j hj hne; have p2 := hOthS8B j hj hne
      exact ⟨p2.1.trans (p1.1.trans p0.1), p2.2.1.trans (p1.2.1.trans p0.2.1),
        p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1), p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1),
        p2.2.2.2.2.trans (p1.2.2.2.2.trans p0.2.2.2.2)⟩,
    hOthS18 := hOthS18,
    hMkt05_mp := by
      rw [hMkt45 MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          memEqOutside_acc_readU64_eq hm (by decide) hA24, hMP12, hMP01],
    hMkt05_mmb := by
      rw [← hMmb01, ← hMmb12]; unfold svmMktOpenSpreadCapBps
      rw [hMkt45 MktOff.imBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMkt45 MktOff.mmBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          memEqOutside_acc_readU64_eq hm (by decide) hA24,
          memEqOutside_acc_readU64_eq hm (by decide) hA24],
    hMid0B := by rw [hMkt2_B MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMidM12, hMidM01],
    hKL0B := by rw [hMkt2_B MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hKL12, hKL01],
    hKS0B := by rw [hMkt2_B MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hKS12, hKS01],
    hMid8B := hMkt8B MktOff.marketId (by decide),
    hKL8B := hMkt8B MktOff.kLong (by decide),
    hKS8B := hMkt8B MktOff.kShort (by decide),
    hKL07 := by
      rw [memEqOutside_acc_readU64_eq hm (o := MktOff.kLong) (by decide) hA67, hMkt56 MktOff.kLong (by decide),
          hMkt45 MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          memEqOutside_acc_readU64_eq hm (o := MktOff.kLong) (by decide) hA24, hKL12, hKL01],
    hKS18 := by
      rw [hMkt78 MktOff.kShort (by decide), memEqOutside_acc_readU64_eq hm (o := MktOff.kShort) (by decide) hA67,
          hMkt56 MktOff.kShort (by decide),
          hMkt45 MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          memEqOutside_acc_readU64_eq hm (o := MktOff.kShort) (by decide) hA24, hKS12],
    hRew0B := by rw [hMkt2_B MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRew12, hRew01],
    hAdlL5B := by
      rw [hMkt8B MktOff.adlLong (by decide), hMkt78 MktOff.adlLong (by decide),
          memEqOutside_acc_readU64_eq hm (by decide) hA67, hMkt56 MktOff.adlLong (by decide)],
    hAdlS5B := by
      rw [hMkt8B MktOff.adlShort (by decide), hMkt78 MktOff.adlShort (by decide),
          memEqOutside_acc_readU64_eq hm (by decide) hA67, hMkt56 MktOff.adlShort (by decide)] }⟩

private theorem mode1_eff_and_red
    {mData fLData fSData : Ptr} {qty execPrice : UInt64} {allowWideClose : UInt8} {sClk sOut : SvmState}
    {slotL slotS : UInt64} {s1 s4 s5 s7 s8 : SvmState} {redL redS : UInt64} {spL spS : Nat}
    (t : Mode1Summary mData fLData fSData qty execPrice allowWideClose sClk sOut slotL slotS s1 s4 s5 s7 s8 redL redS spL spS) :
    TradeCoreEffQtyPost mData fLData fSData 1 sClk sOut ∧
    SvmMktPureReduce mData fLData sClk sOut ∧
    SvmMktPureReduce mData fSData sClk sOut := by
  have hEffL_slot : sOut.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 →
      0 < (sOut.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat →
      sOut.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG ∧
      0 < mulDivNat (sOut.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat
            (sOut.readU64 (mData + MktOff.adlLong)).toNat ADL_ONE.toNat := fun hAct hRPos => by
    rw [t.hSlotL8B.1] at hAct
    rcases t.hStFrL with hEq8 | ⟨_, _, hA0⟩
    · rw [t.hSlotL8B.2.2.2.1, hEq8, t.hSlotL7.2.1] at hRPos
      have hNe0 : (s4.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL == 0) = false := by
        rw [← t.hBRP.rLegL']; exact beq_eq_false_iff_ne.mpr fun h => by rw [h] at hRPos; change 0 < 0 at hRPos; omega
      refine ⟨by rw [t.hSlotL8B.2.1, hEq8, t.hSlotL7.1, t.hBRP.sideL', hNe0, t.hSideL4]; rfl,
              by rw [t.hSlotL8B.2.2.2.1, hEq8, t.hSlotL7.2.1, t.hAdlL5B]; exact t.hBRP.effPosL' rfl hRPos⟩
    · exact absurd hA0 hAct
  have hEffS_slot : sOut.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 →
      0 < (sOut.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat →
      sOut.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT ∧
      0 < mulDivNat (sOut.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat
            (sOut.readU64 (mData + MktOff.adlShort)).toNat ADL_ONE.toNat := fun hAct hRPos => by
    rcases t.hStFrS with rfl | ⟨_, _, hA0⟩
    · rw [t.hSlotS58.2.2.2.1] at hRPos
      have hNe0 : (s4.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS == 0) = false := by
        rw [← t.hBRP.rLegS']; exact beq_eq_false_iff_ne.mpr fun h => by rw [h] at hRPos; change 0 < 0 at hRPos; omega
      refine ⟨by rw [t.hSlotS58.2.1, t.hBRP.sideS', hNe0, t.hSideS4]; rfl,
              by rw [t.hSlotS58.2.2.2.1, t.hAdlS5B]; exact t.hBRP.effPosS' rfl hRPos⟩
    · exact absurd hA0 hAct
  have hSNeL : SIDE_SHORT ≠ SIDE_LONG := by decide
  refine ⟨⟨fun h => absurd h (by decide),
    fun _ => ⟨⟨slotL, slotS, t.hIdxL, t.hIdxS, hEffL_slot, hEffS_slot⟩, fun hMono => ⟨?_, ?_⟩⟩,
    fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩, ?_, ?_⟩
  · exact svmPflMktEffQtyPos_of_single_slot t.hMid0B hMono.1 hMono.2
      (fun j hj hne => by have p := t.hOthL0B j hj hne; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      (fun hAct _ hRPos => by have ⟨hS, hE⟩ := hEffL_slot hAct hRPos; rw [hS]; simp only [↓reduceIte]; exact hE)
  · exact svmPflMktEffQtyPos_of_single_slot t.hMid0B hMono.1 hMono.2
      (fun j hj hne => by have p := t.hOthS0B j hj hne; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      (fun hAct _ hRPos => by have ⟨hS, hE⟩ := hEffS_slot hAct hRPos; rw [hS]; simp only [hSNeL, ↓reduceIte]; exact hE)
  · refine svmMktPureReduce_of_single_slot t.hIdxL t.hMid0B
      (fun j hj hne => by have p := t.hOthL0B j hj hne; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      t.hActL0 t.hMidL0 t.hMinL0 (fun hAct _ hSdNe => by
        rw [t.hSlotL8B.1] at hAct
        rcases t.hStFrL with hEq8 | ⟨_, _, hA0⟩
        · rw [t.hSlotL8B.2.1, hEq8, t.hSlotL7.1] at hSdNe
          have hNe0 : s4.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL ≠ 0 := fun h0 =>
            hSdNe (by rw [t.hBRP.sideL', beq_iff_eq.mpr h0]; rfl)
          refine ⟨?_, ?_⟩
          · rw [t.hSlotL8B.2.1, hEq8, t.hSlotL7.1, t.hBRP.sideL', beq_eq_false_iff_ne.mpr hNe0]
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [t.hSideL4, t.hSideL0]
          · rw [t.hSlotL8B.2.2.2.1, hEq8, t.hSlotL7.2.1, t.hBRP.rLegL', t.hRawL4]
            have hLeL := t.hBRP.redLLeLeg; rw [t.hRawL4] at hLeL
            rw [u64_sub_toNat_noWrap hLeL]; have := t.hBRP.redLPos; omega
        · exact absurd hA0 hAct)
  · refine svmMktPureReduce_of_single_slot t.hIdxS t.hMid0B
      (fun j hj hne => by have p := t.hOthS0B j hj hne; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      t.hActS0 t.hMidS0 t.hMinS0 (fun hAct _ hSdNe => by
        rcases t.hStFrS with rfl | ⟨_, _, hA0⟩
        · rw [t.hSlotS58.2.1] at hSdNe
          have hNe0 : s4.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS ≠ 0 := fun h0 =>
            hSdNe (by rw [t.hBRP.sideS', beq_iff_eq.mpr h0]; rfl)
          refine ⟨?_, ?_⟩
          · rw [t.hSlotS58.2.1, t.hBRP.sideS', beq_eq_false_iff_ne.mpr hNe0]
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [t.hSideS4, t.hSideS0]
          · rw [t.hSlotS58.2.2.2.1, t.hBRP.rLegS', t.hRawS4]
            have hLeS := t.hBRP.redSLeLeg; rw [t.hRawS4] at hLeS
            rw [u64_sub_toNat_noWrap hLeS]; have := t.hBRP.redSPos; omega
        · exact absurd hA0 hAct)

namespace TradeCoreBoundsInternal
/-- Mode 1 (`tradeCore`) exact capital/fee/spread/loss + positive-effQty proof (factored via `sideCapAndRedU64` + `bilateralReduceCore`). -/
theorem tradeCore_mode1_cap_spec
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
  rcases mode1_trace hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hMode1 with
    ⟨slotL, slotS, s1, s4, s5, s7, s8, redL, redS, spL, spS, t⟩
  clear hMode1 hDM hDFL hDFS hMFL hMFS hLS hSpClk hd hm hfL hfS
  have ⟨hEffPost, hPureRedL, hPureRedS⟩ := mode1_eff_and_red t
  let lossL := svmLegLossAt mData fLData slotL sClk
  let lossS := svmLegLossAt mData fSData slotS s1
  refine ⟨sOut, rfl, ⟨hQtyPos, Or.inr (Or.inl rfl), fun hCond hNe => ?_,
    fun h => absurd h (by rintro (h0 | ⟨_, hO⟩); exact absurd h0 (by decide); exact svmMktPureReduce_not_netOpened hPureRedL hO),
    fun h => absurd h (by rintro (h0 | ⟨_, hO⟩); exact absurd h0 (by decide); exact svmMktPureReduce_not_netOpened hPureRedS hO),
    ⟨fun _ => ⟨hPureRedL, hPureRedS⟩, fun h => h.elim (fun h2 => absurd h2 (by decide)) (fun h3 => absurd h3 (by decide))⟩,
    fun hCl => ?_, fun hCl => ?_,
    lossL, lossS, 0, 0, spL, spS, Nat.zero_le _, Nat.zero_le _,
    by rw [t.hRew0B]; exact (Nat.sub_self _).symm,
    by rw [← t.hMkt05_mp, Nat.add_comm]; exact spread_le_maxTradeSpreadNat t.hSpLe,
    t.hCapL, t.hCapS,
    fun _ => svmLegLossAt_le_sum t.hIdxL,
    fun _ => by rw [← t.hLossS01]; exact svmLegLossAt_le_sum t.hIdxS,
    fun hCl => ?_, fun hCl => ?_⟩, hEffPost⟩
  · have hAw : (allowWideClose == 0) = true := by
      rcases hCond with (h | h | h) | ⟨_, hAw⟩ | ⟨h4, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact beq_iff_eq.mpr hAw
      · exact absurd h4 (by decide)
    have hC := t.hClamp hAw (fun h => hNe (by rw [h]; rfl))
    rw [t.hMkt05_mp, t.hMkt05_mmb] at hC; exact hC
  · apply t.hClL8B; apply t.hClL78
    exact svmPflLegsClean_of_single_slot hCl
      (fun j hj hne => by have p := t.hOthL07 j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => by
        rw [t.hSlotL7.2.1, t.hBRP.rLegL'] at hR
        rw [t.hSlotL7.1, t.hBRP.sideL', beq_iff_eq.mpr hR]; rfl)
  · apply t.hClS8B
    exact svmPflLegsClean_of_single_slot (t.hCleanS01 hCl)
      (fun j hj hne => by have p := t.hOthS18 j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => by
        rw [t.hSlotS58.2.2.2.1, t.hBRP.rLegS'] at hR
        rw [t.hSlotS58.2.1, t.hBRP.sideS', beq_iff_eq.mpr hR]; rfl)
  · have hZL7 : svmLegLossAt mData fLData slotL s7 = 0 := by
      by_cases hR0 : s4.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL = 0
      · exact svmLegLossAt_zero_of_side_flat (by rw [t.hSlotL7.1, t.hBRP.sideL', beq_iff_eq.mpr hR0]; rfl)
      · apply svmLegLossAt_zero_of_entryK_eq
        rw [t.hSlotL7.1, t.hBRP.sideL', t.hSlotL7.2.2, t.hBRP.entryKL', t.hEKL4]
        simp only [beq_eq_false_iff_ne.mpr hR0, Bool.false_eq_true, ↓reduceIte, t.hSideL4, beq_self_eq_true]
        exact t.hKL07.symm
    have hZLB : svmLegLossAt mData fLData slotL sOut = 0 := by
      have hZL8 := t.hZL78 hZL7
      have p := t.hSlotL8B
      rw [svmLegLossAt_eq_of_fields t.hMid8B t.hKL8B t.hKS8B p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2, hZL8]
    have hEq := svmPflMktLossSum_single_slot_zero t.hIdxL (fun j hj hne => by
      have p := t.hOthL0B j hj hne
      exact svmLegLossAt_eq_of_fields t.hMid0B t.hKL0B t.hKS0B p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hZLB
    exact Nat.le_of_eq hEq
  · have hZS8 : svmLegLossAt mData fSData slotS s8 = 0 := by
      have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
      by_cases hR0 : s4.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS = 0
      · exact svmLegLossAt_zero_of_side_flat (by rw [t.hSlotS58.2.1, t.hBRP.sideS', beq_iff_eq.mpr hR0]; rfl)
      · apply svmLegLossAt_zero_of_entryK_eq
        rw [t.hSlotS58.2.1, t.hBRP.sideS', t.hSlotS58.2.2.2.2, t.hBRP.entryKS', t.hEKS4]
        simp only [beq_eq_false_iff_ne.mpr hR0, Bool.false_eq_true, ↓reduceIte, t.hSideS4, hSNeL]
        exact t.hKS18.symm
    have hZSB := t.hZS8B hZS8
    have hEq := svmPflMktLossSum_single_slot_zero t.hIdxS (fun j hj hne => by
      have p := t.hOthS0B j hj hne
      exact svmLegLossAt_eq_of_fields t.hMid0B t.hKL0B t.hKS0B p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hZSB
    change svmLegLossAt mData fSData slotS s1 + svmPflMktLossSum mData fSData sOut ≤ svmPflMktLossSum mData fSData sClk
    rw [t.hLegLossS01]
    exact Nat.le_of_eq hEq

end TradeCoreBoundsInternal

end Percolator.Verify.KernelSpecs
