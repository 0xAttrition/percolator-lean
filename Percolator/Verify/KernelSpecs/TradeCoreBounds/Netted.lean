/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds.Netted
  Mode 4 (tradeNettedCore) capital, fee, spread, and loss spec.
-/
import Percolator.Verify.KernelSpecs.TradeCoreBounds.CallerFrame
import Percolator.Verify.KernelSpecs.TradeCoreBounds.TradeCoreCap

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal
open TradeCoreBoundsInternal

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
    fun hq hw => let ⟨rB, rS⟩ := hRedW hq hw; ⟨svmMktPureReduce_acc_post hm hfB hAcc rB, svmMktPureReduce_acc_post hm hfS hAcc rS⟩,
    fun hq hw => let ⟨rB, rS⟩ := hImW hq hw
      ⟨rB.elim (fun hI => Or.inl (by rw [memEqOutside_acc_readU64_eq hfB (by decide) hAcc, accMem_preserves_totalCap hfB hAcc]; exact hI))
         (fun ⟨ha, r⟩ => Or.inr ⟨ha, svmMktPureReduce_acc_post hm hfB hAcc r⟩),
       rS.elim (fun hI => Or.inl (by rw [memEqOutside_acc_readU64_eq hfS (by decide) hAcc, accMem_preserves_totalCap hfS hAcc]; exact hI))
         (fun ⟨ha, r⟩ => Or.inr ⟨ha, svmMktPureReduce_acc_post hm hfS hAcc r⟩)⟩,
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
    fun hq hw => let ⟨rB, rS⟩ := hRedW hq hw; ⟨svmMktPureReduce_acc_pre hm hfB hAcc rB, svmMktPureReduce_acc_pre hm hfS hAcc rS⟩,
    fun hq hw => let ⟨rB, rS⟩ := hImW hq hw
      ⟨rB.elim Or.inl (fun ⟨ha, r⟩ => Or.inr ⟨ha, svmMktPureReduce_acc_pre hm hfB hAcc r⟩),
       rS.elim Or.inl (fun ⟨ha, r⟩ => Or.inr ⟨ha, svmMktPureReduce_acc_pre hm hfS hAcc r⟩)⟩,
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
    · exact absurd h0 (Nat.ne_of_gt hq)
    · have hEq : (if q = 0 ∨ execPrice.toNat = 0 ∨ execPrice.toNat = markP then 0
          else mulDivCeilNat q (natAbsDiff execPrice.toNat markP) POS_SCALE.toNat) =
        (if execPrice.toNat = 0 ∨ execPrice.toNat = markP then 0
          else mulDivCeilNat q (natAbsDiff execPrice.toNat markP) POS_SCALE.toNat + 0) := by
        split <;> split
        · rfl
        · rename_i h1 h2; exact absurd (h1.resolve_left h0) h2
        · rename_i h1 h2; exact absurd (Or.inr h2) h1
        · exact (Nat.add_zero _).symm
      rw [hEq]; exact hSp'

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
          · exact svmMktPureReduce_trans (hRA hq1) hR2'
          · exact svmMktPureReduce_acc_pre hm hfX (hq1_0 (by omega)) hR2'
        exact svmMktPureReduce_acc_post hm hfX hAcc3 hSB
    · have hq1 : 0 < q1 := by omega
      exact Or.inr (svmMktPureReduce_acc_post hm hfX ((hq2_0 (by omega)).trans hAcc3) (hRA hq1))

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
    split
    · split
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · split
      · rename_i h1' h2'; exact absurd (Or.inr h2') h1'
      · exact Nat.le_add_right _ _
  have a1 := Nat.le_trans h1 (hBnd 1 q1 (by decide))
  have a2 := Nat.le_trans h2 (hBnd 2 q2 (by decide))
  have a3 := Nat.le_trans h3 (hBnd 0 q3 (by decide))
  have hSumSp : (spB1 + spB2 + spB3) + (spS1 + spS2 + spS3) =
      (spB1 + spS1) + (spB2 + spS2) + (spB3 + spS3) := by ac_rfl
  rw [hSumSp]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add a1 a2) a3) hTri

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
      (fun ⟨_, hO⟩ => hImOrRedB.elim id (fun hR => absurd hO (svmMktPureReduce_not_netOpened hR))),
    fun hCond => hCond.elim (fun h0 => absurd h0 (by decide))
      (fun ⟨_, hO⟩ => hImOrRedS.elim id (fun hR => absurd hO (svmMktPureReduce_not_netOpened hR))),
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
        have hRedB : SvmMktPureReduce mData fBuyer s s' := svmMktPureReduce_acc_post hm hfB hAccAS (hRed1 hq1 rfl).1
        have hRedS : SvmMktPureReduce mData fSeller s s' := svmMktPureReduce_acc_post hm hfS hAccAS (hRed1 hq1 rfl).2
        exact False.elim (hOpen.elim (fun h => svmMktPureReduce_not_netOpened hRedB h) (fun h => svmMktPureReduce_not_netOpened hRedS h))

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


end Percolator.Verify.KernelSpecs
