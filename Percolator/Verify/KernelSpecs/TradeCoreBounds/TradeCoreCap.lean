/-
  Percolator.Verify.KernelSpecs.TradeCoreBounds.TradeCoreCap
  Unified kernel_tradeCore_cap_spec and kernel_tradeCore_effQtyPos_spec combining Modes 0, 1, 2/3.
-/
import Percolator.Verify.KernelSpecs.TradeCoreBounds.Mode0
import Percolator.Verify.KernelSpecs.TradeCoreBounds.Mode1
import Percolator.Verify.KernelSpecs.TradeCoreBounds.Mode23

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Internal
open TradeCoreBoundsInternal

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
  rcases svmMktPureReduce_acc_pre hm hfX hAccClk hR with ⟨hM, hJ, hS⟩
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


end Percolator.Verify.KernelSpecs
