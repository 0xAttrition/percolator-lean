import Percolator.Verify.TypedOpenStepDmpHelpers

namespace Percolator.Verify.TypedOpenStepRefreshClaim
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepReadback
open Percolator.Verify.TypedOpenStepMatcherLoop Percolator.Verify.TypedOpenStepDmpHelpers

private theorem refresh_probe_equity {d m p slotIdx slot : Ptr} {s post : SvmState}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (hRm : StackRoom s 2000)
    (hP : (do
      let side ← Leg.get_side (legPtrAt p slotIdx)
      let rawB ← Leg.get_rawBasis (legPtrAt p slotIdx)
      SolanaM.require (side != SIDE_FLAT && decide (rawB > 0)) PErr.positionHealthy
      let kSide ← if side == SIDE_LONG then Market.get_kLong m else Market.get_kShort m
      let entryK ← Leg.get_entryK (legPtrAt p slotIdx)
      SolanaM.require (decide (entryK > kSide)) PErr.positionHealthy
      let loss ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
      let avail1 ← checkedAdd64 (← Leg.get_posPnl (legPtrAt p slotIdx)) (← PortfolioHeader.get_capital p)
      let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm (legPtrAt p slotIdx))
      SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
      Leg.set_bankruptMark (legPtrAt p slotIdx) 1
      Leg.set_lastRefreshSlot (legPtrAt p slotIdx) slot) s = .ok () post) :
    portfolioEquityState post p = portfolioEquityState s p ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState post p j = legEquityState s p j) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl post p) := by
  have afterLow := hRm.1
  have afterHigh := hRm.2
  svm_symexec +split hP using [ceilSat_frame]
  all_goals try omega
  all_goals
    have hM1 := leg_meta_write_pres pf.vp hi (by decide)
      (hs₂ ▸ leg_writeU8_memStackOr pf.vp hi (by decide : Leg.bankruptMarkOff.toNat + 1 ≤ Leg.size.toNat))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hM2 := leg_meta_write_pres pf.vp hi (by decide)
      (hs₃ ▸ leg_writeU64_memStackOr pf.vp hi (by decide : Leg.lastRefreshSlotOff.toNat + 8 ≤ Leg.size.toNat))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hPr := equity_eq_of_memStackOr pf.vp hi (hF₁.to_memStackOr afterHigh) (fun _ _ b => b)
    refine ⟨by rw [hM2.1, hM1.1, hPr.2.2.1], fun j hj => ?_, fun hc => hM2.2.2 (hM1.2.2 (hc.of_legs_eq hPr.2.1))⟩
    rw [hM2.2.1 j hj, hM1.2.1 j hj]
    unfold legEquityState
    rw [hPr.1, hPr.2.1 j hj]

private theorem refresh_settle_equity {d m p slotIdx slot : Ptr} {s post : SvmState}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0)
    (hRm : StackRoom s 2000)
    (hS : (do
      let _ ← settleAndRefreshLeg d m p slotIdx slot false
      freeLegIfEmpty p slotIdx) s = .ok () post) :
    MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p slotIdx)) 0
      (portfolioEquityState s p) (portfolioEquityState post p) ∧
    MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p slotIdx)) 0
      (legEquityState s p slotIdx) (legEquityState post p slotIdx) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl post p) := by
  obtain ⟨sf, settled, hSettle, hFree⟩ := (bind_ok_iff ..).mp hS
  have hSEq := settleAndRefreshLeg_equity pf hi (hRm.mono (by omega)) hSettle
  have hSf0 : sf = 0 := Classical.byContradiction fun hne => Bool.false_ne_true (hSEq.2.2.1 hne)
  have hSAct : (Leg.read settled (legPtrAt p slotIdx)).active ≠ 0 :=
    (settleAndRefreshLeg_pres pf hi slot hAct (hRm.mono (by omega)) hSettle).2.2.2.1 ▸ hAct
  have hFrEq := freeLegIfEmpty_equity pf hi hFree
  have hSetClean : InactiveLegsZeroPnl s p → InactiveLegsZeroPnl settled p := fun hC =>
    ⟨fun j hj ha => by
      by_cases hji : j = slotIdx
      · exact absurd (hji ▸ ha) hSAct
      · rw [hSEq.2.2.2.2.2.2.2 j hj hji] at ha ⊢
        exact hC.1 j hj ha,
     fun j hj ha hr => by
      by_cases hji : j = slotIdx
      · subst hji
        rw [hSEq.2.2.2.2.2.1]
        rw [hSEq.2.2.2.2.2.2.1] at hr
        exact hC.2 j hj hAct hr
      · rw [hSEq.2.2.2.2.2.2.2 j hj hji] at ha hr ⊢
        exact hC.2 j hj ha hr⟩
  refine ⟨?_, ?_, fun hc => freeLegIfEmpty_preserves_clean pf hi hFree (hSetClean hc)⟩
  · have h1 := hSEq.1
    rwa [hSf0, ← hFrEq.1] at h1
  · have h2 := hSEq.2.1
    rwa [hSf0, ← hFrEq.2.1] at h2

theorem markSettle_rw {M1 M2 : Market} {L1 L2 : Leg} {sf : UInt64} {a1 a2 b1 b2 : Nat}
    (hM : M1 = M2) (hL : L1 = L2) (hA : a1 = a2) (hB : b1 = b2)
    (h : MarkSettleEquityRule M1 L1 sf a1 b1) : MarkSettleEquityRule M2 L2 sf a2 b2 := by
  subst hM
  subst hL
  subst hA
  subst hB
  exact h

theorem markSettle_clamp_sf {M : Market} {L : Leg} {sf : UInt64} {a1 b1 a2 b2 : Nat}
    (h1 : MarkSettleEquityRule M L sf a1 b1) (h2 : MarkSettleEquityRule M L sf a2 b2) :
    ∃ sf' : UInt64, sf'.toNat ≤ markLossNat M L ∧
      MarkSettleEquityRule M L sf' a1 b1 ∧ MarkSettleEquityRule M L sf' a2 b2 := by
  unfold MarkSettleEquityRule at h1 h2
  unfold markLossNat
  dsimp only at h1 h2 ⊢
  by_cases hf : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · unfold MarkSettleEquityRule
      dsimp only
      rw [ite_eq_left hf] at h1 ⊢
      exact h1
    · unfold MarkSettleEquityRule
      dsimp only
      rw [ite_eq_left hf] at h2 ⊢
      exact h2
  · by_cases hg : L.entryK < if L.side = SIDE_LONG then M.kLong else M.kShort
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · unfold MarkSettleEquityRule
        dsimp only
        rw [ite_eq_right hf, ite_eq_left hg] at h1 ⊢
        exact h1
      · unfold MarkSettleEquityRule
        dsimp only
        rw [ite_eq_right hf, ite_eq_left hg] at h2 ⊢
        exact h2
    · by_cases hl : (if L.side = SIDE_LONG then M.kLong else M.kShort) < L.entryK
      · rw [ite_eq_right hf, ite_eq_right hg, ite_eq_left hl] at h1 h2
        have hNo : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
            ¬ (if L.side = SIDE_LONG then M.kLong else M.kShort) < L.entryK) :=
          fun bad => bad.elim (hf ∘ Or.inl) (fun b => b.elim (hf ∘ Or.inr) (· hl))
        refine ⟨sf, ?_, ?_, ?_⟩
        · rw [ite_eq_right hNo]
          exact h1.1
        · unfold MarkSettleEquityRule
          dsimp only
          rw [ite_eq_right hf, ite_eq_right hg, ite_eq_left hl]
          exact h1
        · unfold MarkSettleEquityRule
          dsimp only
          rw [ite_eq_right hf, ite_eq_right hg, ite_eq_left hl]
          exact h2
      · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
        · unfold MarkSettleEquityRule
          dsimp only
          rw [ite_eq_right hf, ite_eq_right hg, ite_eq_right hl] at h1 ⊢
          exact h1
        · unfold MarkSettleEquityRule
          dsimp only
          rw [ite_eq_right hf, ite_eq_right hg, ite_eq_right hl] at h2 ⊢
          exact h2

section
attribute [local irreducible] MarkSettleEquityRule

theorem handleRefreshLeg_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      (after = pre ∨
        ∃ (hM3 : 3 ≤ metas.length) (i : Nat) (_ : i < 8),
          pKey = (metas.get ⟨2, by omega⟩).key ∧
          let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
          ((portfolioEquity after = portfolioEquity pre ∧ ∀ j < 8, legEquity after j = legEquity pre j) ∨
            (MarkSettleEquityRule mkt (legOf pre i) 0 (portfolioEquity pre) (portfolioEquity after) ∧
             MarkSettleEquityRule mkt (legOf pre i) 0 (legEquity pre i) (legEquity after i))) ∧
          (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after)) := by
  obtain ⟨u, cert⟩ := handleRefreshLeg_cert w bounds run
  by_cases hTgt : pKey = u.b.key 2
  · obtain ⟨after, hLk, _, hMktPre, hEqPre, hLegsPre, hLegEqPre, hCleanPre,
      hEqPost, hLegEqPost, hCleanPost⟩ := dmp_target_readback u cert lookup hTgt
    have hRun := run
    unfold handleRefreshLeg at hRun
    obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp hRun
    dsimp only at h
    obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u', e1, e2, e3, e4, e5, e6, e7, e8⟩ := dmp_prefix cpi bounds parse check md pd
    subst dex mkt pfl prog parsed s1 s2 s3
    have pf := u'.pf
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
      (k := 2048) (by decide)
    svm_symexec h
    obtain ⟨slot, clockPost, clock, h⟩ := (bind_ok_iff ..).mp h
    have clockFrame := (o13_clock (room.mono (by omega)) clock).1
    obtain ⟨mid, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨slotIdx, afterFind, hFind, h⟩ := (bind_ok_iff ..).mp h
    have hAfterEq : afterFind = clockPost := (findLegLoop_spec (h := hFind)).1
    subst afterFind
    obtain ⟨hIdxLtB, h⟩ := SvmPeel.bind_require_ok h
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxLtB)
    have hAct := (findLegLoop_spec (h := hFind)).2.active (of_decide_eq_true hIdxLtB)
    have hRm : StackRoom clockPost 2000 := (o13_clock (room.mono (by omega)) clock).2.room_after
      (need := 2000) (room.mono (by omega))
    svm_symexec h 5
    have hClockToPre : MemStackOr u.b.sPre clockPost (fun _ => False) :=
      (show MemStackOr u.b.sPre (u.b.sPreCpi cpi) (fun _ => False) from fun x _ =>
        congrFun (serializeTxWithCpi_mem c metas signers ix w.progId cpi) x).trans_same clockFrame
    have hClockP := equity_eq_of_memStackOr pf.vp hi hClockToPre (fun _ _ b => b)
    have hClockM := Market.read_eq_of_memStackOr pf.vm hClockToPre (fun _ _ b => b)
    have hU2 : u'.b.dataPtr 2 = u.b.dataPtr 2 := rfl
    have hU1 : u'.b.dataPtr 1 = u.b.dataPtr 1 := rfl
    obtain ⟨flag, sFlag, hFlag, hF⟩ := KernelSpecs.do_if_val_jp_ok h
    have hSFlag : sFlag = clockPost := by
      by_cases hLen : slice.len ≥ 2
      · rw [ite_eq_left hLen] at hFlag
        exact ((loadU8_ok_iff ..).mp hFlag).2
      · rw [ite_eq_right hLen] at hFlag
        exact ((pure_ok_iff ..).mp hFlag).2
    subst sFlag
    rcases TypedTradeAndLiqSpecs.ifRun hF with ⟨_, hP⟩ | ⟨_, hS⟩
    · obtain ⟨hPEq, hPLeg, hPCl⟩ := refresh_probe_equity pf hi hRm hP
      refine ⟨after, hLk, Or.inr ⟨u.b.hLen, slotIdx.toNat, hi, hTgt, Or.inl ⟨?_, fun j hj => ?_⟩, fun hc =>
        hCleanPost.mpr (hU2 ▸ hPCl ((hCleanPre.mp hc).of_legs_eq (hU2 ▸ hClockP.2.1)))⟩⟩
      · rw [hEqPost, ← hU2, hPEq, hClockP.2.2.1, hU2, hEqPre]
      · rw [hLegEqPost j hj, ← hU2, hPLeg _ (Specs.ofNat_lt8 hj)]
        unfold legEquityState
        rw [hClockP.1, hClockP.2.1 _ (Specs.ofNat_lt8 hj), hU2, ← legEquityState, hLegEqPre j hj]
    · obtain ⟨_, hS⟩ := SvmPeel.bind_require_ok hS
      obtain ⟨hR1, hR2, hSCl⟩ := refresh_settle_equity pf hi hAct hRm hS
      have hIdxOf : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
      have hMktEq : Market.read clockPost (u'.b.dataPtr 1) =
          mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) u.b.hLen⟩).key) := by
        rw [hClockM, hU1, ← hMktPre]
        exact (congrArg (fun k => mktOf (c.acctOrEmpty k))
          (congrArg TxAccMeta.key (congrArg metas.get (Fin.ext rfl)))).symm
      have hLegEq : Leg.read clockPost (legPtrAt (u'.b.dataPtr 2) slotIdx) = legOf pre slotIdx.toNat := by
        rw [hLegsPre slotIdx.toNat hi, hIdxOf, ← hU2, hClockP.2.1 slotIdx hi]
      have hEq1 : portfolioEquityState clockPost (u'.b.dataPtr 2) = portfolioEquity pre := by
        rw [hClockP.2.2.1, hU2, ← hEqPre]
      have hEq2 : portfolioEquityState post (u'.b.dataPtr 2) = portfolioEquity after := by
        rw [hU2, ← hEqPost]
      have hLEq1 : legEquityState clockPost (u'.b.dataPtr 2) slotIdx = legEquity pre slotIdx.toNat := by
        rw [hClockP.2.2.2, hU2, hLegEqPre slotIdx.toNat hi, hIdxOf]
      have hLEq2 : legEquityState post (u'.b.dataPtr 2) slotIdx = legEquity after slotIdx.toNat := by
        rw [hU2, hLegEqPost slotIdx.toNat hi, hIdxOf]
      have hF1 := markSettle_rw hMktEq hLegEq hEq1 hEq2 hR1
      have hF2 := markSettle_rw hMktEq hLegEq hLEq1 hLEq2 hR2
      exact ⟨after, hLk, Or.inr ⟨u.b.hLen, slotIdx.toNat, hi, hTgt, Or.inr ⟨hF1, hF2⟩,
        fun hc => hCleanPost.mpr (hU2 ▸ hSCl ((hCleanPre.mp hc).of_legs_eq (hU2 ▸ hClockP.2.1)))⟩⟩
  · exact ⟨pre, dmp_non_target_stutter u cert hOpen lookup hTgt, Or.inl rfl⟩

end

#print axioms handleRefreshLeg_step_equity
end Percolator.Verify.TypedOpenStepRefreshClaim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepRefreshClaim."
