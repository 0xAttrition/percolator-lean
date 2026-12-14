import Percolator.Verify.TypedOpenStepRefreshClaim

namespace Percolator.Verify.TypedOpenStepClearClaim
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleHelpers Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeM01
open Percolator.Verify.TypedOpenStepReadback Percolator.Verify.TypedOpenStepMatcherLoop
open Percolator.Verify.TypedOpenStepDmpHelpers Percolator.Verify.TypedOpenStepRefreshClaim

private theorem closeSide_cond {m oiOff rawOff adlOff rawB : Ptr} {w : Bool} {s t : SvmState}
    (h : closeSingleLegSide m oiOff rawOff adlOff rawB w s = .ok () t) :
    w = true ∨ s.readU64 (m + oiOff) = 0 := by
  unfold closeSingleLegSide at h
  cases w
  · simp only [Bool.not_false, ↓reduceIte] at h
    obtain ⟨oi, s1, hLd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hLd
    obtain ⟨hEqB, _⟩ := SvmPeel.bind_require_ok h
    exact Or.inr (beq_iff_eq.mp hEqB)
  · exact Or.inl rfl

private theorem clear_tail_equity {d m p slotIdx rawB slot : Ptr} {side st : UInt8}
    {beforeClose post : SvmState} (pf : PFrame d m p) (hi : slotIdx.toNat < 8)
    (hRmClose : StackRoom beforeClose 1600)
    (hTail : (do
      if side == SIDE_LONG then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB (st == STATUS_WINDDOWN)
      else
        closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB (st == STATUS_WINDDOWN)
      Leg.set_side (legPtrAt p slotIdx) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p slotIdx) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p slotIdx slot
      freeLegIfEmpty p slotIdx) beforeClose = .ok () post) :
    (st = STATUS_WINDDOWN ∨
      (if side = SIDE_LONG then (Market.read beforeClose m).oiLong else (Market.read beforeClose m).oiShort) = 0) ∧
    portfolioEquityState post p = portfolioEquityState beforeClose p ∧
    legEquityState post p slotIdx = legEquityState beforeClose p slotIdx ∧
    (InactiveLegsZeroPnl beforeClose p → InactiveLegsZeroPnl post p) := by
  obtain ⟨_, beforeFlat, hClose, hTail⟩ := KernelSpecs.do_if_val_jp_ok hTail
  obtain ⟨_, afterSide, hSide, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨_, beforeCnt, hRaw, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨_, afterCnt, hCnt, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨_, synced, hSync, hFree⟩ := (bind_ok_iff ..).mp hTail
  have hCloseFr := closeSingleLegSide_frame pf (side == SIDE_LONG) rawB (st == STATUS_WINDDOWN)
    (hRmClose.mono (by omega)) hClose
  have hRmSync : StackRoom afterCnt 160 := by
    have hSpC : afterCnt.stackSp = beforeFlat.stackSp := by
      obtain ⟨_, _, _, h4⟩ := (subU64At_ok_iff ..).mp hCnt
      rw [h4, (storeU64_ok_iff ..).mp hRaw, (storeU8_ok_iff ..).mp hSide]
      rfl
    exact StackRoom.of_sp_eq (hCloseFr.2.room_after (need := 160) (hRmClose.mono (by omega))) hSpC
  have hECl := equity_eq_of_memStackOr pf.vp hi hCloseFr.1
    (fun x hx hIn => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hIn))
  have hEFl := leg_set_flat_zero_pres pf.vp hi hSide hRaw
  have hECnt := equity_eq_of_memStackOr pf.vp hi
    (subU64_mem pf.vm (by decide : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat) hCnt)
    (fun x hx hIn => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hIn))
  have hESync := syncLegMargins_equity pf hi (hRmSync.mono (by omega)) hSync
  have hEFree := freeLegIfEmpty_equity pf hi hFree
  have hGate : st = STATUS_WINDDOWN ∨
      (if side = SIDE_LONG then (Market.read beforeClose m).oiLong else (Market.read beforeClose m).oiShort) = 0 := by
    by_cases hL : side = SIDE_LONG
    · have hLb : (side == SIDE_LONG) = true := beq_iff_eq.mpr hL
      rw [ite_eq_left hLb] at hClose
      rcases closeSide_cond hClose with hWd | hOi
      · exact Or.inl (beq_iff_eq.mp hWd)
      · right
        rw [ite_eq_left hL]
        exact hOi
    · have hLb : (side == SIDE_LONG) = false := beq_false_of_ne hL
      rw [ite_eq_right (by simp [hLb])] at hClose
      rcases closeSide_cond hClose with hWd | hOi
      · exact Or.inl (beq_iff_eq.mp hWd)
      · right
        rw [ite_eq_right hL]
        exact hOi
  refine ⟨hGate, by rw [hEFree.1, hESync.1, hECnt.2.2.1, hEFl.1, hECl.2.2.1],
    by rw [hEFree.2.1, hESync.2.1, hECnt.2.2.2, hEFl.2.1 slotIdx hi, hECl.2.2.2], fun hc => ?_⟩
  have hC2 : InactiveLegsZeroPnl afterCnt p :=
    (hEFl.2.2 (hc.of_legs_eq hECl.2.1)).of_legs_eq hECnt.2.1
  obtain ⟨_, _, _, _, cSync, _⟩ := syncLegMargins_spec pf hi slot afterCnt synced rfl rfl rfl rfl
    (hRmSync.mono (by omega)) hSync
  have hActSync : (Leg.read synced (legPtrAt p slotIdx)).active = (Leg.read afterCnt (legPtrAt p slotIdx)).active := by
    rw [cSync.rl]
  have hSdSync : (Leg.read synced (legPtrAt p slotIdx)).side = (Leg.read afterCnt (legPtrAt p slotIdx)).side := by
    rw [cSync.rl]
  have hRwSync : (Leg.read synced (legPtrAt p slotIdx)).rawBasis =
      (Leg.read afterCnt (legPtrAt p slotIdx)).rawBasis := by
    rw [cSync.rl]
  have hC3 : InactiveLegsZeroPnl synced p :=
    ⟨fun j hj ha => by
      by_cases hji : j = slotIdx
      · subst hji
        rw [hActSync] at ha
        rw [hESync.2.2.2.1]
        exact hC2.1 j hj ha
      · rw [hESync.2.2.2.2.2.2.2.2 j hj hji] at ha ⊢
        exact hC2.1 j hj ha,
     fun j hj ha hr => by
      by_cases hji : j = slotIdx
      · subst hji
        rw [hActSync] at ha
        rw [hRwSync] at hr
        rw [hSdSync]
        exact hC2.2 j hj ha hr
      · rw [hESync.2.2.2.2.2.2.2.2 j hj hji] at ha hr ⊢
        exact hC2.2 j hj ha hr⟩
  exact freeLegIfEmpty_preserves_clean pf hi hFree hC3

private theorem clear_fresh_tail {d m p mktView pfl progId sf slotIdx rawB slot : Ptr} {side st : UInt8}
    {settled post : SvmState} (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (hRmS : StackRoom settled 1900)
    (h : (do
      if sf > 0 then
        let n ← Input.numAccounts ACC_MEM_LO
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mktView
        let tc := if n > 3 then n - 3 else 0
        let ts ← if tc > 0 then AccountView.nextCursor pfl else pure (0 : UInt64)
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        checkAllLegsFreshLoop p freshCtx slot 0 false
      if side == SIDE_LONG then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB (st == STATUS_WINDDOWN)
      else
        closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB (st == STATUS_WINDDOWN)
      Leg.set_side (legPtrAt p slotIdx) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p slotIdx) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p slotIdx slot
      freeLegIfEmpty p slotIdx) settled = .ok () post) :
    ∃ beforeClose,
      MemStackOr settled beforeClose (fun _ => False) ∧
      ((st = STATUS_WINDDOWN ∨
        (if side = SIDE_LONG then (Market.read beforeClose m).oiLong
         else (Market.read beforeClose m).oiShort) = 0) ∧
      portfolioEquityState post p = portfolioEquityState beforeClose p ∧
      legEquityState post p slotIdx = legEquityState beforeClose p slotIdx ∧
      (InactiveLegsZeroPnl beforeClose p → InactiveLegsZeroPnl post p)) := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hLowS := hRmS.1
    have hHighS := hRmS.2
    svm_symexec h 3
    obtain ⟨ts, sTs, hTs, hRest⟩ := KernelSpecs.do_if_val_jp_ok h
    have hTsEq : sTs = settled₂ := by
      by_cases hgt : (if settled.readU64 ACC_MEM_LO > 3 then settled.readU64 ACC_MEM_LO - 3 else 0) > 0
      · rw [ite_eq_left hgt] at hTs
        exact ((nextCursor_ok_iff _ _ _ _).mp hTs).1
      · rw [ite_eq_right hgt] at hTs
        exact ((pure_ok_iff ..).mp hTs).2
    subst sTs
    have hRmTs : StackRoom settled₂ 1850 := hstack.room_after (need := 1850) (hRmS.mono (by omega))
    have hLoT := hRmTs.1
    have hHiT := hRmTs.2
    have hMemTs : MemStackOr settled settled₂ (fun _ => False) := by svm_frame_close
    clear hstack hframe
    svm_symexec hRest 6
    obtain ⟨_, beforeClose, hFr, hRest⟩ := (bind_ok_iff ..).mp hRest
    have hRmFr : StackRoom _ 192 := hstack.room_after (need := 192) (hRmTs.mono (by omega))
    obtain ⟨hFrF, _⟩ := TypedTradeAndLiqSpecs.freshLoop_frame (portfolio_frame pf.vp) freshCtx slot 0 false hRmFr hFr
    have hMemRest : MemStackOr settled₂ settled₂₆ (fun _ => False) := by svm_frame_close
    have hMemFr := (AccountFrameAuto.StepFrame.iff_symFrame.mp hFrF).1.to_memStackOr hRmFr.2
    have hRmCl : StackRoom beforeClose 1600 :=
      (hstack.trans (AccountFrameAuto.StepFrame.iff_symFrame.mp hFrF).2).room_after (need := 1600)
        (hRmTs.mono (by decide))
    exact ⟨beforeClose, (hMemTs.trans_same hMemRest).trans_same hMemFr, clear_tail_equity pf hi hRmCl hRest⟩
  · exact ⟨settled, MemStackOr.refl _ _, clear_tail_equity pf hi (hRmS.mono (by omega)) h⟩

section
attribute [local irreducible] MarkSettleEquityRule

theorem handleClearDeadLeg_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      (after = pre ∨
        ∃ (hM3 : 3 ≤ metas.length) (i : Nat) (_ : i < 8) (sf : UInt64),
          pKey = (metas.get ⟨2, by omega⟩).key ∧
          let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
          sf.toNat ≤ markLossNat mkt (legOf pre i) ∧
          (mkt.status = STATUS_WINDDOWN ∨
            (if (legOf pre i).side = SIDE_LONG then mkt.oiLong else mkt.oiShort) = 0) ∧
          MarkSettleEquityRule mkt (legOf pre i) sf (portfolioEquity pre) (portfolioEquity after) ∧
          MarkSettleEquityRule mkt (legOf pre i) sf (legEquity pre i) (legEquity after i) ∧
          (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after)) := by
  obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  by_cases hTgt : pKey = u.b.key 2
  · obtain ⟨after, hLk, _, hMktPre, hEqPre, hLegsPre, hLegEqPre, hCleanPre,
      hEqPost, hLegEqPost, hCleanPost⟩ := dmp_target_readback u cert lookup hTgt
    have hRun := run
    unfold handleClearDeadLeg at hRun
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
    svm_symexec h 8
    obtain ⟨sf, settled, hSettle, h⟩ := (bind_ok_iff ..).mp h
    have hSEq := settleAndRefreshLeg_equity pf hi (hRm.mono (by omega)) hSettle
    have hSAct : (Leg.read settled (legPtrAt (u'.b.dataPtr 2) slotIdx)).active ≠ 0 := by
      obtain ⟨hLoss, hWin⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge
        (u'.b.dataPtr 0) (u'.b.dataPtr 1) (u'.b.dataPtr 2) slotIdx true
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, move, _⟩, _⟩ :=
        settleAndRefreshLeg_core pf hi slot true clockPost settled sf
          rfl rfl rfl rfl (hRm.mono (by omega)) hLoss hWin hSettle
      have ids := move.identity
      simp only [Prod.mk.injEq] at ids
      rw [(congrArg Leg.active ctx.rl).trans ids.2.2]
      exact hAct
    have hRmS : StackRoom settled 1900 :=
      (TypedLiqMode1.settle_keeps pf hi slot true (hRm.mono (by omega)) hSettle).2.room_after
        (need := 1900) (hRm.mono (by omega))
    obtain ⟨beforeClose, hMemFr, hGateRaw, hEqAfter, hLegAfter, hCleanAfter⟩ := clear_fresh_tail pf hi hRmS h
    have hEFr := equity_eq_of_memStackOr pf.vp hi hMemFr (fun _ _ b => b)
    have hMFr := Market.read_eq_of_memStackOr pf.vm hMemFr (fun _ _ b => b)
    have hClockToPre : MemStackOr u.b.sPre clockPost (fun _ => False) :=
      (show MemStackOr u.b.sPre (u.b.sPreCpi cpi) (fun _ => False) from fun x _ =>
        congrFun (serializeTxWithCpi_mem c metas signers ix w.progId cpi) x).trans_same clockFrame
    have hClockP := equity_eq_of_memStackOr pf.vp hi hClockToPre (fun _ _ b => b)
    have hClockM := Market.read_eq_of_memStackOr pf.vm hClockToPre (fun _ _ b => b)
    have hU2 : u'.b.dataPtr 2 = u.b.dataPtr 2 := rfl
    have hU1 : u'.b.dataPtr 1 = u.b.dataPtr 1 := rfl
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
    have hEq2 : portfolioEquityState settled (u'.b.dataPtr 2) = portfolioEquity after := by
      rw [← hEFr.2.2.1, ← hEqAfter, hU2, ← hEqPost]
    have hLEq1 : legEquityState clockPost (u'.b.dataPtr 2) slotIdx = legEquity pre slotIdx.toNat := by
      rw [hClockP.2.2.2, hU2, hLegEqPre slotIdx.toNat hi, hIdxOf]
    have hLEq2 : legEquityState settled (u'.b.dataPtr 2) slotIdx = legEquity after slotIdx.toNat := by
      rw [← hEFr.2.2.2, ← hLegAfter, hU2, hLegEqPost slotIdx.toNat hi, hIdxOf]
    have hGate : (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) u.b.hLen⟩).key)).status =
        STATUS_WINDDOWN ∨
        (if (legOf pre slotIdx.toNat).side = SIDE_LONG then
          (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) u.b.hLen⟩).key)).oiLong
         else (mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) u.b.hLen⟩).key)).oiShort) = 0 := by
      rw [← hMktEq, ← hLegEq]
      rcases hGateRaw with hWd | hOi
      · left
        have hStPre : (Market.read u.b.sPre (u.b.dataPtr 1)).status =
            (serializeTxWithCpi c metas signers ix w.progId cpi).readU8 (u'.b.dataPtr 1 + Market.statusOff) := by
          change u.b.sPre.mem _ = (serializeTxWithCpi c metas signers ix w.progId cpi).mem _
          exact (congrFun (serializeTxWithCpi_mem c metas signers ix w.progId cpi) _).symm
        rw [hClockM, hU1, hStPre]
        exact hWd
      · right
        rw [hMFr, hSEq.2.2.2.2.1.1, hSEq.2.2.2.2.1.2.1] at hOi
        exact hOi
    obtain ⟨sf', hSfLe, hF1, hF2⟩ := markSettle_clamp_sf
      (markSettle_rw hMktEq hLegEq hEq1 hEq2 hSEq.1)
      (markSettle_rw hMktEq hLegEq hLEq1 hLEq2 hSEq.2.1)
    have hCleanAll : InactiveLegsZeroPnl clockPost (u'.b.dataPtr 2) →
        InactiveLegsZeroPnl post (u'.b.dataPtr 2) := fun hc => by
      have hC1 : InactiveLegsZeroPnl settled (u'.b.dataPtr 2) :=
        ⟨fun j hj ha => by
          by_cases hji : j = slotIdx
          · exact absurd (hji ▸ ha) hSAct
          · rw [hSEq.2.2.2.2.2.2.2 j hj hji] at ha ⊢
            exact hc.1 j hj ha,
         fun j hj ha hr => by
          by_cases hji : j = slotIdx
          · subst hji
            rw [hSEq.2.2.2.2.2.1]
            rw [hSEq.2.2.2.2.2.2.1] at hr
            exact hc.2 j hj hAct hr
          · rw [hSEq.2.2.2.2.2.2.2 j hj hji] at ha hr ⊢
            exact hc.2 j hj ha hr⟩
      exact hCleanAfter (hC1.of_legs_eq hEFr.2.1)
    exact ⟨after, hLk, Or.inr ⟨u.b.hLen, slotIdx.toNat, hi, sf', hTgt, hSfLe, hGate, hF1, hF2,
      fun hc => hCleanPost.mpr (hU2 ▸ hCleanAll ((hCleanPre.mp hc).of_legs_eq (hU2 ▸ hClockP.2.1)))⟩⟩
  · exact ⟨pre, dmp_non_target_stutter u cert hOpen lookup hTgt, Or.inl rfl⟩
end
#print axioms handleClearDeadLeg_step_equity
end Percolator.Verify.TypedOpenStepClearClaim
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepClearClaim."
