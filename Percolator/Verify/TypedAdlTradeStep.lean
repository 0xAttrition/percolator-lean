import Percolator.Verify.TypedAdlTradeHyps

/-!
Helper lemmas and pre-IM execution prefix (`getClockSlot` through `applyExecSpread`) for
post-ADL (`oi ≤ rawBasis`), multi-leg `tradeCore` (`mode = 1`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedAdlTradeStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlReducePrims
open Percolator.Verify.TypedAdlBilateralReduce Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.TypedLiqMode1Exists (Below foreign_leg hdr_pfl)
open Percolator.Verify.TypedLiqMode1StackFrame (settleAndRefreshLeg_belowSp)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall legPtrAt_inSpan_pfl)

theorem c_max : MAX_LEGS.toNat = 8 := rfl

theorem lock0 (oldLock cap tot : UInt64) : (lockRebal oldLock 0 cap tot).1 = 0 := by
  unfold lockRebal
  by_cases hPos : oldLock > 0
  · simp [hPos]
  · have hZero : oldLock = 0 := UInt64.toNat_inj.mp (by
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
      have hz : (0 : UInt64).toNat = 0 := rfl
      omega)
    simp [hZero]

theorem op17_to_quadL {d m pL pS : Ptr} {i : UInt64} (qf : QuadFrame d m pL pS)
    (hi : i.toNat < 8) {x : Ptr} (h : Op17Wall d m pL (legPtrAt pL i) x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (hdr_pfl h)))
  · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL hi h)))

theorem op17_to_quadS {d m pL pS : Ptr} {i : UInt64} (qf : QuadFrame d m pL pS)
    (hi : i.toNat < 8) {x : Ptr} (h : Op17Wall d m pS (legPtrAt pS i) x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (hdr_pfl h)))
  · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS hi h)))

/-- Post-spread header for the short (`pS`) counterparty. -/
def postSpreadHdrS (H : PortfolioHeader) (L : Leg) (M M3 : Market)
    (red qty execPrice curSlot : UInt64) : PortfolioHeader :=
  let base := reducedHdrAdl (settledHdr H L M) (settledLeg H L M curSlot) M3 red
  let spr := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M3.markPrice.toNat)
  if execPrice = 0 ∨ execPrice = M3.markPrice then base
  else if execPrice > M3.markPrice then { base with capital := base.capital - spr }
  else { base with capital := base.capital + spr }

/-- Post-spread header for the long (`pL`) counterparty. -/
def postSpreadHdrL (H : PortfolioHeader) (L : Leg) (M M3 : Market)
    (red qty execPrice curSlot : UInt64) : PortfolioHeader :=
  let base := reducedHdrAdl (settledHdr H L M) (settledLeg H L M curSlot) M3 red
  let spr := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M3.markPrice.toNat)
  if execPrice = 0 ∨ execPrice = M3.markPrice then base
  else if execPrice > M3.markPrice then { base with capital := base.capital + spr }
  else { base with capital := base.capital - spr }

/-- Bundled post-spread state produced by `getClockSlot`..`applyExecSpread` of post-ADL `tradeCore`. -/
structure AdlSpreadState {d m pL pS args : Ptr} {s : SvmState}
    (H : AdlMultiMode1Hyps d m pL pS args s) where
  sCk : SvmState
  s2 : SvmState
  s3 : SvmState
  s3a : SvmState
  s3b : SvmState
  s4 : SvmState
  s5 : SvmState
  redL : UInt64
  redS : UInt64
  M3 : Market
  hRedL : redL = sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
  hRedS : redS = sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
  hM3 : M3 = reducedMktAdl H.M H.LL H.LS H.qty redL redS
  hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk
  hCkMem : MemStackOr s sCk (fun _ => False)
  hFindL : findLegLoop pL H.M.marketId 0 sCk = .ok H.slotL sCk
  hFindS : findLegLoop pS H.M.marketId 0 sCk = .ok H.slotS sCk
  cLCk : Ctx s sCk d m pL (legPtrAt pL H.slotL) H.D H.M H.HL H.LL
  cSCk : Ctx s sCk d m pS (legPtrAt pS H.slotS) H.D H.M H.HS H.LS
  hSetL : settleAndRefreshLeg d m pL H.slotL s.slot false sCk = .ok 0 s2
  hSetS : settleAndRefreshLeg d m pS H.slotS s.slot false s2 = .ok 0 s3
  c3L : Ctx s3 s3 d m pL (legPtrAt pL H.slotL) H.D H.M
    (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
  c3S : Ctx s2 s3 d m pS (legPtrAt pS H.slotS) H.D H.M
    (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
  hCapL : sideCapAndRedU64 H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty s3 = .ok redL s3a
  hCapS : sideCapAndRedU64 H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty s3a = .ok redS s3b
  hBilat : bilateralReduceCore m pL pS H.slotL H.slotS H.qty redL redS s.slot true s3b = .ok () s4
  hSpr : applyExecSpread m pS pL H.qty H.execPrice (H.allowWide == 0) s4 = .ok () s5
  hW05 : MemStackOr s s5 (QuadWall d m pL pS)
  hB05 : Below s s5 (QuadWall d m pL pS)
  hSp05 : StackStep s s5 280
  room5 : StackRoom s5 360
  hOtherL5 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
    Leg.read s5 (legPtrAt pL j) = Leg.read s (legPtrAt pL j)
  hOtherS5 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
    Leg.read s5 (legPtrAt pS j) = Leg.read s (legPtrAt pS j)
  c5S : Ctx s5 s5 d m pS (legPtrAt pS H.slotS) H.D M3
    (postSpreadHdrS H.HS H.LS H.M M3 redS H.qty H.execPrice s.slot)
    (reducedLegAdl (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) M3 redS s.slot)
  c5L : Ctx s5 s5 d m pL (legPtrAt pL H.slotL) H.D M3
    (postSpreadHdrL H.HL H.LL H.M M3 redL H.qty H.execPrice s.slot)
    (reducedLegAdl (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) M3 redL s.slot)

/-- Construct the pre-IM execution prefix (`getClockSlot`..`applyExecSpread`) of post-ADL `tradeCore`. -/
theorem adl_spread_prefix_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : AdlMultiMode1Hyps d m pL pS args s) :
    Nonempty (AdlSpreadState H) := by
  let redL := sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
  let redS := sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
  let M3 := reducedMktAdl H.M H.LL H.LS H.qty redL redS
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  obtain ⟨rClk, sCk, hClkExec, hrClk, spCk⟩ := fwd_getClockSlot s (H.room.mono (by omega)) H.align
  subst hrClk
  have hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk := by
    unfold LeanSVM.getClockSlot at hClkExec
    obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp hClkExec.run
    obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
    exact bind_step a (bind_step r (bind_step (guard chk)
      (by simpa only [LeanSVM.loadU64, u64_add_0] using next)))
  have hCkMem : MemStackOr s sCk (fun _ => False) := hClkExec.mem
  have hCkStep : StackStep s sCk 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSubCk : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        have := H.room.1
        rw [h40]
        omega))
    unfold StackStep
    rw [spCk, hSubCk]
    omega
  have roomCk : StackRoom sCk 600 := hCkStep.room_after H.room
  have hFindL_ck := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
    hCkMem x (fun hF => hF.elim (fun hlt =>
      absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findL
  have hFindS_ck := findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
    hCkMem x (fun hF => hF.elim (fun hlt =>
      absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findS
  have cLCk := H.cL.stackOnly fL hCkMem
  have cSCk := H.cS.stackOnly fS hCkMem
  have cLCk0 : Ctx sCk sCk d m pL (legPtrAt pL H.slotL) H.D H.M H.HL H.LL :=
    ⟨cLCk.rd, cLCk.rm, cLCk.rh, cLCk.rl, MemStackOr.refl _ _⟩
  obtain ⟨hRedLPos, hRedLLeg, _, _⟩ := sideRedVal_props H.oiLPos H.adlL H.mktL H.qtyPos H.leL
  obtain ⟨hRedSPos, hRedSLeg, _, _⟩ := sideRedVal_props H.oiSPos H.adlS H.mktS H.qtyPos H.leS
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le hRedLPos (UInt64.le_iff_toNat_le.mp hRedLLeg)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le hRedSPos (UInt64.le_iff_toNat_le.mp hRedSLeg)
  obtain ⟨s2, _, _, hSetL, spSetL, _, _, c2L⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfL H.hiL s.slot false cLCk0 (roomCk.mono (by omega))
      (Or.inl H.sideL) hRawL H.entryL H.pnlL H.fitsSettleL
  have c2S := quad_transport_other_pfl qf H.hiS H.hiL c2L
    ⟨cSCk.rd, cSCk.rm, cSCk.rh, cSCk.rl, MemStackOr.refl _ _⟩
  have room2 : StackRoom s2 560 := spSetL.room_after roomCk
  obtain ⟨s3, _, _, hSetS, spSetS, _, _, c3S⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfS H.hiS s.slot false c2S (room2.mono (by omega))
      (Or.inr H.sideS) hRawS H.entryS H.pnlS H.fitsSettleS
  have c2L0 : Ctx s2 s2 d m pL (legPtrAt pL H.slotL) H.D H.M
      (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) :=
    ⟨c2L.rd, c2L.rm, c2L.rh, c2L.rl, MemStackOr.refl _ _⟩
  have c3L := quad_transport_other_pfl qf.swap H.hiL H.hiS c3S c2L0
  have hWck2_op := op17_wall_of_ctx fL c2L
  have hW23_op := op17_wall_of_ctx fS c3S
  have hW03 : MemStackOr s s3 (QuadWall d m pL pS) :=
    ((MemStackOr.weaken (fun _ h => h.elim) hCkMem).trans_same
      (MemStackOr.weaken (fun _ => op17_to_quadL qf H.hiL) hWck2_op)).trans_same
      (MemStackOr.weaken (fun _ => op17_to_quadS qf H.hiS) hW23_op)
  have room3 : StackRoom s3 520 := spSetS.room_after room2
  obtain ⟨s3a, hCapL, spCapL, mCapL, bCapL, _⟩ :=
    sideCapAndRedU64_adl_ok H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty s3
      H.oiLPos H.adlL H.mktL H.qtyPos H.leL (room3.mono (by omega))
  have room3a : StackRoom s3a 504 := spCapL.room_after room3
  obtain ⟨s3b, hCapS, spCapS, mCapS, bCapS, _⟩ :=
    sideCapAndRedU64_adl_ok H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty s3a
      H.oiSPos H.adlS H.mktS H.qtyPos H.leS (room3a.mono (by omega))
  have room3b : StackRoom s3b 488 := spCapS.room_after room3a
  have m3b : MemStackOr s3 s3b (fun _ => False) := mCapL.trans_same mCapS
  have c3Lb := c3L.stackOnly fL m3b
  have c3Sb := (⟨c3S.rd, c3S.rm, c3S.rh, c3S.rl, MemStackOr.refl _ _⟩ :
    Ctx s3 s3 d m pS _ H.D H.M _ _).stackOnly fS m3b
  have hSideNeL : (settledLeg H.HL H.LL H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideL, SIDE_LONG, SIDE_FLAT]
  have hSideNeS : (settledLeg H.HS H.LS H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideS, SIDE_SHORT, SIDE_FLAT]
  have hRL_eq : (settledLeg H.HL H.LL H.M s.slot).rawBasis = H.LL.rawBasis := rfl
  have hRS_eq : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.LS.rawBasis := rfl
  have hCntS' : (settledLeg H.HS H.LS H.M s.slot).rawBasis = redS →
      1 ≤ (debitedMkt H.M (settledLeg H.HL H.LL H.M s.slot) redL).activeLegs.toNat := by
    intro hEq
    simpa only [debitedMkt, hRL_eq] using H.cntS hEq
  have hFitsS' : SyncFits (debitedLeg (settledLeg H.HS H.LS H.M s.slot) redS)
      (reducedMktAdl H.M (settledLeg H.HL H.LL H.M s.slot) (settledLeg H.HS H.LS H.M s.slot)
        H.qty redL redS) (settledHdr H.HS H.LS H.M) := by
    simpa only [reducedMktAdl, debitedMkt, hRL_eq, hRS_eq] using H.fitsRedS
  obtain ⟨s4, hBilat, spBilat, hW3b4, hBilL, hBilS, c4L0, c4S0⟩ :=
    bilateralReduceCore_adl_exists qf H.hiL H.hiS H.qty s.slot c3Lb c3Sb (room3b.mono (by omega))
      hSideNeL hSideNeS H.oiLPos H.oiSPos H.adlL H.adlS H.mktL H.mktS H.qtyPos H.leL H.leS
      H.remPosL H.remPosS H.cntL hCntS' H.fullMmL H.fullImL H.fullMmS H.fullImS H.fitsRedL hFitsS'
  have hM3_eq : reducedMktAdl H.M (settledLeg H.HL H.LL H.M s.slot)
      (settledLeg H.HS H.LS H.M s.slot) H.qty
      (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
      (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty) = M3 := by
    simp only [M3, redL, redS, reducedMktAdl, debitedMkt, hRL_eq, hRS_eq]
  have c4L : Ctx s4 s4 d m pL (legPtrAt pL H.slotL) H.D M3
      (reducedHdrAdl (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) M3 redL)
      (reducedLegAdl (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) M3 redL s.slot) := by
    simpa only [hRL_eq, hRS_eq, hM3_eq] using c4L0
  have c4S : Ctx s4 s4 d m pS (legPtrAt pS H.slotS) H.D M3
      (reducedHdrAdl (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) M3 redS)
      (reducedLegAdl (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) M3 redS s.slot) := by
    simpa only [hRL_eq, hRS_eq, hM3_eq] using c4S0
  have hW04 : MemStackOr s s4 (QuadWall d m pL pS) :=
    (hW03.trans_same (MemStackOr.weaken (fun _ h => h.elim) m3b)).trans_same hW3b4
  have room4 : StackRoom s4 376 := spBilat.room_after room3b
  have hM3F := reducedMktAdl_fields H.M H.LL H.LS H.qty redL redS
  have hMarkEq : M3.markPrice = H.M.markPrice := hM3F.2.2.2.2.2.2.1
  have hClamp' : (H.allowWide == 0) = true → H.execPrice ≠ 0 → H.execPrice ≠ M3.markPrice →
      M3.mmBps ≤ M3.imBps ∧
      floorMulDiv M3.markPrice.toNat (M3.imBps - M3.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat H.execPrice.toNat M3.markPrice.toNat ≤
        coreMaxSlipNat M3.markPrice.toNat M3.imBps.toNat M3.mmBps.toNat := by
    intro hA h0 hNe
    rw [hMarkEq] at hNe
    rw [hMarkEq, hM3F.2.2.2.2.2.2.2.1, hM3F.2.2.2.2.2.2.2.2.1]
    exact H.clampOk (beq_iff_eq.mp hA) h0 hNe
  obtain ⟨s5, hSpr, spSpr, hW45, hSprS, hSprL, c5S, c5L⟩ :=
    applyExecSpread_exists qf.swap H.hiS H.hiL H.qty H.execPrice (H.allowWide == 0) c4S c4L
      (room4.mono (by omega)) hClamp'
      (by rw [hMarkEq]
          exact H.sprBound)
      (fun h0 hgt => by
        rw [hMarkEq] at hgt ⊢
        exact H.payS h0 hgt)
      (fun h0 hgt => by
        rw [hMarkEq] at hgt ⊢
        exact H.recvL h0 hgt)
      (fun h0 hlt => by
        rw [hMarkEq] at hlt ⊢
        exact H.payL h0 hlt)
      (fun h0 hlt => by
        rw [hMarkEq] at hlt ⊢
        exact H.recvS h0 hlt)
  have hB05 : Below s s5 (QuadWall d m pL pS) := by
    have bClk := getClockSlot_belowSp (H.room.mono (by omega)) hClkExec.run
    have bL := settleAndRefreshLeg_belowSp qf.pfL H.hiL (roomCk.mono (by omega)) hSetL
    have bS := settleAndRefreshLeg_belowSp qf.pfS H.hiS (room2.mono (by omega)) hSetS
    have bB := bilateralReduceCore_belowSp qf H.hiL H.hiS (room3b.mono (by omega)) hBilat
    have bX := applyExecSpread_belowSp qf.swap (room4.mono (by omega)) hSpr
    exact (((((Below.weaken (fun _ h => h.elim) ⟨bClk.1, bClk.2⟩).trans
      (Below.weaken (fun _ => wall_of_triL) ⟨bL.1, bL.2⟩)).trans
      (Below.weaken (fun _ => wall_of_triS) ⟨bS.1, bS.2⟩)).trans
      (Below.weaken (fun _ h => h.elim) (bCapL.trans bCapS))).trans
      (Below.weaken (fun _ h => h) ⟨bB.mem, bB.stack.2⟩)).trans
      (Below.weaken (fun _ => wall_swap) ⟨bX.mem, bX.stack.2⟩)
  have hSp05 : StackStep s s5 280 := by
    rcases hCkStep with ⟨a0, b0⟩
    rcases spSetL with ⟨a1, b1⟩
    rcases spSetS with ⟨a2, b2⟩
    rcases spCapL with ⟨a3, b3⟩
    rcases spCapS with ⟨a4, b4⟩
    rcases spBilat with ⟨a5, b5⟩
    rcases spSpr with ⟨a6, b6⟩
    exact ⟨by omega, by omega⟩
  have hSp05_mem : MemStackOr s s5 (QuadWall d m pL pS) :=
    hW04.trans_same (MemStackOr.weaken (fun _ => wall_swap) hW45)
  exact ⟨⟨sCk, s2, s3, s3a, s3b, s4, s5, redL, redS, M3, rfl, rfl, rfl,
    hClk, hCkMem, hFindL_ck, hFindS_ck, cLCk, cSCk, hSetL, hSetS, c3L, c3S,
    hCapL, hCapS, hBilat, hSpr, hSp05_mem, hB05, hSp05, spSpr.room_after room4,
    fun j hj hneJ => (hSprL j hj).trans ((hBilL j hj hneJ).trans
      ((Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl m3b fun _ _ h => h).trans
        ((foreign_leg qf.swap H.hiS hj hW23_op).trans
          ((Ctx.other_leg qf.pfL H.hiL hj hneJ.symm c2L).trans
            (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCkMem fun _ _ h => h))))),
    fun j hj hneJ => (hSprS j hj).trans ((hBilS j hj hneJ).trans
      ((Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl m3b fun _ _ h => h).trans
        ((Ctx.other_leg qf.pfS H.hiS hj hneJ.symm c3S).trans
          ((foreign_leg qf H.hiL hj hWck2_op).trans
            (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h))))),
    c5S, c5L⟩⟩

end Percolator.Verify.TypedAdlTradeStep

#print axioms Percolator.Verify.TypedAdlTradeStep.adl_spread_prefix_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAdlTradeStep."
