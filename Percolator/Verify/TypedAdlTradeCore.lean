import Percolator.Verify.TypedAdlTradeStep

/-!
Post-ADL (`oi ≤ rawBasis`), arbitrary-`allowWide`, multi-leg constructive forward existence for
`Core.Kernels.tradeCore` (`mode = 1`). Composes `adl_spread_prefix_exists` with
`requirePortfolioIm_multi_below` and `freeLegIfEmpty`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedAdlTradeCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedAdlTradeStep Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall legPtrAt_inSpan_pfl)

private theorem stackStep_combine {s t u v w : SvmState} {k1 k2 k3 : Nat}
    (h1 : StackStep s t k1) (h2 : StackStep t u k2) (h3 : v.stackSp = u.stackSp)
    (h4 : w.stackSp = v.stackSp) (hk : k1 + k2 ≤ k3) : StackStep s w k3 := by
  rcases h1 with ⟨a0, b0⟩
  rcases h2 with ⟨a1, b1⟩
  unfold StackStep
  rw [h4, h3]
  exact ⟨by omega, by omega⟩

private theorem below_release {p : Ptr} {s t : SvmState} {i : UInt64} {W : Ptr → Prop}
    (hSub : ∀ x, inSpan (legPtrAt p i) Leg.size x → W x)
    (rel : ReleaseEffect p i s t) :
    Below s t W ∧ MemStackOr s t W :=
  ⟨⟨MemBelowSpOr.of_acc fun x hx => rel.memory x fun hi => hx (hSub x hi),
    Nat.le_of_eq (congrArg UInt64.toNat rel.stack)⟩,
   fun x hx => rel.memory x fun hi => hx (Or.inr (hSub x hi))⟩

private theorem freeLeg_reduced_outcome {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {s t : SvmState} {H : PortfolioHeader} {L : Leg} {M M3 : Market}
    {red curSlot : UInt64} (hAct : L.active ≠ 0) (hPnl : L.posPnl = 0) (hLe : red ≤ L.rawBasis)
    (hRead : Leg.read s (legPtrAt p slot) =
      reducedLegAdl (settledHdr H L M) (settledLeg H L M curSlot) M3 red curSlot)
    (hFree : freeLegIfEmpty p slot s = .ok () t) :
    (red = L.rawBasis → Leg.read t (legPtrAt p slot) = zeroLeg) ∧
    (red < L.rawBasis → (Leg.read t (legPtrAt p slot)).rawBasis = L.rawBasis - red) := by
  obtain ⟨_, zF, kF, _, _, _, _⟩ := freeLegIfEmpty_spec pf slot hi s t hFree
  refine ⟨fun hEq => ?_, fun hLt => ?_⟩
  · refine zF ⟨by simp [hRead, reducedLegAdl, debitedLeg, settledLeg, hEq.symm, hAct],
      by simp [hRead, reducedLegAdl, debitedLeg, settledLeg, hEq.symm],
      by simp [hRead, reducedLegAdl, debitedLeg, settledLeg, hEq.symm],
      by simp [hRead, reducedLegAdl, debitedLeg, settledLeg, hEq.symm, hPnl], ?_⟩
    have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg (settledLeg H L M curSlot) red)
        M3 M3.mmBps) = 0 := by
      simp [debitedLeg, settledLeg, hEq.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
    simp [hRead, reducedLegAdl, hNm0, lock0]
  · have hNe : L.rawBasis ≠ red := fun e =>
      Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLt) (congrArg UInt64.toNat e.symm)
    have hKeep : t = s := kF fun h => by
      have hrb : (Leg.read s (legPtrAt p slot)).rawBasis = L.rawBasis - red := by
        simp [hRead, reducedLegAdl, debitedLeg, settledLeg, ite_eq_right hNe]
      rw [h.2.2.1] at hrb
      have hPos : 0 < (L.rawBasis - red).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ hLe]
        have := UInt64.lt_iff_toNat_lt.mp hLt
        omega
      rw [← hrb] at hPos
      simp at hPos
    rw [hKeep, hRead]
    simp [reducedLegAdl, debitedLeg, settledLeg, ite_eq_right hNe]

/-- Post-ADL multi-leg `tradeCore` (`mode = 1`) forward existence for any `oi ≤ rawBasis`
    and any `allowWide ∈ {0, 1}`. -/
theorem tradeCore_mode1_adl_multi_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : AdlMultiMode1Hyps d m pL pS args s) :
    let redL := sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
    let redS := sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Below s sPost (QuadWall d m pL pS) ∧
      StackStep s sPost 640 ∧
      Market.read sPost m = reducedMktAdl H.M H.LL H.LS H.qty redL redS ∧
      (redL = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (redL < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - redL) ∧
      (redS = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (redS < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - redS) := by
  dsimp only
  let redL := sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
  let redS := sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
  let M3 := reducedMktAdl H.M H.LL H.LS H.qty redL redS
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  have hMd := H.modeRead rfl
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  have hStOk : (H.M.status == STATUS_ACTIVE || H.M.status == STATUS_WINDDOWN) = true := by
    rcases H.statusOk with h | h
    · simp [h]
    · simp [h]
  obtain ⟨P⟩ := adl_spread_prefix_exists qf H
  have hRedLEq : P.redL = redL := P.hRedL
  have hRedSEq : P.redS = redS := P.hRedS
  have hM3Eq : P.M3 = M3 := by
    rw [P.hM3, hRedLEq, hRedSEq]
  have hM3F := reducedMktAdl_fields H.M H.LL H.LS H.qty redL redS
  have hImStep : ∃ s6, (if (H.execPrice != 0 && H.execPrice != M3.markPrice) = true then
        if H.execPrice > M3.markPrice then requirePortfolioIm pS H.freshCtx s.slot
        else requirePortfolioIm pL H.freshCtx s.slot
      else pure ()) P.s5 = .ok () s6 ∧
      Below P.s5 s6 (fun _ => False) ∧ StackStep P.s5 s6 320 ∧ MemStackOr P.s5 s6 (fun _ => False) ∧
      Market.read s6 m = M3 ∧
      Leg.read s6 (legPtrAt pL H.slotL) =
        reducedLegAdl (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) M3 redL s.slot ∧
      Leg.read s6 (legPtrAt pS H.slotS) =
        reducedLegAdl (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) M3 redS s.slot := by
    have c5S_M := P.c5S
    have c5L_M := P.c5L
    rw [hM3Eq, hRedSEq] at c5S_M
    rw [hM3Eq, hRedLEq] at c5L_M
    by_cases hOff : (H.execPrice != 0 && H.execPrice != M3.markPrice) = true
    · obtain ⟨h0b, hmb⟩ := Bool.and_eq_true _ _ |>.mp hOff
      have h0 : H.execPrice ≠ 0 := bne_iff_ne.mp h0b
      have hne : H.execPrice ≠ H.M.markPrice := hM3F.2.2.2.2.2.2.1 ▸ bne_iff_ne.mp hmb
      have hNz : H.freshCtx ≠ 0 := H.freshNz h0 hne
      have hCondF : ¬ (H.execPrice = 0 ∨ H.execPrice = H.M.markPrice) := not_or.mpr ⟨h0, hne⟩
      simp only [hOff, ↓reduceIte]
      by_cases hGt : H.execPrice > M3.markPrice
      · simp only [hGt, ↓reduceIte]
        have hGt' : H.execPrice > H.M.markPrice := hM3F.2.2.2.2.2.2.1 ▸ hGt
        have hRhS : PortfolioHeader.read P.s5 pS =
            { reducedHdrAdl (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) M3 redS with
              capital := (reducedHdrAdl (settledHdr H.HS H.LS H.M)
                (settledLeg H.HS H.LS H.M s.slot) M3 redS).capital -
                UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) } := by
          rw [c5S_M.rh]
          unfold postSpreadHdrS
          rw [hM3F.2.2.2.2.2.2.1]
          simp only [hCondF, hGt', ↓reduceIte]
        obtain ⟨fit, cover, live⟩ :=
          H.multiGateS h0 hGt' P.s5 P.hB05 hRhS c5S_M.rl c5S_M.rm P.hOtherS5
        obtain ⟨s6, hReq, hB6, hSp6, hM6⟩ := requirePortfolioIm_multi_below pS H.freshCtx s.slot P.s5
          qf.pfS.vp hNz (P.room5.mono (by omega)) live (hRhS.symm ▸ fit) (hRhS.symm ▸ cover)
        exact ⟨s6, hReq, hB6, hSp6, hM6,
          (Market.read_eq_of_memStackOr fS.vm hM6 fun _ _ h => h).trans c5S_M.rm,
          (Leg.read_eq_of_memStackOr fL.vl hM6 fun _ _ h => h).trans c5L_M.rl,
          (Leg.read_eq_of_memStackOr fS.vl hM6 fun _ _ h => h).trans c5S_M.rl⟩
      · simp only [hGt, ↓reduceIte]
        have hLt' : H.execPrice < H.M.markPrice := UInt64.lt_iff_toNat_lt.mpr (by
          have := UInt64.le_iff_toNat_le.mp (hM3F.2.2.2.2.2.2.1 ▸ UInt64.not_lt.mp hGt)
          have hneN : H.execPrice.toNat ≠ H.M.markPrice.toNat := fun e => hne (UInt64.toNat_inj.mp e)
          omega)
        have hNotGt' : ¬ H.execPrice > H.M.markPrice := hM3F.2.2.2.2.2.2.1 ▸ hGt
        have hRhL : PortfolioHeader.read P.s5 pL =
            { reducedHdrAdl (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) M3 redL with
              capital := (reducedHdrAdl (settledHdr H.HL H.LL H.M)
                (settledLeg H.HL H.LL H.M s.slot) M3 redL).capital -
                UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) } := by
          rw [c5L_M.rh]
          unfold postSpreadHdrL
          rw [hM3F.2.2.2.2.2.2.1]
          simp only [hCondF, hNotGt', ↓reduceIte]
        obtain ⟨fit, cover, live⟩ :=
          H.multiGateL h0 hLt' P.s5 P.hB05 hRhL c5L_M.rl c5L_M.rm P.hOtherL5
        obtain ⟨s6, hReq, hB6, hSp6, hM6⟩ := requirePortfolioIm_multi_below pL H.freshCtx s.slot P.s5
          qf.pfL.vp hNz (P.room5.mono (by omega)) live (hRhL.symm ▸ fit) (hRhL.symm ▸ cover)
        exact ⟨s6, hReq, hB6, hSp6, hM6,
          (Market.read_eq_of_memStackOr fL.vm hM6 fun _ _ h => h).trans c5L_M.rm,
          (Leg.read_eq_of_memStackOr fL.vl hM6 fun _ _ h => h).trans c5L_M.rl,
          (Leg.read_eq_of_memStackOr fS.vl hM6 fun _ _ h => h).trans c5S_M.rl⟩
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨P.s5, rfl, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, ⟨Nat.sub_le _ _, Nat.le_refl _⟩,
        MemStackOr.refl _ _, c5S_M.rm, c5L_M.rl, c5S_M.rl⟩
  obtain ⟨s6, hImRun, hB56, hSp56, hM56, hM6, hL6, hS6⟩ := hImStep
  obtain ⟨s7, hFreeL⟩ := op17_freeLeg_total pL H.slotL s6
  have relL := release_effect fL.vl hFreeL
  obtain ⟨hB67, hW67⟩ := below_release (W := QuadWall d m pL pS)
    (fun _ hx => Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL H.hiL hx)))) relL
  obtain ⟨_, _, _, _, _, _, hM7⟩ := freeLegIfEmpty_spec qf.pfL H.slotL H.hiL s6 s7 hFreeL
  obtain ⟨s8, hFreeS⟩ := op17_freeLeg_total pS H.slotS s7
  have relS := release_effect fS.vl hFreeS
  obtain ⟨hB78, hW78⟩ := below_release (W := QuadWall d m pL pS)
    (fun _ hx => Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS H.hiS hx)))) relS
  obtain ⟨_, _, _, _, _, _, hM8⟩ := freeLegIfEmpty_spec qf.pfS H.slotS H.hiS s7 s8 hFreeS
  have hS7_eq : Leg.read s7 (legPtrAt pS H.slotS) = Leg.read s6 (legPtrAt pS H.slotS) :=
    Leg.read_eq_of_mem_agree fS.vl fun x hx =>
      (relL.memory x fun h => not_inSpan_of_spansDisjoint qf.disjLS
        (legPtrAt_inSpan_pfl qf.pfS H.hiS hx) (legPtrAt_inSpan_pfl qf.pfL H.hiL h)).symm
  have hL8_eq : Leg.read s8 (legPtrAt pL H.slotL) = Leg.read s7 (legPtrAt pL H.slotL) :=
    Leg.read_eq_of_mem_agree fL.vl fun x hx =>
      (relS.memory x fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS)
        (legPtrAt_inSpan_pfl qf.pfL H.hiL hx) (legPtrAt_inSpan_pfl qf.pfS H.hiS h)).symm
  have hSp08 : StackStep s s8 640 :=
    stackStep_combine P.hSp05 hSp56 relL.stack relS.stack (by decide)
  have hKeyCk : readPubkey P.sCk H.mktKey = readPubkey s H.mktKey := by
    simpa only [u64_add_0] using
      P.hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  have hReqMktL : Leg.require_market (legPtrAt pL H.slotL) H.mktKey PErr.marketMismatch P.sCk =
      .ok () P.sCk :=
    (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market P.cLCk.rl).trans (H.mktKeyL.trans hKeyCk.symm), rfl⟩
  have hReqMktS : Leg.require_market (legPtrAt pS H.slotS) H.mktKey PErr.marketMismatch P.sCk =
      .ok () P.sCk :=
    (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market P.cSCk.rl).trans (H.mktKeyS.trans hKeyCk.symm), rfl⟩
  have hSidesOk : (H.LL.side == SIDE_LONG && H.LS.side == SIDE_SHORT) = true := by
    rw [H.sideL, H.sideS]
    rfl
  have hMark5 : Market.get_markPrice m P.s5 = .ok M3.markPrice P.s5 := by
    rw [← hM3Eq]
    exact fieldRun Market.markPrice P.c5S.rm
  have hRunCore : tradeCore d m pL pS args s = .ok () s8 := by
    unfold tradeCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      unfold TradeArgs.get_mktKey loadU64 rawLoadU64
      rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
      simp [hMk]) ?_
    refine bind_step (show TradeArgs.get_mode args s = .ok 1 s from by
      unfold TradeArgs.get_mode loadU8 rawLoadU8
      simp [hMd]) ?_
    refine bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
      unfold TradeArgs.get_allowWideClose loadU8 rawLoadU8
      simp [hAw]) ?_
    refine bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
      unfold TradeArgs.get_qty loadU64 rawLoadU64
      simp [hQy]) ?_
    refine bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
      unfold TradeArgs.get_execPrice loadU64 rawLoadU64
      simp [hPx]) ?_
    refine bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
      unfold TradeArgs.get_freshCtx loadU64 rawLoadU64
      simp [hFc]) ?_
    refine bind_step (guard hQpos) (bind_step (fieldRun Market.status H.cL.rm)
      (bind_step P.hClk (bind_step (fieldRun Market.marketId P.cLCk.rm) ?_)))
    simp only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show ((1 : UInt8) == 1) = true from rfl]
    refine bind_step (guard hStOk) (bind_step P.hFindL (bind_step P.hFindS
      (bind_step (guard (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, TypedAdlTradeStep.c_max]
        exact ⟨H.hiL, H.hiS⟩))
      (bind_step hReqMktL (bind_step hReqMktS (bind_step (fieldRun Leg.side P.cLCk.rl)
      (bind_step (fieldRun Leg.side P.cSCk.rl) (bind_step (guard hSidesOk)
      (bind_step P.hSetL (bind_step P.hSetS (bind_step (fieldRun Market.oiLong P.c3L.rm)
      (bind_step (fieldRun Market.oiShort P.c3L.rm) (bind_step (fieldRun Leg.rawBasis P.c3L.rl)
      (bind_step (fieldRun Leg.rawBasis P.c3S.rl) (bind_step (fieldRun Market.rawBasisLong P.c3L.rm)
      (bind_step (fieldRun Market.rawBasisShort P.c3L.rm) (bind_step P.hCapL (bind_step P.hCapS
      (bind_step P.hBilat (bind_step P.hSpr (bind_step hMark5 ?_)))))))))))))))))))))
    by_cases hOff : (H.execPrice != 0 && H.execPrice != M3.markPrice) = true
    · simp only [hOff, ↓reduceIte] at hImRun ⊢
      by_cases hGt : H.execPrice > M3.markPrice
      · simp only [hGt, ↓reduceIte] at hImRun ⊢
        exact bind_step hImRun (bind_step hFreeL hFreeS)
      · simp only [hGt, ↓reduceIte] at hImRun ⊢
        exact bind_step hImRun (bind_step hFreeL hFreeS)
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte] at hImRun ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hImRun
      exact bind_step hFreeL hFreeS
  have hLeL := (sideRedVal_props H.oiLPos H.adlL H.mktL H.qtyPos H.leL).2.1
  have hLeS := (sideRedVal_props H.oiSPos H.adlS H.mktS H.qtyPos H.leS).2.1
  obtain ⟨hOutL0, hOutL1⟩ := freeLeg_reduced_outcome qf.pfL H.hiL H.actL H.pnlL hLeL hL6 hFreeL
  obtain ⟨hOutS0, hOutS1⟩ :=
    freeLeg_reduced_outcome qf.pfS H.hiS H.actS H.pnlS hLeS (hS7_eq.trans hS6) hFreeS
  exact ⟨s8, hRunCore, ((P.hW05.trans_same (MemStackOr.weaken (fun _ h => h.elim) hM56)).trans_same
      hW67).trans_same hW78,
    ((P.hB05.trans (Below.weaken (fun _ h => h.elim) hB56)).trans hB67).trans hB78, hSp08,
    hM8.trans (hM7.trans hM6), fun h => hL8_eq.trans (hOutL0 h),
    fun h => (congrArg Leg.rawBasis hL8_eq).trans (hOutL1 h), hOutS0, hOutS1⟩

end Percolator.Verify.TypedAdlTradeCore

#print axioms Percolator.Verify.TypedAdlTradeCore.tradeCore_mode1_adl_multi_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAdlTradeCore."
