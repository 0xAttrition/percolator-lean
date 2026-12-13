import Percolator.Verify.TypedAdlTradeCore

/-!
Post-ADL (`oi ≤ rawBasis`), arbitrary-`allowWide`, multi-leg constructive forward existence for
`Core.Kernels.tradeNettedCore` (`mode = 4`). Uses `legCloseCapU64_adl_ok` on both sides and
delegates to `tradeCore_mode1_adl_multi_exists`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedAdlNettedCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlReducePrims
open Percolator.Verify.TypedAdlTradeHyps Percolator.Verify.TypedAdlTradeCore
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)

private theorem writeSubArgs_ok {s : SvmState} {subArgs mktKey execPrice freshCtx qty : UInt64}
    {allowWide : UInt8} {bound : Nat} (hFit : subArgs.toNat + 40 ≤ bound)
    (hHi : bound ≤ STACK_MEM_HI.toNat) :
    ∃ s2 s3 s4 s5 s6 s7 : SvmState,
      TradeArgs.set_mktKey subArgs mktKey s = .ok () s2 ∧
      TradeArgs.set_execPrice subArgs execPrice s2 = .ok () s3 ∧
      TradeArgs.set_freshCtx subArgs freshCtx s3 = .ok () s4 ∧
      TradeArgs.set_mode subArgs 1 s4 = .ok () s5 ∧
      TradeArgs.set_allowWideClose subArgs allowWide s5 = .ok () s6 ∧
      TradeArgs.set_qty subArgs qty s6 = .ok () s7 ∧
      MemStackOr s s7 (fun _ => False) ∧
      MemBelowBoundOr bound s s7 (fun _ => False) ∧
      s7.stackSp = s.stackSp ∧ s7.slot = s.slot ∧
      s7.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧
      s7.readU8 (subArgs + TradeArgs.modeOff) = 1 ∧
      s7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = allowWide ∧
      s7.readU64 (subArgs + TradeArgs.qtyOff) = qty ∧
      s7.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice ∧
      s7.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx := by
  have hNw : subArgs.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans hFit hHi) (by decide)
  let s2 := s.writeU64 (subArgs + 0) mktKey
  let s3 := s2.writeU64 (subArgs + 24) execPrice
  let s4 := s3.writeU64 (subArgs + 32) freshCtx
  let s5 := s4.writeU8 (subArgs + 8) 1
  let s6 := s5.writeU8 (subArgs + 9) allowWide
  let s7 := s6.writeU64 (subArgs + 16) qty
  have hB : MemBelowBoundOr bound s s7 (fun _ => False) :=
    (((((below_writeU64_at (s := s) (c := 0) (by decide) hFit hNw).trans_same
      (below_writeU64_at (s := s2) (c := 24) (by decide) hFit hNw)).trans_same
      (below_writeU64_at (s := s3) (c := 32) (by decide) hFit hNw)).trans_same
      (below_writeU8_at (s := s4) (c := 8) (by decide) hFit hNw)).trans_same
      (below_writeU8_at (s := s5) (c := 9) (by decide) hFit hNw)).trans_same
      (below_writeU64_at (s := s6) (c := 16) (by decide) hFit hNw)
  have hOk64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) : subArgs.toNat + c.toNat + 8 ≤ 2 ^ 64 := by omega
  have hOk8 (c : UInt64) (hc : c.toNat + 1 ≤ 40) : subArgs.toNat + c.toNat + 1 ≤ 2 ^ 64 := by omega
  refine ⟨s2, s3, s4, s5, s6, s7, rfl, rfl, rfl, rfl, rfl, rfl,
    fun x hx => hB x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hHi)) Or.inr),
    hB, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s7.readU64 (subArgs + 0) = mktKey
    rw [readU64_writeU64_field_disj _ subArgs 0 16 qty (by decide) (hOk64 0 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 0 9 allowWide (by decide) (hOk64 0 (by decide)) (hOk8 9 (by decide)),
      readU64_writeU8_field_disj _ subArgs 0 8 1 (by decide) (hOk64 0 (by decide)) (hOk8 8 (by decide)),
      readU64_writeU64_field_disj _ subArgs 0 32 freshCtx (by decide) (hOk64 0 (by decide)) (hOk64 32 (by decide)),
      readU64_writeU64_field_disj _ subArgs 0 24 execPrice (by decide) (hOk64 0 (by decide)) (hOk64 24 (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  · change s7.readU8 (subArgs + 8) = 1
    rw [readU8_writeU64_field_disj _ subArgs 8 16 qty (by decide) (hOk8 8 (by decide)) (hOk64 16 (by decide))]
    have hNe89 : subArgs + 8 ≠ subArgs + 9 := fun e => by
      have h1 := congrArg UInt64.toNat e
      rw [u64_add_toNat_noWrap (by change subArgs.toNat + 8 < 2 ^ 64
                                   omega),
        u64_add_toNat_noWrap (by change subArgs.toNat + 9 < 2 ^ 64
                                 omega)] at h1
      have : (8 : UInt64).toNat = 8 := rfl
      have : (9 : UInt64).toNat = 9 := rfl
      omega
    exact (mem_writeU8_ne s5 (subArgs + 9) (subArgs + 8) allowWide hNe89).trans
      (mem_writeU8_same _ _ _)
  · change s7.readU8 (subArgs + 9) = allowWide
    rw [readU8_writeU64_field_disj _ subArgs 9 16 qty (by decide) (hOk8 9 (by decide)) (hOk64 16 (by decide))]
    exact mem_writeU8_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _
  · change s7.readU64 (subArgs + 24) = execPrice
    rw [readU64_writeU64_field_disj _ subArgs 24 16 qty (by decide) (hOk64 24 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 24 9 allowWide (by decide) (hOk64 24 (by decide)) (hOk8 9 (by decide)),
      readU64_writeU8_field_disj _ subArgs 24 8 1 (by decide) (hOk64 24 (by decide)) (hOk8 8 (by decide)),
      readU64_writeU64_field_disj _ subArgs 24 32 freshCtx (by decide) (hOk64 24 (by decide)) (hOk64 32 (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  · change s7.readU64 (subArgs + 32) = freshCtx
    rw [readU64_writeU64_field_disj _ subArgs 32 16 qty (by decide) (hOk64 32 (by decide)) (hOk64 16 (by decide)),
      readU64_writeU8_field_disj _ subArgs 32 9 allowWide (by decide) (hOk64 32 (by decide)) (hOk8 9 (by decide)),
      readU64_writeU8_field_disj _ subArgs 32 8 1 (by decide) (hOk64 32 (by decide)) (hOk8 8 (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _

private theorem step_netted_combine {s sA sB s1 s7 sPost : SvmState} {k1 k2 k3 k4 k5 : Nat}
    (spA : StackStep s sA k1) (spB : StackStep sA sB k2)
    (h1 : s1.stackSp.toNat = sB.stackSp.toNat - k3) (h7 : s7.stackSp = s1.stackSp)
    (spCore : StackStep s7 sPost k4) (hk : k1 + k2 + k3 + k4 ≤ k5) : StackStep s sPost k5 := by
  have a1 := spA.1
  have b1 := spA.2
  have a2 := spB.1
  have b2 := spB.2
  have a3 := spCore.1
  have b3 := spCore.2
  have h7n : s7.stackSp.toNat = sB.stackSp.toNat - k3 := (congrArg UInt64.toNat h7).trans h1
  rw [h7n] at a3 b3
  exact ⟨by omega, by omega⟩

/-- Post-ADL multi-leg `tradeNettedCore` (`mode = 4`) forward existence for any `oi ≤ rawBasis`
    and any `allowWide ∈ {0, 1}`. -/
theorem tradeNettedCore_adl_multi_exists {d m pBuyer pSeller args : Ptr}
    (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    (H : AdlMultiNettedHyps d m pBuyer pSeller args s) :
    let redL := sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
    let redS := sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Below s sPost (QuadWall d m pSeller pBuyer) ∧
      StackStep s sPost 704 ∧
      Market.read sPost m = reducedMktAdl H.M H.LL H.LS H.qty redL redS ∧
      (redL = H.LL.rawBasis → Leg.read sPost (legPtrAt pSeller H.slotL) = zeroLeg) ∧
      (redL < H.LL.rawBasis → (Leg.read sPost (legPtrAt pSeller H.slotL)).rawBasis = H.LL.rawBasis - redL) ∧
      (redS = H.LS.rawBasis → Leg.read sPost (legPtrAt pBuyer H.slotS) = zeroLeg) ∧
      (redS < H.LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer H.slotS)).rawBasis = H.LS.rawBasis - redS) := by
  dsimp only
  let capL := sideCapVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis
  let capS := sideCapVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  obtain ⟨hRedLPos, hRedLLeg, _, _⟩ := sideRedVal_props H.oiLPos H.adlL H.mktL H.qtyPos H.leL
  obtain ⟨hRedSPos, hRedSLeg, _, _⟩ := sideRedVal_props H.oiSPos H.adlS H.mktS H.qtyPos H.leS
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le hRedLPos (UInt64.le_iff_toNat_le.mp hRedLLeg)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le hRedSPos (UInt64.le_iff_toNat_le.mp hRedSLeg)
  have hShortNe : (SIDE_SHORT == SIDE_LONG) = false := rfl
  obtain ⟨sA, hCapB, spA, mA, bA, hSlA, hAlA⟩ := legCloseCapU64_adl_ok H.hiS H.cS SIDE_SHORT H.findS
    H.sideS hRawS (by simpa only [hShortNe, Bool.false_eq_true, ↓reduceIte] using H.oiSPos)
    (by simpa only [hShortNe, Bool.false_eq_true, ↓reduceIte] using H.adlS)
    (by simpa only [hShortNe, Bool.false_eq_true, ↓reduceIte] using H.mktS) (H.room.mono (by omega))
  simp only [hShortNe, Bool.false_eq_true, ↓reduceIte] at hCapB
  have roomA : StackRoom sA 696 := spA.room_after H.room
  have cLA := H.cL.stackOnly fL mA
  have hFindLA := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
    mA x (fun hF => hF.elim (fun hlt =>
      absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findL
  obtain ⟨sB, hCapS, spB, mB, bB, hSlB, hAlB⟩ := legCloseCapU64_adl_ok H.hiL cLA SIDE_LONG hFindLA
    H.sideL hRawL (by simpa only [beq_self_eq_true, ↓reduceIte] using H.oiLPos)
    (by simpa only [beq_self_eq_true, ↓reduceIte] using H.adlL)
    (by simpa only [beq_self_eq_true, ↓reduceIte] using H.mktL) (roomA.mono (by omega))
  simp only [beq_self_eq_true, ↓reduceIte] at hCapS
  have roomB : StackRoom sB 688 := spB.room_after roomA
  have hMin : H.qty ≤ (if capS < capL then capS else capL) := by
    split
    · exact H.leS
    · exact H.leL
  have hCBoth : (if H.qty < (if capS < capL then capS else capL)
      then H.qty else (if capS < capL then capS else capL)) = H.qty := by
    by_cases h : H.qty < (if capS < capL then capS else capL)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact UInt64.le_antisymm (UInt64.not_lt.mp h) hMin
  have h40_al : ((TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hAllocExec := fwd_stackAlloc TradeArgs.size sB (by
    rw [h40_al, h40n]
    exact roomB.mono (by omega))
  rw [h40_al] at hAllocExec
  let subArgs := sB.stackSp - 40
  let s1 := { sB with stackSp := subArgs }
  have hSpNat : subArgs.toNat = sB.stackSp.toNat - 40 := by
    have hr := roomB.1
    rw [u64_sub_toNat_noWrap (by omega), h40n]
  have hRoom1 : StackRoom s1 640 := by
    have hr1 := roomB.1
    have hr2 := roomB.2
    exact ⟨by change 640 ≤ subArgs.toNat
              omega, by change subArgs.toNat ≤ STACK_MEM_HI.toNat
                        omega⟩
  have hAlign1 : s1.stackSp.toNat % 8 = 0 := by
    have hAB : sB.stackSp.toNat % 8 = 0 := hAlB.trans (hAlA.trans H.align)
    have hr := roomB.1
    change subArgs.toNat % 8 = 0
    omega
  obtain ⟨s2, s3, s4, s5, s6, s7, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6,
      hMem17, hBel17, hSp7, hSl7, hRdMk, hRdMd, hRdAw, hRdQy, hRdPx, hRdFc⟩ :=
    writeSubArgs_ok (s := s1) (subArgs := subArgs) (mktKey := H.mktKey) (execPrice := H.execPrice)
      (freshCtx := H.freshCtx) (qty := H.qty) (allowWide := H.allowWide) (bound := sB.stackSp.toNat)
      (by have := roomB.1
          omega) roomB.2
  have hMem07 : MemStackOr s s7 (fun _ => False) := (mA.trans_same mB).trans_same hMem17
  have hBel07 : Below s s7 (fun _ => False) :=
    (bA.trans bB).trans ⟨hBel17, by rw [hSp7]
                                    change subArgs.toNat ≤ sB.stackSp.toNat
                                    omega⟩
  have hSl07 : s7.slot = s.slot := hSl7.trans (hSlB.trans hSlA)
  have cL7_0 := H.cL.stackOnly fL hMem07
  have cS7_0 := H.cS.stackOnly fS hMem07
  have hMk7 : readPubkey s7 H.mktKey = readPubkey s H.mktKey := by
    simpa only [u64_add_0] using
      hMem07.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  let hSub : AdlMultiMode1Hyps d m pSeller pBuyer subArgs s7 :=
    { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS,
      slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty,
      execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide,
      hiL := H.hiL, hiS := H.hiS, room := hRoom1.of_sp_eq hSp7,
      align := by rw [hSp7]
                  exact hAlign1,
      modeRead := fun _ => hRdMd, argsRead := ⟨hRdMk, hRdAw, hRdQy, hRdPx, hRdFc⟩,
      cL := ⟨cL7_0.rd, cL7_0.rm, cL7_0.rh, cL7_0.rl, MemStackOr.refl _ _⟩,
      cS := ⟨cS7_0.rd, cS7_0.rm, cS7_0.rh, cS7_0.rl, MemStackOr.refl _ _⟩,
      statusOk := H.statusOk,
      findL := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
        hMem07 x (fun hF => hF.elim (fun hlt =>
          absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findL,
      findS := findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
        hMem07 x (fun hF => hF.elim (fun hlt =>
          absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findS,
      mktKeyL := H.mktKeyL.trans hMk7.symm, mktKeyS := H.mktKeyS.trans hMk7.symm,
      mktKeyValid := H.mktKeyValid, mktKeyNotStack := H.mktKeyNotStack,
      actL := H.actL, actS := H.actS, sideL := H.sideL, sideS := H.sideS,
      entryL := H.entryL, entryS := H.entryS, pnlL := H.pnlL, pnlS := H.pnlS,
      oiLPos := H.oiLPos, oiSPos := H.oiSPos, adlL := H.adlL, adlS := H.adlS,
      mktL := H.mktL, mktS := H.mktS, qtyPos := H.qtyPos, leL := H.leL, leS := H.leS,
      remPosL := H.remPosL, remPosS := H.remPosS, cntL := H.cntL, cntS := H.cntS,
      fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS,
      fullMmL := hSl07 ▸ H.fullMmL, fullImL := hSl07 ▸ H.fullImL,
      fullMmS := hSl07 ▸ H.fullMmS, fullImS := hSl07 ▸ H.fullImS,
      fitsRedL := hSl07 ▸ H.fitsRedL, fitsRedS := hSl07 ▸ H.fitsRedS,
      clampOk := H.clampOk, sprBound := H.sprBound,
      payS := hSl07 ▸ H.payS, recvL := hSl07 ▸ H.recvL,
      payL := hSl07 ▸ H.payL, recvS := hSl07 ▸ H.recvS, freshNz := H.freshNz,
      multiGateL := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
        have hg := H.multiGateL h0 hCmp t ((Below.weaken (fun _ h => h.elim) hBel07).trans hMemT)
        rw [hSl07] at hPt hLt ⊢
        exact hg hPt hLt hMt fun j hj hNe =>
          (hSib j hj hNe).trans (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hMem07 fun _ _ h => h),
      multiGateS := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
        have hg := H.multiGateS h0 hCmp t ((Below.weaken (fun _ h => h.elim) hBel07).trans hMemT)
        rw [hSl07] at hPt hLt ⊢
        exact hg hPt hLt hMt fun j hj hNe =>
          (hSib j hj hNe).trans (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem07 fun _ _ h => h) }
  obtain ⟨sPost, hCoreRun, hWallPost, hBelPost, hSpCore, hPostM, hL0, hL1, hS0, hS1⟩ :=
    tradeCore_mode1_adl_multi_exists qf hSub
  have hGt0 : H.qty > 0 := UInt64.lt_iff_toNat_lt.mpr H.qtyPos
  have hRemZero : ¬ (H.qty - H.qty > 0) := by
    rw [UInt64.sub_self]
    decide
  have hRunNetted : tradeNettedCore d m pBuyer pSeller args s = .ok () sPost := by
    unfold tradeNettedCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      unfold TradeArgs.get_mktKey loadU64 rawLoadU64
      rw [TradeArgs.mktKeyOff, u64_add_0] at hMk
      simp [hMk]) (bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
      unfold TradeArgs.get_allowWideClose loadU8 rawLoadU8
      simp [hAw]) (bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
      unfold TradeArgs.get_qty loadU64 rawLoadU64
      simp [hQy]) (bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
      unfold TradeArgs.get_execPrice loadU64 rawLoadU64
      simp [hPx]) (bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
      unfold TradeArgs.get_freshCtx loadU64 rawLoadU64
      simp [hFc]) (bind_step (guard hQpos) (bind_step (fieldRun Market.marketId H.cL.rm)
      (bind_step hCapB (bind_step hCapS ?_))))))))
    rw [hCBoth]
    refine bind_step hAllocExec.run (bind_step hSt1 (bind_step hSt2 (bind_step hSt3 ?_)))
    simp only [hGt0, ↓reduceIte]
    refine bind_step hSt4 (bind_step hSt5 (bind_step hSt6 (bind_step hCoreRun ?_)))
    simp only [hRemZero, ↓reduceIte]
    rfl
  exact ⟨sPost, hRunNetted, (MemStackOr.weaken (fun _ h => h.elim) hMem07).trans_same hWallPost,
    (Below.weaken (fun _ h => h.elim) hBel07).trans hBelPost,
    step_netted_combine spA spB hSpNat hSp7 hSpCore (by decide), hPostM, hL0, hL1, hS0, hS1⟩

end Percolator.Verify.TypedAdlNettedCore

#print axioms Percolator.Verify.TypedAdlNettedCore.tradeNettedCore_adl_multi_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAdlNettedCore."
