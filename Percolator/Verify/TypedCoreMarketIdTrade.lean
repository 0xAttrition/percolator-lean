import Percolator.Verify.TypedCoreMarketIdLiq
/-! `Market.marketId` preservation for `tradeCore` (modes 0–3) and `tradeNettedCore` (mode 4). -/
namespace Percolator.Verify.TypedCoreMarketIdTrade
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedCoreMarketIdKernels
open Percolator.Verify.TypedCoreMarketIdLiq
private theorem hPure {α : Type} {act : SolanaM α} {f : α → SolanaM Unit} {st s' : SvmState}
    (hp : PureM act) (hr : (act >>= f) st = .ok () s') : ∃ a, f a st = .ok () s' := by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp hr
  exact ⟨a, hp _ _ _ h1 ▸ h2⟩
private theorem hOptOracle {c : Prop} [Decidable c] {m cur : UInt64} {k : Unit → SolanaM Unit}
    {st s' : SvmState} (hr : (if c then checkOracleFresh m cur >>= k else k ()) st = .ok () s') :
    k () st = .ok () s' := by
  split at hr
  · obtain ⟨⟨⟩, hk⟩ := hPure (oracleFresh_pure _ _) hr
    exact hk
  · exact hr

private theorem mode0_tail {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS qty execPrice curSlot freshCtx : UInt64}
    (hL : slotL.toNat < 8) (hS : slotS.toNat < 8) {s2 s' : SvmState} (hSp2 : StackRoom s2 981)
    (h : (do
      let lpL := legPtrAt pL slotL
      let lpS := legPtrAt pS slotS
      let sL ← Leg.get_side lpL
      let sS ← Leg.get_side lpS
      SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
      SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
      let _ ← settleAndRefreshLeg d m pL slotL curSlot false
      let _ ← settleAndRefreshLeg d m pS slotS curSlot false
      applyExecSpread m pL pS qty execPrice
      let oiL ← Market.get_oiLong m
      let oiS ← Market.get_oiShort m
      let rL ← Market.get_rawBasisLong m
      let rS ← Market.get_rawBasisShort m
      let maxOi ← Market.get_maxOi m
      let oiL' ← checkedAdd64 oiL qty
      let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← Market.get_markPrice m
      let maxOi' := if oiL' > oiS' then oiL' else oiS'
      let openNot ← mulDiv64Ceil maxOi' markP POS_SCALE
      SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← postAdlRawAddU64 qty oiL rL
      let rawAddS ← postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL
      let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let adlL' ← deriveAdlU64 oiL' rL'
      let adlS' ← deriveAdlU64 oiS' rS'
      let newRawL ← checkedAdd64 (← Leg.get_rawBasis lpL) rawAddL
      let newRawS ← checkedAdd64 (← Leg.get_rawBasis lpS) rawAddS
      SolanaM.require ((← legCloseCap newRawL oiL' rL') > 0 &&
        (← legCloseCap newRawS oiS' rS') > 0) PErr.invalidParams
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cL ← PortfolioHeader.get_capital pL
        let cS ← PortfolioHeader.get_capital pS
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pL (cL - fee)
        PortfolioHeader.set_capital pS (cS - fee)
        creditTradeFee d m (← checkedAdd64 fee fee)
        updatePremiumEwma m qty execPrice markP maxOi'
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m pL slotL SIDE_LONG rawAddL curSlot
      creditLegRaw m pS slotS SIDE_SHORT rawAddS curSlot
      requirePortfolioIm pL freshCtx curSlot
      requirePortfolioIm pS freshCtx curSlot) s2 = .ok () s') :
    StackStep s2 s' 981 ∧ KeepsMid m s2 s' := by
  have vm := qf.pfL.vm
  exact IdK.run (Q := KeepsMid m) (k := 981) (hr := fun _ => hSp2) (hok := h) (by
    apply IdK.mono
    · ikunf
      repeat' first
        | with_reducible exact settleAndRefreshLeg_idk qf.pfL hL _ _
        | with_reducible exact settleAndRefreshLeg_idk qf.pfS hS _ _
        | with_reducible exact applyExecSpread_idk qf _ _ _
        | with_reducible exact postAdlRawAdd_idk vm _ _ _
        | with_reducible exact deriveAdl_idk vm _ _
        | with_reducible exact legCloseCap_idk vm _ _ _
        | with_reducible exact computeMarginReq_idk vm _ _ _
        | with_reducible exact creditTradeFee_idk qf _
        | with_reducible exact updatePremiumEwma_idk qf _ _ _ _
        | with_reducible exact creditLegRaw_idk qf.pfL hL _ _ _
        | with_reducible exact creditLegRaw_idk qf.pfS hS _ _ _
        | with_reducible exact idk_requirePortfolioIm vm
        | with_reducible exact idk_mkt_store64 vm (by decide)
        | with_reducible exact idk_disj_s64 vm qf.pfL.vp (spansDisjoint_symm qf.pfL.mp) (by decide)
        | with_reducible exact idk_disj_s64 vm qf.pfS.vp (spansDisjoint_symm qf.pfS.mp) (by decide)
        | ik_step (clMid vm)
    · omega)
private theorem mode1_tail {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS qty execPrice curSlot freshCtx mktKeyPtr : UInt64} {allowWideClose : UInt8}
    (hL : slotL.toNat < 8) (hS : slotS.toNat < 8) {sClk s' : SvmState} (hSpClk : StackRoom sClk 983)
    (h : (do
      let lpL := legPtrAt pL slotL
      let lpS := legPtrAt pS slotS
      Leg.require_market lpL mktKeyPtr PErr.marketMismatch
      Leg.require_market lpS mktKeyPtr PErr.marketMismatch
      SolanaM.require ((← Leg.get_side lpL) == SIDE_LONG && (← Leg.get_side lpS) == SIDE_SHORT) PErr.invalidSide
      let _ ← settleAndRefreshLeg d m pL slotL curSlot false
      let _ ← settleAndRefreshLeg d m pS slotS curSlot false
      let oiL ← Market.get_oiLong m
      let oiS ← Market.get_oiShort m
      let rLegL ← Leg.get_rawBasis lpL
      let rLegS ← Leg.get_rawBasis lpS
      let rMktL ← Market.get_rawBasisLong m
      let rMktS ← Market.get_rawBasisShort m
      let redL ← sideCapAndRedU64 oiL rMktL rLegL qty
      let redS ← sideCapAndRedU64 oiS rMktS rLegS qty
      bilateralReduceCore m pL pS slotL slotS qty redL redS curSlot true
      applyExecSpread m pS pL qty execPrice (allowWideClose == 0)
      let markP ← Market.get_markPrice m
      if execPrice != 0 && execPrice != markP then
        if execPrice > markP then requirePortfolioIm pS freshCtx curSlot
        else requirePortfolioIm pL freshCtx curSlot
      freeLegIfEmpty pL slotL
      freeLegIfEmpty pS slotS) sClk = .ok () s') :
    StackStep sClk s' 983 ∧ KeepsMid m sClk s' := by
  have vm := qf.pfL.vm
  exact IdK.run (Q := KeepsMid m) (k := 983) (hr := fun _ => hSpClk) (hok := h) (by
    apply IdK.mono
    · ikunf
      repeat' first
        | with_reducible exact pure_idk_of vm (legRequireMarket_pure _ _ _)
        | with_reducible exact settleAndRefreshLeg_idk qf.pfL hL _ _
        | with_reducible exact settleAndRefreshLeg_idk qf.pfS hS _ _
        | with_reducible exact sideCapAndRed_idk vm _ _ _ _
        | with_reducible exact bilateralReduceCore_idk qf hL hS _ _ _ _ _
        | with_reducible exact applyExecSpread_idk qf.swap _ _ _
        | with_reducible exact idk_requirePortfolioIm vm
        | with_reducible exact idk_freeLeg qf.pfL hL
        | with_reducible exact idk_freeLeg qf.pfS hS
        | ik_step (clMid vm)
    · omega)
private theorem mode23_tail {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotSell slotBuy oiSide rMktSide qty execPrice curSlot freshCtx : UInt64} {mode targetSide : UInt8}
    (hSell : slotSell.toNat < 8) (hBuy : slotBuy.toNat < 8) {s1 s' : SvmState} (hSp1 : StackRoom s1 982)
    (h : (do
      let lpSell := legPtrAt pL slotSell
      let lpBuy := legPtrAt pS slotBuy
      let sBuy ← Leg.get_side lpBuy
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
      let _ ← settleAndRefreshLeg d m pL slotSell curSlot false
      let _ ← settleAndRefreshLeg d m pS slotBuy curSlot false
      let rSell ← Leg.get_rawBasis lpSell
      let rawXfer ← sideCapAndRedU64 oiSide rMktSide rSell qty
      let rSell' := rSell - rawXfer
      if rSell' > 0 then
        SolanaM.require ((← legCloseCap rSell' oiSide rMktSide) > 0) PErr.invalidParams
      debitLegRaw m pL slotSell rawXfer curSlot
      if mode == 2 then applyExecSpread m pS pL qty execPrice
      else applyExecSpread m pL pS qty execPrice
      let markP ← Market.get_markPrice m
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cBuy ← PortfolioHeader.get_capital pS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty execPrice markP oiSide
      creditLegRaw m pS slotBuy targetSide rawXfer curSlot
      requirePortfolioIm pS freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
        if sellerPaid then requirePortfolioIm pL freshCtx curSlot
      freeLegIfEmpty pL slotSell) s1 = .ok () s') :
    StackStep s1 s' 982 ∧ KeepsMid m s1 s' := by
  have vm := qf.pfL.vm
  exact IdK.run (Q := KeepsMid m) (k := 982) (hr := fun _ => hSp1) (hok := h) (by
    apply IdK.mono
    · ikunf
      repeat' first
        | with_reducible exact settleAndRefreshLeg_idk qf.pfL hSell _ _
        | with_reducible exact settleAndRefreshLeg_idk qf.pfS hBuy _ _
        | with_reducible exact sideCapAndRed_idk vm _ _ _ _
        | with_reducible exact legCloseCap_idk vm _ _ _
        | with_reducible exact debitLegRaw_idk qf.pfL hSell _ _
        | with_reducible exact applyExecSpread_idk qf _ _ _
        | with_reducible exact applyExecSpread_idk qf.swap _ _ _
        | with_reducible exact computeMarginReq_idk vm _ _ _
        | with_reducible exact creditTradeFee_idk qf _
        | with_reducible exact updatePremiumEwma_idk qf _ _ _ _
        | with_reducible exact creditLegRaw_idk qf.pfS hBuy _ _ _
        | with_reducible exact idk_requirePortfolioIm vm
        | with_reducible exact idk_freeLeg qf.pfL hSell
        | with_reducible exact idk_disj_s64 vm qf.pfS.vp (spansDisjoint_symm qf.pfS.mp) (by decide)
        | ik_step (clMid vm)
    · omega)
/-- `tradeCore` preserves `Market.marketId` across all modes (0, 1, 2, 3). -/
theorem tradeCore_mid {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (hSp : StackRoom s 1024) (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 1024 ∧ KeepsMid m s s' := by
  have vm := qf.pfL.vm
  unfold tradeCore at h
  iterate 8 obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
  obtain ⟨curSlot, sClk, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stClk, qClk⟩ := (idk_getClockSlot vm).run (fun _ => hSp.mono (by omega)) hClk
  have hSpClk := stClk.room_after (need := 983) hSp
  obtain ⟨mid, h⟩ := hPure SvmPeel.PureOp.pureM h
  split at h
  · obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
    obtain ⟨_, h⟩ := hPure (oracleFresh_pure _ _) h
    obtain ⟨slotL, s1, hA1, h⟩ := (bind_ok_iff ..).mp h
    have hL : slotL.toNat < 8 := (findOrAllocLegSlot_pres qf.pfL _ _ hA1).1
    obtain ⟨st1, q1⟩ := (idk_findOrAlloc qf.pfL mid).run (fun _ => hSpClk.mono (by omega)) hA1
    have hSp1 := st1.room_after (need := 982) hSpClk
    obtain ⟨slotS, s2, hA2, h⟩ := (bind_ok_iff ..).mp h
    have hS : slotS.toNat < 8 := (findOrAllocLegSlot_pres qf.pfS _ _ hA2).1
    obtain ⟨st2, q2⟩ := (idk_findOrAlloc qf.pfS mid).run (fun _ => hSp1.mono (by omega)) hA2
    obtain ⟨stR, qR⟩ := mode0_tail qf hL hS (st2.room_after (need := 981) hSp1) h
    exact ⟨((stClk.trans st1).trans (st2.trans stR)).mono (by omega),
      (qClk.trans q1).trans (q2.trans qR)⟩
  · split at h
    · obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
      obtain ⟨slotL, h⟩ := hPure (findLegLoop_pureM _ _ _) h
      obtain ⟨slotS, h⟩ := hPure (findLegLoop_pureM _ _ _) h
      obtain ⟨hReq, h⟩ := SvmPeel.bind_require_ok h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
      obtain ⟨stR, qR⟩ := mode1_tail qf (UInt64.lt_iff_toNat_lt.mp hReq.1)
        (UInt64.lt_iff_toNat_lt.mp hReq.2) hSpClk h
      exact ⟨(stClk.trans stR).mono (by omega), qClk.trans qR⟩
    · split at h
      · obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
        have hBody := hOptOracle h
        iterate 3 obtain ⟨_, hBody⟩ := hPure SvmPeel.PureOp.pureM hBody
        obtain ⟨slotSell, hBody⟩ := hPure (findLegLoop_pureM _ _ _) hBody
        obtain ⟨hReq, hBody⟩ := SvmPeel.bind_require_ok hBody
        obtain ⟨_, hBody⟩ := hPure (legRequireMarket_pure _ _ _) hBody
        iterate 2 obtain ⟨_, hBody⟩ := hPure SvmPeel.PureOp.pureM hBody
        obtain ⟨slotBuy, s1, hA, hBody⟩ := (bind_ok_iff ..).mp hBody
        have hBuy : slotBuy.toNat < 8 := (findOrAllocLegSlot_pres qf.pfS _ _ hA).1
        obtain ⟨st1, q1⟩ := (idk_findOrAlloc qf.pfS mid).run (fun _ => hSpClk.mono (by omega)) hA
        obtain ⟨stR, qR⟩ := mode23_tail qf (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hReq))
          hBuy (st1.room_after (need := 982) hSpClk) hBody
        exact ⟨((stClk.trans st1).trans stR).mono (by omega), (qClk.trans q1).trans qR⟩
      · cases h

/-- `tradeNettedCore` preserves `Market.marketId` across all netted sub-legs. -/
theorem tradeNettedCore_mid {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (hSp : StackRoom s 3368) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    KeepsMid m s s' := by
  have vm := qf.pfL.vm
  unfold tradeNettedCore at h
  iterate 7 obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨st1, q1⟩ := (legCloseCapU64_idk vm _ _).run (fun _ => hSp.mono (by omega)) h1
  have hSp1 := st1.room_after (need := 3360) hSp
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨st2, q2⟩ := (legCloseCapU64_idk vm _ _).run (fun _ => hSp1.mono (by omega)) h2
  have hSp2 := st2.room_after (need := 3352) hSp1
  obtain ⟨subArgs, s3, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  unfold stackAlloc TradeArgs.size at hAlloc
  cases hAlloc
  have hLo := hSp2.1
  have hHi := hSp2.2
  have h40 : ((40 : UInt64) + 7 &&& 18446744073709551608) = 40 := by decide
  have h40n : (40 : UInt64).toNat = 40 := rfl
  let sp3 := s2.stackSp - 40
  have hSub : sp3.toNat = s2.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  rw [h40] at h
  have hOff64 {o : UInt64} (ho : o.toNat + 8 ≤ 40) : sp3.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat := by omega
  have hOff8 {o : UInt64} (ho : o.toNat + 1 ≤ 40) : sp3.toNat + o.toNat + 1 ≤ STACK_MEM_HI.toNat := by omega
  have hRoom3 : StackRoom { s2 with stackSp := sp3 } 3312 :=
    show 3312 ≤ sp3.toNat ∧ sp3.toNat ≤ STACK_MEM_HI.toNat from ⟨by omega, by omega⟩
  have hTC : IdK (KeepsMid m) 1024 (tradeCore d m pL pS sp3) := by
    unfold IdK
    exact fun _ _ _ hr hok => tradeCore_mid qf (hr (by decide)) hok
  have hTCs : IdK (KeepsMid m) 1024 (tradeCore d m pS pL sp3) := by
    unfold IdK
    exact fun _ _ _ hr hok => tradeCore_mid qf.swap (hr (by decide)) hok
  have hq := (IdK.run (Q := KeepsMid m) (k := 3312) (hr := fun _ => hRoom3) (hok := h) (by
    apply IdK.mono
    · unfold TradeArgs.set_mktKey TradeArgs.set_execPrice TradeArgs.set_freshCtx
        TradeArgs.set_mode TradeArgs.set_allowWideClose TradeArgs.set_qty
      repeat' first
        | with_reducible exact hTC
        | with_reducible exact hTCs
        | with_reducible exact legCloseCapU64_idk vm _ _
        | with_reducible exact idk_of_stack_write64 vm (hOff64 (by decide))
        | with_reducible exact idk_of_stack_write8 vm (hOff8 (by decide))
        | ik_step (clMid vm)
    · omega)).2
  exact (q1.trans q2).trans hq

#print axioms tradeCore_mid
#print axioms tradeNettedCore_mid
end Percolator.Verify.TypedCoreMarketIdTrade
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreMarketIdTrade."
