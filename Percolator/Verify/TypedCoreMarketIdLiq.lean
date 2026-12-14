import Percolator.Verify.TypedCoreMarketIdKernels

/-!
`Market.marketId` preservation for liquidation (`mode0Phase`, `mode1Rest`)
and building-block trading sub-kernels.
-/
namespace Percolator.Verify.TypedCoreMarketIdLiq

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedCoreMarketIdKernels

theorem mode0Phase_mid {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s (64 + 40))
    (h : mode0Phase m p i side rawClose curSlot s = .ok () s') : KeepsMid m s s' := by
  replace h := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hk1 : IdK (KeepsMid m) 64 (if (Market.read s m).status == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
      else
        closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      else adlActive m side rawClose) := by
    apply IdK.mono
    · unfold adlActive proportionalOiForRawU64 deriveAdlU64
      ikunf
      repeat' first
        | exact closeSingleLegSide_idk_long pf _ _
        | exact closeSingleLegSide_idk_short pf _ _
        | ik_mid
    · omega
  obtain ⟨st1, q1⟩ := hk1.run (fun _ => hSp.mono (by omega)) hk
  obtain ⟨_, s2, hd, hf⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  have q2 := ((debitLegRaw_idk pf hi rawClose curSlot).run
    (fun _ => st1.room_after (need := 40) hSp) hd).2
  have q3 := ((idk_freeLeg pf hi).run (fun k => absurd k (by omega)) hf).2
  exact (q1.trans q2).trans q3

theorem mode1Rest_mid {dex mkt pfl lq : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {sFee sPost : SvmState} (hSp : StackRoom sFee (56 + 40 + 320 + 40))
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    KeepsMid mkt.dataPtr sFee sPost := by
  obtain ⟨_, s4, hfind, h⟩ := (bind_ok_iff _ _ _ _ _).mp (bind_require_ok h).2
  obtain ⟨hs8, _, _, _, _, _, hsp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ hfind
  have q4 := ((idk_findOrAlloc tf.pf mid).run (fun _ => hSp.mono (by omega)) hfind).2
  have hR4 := hSp.of_sp_eq hsp4
  obtain ⟨_, s6, hset, h⟩ := (bind_ok_iff _ _ _ _ _).mp (bind_require_ok (bind_loadU8_ok h)).2
  obtain ⟨st6, q6⟩ := (settleAndRefreshLeg_idk tf.pf hs8 curSlot false).run
    (fun _ => hR4.mono (by omega)) hset
  have hR6 := st6.room_after (need := 40 + 320 + 40) hR4
  obtain ⟨_, s7, hcr, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨st7, q7⟩ := (creditLegRaw_idk tf.pf hs8 side rawClose curSlot).run
    (fun _ => hR6.mono (by omega)) hcr
  have hR7 := st7.room_after (need := 320 + 40) hR6
  obtain ⟨_, s8, hIm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨st8, q8⟩ := (idk_requirePortfolioIm tf.pf.vm).run (fun _ => hR7.mono (by omega)) hIm
  have hR8 := st8.room_after (need := 40) hR7
  obtain ⟨_, s9, hd, hf⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have q9 := ((debitLegRaw_idk pf hi rawClose curSlot).run (fun _ => hR8) hd).2
  have q10 := ((idk_freeLeg pf hi).run (fun k => absurd k (by omega)) hf).2
  exact ((((q4.trans q6).trans q7).trans q8).trans q9).trans q10

theorem creditTradeFee_idk {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) (tot : UInt64) :
    IdK (KeepsMid m) 0 (creditTradeFee d m tot) := by
  have pf := qf.pfL
  have hi : (0 : UInt64).toNat < 8 := by decide
  apply IdK.mono
  · unfold creditTradeFee
    ikunf
    ik_mid
  · omega

theorem updatePremiumEwma_idk {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    (qty px mark oi : UInt64) : IdK (KeepsMid m) 0 (updatePremiumEwma m qty px mark oi) := by
  have pf := qf.pfL
  have hi : (0 : UInt64).toNat < 8 := by decide
  apply IdK.mono
  · unfold updatePremiumEwma
    ikunf
    ik_mid
  · omega

theorem applyExecSpread_idk {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    (qty px : UInt64) (clamp : Bool) : IdK (KeepsMid m) 16 (applyExecSpread m pL pS qty px clamp) := by
  apply IdK.mono
  · unfold applyExecSpread
    ikunf
    repeat' first
      | with_reducible exact idk_disj_s64 qf.pfL.vm qf.pfL.vp (spansDisjoint_symm qf.pfL.mp) (by decide)
      | with_reducible exact idk_disj_a64 qf.pfL.vm qf.pfL.vp (spansDisjoint_symm qf.pfL.mp) (by decide)
      | with_reducible exact idk_disj_s64 qf.pfS.vm qf.pfS.vp (spansDisjoint_symm qf.pfS.mp) (by decide)
      | with_reducible exact idk_disj_a64 qf.pfS.vm qf.pfS.vp (spansDisjoint_symm qf.pfS.mp) (by decide)
      | ik_step (clMid qf.pfL.vm)
  · omega

theorem deriveAdl_idk {m : Ptr} (vm : SpanValid m Market.size) (oi r : UInt64) :
    IdK (KeepsMid m) 8 (deriveAdlU64 oi r) := by
  apply IdK.mono
  · unfold deriveAdlU64
    repeat' ik_step (clMid vm)
  · omega

theorem legCloseCap_idk {m : Ptr} (vm : SpanValid m Market.size) (r oi raw : UInt64) :
    IdK (KeepsMid m) 8 (legCloseCap r oi raw) := by
  apply IdK.mono
  · unfold legCloseCap
    repeat' ik_step (clMid vm)
  · omega

theorem bilateralReduceCore_idk {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS : UInt64} (hL : slotL.toNat < 8) (hS : slotS.toNat < 8)
    (qty redL redS curSlot : UInt64) (clamp : Bool) :
    IdK (KeepsMid m) 128 (bilateralReduceCore m pL pS slotL slotS qty redL redS curSlot clamp) := by
  have vm := qf.pfL.vm
  apply IdK.mono
  · unfold bilateralReduceCore
    ikunf
    repeat' first
      | with_reducible exact idk_mkt_store64 vm (by decide)
      | with_reducible exact deriveAdl_idk vm _ _
      | with_reducible exact legCloseCap_idk vm _ _ _
      | with_reducible exact debitLegRaw_idk qf.pfL hL _ _
      | with_reducible exact debitLegRaw_idk qf.pfS hS _ _
      | ik_step (clMid vm)
  · omega

theorem pure_idk_of {m : Ptr} (vm : SpanValid m Market.size) {α : Type} {act : SolanaM α}
    (hp : PureM act) : IdK (KeepsMid m) 0 act := IdK.of_pure (clMid vm) hp

theorem postAdlRawAdd_idk {m : Ptr} (vm : SpanValid m Market.size) (q oi raw : UInt64) :
    IdK (KeepsMid m) 8 (postAdlRawAddU64 q oi raw) := by
  apply IdK.mono
  · unfold postAdlRawAddU64
    repeat' ik_step (clMid vm)
  · omega

theorem sideCapAndRed_idk {m : Ptr} (vm : SpanValid m Market.size) (oi rM rL q : UInt64) :
    IdK (KeepsMid m) 16 (sideCapAndRedU64 oi rM rL q) := by
  apply IdK.mono
  · unfold sideCapAndRedU64 proportionalRawRedU64
    repeat' ik_step (clMid vm)
  · omega

theorem computeMarginReq_idk {m : Ptr} (vm : SpanValid m Market.size) (e p b : UInt64) :
    IdK (KeepsMid m) 16 (computeMarginReq e p b) := by
  apply IdK.mono
  · unfold computeMarginReq
    repeat' ik_step (clMid vm)
  · omega

theorem legCloseCapU64_idk {m p : Ptr} (vm : SpanValid m Market.size) (mid : UInt64)
    (side : UInt8) : IdK (KeepsMid m) 8 (legCloseCapU64 m p mid side) := by
  apply IdK.mono
  · unfold legCloseCapU64
    ikunf
    repeat' first
      | exact pure_idk_of vm (findLegLoop_pureM _ _ _)
      | ik_step (clMid vm)
  · omega

theorem idk_of_stack_write64 {m b o v : Ptr} (vm : SpanValid m Market.size)
    (hb : b.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat) : IdK (KeepsMid m) 0 (storeU64 b o v) := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd : (b + o).toNat = b.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine IdK.store64 (clMid vm) (by omega) fun x hx hm => ?_
  have hIn := midSpan_in_mkt vm hm
  unfold inSpan at hx hIn
  have hM := vm.1
  omega

theorem idk_of_stack_write8 {m b o : Ptr} {v : UInt8} (vm : SpanValid m Market.size)
    (hb : b.toNat + o.toNat + 1 ≤ STACK_MEM_HI.toNat) : IdK (KeepsMid m) 0 (storeU8 b o v) := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAdd : (b + o).toNat = b.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine IdK.store8 (clMid vm) fun x hx hm => ?_
  have hIn := midSpan_in_mkt vm hm
  unfold inSpan at hx hIn
  have hM := vm.1
  omega

theorem probeTail_mid {d m p idx cur : Ptr} (pf : PFrame d m p) (hi : idx.toNat < 8)
    {st post : SvmState}
    (ht : (do
      Leg.set_bankruptMark (legPtrAt p idx) 1
      Leg.set_lastRefreshSlot (legPtrAt p idx) cur) st = .ok () post) : KeepsMid m st post :=
  (IdK.run (Q := KeepsMid m) (k := 0) (hr := fun k => absurd k (by omega)) (hok := ht) (by
    apply IdK.mono
    · ikunf
      ik_mid
    · omega)).2

theorem clearTail_mid {d m p idx cur rawB : Ptr} {side : UInt8} {wd : Bool}
    (pf : PFrame d m p) (hi : idx.toNat < 8) {st post : SvmState} (hSp : StackRoom st 56)
    (ht : (do
      if side == SIDE_LONG then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd
      else
        closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd
      Leg.set_side (legPtrAt p idx) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p idx) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p idx cur
      freeLegIfEmpty p idx) st = .ok () post) : KeepsMid m st post :=
  (IdK.run (Q := KeepsMid m) (k := 56) (hr := fun _ => hSp) (hok := ht) (by
    apply IdK.mono
    · ikunf
      repeat' first
        | with_reducible exact closeSingleLegSide_idk_long pf _ _
        | with_reducible exact closeSingleLegSide_idk_short pf _ _
        | ik_mid
    · omega)).2

theorem claimTail_mid {d m p idx pay pp : Ptr} (pf : PFrame d m p) (hi : idx.toNat < 8)
    {st post : SvmState}
    (ht : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p idx) 0
      freeLegIfEmpty p idx
      sweepResolvedDust d m) st = .ok () post) : KeepsMid m st post :=
  (IdK.run (Q := KeepsMid m) (k := 0) (hr := fun k => absurd k (by omega)) (hok := ht) (by
    apply IdK.mono
    · ikunf
      repeat' first | with_reducible exact sweepResolvedDust_idk pf | ik_mid
    · omega)).2

theorem liq_prefix_mid {d m p : Ptr} (pf : PFrame d m p) {i cur r : UInt64} {ab : Bool}
    {s0 sIn sSettle sFeeIn : SvmState} (hi : i.toNat < 8) (hSp : StackRoom sIn 56)
    (hIn : MemStackOr s0 sIn (fun _ => False))
    (hSet : settleAndRefreshLeg d m p i cur ab sIn = .ok r sSettle)
    (hMem : MemStackOr sSettle sFeeIn (fun _ => False)) : KeepsMid m s0 sFeeIn :=
  (KeepsMid.trans (congrArg Market.marketId (Market.read_eq_of_memStackOr pf.vm hIn (fun _ _ h => h)))
    ((settleAndRefreshLeg_idk pf hi cur ab).run (fun _ => hSp) hSet).2).trans
    (congrArg Market.marketId (Market.read_eq_of_memStackOr pf.vm hMem (fun _ _ h => h)))

#print axioms mode0Phase_mid
#print axioms mode1Rest_mid
#print axioms bilateralReduceCore_idk

end Percolator.Verify.TypedCoreMarketIdLiq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreMarketIdLiq."
