/-
  Tail-phase post-state lemmas for `mode1Rest` and `mode0Phase` (Issue #137):
  composes taker takeover ops (`findOrAllocLegSlot`, `settleAndRefreshLeg`, `creditLegRaw`,
  `requirePortfolioIm`) with victim `debitFreeK`, proving partial-liquidation remainder
  post-equity and firewall self-sufficiency, plus exact `capital + totalLockedMm` and
  `posPnl` preservation across both liquidation modes.
-/
import Percolator.Verify.TypedLiqMode1Post
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqMode1Post

namespace Percolator.Verify.TypedLiqTailPost

/-- Taker prefix of `mode1Rest` (before victim `debitFreeK`): preserves `MarginFieldsEq` on the
    market and leaves the entire victim portfolio (header + all 8 legs) untouched. -/
private theorem mode1_taker_prefix {dex mkt pfl lq : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {side : UInt8} {rawClose curSlot mid freshCtx slotIdx oi : UInt64}
    {sFee sPost : SvmState} (room : StackRoom sFee (56 + 40 + 320 + 40))
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    ∃ sMid : SvmState,
      MarginFieldsEq (Market.read sFee mkt.dataPtr) (Market.read sMid mkt.dataPtr) ∧
      PortfolioHeader.read sMid pfl.dataPtr = PortfolioHeader.read sFee pfl.dataPtr ∧
      (∀ j : UInt64, j.toNat < 8 →
        Leg.read sMid (legPtrAt pfl.dataPtr j) = Leg.read sFee (legPtrAt pfl.dataPtr j)) ∧
      StackRoom sMid 40 ∧
      debitFreeK mkt.dataPtr pfl.dataPtr slotIdx rawClose curSlot sMid = .ok () sPost := by
  unfold mode1Rest at h
  obtain ⟨_, h⟩ := bind_require_ok h
  obtain ⟨liqSlot, s4, hfind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs8, _, _, hMk4, hW4⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW sFee s4 hfind
  obtain ⟨_, hA4, _, _, _, _, hsp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ hfind
  have hR4 : StackRoom s4 (56 + 40 + 320 + 40) := room.of_sp_eq hsp4
  obtain ⟨_, h⟩ := bind_require_ok (bind_loadU8_ok h)
  obtain ⟨_, s6, hset, h⟩ := (bind_ok_iff ..).mp h
  have hMfe6 := (settleAndRefreshLeg_margin_and_settled tf.pf hs8 (hR4.mono (by omega)) hset).1
  obtain ⟨_, _, _, _, _, _, st6, _⟩ :=
    TypedTradeWire3.settleAndRefreshLeg_pres tf.pf hs8 curSlot hA4 (hR4.mono (by omega)) hset
  have hR6 : StackRoom s6 (40 + 320 + 40) := st6.room_after (need := 40 + 320 + 40) hR4
  obtain ⟨_, s7, hcr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, c7, _⟩ := rawLeg_effect (side := some side) tf.pf hs8 (hR6.mono (by omega)) hcr
  have hMfe7 : MarginFieldsEq (Market.read s6 mkt.dataPtr) (Market.read s7 mkt.dataPtr) := by
    rw [c7.rm]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have st7 : StackStep s6 s7 40 := creditLegRaw_stack tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have hR7 : StackRoom s7 (320 + 40) := st7.room_after (need := 320 + 40) hR6
  obtain ⟨_, s8, hIm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hMk8 : Market.read s8 mkt.dataPtr = Market.read s7 mkt.dataPtr :=
    Market.read_eq_of_memStackOr pf.vm hm8 (fun _ _ hx => hx)
  have hMfe4 : MarginFieldsEq (Market.read sFee mkt.dataPtr) (Market.read s4 mkt.dataPtr) := by
    rw [hMk4]
    exact MarginFieldsEq.refl _
  have hMfe8 : MarginFieldsEq (Market.read s7 mkt.dataPtr) (Market.read s8 mkt.dataPtr) := by
    rw [hMk8]
    exact MarginFieldsEq.refl _
  have hMfeAll : MarginFieldsEq (Market.read sFee mkt.dataPtr) (Market.read s8 mkt.dataPtr) :=
    (hMfe4.trans hMfe6).trans (hMfe7.trans hMfe8)
  have hq48 : MemStackOr sFee s8 (PflFoot dex.dataPtr mkt.dataPtr lq.dataPtr) :=
    ((hW4.trans_same ((TypedTradeWire1.o13_settle_cert tf.pf hs8 (hR4.mono (by omega)) hA4 hset).1).1).trans_same
      (creditLegRaw_preserves_inv tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr).2.2.2).trans_same
      (hm8.weaken fun _ hx => hx.elim)
  obtain ⟨hHdr, hLegs⟩ := pfl_read_frame pf hq48 (pflFoot_disj pf tf.disj)
  exact ⟨s8, hMfeAll, hHdr, hLegs, st8.room_after (need := 40) hR7, h⟩

/-- Partial-liquidation post-state of `mode1Rest`: propagates all victim leg/header fields,
    `MarginFieldsEq`, post-state equity `≥ cachedMm'`, and firewall self-sufficiency
    (`cachedMm' ≤ lockedMm' + posPnl'`). -/
theorem mode1Rest_partial_post {dex mkt pfl lq : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    {sFee sPost : SvmState} (room : StackRoom sFee (56 + 40 + 320 + 40))
    (hSide : (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side ≠ SIDE_FLAT)
    (hLt : rawClose.toNat < (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).rawBasis.toNat)
    (hCapFit : (PortfolioHeader.read sFee pfl.dataPtr).capital.toNat +
      (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).lockedMm.toNat < 2 ^ 64)
    (hRun : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    let L := Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)
    let M := Market.read sFee mkt.dataPtr
    let L' := Leg.read sPost (legPtrAt pfl.dataPtr slotIdx)
    let H' := PortfolioHeader.read sPost pfl.dataPtr
    let remRaw := L.rawBasis - rawClose
    let remMm := marginAdlFloorNat
      (effQtyCeilNat remRaw.toNat (sideOi L.side M).toNat (sideRaw L.side M).toNat)
      (sideOi L.side M).toNat (sideRaw L.side M).toNat M.markPrice.toNat M.mmBps.toNat M.minMm.toNat
    MarginFieldsEq M (Market.read sPost mkt.dataPtr) ∧
    L'.side = L.side ∧ L'.rawBasis = remRaw ∧ L'.entryK = L.entryK ∧ L'.posPnl = L.posPnl ∧
    L'.cachedMm.toNat = newMarginNat L' (Market.read sPost mkt.dataPtr)
      (Market.read sPost mkt.dataPtr).mmBps ∧
    (M.minMm.toNat ≤ remMm → L'.cachedMm.toNat = remMm) ∧
    H'.capital.toNat + L'.lockedMm.toNat =
      (PortfolioHeader.read sFee pfl.dataPtr).capital.toNat + L.lockedMm.toNat ∧
    H'.capital.toNat + H'.totalLockedMm.toNat =
      (PortfolioHeader.read sFee pfl.dataPtr).capital.toNat +
      (PortfolioHeader.read sFee pfl.dataPtr).totalLockedMm.toNat ∧
    (M.minMm.toNat ≤ remMm →
      remMm ≤ (PortfolioHeader.read sFee pfl.dataPtr).capital.toNat + L.lockedMm.toNat + L.posPnl.toNat →
      L'.cachedMm.toNat ≤ H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat ∧
      L'.cachedMm.toNat ≤ L'.lockedMm.toNat + L'.posPnl.toNat) := by
  obtain ⟨sMid, hMfe1, hHdr1, hLegs1, hRoomMid, hDF⟩ := mode1_taker_prefix pf tf room hRun
  obtain ⟨_, sDeb, hDeb, hFree⟩ := (bind_ok_iff ..).mp hDF
  have hLegMid : Leg.read sMid (legPtrAt pfl.dataPtr slotIdx) =
      Leg.read sFee (legPtrAt pfl.dataPtr slotIdx) := hLegs1 slotIdx hi
  have hPost := debitLegRaw_partial_post pf hi hRoomMid
    (hLegMid ▸ hSide) (hLegMid ▸ hLt) (hHdr1 ▸ hLegMid ▸ hCapFit) hDeb
  have hFreeEq : sPost = sDeb := by
    apply freeLegIfEmpty_open_eq pf hi _ hFree
    rw [hPost.2.1, hLegMid]
    exact hSide
  subst hFreeEq
  have hMfeAll : MarginFieldsEq (Market.read sFee mkt.dataPtr) (Market.read sPost mkt.dataPtr) :=
    hMfe1.trans hPost.1
  have hOiEq : sideOi (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sMid mkt.dataPtr) =
      sideOi (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sFee mkt.dataPtr) := by
    unfold sideOi
    rw [hMfe1.oiLong, hMfe1.oiShort]
  have hRawEq : sideRaw (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sMid mkt.dataPtr) =
      sideRaw (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sFee mkt.dataPtr) := by
    unfold sideRaw
    rw [hMfe1.rawBasisLong, hMfe1.rawBasisShort]
  have hMmPost : newMarginNat (Leg.read sPost (legPtrAt pfl.dataPtr slotIdx))
      (Market.read sPost mkt.dataPtr) (Market.read sPost mkt.dataPtr).mmBps =
      newMarginNat (Leg.read sPost (legPtrAt pfl.dataPtr slotIdx))
        (Market.read sMid mkt.dataPtr) (Market.read sMid mkt.dataPtr).mmBps :=
    hPost.1.newMarginNat_eq _
  have hRemEq : marginAdlFloorNat
      (effQtyCeilNat ((Leg.read sMid (legPtrAt pfl.dataPtr slotIdx)).rawBasis - rawClose).toNat
        (sideOi (Leg.read sMid (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sMid mkt.dataPtr)).toNat
        (sideRaw (Leg.read sMid (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sMid mkt.dataPtr)).toNat)
      (sideOi (Leg.read sMid (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sMid mkt.dataPtr)).toNat
      (sideRaw (Leg.read sMid (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sMid mkt.dataPtr)).toNat
      (Market.read sMid mkt.dataPtr).markPrice.toNat (Market.read sMid mkt.dataPtr).mmBps.toNat
      (Market.read sMid mkt.dataPtr).minMm.toNat =
    marginAdlFloorNat
      (effQtyCeilNat ((Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).rawBasis - rawClose).toNat
        (sideOi (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sFee mkt.dataPtr)).toNat
        (sideRaw (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sFee mkt.dataPtr)).toNat)
      (sideOi (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sFee mkt.dataPtr)).toNat
      (sideRaw (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).side (Market.read sFee mkt.dataPtr)).toNat
      (Market.read sFee mkt.dataPtr).markPrice.toNat (Market.read sFee mkt.dataPtr).mmBps.toNat
      (Market.read sFee mkt.dataPtr).minMm.toNat := by
    rw [hLegMid, hOiEq, hRawEq, hMfe1.markPrice, hMfe1.mmBps, hMfe1.minMm]
  refine ⟨hMfeAll, by rw [hPost.2.1, hLegMid], by rw [hPost.2.2.1, hLegMid],
    by rw [hPost.2.2.2.1, hLegMid], by rw [hPost.2.2.2.2.1, hLegMid],
    by rw [hPost.2.2.2.2.2.1, hMmPost], fun hMin => ?_,
    by rw [hPost.2.2.2.2.2.2.2.1, hHdr1, hLegMid],
    by rw [hPost.2.2.2.2.2.2.2.2.1, hHdr1], fun hMin hEq => ?_⟩
  · refine (hPost.2.2.2.2.2.2.1 ?_).trans hRemEq
    rw [hRemEq, hMfe1.minMm]
    exact hMin
  · refine hPost.2.2.2.2.2.2.2.2.2 ?_ ?_
    · rw [hRemEq, hMfe1.minMm]
      exact hMin
    · rw [hRemEq, hHdr1, hLegMid]
      exact hEq

/-- Unconditional `capital + totalLockedMm` and per-leg `posPnl` preservation across `mode1Rest`. -/
theorem mode1Rest_cap_and_pnl {dex mkt pfl lq : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    {sFee sPost : SvmState} (room : StackRoom sFee (56 + 40 + 320 + 40))
    (hRun : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    (PortfolioHeader.read sPost pfl.dataPtr).capital.toNat +
      (PortfolioHeader.read sPost pfl.dataPtr).totalLockedMm.toNat =
      (PortfolioHeader.read sFee pfl.dataPtr).capital.toNat +
      (PortfolioHeader.read sFee pfl.dataPtr).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read sPost (legPtrAt pfl.dataPtr j)).posPnl =
      (Leg.read sFee (legPtrAt pfl.dataPtr j)).posPnl) := by
  obtain ⟨sMid, _, hHdr1, hLegs1, hRoomMid, hDF⟩ := mode1_taker_prefix pf tf room hRun
  obtain ⟨hCap, hPnl⟩ := debitFreeK_cap_and_pnl pf hi hRoomMid hDF
  exact ⟨by rw [hCap, hHdr1], fun j hj => (hPnl j hj).trans (congrArg Leg.posPnl (hLegs1 j hj))⟩

/-- Unconditional `capital + totalLockedMm`, per-leg `posPnl`, and `PflFoot` across `mode0Phase`. -/
theorem mode0Phase_cap_and_pnl {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64)
    {sFee sPost : SvmState} (room : StackRoom sFee (64 + 40))
    (hRun : mode0Phase m p slotIdx side rawClose curSlot sFee = .ok () sPost) :
    (PortfolioHeader.read sPost p).capital.toNat +
      (PortfolioHeader.read sPost p).totalLockedMm.toNat =
      (PortfolioHeader.read sFee p).capital.toNat +
      (PortfolioHeader.read sFee p).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read sPost (legPtrAt p j)).posPnl = (Leg.read sFee (legPtrAt p j)).posPnl) ∧
    MemStackOr sFee sPost (PflFoot d m p) := by
  unfold mode0Phase Market.get_status at hRun
  replace hRun := bind_loadU8_ok hRun
  rw [← ite_bind_solana, ← ite_bind_solana] at hRun
  obtain ⟨_, sMid, hClose, hDF⟩ := (bind_ok_iff ..).mp hRun
  have hq3 : StackStep sFee sMid 64 ∧ TypedTradeWire1.Q3 false d m sFee sMid :=
    TypedTradeWire1.IdK.run (hr := fun _ => room.mono (by omega)) (hok := hClose) (by
      have c := TypedTradeWire1.cl3 false d m
      apply TypedTradeWire1.IdK.mono
      unfold adlActive proportionalOiForRawU64 deriveAdlU64
      ikunf
      repeat' first
        | exact TypedTradeWire1.close_idk3_long pf _ _
        | exact TypedTradeWire1.close_idk3_short pf _ _
        | ik3s
        | omega)
  have hW1 := hq3.2.weaken fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id
  obtain ⟨hHdr1, hLegs1⟩ := pfl_read_frame pf hW1 fun x hx hF =>
    not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hF)
  have hR40 : StackRoom sMid 40 := hq3.1.room_after (need := 40) room
  obtain ⟨hCap, hPnl⟩ := debitFreeK_cap_and_pnl pf hi hR40 hDF
  have hFoot1 : MemStackOr sFee sMid (PflFoot d m p) :=
    hW1.weaken fun _ hF => Or.inr (Or.inl hF)
  have hFoot2 : MemStackOr sMid sPost (PflFoot d m p) :=
    (debitFree_id_frame_gsum pf hi rawClose curSlot hR40 hDF).2.2.1
  exact ⟨by rw [hCap, hHdr1], fun j hj => (hPnl j hj).trans (congrArg Leg.posPnl (hLegs1 j hj)),
    hFoot1.trans_same hFoot2⟩

end Percolator.Verify.TypedLiqTailPost

#print axioms Percolator.Verify.TypedLiqTailPost.mode1Rest_partial_post
#print axioms Percolator.Verify.TypedLiqTailPost.mode1Rest_cap_and_pnl
#print axioms Percolator.Verify.TypedLiqTailPost.mode0Phase_cap_and_pnl
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqTailPost."
