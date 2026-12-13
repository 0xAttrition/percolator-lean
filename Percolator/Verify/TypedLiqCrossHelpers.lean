/-
  Per-leg cross-market preservation helpers for Issue #137 P2:
  - `findOrAllocLegSlot_other_and_mid`, `debitFreeK_other_and_self`, `mode0Phase_other_and_self`,
    and `mode1Rest_victim_and_taker_legs`: exact per-leg preservation on both victim and taker.
-/
import Percolator.Verify.TypedLiqCommitFrame
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqMode1Post Percolator.Verify.TypedLiqTailPost
open Percolator.Verify.TypedLiqFeeCpi Percolator.Verify.TypedLiqPrefix

namespace Percolator.Verify.TypedLiqCrossHelpers

/-- `findOrAllocLegSlot` returns a slot that was either empty or already matching `mid`, sets its
    `marketId` to `mid`, and leaves all other leg slots untouched. -/
theorem findOrAllocLegSlot_other_and_mid {d m p : Ptr} (pf : PFrame d m p)
    {key mid i : UInt64} {s t : SvmState}
    (h : findOrAllocLegSlot p key mid s = .ok i t) :
    i.toNat < 8 ∧
    ((Leg.read s (legPtrAt p i)).active = 0 ∨ (Leg.read s (legPtrAt p i)).marketId = mid) ∧
    (Leg.read t (legPtrAt p i)).marketId = mid ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have alloc := TypedKernelInvPfl.allocation_effect pf h
  unfold findOrAllocLegSlot at h
  obtain ⟨found, s1, hFind, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs1, hRes⟩ := findLegLoop_spec (h := hFind)
  subst s1
  split at hRest
  · rename_i hHit
    svm_peel_body hRest
    subst i t
    have hHitN : found.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hHit
    have hMid := hRes.elim (·.2.2.1.2) fun h0 => absurd (h0.1 ▸ hHitN) (by decide)
    exact ⟨alloc.bound, Or.inr hMid, hMid, alloc.others⟩
  · obtain ⟨empty, s2, hEmp, hTail⟩ := (bind_ok_iff ..).mp hRest
    obtain ⟨hs2, _, hUnused⟩ := findEmptySlotLoop_pure p _ 0 empty _ _ rfl hEmp
    subst s2
    svm_step_one hTail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have hEmpAct : (Leg.read s (legPtrAt p empty)).active = 0 := hUnused hi
    have vl := (pf.leg hi).vl
    svm_symexec hTail
    subst i
    have hMid : (Leg.read t (legPtrAt p empty)).marketId = mid := by svm_pres_close
    exact ⟨alloc.bound, Or.inl hEmpAct, hMid, alloc.others⟩

/-- `debitFreeK` preserves all other legs (`j ≠ slotIdx`) and either clears `slotIdx` (`active = 0`)
    or preserves its `marketId`. -/
theorem debitFreeK_other_and_self {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) {rawClose curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : debitFreeK m p slotIdx rawClose curSlot s = .ok () t) :
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    ((Leg.read t (legPtrAt p slotIdx)).active = 0 ∨
      (Leg.read t (legPtrAt p slotIdx)).marketId = (Leg.read s (legPtrAt p slotIdx)).marketId) := by
  obtain ⟨_, s1, hDeb, hFree⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, ctx, _⟩ := rawLeg_effect (side := none) pf hi room hDeb
  have hMid1 : (Leg.read s1 (legPtrAt p slotIdx)).marketId =
      (Leg.read s (legPtrAt p slotIdx)).marketId := by
    have hF := pf.leg hi
    unfold debitLegRaw at hDeb
    obtain ⟨rawB, sA, hRaw, h1⟩ := (bind_ok_iff ..).mp hDeb
    obtain ⟨hRawEq, hSa⟩ := (Leg.get_rawBasis_ok_iff ..).mp hRaw
    rw [hSa] at h1
    subst hRawEq
    obtain ⟨_, sB, hSetR, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨hLb, _⟩ := Leg.read_after_set_rawBasis (legPtrAt p slotIdx) _ s sB hF.vl hSetR
    have hRb := StackRoom.of_sp_eq room (storeU64_sp hSetR)
    by_cases hRem : (Leg.read s (legPtrAt p slotIdx)).rawBasis - rawClose == 0
    · simp only [hRem, ↓reduceIte] at h2
      obtain ⟨_, sC, h3, h4⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨hLc, _⟩ := Leg.read_after_set_side (legPtrAt p slotIdx) SIDE_FLAT sB sC hF.vl h3
      obtain ⟨_, sD, h5, h6⟩ := (bind_ok_iff ..).mp h4
      obtain ⟨_, _, _, _, hMemD⟩ := Market.read_after_sub_activeLegs m 1 _ _ _ _ hF.vm h5
      have hLd := Leg.read_eq_of_memStackOr hF.vl hMemD fun _ hx hw =>
        not_inSpan_of_spansDisjoint hF.ml hx (inFieldSpans_inSpan hF.vm (by decide) hw)
      obtain ⟨_, _, _, _, cS, _, _, _, _⟩ := syncLegMargins_spec pf hi curSlot sD s1 rfl rfl rfl rfl
        (StackRoom.of_sp_eq (StackRoom.of_sp_eq hRb (storeU8_sp h3)) (subU64At_sp h5)) h6
      rw [cS.rl, hLd, hLc, hLb]
    · simp only [hRem, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨_, _, _, _, cS, _, _, _, _⟩ := syncLegMargins_spec pf hi curSlot sB s1 rfl rfl rfl rfl hRb h2
      rw [cS.rl, hLb]
  obtain ⟨_, hClear, hNoop, hOth, _, _, _⟩ := freeLegIfEmpty_spec pf slotIdx hi s1 t hFree
  refine ⟨fun j hj hne => (hOth j hj hne).trans (Ctx.other_leg pf hi hj hne.symm ctx), ?_⟩
  by_cases hCond : (Leg.read s1 (legPtrAt p slotIdx)).active ≠ 0 ∧
      (Leg.read s1 (legPtrAt p slotIdx)).side = SIDE_FLAT ∧
      (Leg.read s1 (legPtrAt p slotIdx)).rawBasis = 0 ∧
      (Leg.read s1 (legPtrAt p slotIdx)).posPnl = 0 ∧
      (Leg.read s1 (legPtrAt p slotIdx)).lockedMm = 0
  · refine Or.inl ?_
    rw [hClear hCond]
    rfl
  · exact Or.inr (by rw [hNoop hCond, hMid1])

/-- `mode0Phase` preserves all other legs (`j ≠ slotIdx`) and either clears `slotIdx` (`active = 0`)
    or preserves its `marketId`. -/
theorem mode0Phase_other_and_self {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64)
    {sFee sPost : SvmState} (room : StackRoom sFee (64 + 40))
    (hRun : mode0Phase m p slotIdx side rawClose curSlot sFee = .ok () sPost) :
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read sPost (legPtrAt p j) = Leg.read sFee (legPtrAt p j)) ∧
    ((Leg.read sPost (legPtrAt p slotIdx)).active = 0 ∨
      (Leg.read sPost (legPtrAt p slotIdx)).marketId =
        (Leg.read sFee (legPtrAt p slotIdx)).marketId) := by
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
  have hLegs1 := (pfl_read_frame pf hW1 fun x hx hF =>
    not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hF)).2
  obtain ⟨hOth, hSelf⟩ := debitFreeK_other_and_self pf hi (hq3.1.room_after (need := 40) room) hDF
  exact ⟨fun j hj hne => (hOth j hj hne).trans (hLegs1 j hj),
    hSelf.imp_right fun h => h.trans (congrArg Leg.marketId (hLegs1 slotIdx hi))⟩

/-- Across `mode1Rest`: on victim (`pfl`), all other legs `j ≠ slotIdx` are untouched and `slotIdx`
    either becomes `active = 0` or keeps its `marketId`. On taker (`lq`), any active leg for a
    different market `targetMid ≠ mid` is untouched and no earlier leg becomes active for `targetMid`. -/
theorem mode1Rest_victim_and_taker_legs {dex mkt pfl lq : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    {sFee sPost : SvmState} (room : StackRoom sFee (56 + 40 + 320 + 40))
    (hRun : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read sPost (legPtrAt pfl.dataPtr j) = Leg.read sFee (legPtrAt pfl.dataPtr j)) ∧
    ((Leg.read sPost (legPtrAt pfl.dataPtr slotIdx)).active = 0 ∨
      (Leg.read sPost (legPtrAt pfl.dataPtr slotIdx)).marketId =
        (Leg.read sFee (legPtrAt pfl.dataPtr slotIdx)).marketId) ∧
    (∀ tIdx : Nat, tIdx < 8 →
      let Lt := Leg.read sFee (legPtrAt lq.dataPtr (UInt64.ofNat tIdx))
      Lt.active ≠ 0 → Lt.marketId ≠ mid →
        Leg.read sPost (legPtrAt lq.dataPtr (UInt64.ofNat tIdx)) = Lt ∧
        (∀ j : Nat, j < tIdx →
          ((Leg.read sFee (legPtrAt lq.dataPtr (UInt64.ofNat j))).active = 0 ∨
            (Leg.read sFee (legPtrAt lq.dataPtr (UInt64.ofNat j))).marketId ≠ Lt.marketId) →
          ((Leg.read sPost (legPtrAt lq.dataPtr (UInt64.ofNat j))).active = 0 ∨
            (Leg.read sPost (legPtrAt lq.dataPtr (UInt64.ofNat j))).marketId ≠ Lt.marketId))) := by
  unfold mode1Rest at hRun
  obtain ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨liqSlot, s4, hfind, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hs8, hSlotPre, hMid4, hOth4⟩ := findOrAllocLegSlot_other_and_mid tf.pf hfind
  obtain ⟨_, _, _, _, hW4⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW sFee s4 hfind
  obtain ⟨_, hA4, _, _, _, _, hsp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ hfind
  have hR4 : StackRoom s4 (56 + 40 + 320 + 40) := room.of_sp_eq hsp4
  obtain ⟨_, hRun⟩ := bind_require_ok (bind_loadU8_ok hRun)
  obtain ⟨_, s6, hset, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, _, _, _, _, st6, _⟩ :=
    TypedTradeWire3.settleAndRefreshLeg_pres tf.pf hs8 curSlot hA4 (hR4.mono (by omega)) hset
  obtain ⟨_, hMid6, hOth6⟩ := settleAndRefreshLeg_leg_id tf.pf hs8 (hR4.mono (by omega)) hset
  have hR6 : StackRoom s6 (40 + 320 + 40) := st6.room_after (need := 40 + 320 + 40) hR4
  obtain ⟨_, s7, hcr, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, _, c7, _⟩ := rawLeg_effect (side := some side) tf.pf hs8 (hR6.mono (by omega)) hcr
  have st7 : StackStep s6 s7 40 := creditLegRaw_stack tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have hR7 : StackRoom s7 (320 + 40) := st7.room_after (need := 320 + 40) hR6
  obtain ⟨_, s8, hIm, hDF⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hLegs8q := (pfl_read_frame tf.pf hm8 (fun _ _ hx => hx)).2
  have hq48 : MemStackOr sFee s8 (PflFoot dex.dataPtr mkt.dataPtr lq.dataPtr) :=
    ((hW4.trans_same ((o13_settle_cert tf.pf hs8 (hR4.mono (by omega)) hA4 hset).1).1).trans_same
      (creditLegRaw_preserves_inv tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr).2.2.2).trans_same
      (hm8.weaken fun _ hx => hx.elim)
  have hLegs8p := (pfl_read_frame pf hq48 (pflFoot_disj pf tf.disj)).2
  have hR8 : StackRoom s8 40 := st8.room_after (need := 40) hR7
  obtain ⟨hOthP, hSelfP⟩ := debitFreeK_other_and_self pf hi hR8 hDF
  have hFootDF := (debitFree_id_frame_gsum pf hi rawClose curSlot hR8 hDF).2.2.1
  have hLegsPostQ := (pfl_read_frame tf.pf hFootDF (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))).2
  have hCrMid : (Leg.read s7 (legPtrAt lq.dataPtr liqSlot)).marketId = mid := by
    have hF := tf.pf.leg hs8
    have hTailCr : ∀ sA, (Leg.read sA (legPtrAt lq.dataPtr liqSlot)).marketId = mid →
        StackRoom sA 40 →
        (Leg.add_rawBasis (legPtrAt lq.dataPtr liqSlot) rawClose >>= fun _ =>
          syncLegMargins mkt.dataPtr lq.dataPtr liqSlot curSlot) sA = .ok () s7 →
        (Leg.read s7 (legPtrAt lq.dataPtr liqSlot)).marketId = mid := by
      intro sA hMidA hRA hRestA
      obtain ⟨_, sB, hAdd, hSync⟩ := (bind_ok_iff ..).mp hRestA
      obtain ⟨hLb, _, _, _, _⟩ := Leg.read_after_add_rawBasis _ _ _ _ _ hF.vl hAdd
      obtain ⟨_, _, _, _, cS, _, _, _, _⟩ := syncLegMargins_spec tf.pf hs8 curSlot sB s7
        rfl rfl rfl rfl (hRA.of_sp_eq (kAddU64AtErr_sp hAdd)) hSync
      rw [cS.rl, hLb, hMidA]
    unfold creditLegRaw at hcr
    replace hcr := bind_loadU8_ok hcr
    split at hcr
    · obtain ⟨_, sA, h1, hcr⟩ := (bind_ok_iff ..).mp hcr
      obtain ⟨hLa, _⟩ := Leg.read_after_set_side _ _ _ _ hF.vl h1
      replace hcr := bind_loadU64_ok hcr
      obtain ⟨_, sB, h2, hcr⟩ := (bind_ok_iff ..).mp hcr
      obtain ⟨hLb, _⟩ := Leg.read_after_set_entryK _ _ _ _ hF.vl h2
      obtain ⟨_, sC, h3, hcr⟩ := (bind_ok_iff ..).mp hcr
      obtain ⟨_, _, _, _, hMemC⟩ := Market.read_after_add_activeLegs _ _ _ _ _ hF.vm h3
      have hLc := Leg.read_eq_of_memStackOr hF.vl hMemC fun _ hx hw =>
        not_inSpan_of_spansDisjoint hF.ml hx (inFieldSpans_inSpan hF.vm (by decide) hw)
      have hRC : StackRoom sC 40 := StackRoom.of_sp_eq (StackRoom.of_sp_eq (StackRoom.of_sp_eq
        (hR6.mono (by decide)) (storeU8_sp h1)) (storeU64_sp h2)) (kAddU64AtErr_sp h3)
      exact hTailCr sC (by rw [hLc, hLb, hLa, hMid6, hMid4]) hRC hcr
    · exact hTailCr s6 (by rw [hMid6, hMid4]) (hR6.mono (by omega)) hcr
  have hQOther : ∀ j : UInt64, j.toNat < 8 → j ≠ liqSlot →
      Leg.read sPost (legPtrAt lq.dataPtr j) = Leg.read sFee (legPtrAt lq.dataPtr j) := fun j hj hne =>
    (hLegsPostQ j hj).trans ((hLegs8q j hj).trans ((Ctx.other_leg tf.pf hs8 hj hne.symm c7).trans
      ((hOth6 j hj hne).trans (hOth4 j hj hne))))
  have hQSelfMid : (Leg.read sPost (legPtrAt lq.dataPtr liqSlot)).marketId = mid :=
    (congrArg Leg.marketId (hLegsPostQ liqSlot hs8)).trans
      ((congrArg Leg.marketId (hLegs8q liqSlot hs8)).trans hCrMid)
  refine ⟨fun j hj hne => (hOthP j hj hne).trans (hLegs8p j hj),
    hSelfP.imp_right fun h => h.trans (congrArg Leg.marketId (hLegs8p slotIdx hi)),
    fun tIdx ht hActT hMidNe => ?_⟩
  have htu : (UInt64.ofNat tIdx).toNat < 8 := Specs.ofNat_lt8 ht
  have hNeSlot : UInt64.ofNat tIdx ≠ liqSlot := fun hEq => by
    rw [hEq] at hActT hMidNe
    exact hSlotPre.elim hActT hMidNe
  refine ⟨hQOther (UInt64.ofNat tIdx) htu hNeSlot, fun j hj hPreJ => ?_⟩
  have hj8 : j < 8 := Nat.lt_trans hj ht
  have hju : (UInt64.ofNat j).toNat < 8 := Specs.ofNat_lt8 hj8
  by_cases hJSlot : UInt64.ofNat j = liqSlot
  · rw [hJSlot, hQSelfMid]
    exact Or.inr (Ne.symm hMidNe)
  · rw [hQOther (UInt64.ofNat j) hju hJSlot]
    exact hPreJ

end Percolator.Verify.TypedLiqCrossHelpers

#print axioms Percolator.Verify.TypedLiqCrossHelpers.findOrAllocLegSlot_other_and_mid
#print axioms Percolator.Verify.TypedLiqCrossHelpers.debitFreeK_other_and_self
#print axioms Percolator.Verify.TypedLiqCrossHelpers.mode0Phase_other_and_self
#print axioms Percolator.Verify.TypedLiqCrossHelpers.mode1Rest_victim_and_taker_legs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqCrossHelpers."
