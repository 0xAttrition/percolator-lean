import Percolator.Verify.TypedOpenStepSpread
import Percolator.Verify.TypedCoreMarketIdKernels

namespace Percolator.Verify.TypedOpenStepTradeFields
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread

private theorem tailK_legMid {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur pp r0 r : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : tailK d m p i cur pp r0 s = .ok r t) :
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId := by
  have f := pf.leg hi
  unfold tailK at h
  obtain ⟨ret, sA, hWin, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hRwStep⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  have hStep := hRwStep pp s sA ret (room.mono (by omega)) hWin
  have hMidA : (Leg.read sA (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId := by
    rcases realizeWinnerPnl_spec f pp ret s sA rfl rfl rfl rfl (room.mono (by omega)) hWin with
      ⟨_, cw⟩ | ⟨_, _, _, _, _, cw, _⟩
    · rw [cw.rl]
    · rw [cw.rl]
  obtain ⟨_, sB, hSet, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rSet, _⟩ := Leg.read_after_set_posPnl (legPtrAt p i) ret sA sB f.vl hSet
  obtain ⟨_, sC, hSync, hPure⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp hPure
  subst hEq
  obtain ⟨_, _, _, _, cSync, _⟩ := syncLegMargins_spec pf hi cur sB t rfl rfl rfl rfl
    (StackRoom.of_sp_eq (hStep.room_after room) (storeU64_sp hSet)) hSync
  rw [cSync.rl, rSet]
  exact hMidA

private theorem finK_legMid {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur ks pp r0 r : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : finK d m p i cur ks pp r0 s = .ok r t) :
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId := by
  have f := pf.leg hi
  unfold finK at h
  obtain ⟨_, s1, hEk, hTail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rEk, _⟩ := Leg.read_after_set_entryK (legPtrAt p i) ks s s1 f.vl hEk
  have hMid1 := tailK_legMid pf hi (StackRoom.of_sp_eq room (storeU64_sp hEk)) hTail
  rw [hMid1, rEk]

private theorem firewall_legMid {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {pp loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p (legPtrAt p i) pp loss ab s = .ok ret t) :
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId := by
  have f := pf.leg hi
  let pb := minU loss pp
  let fd := minU (loss - pb) (PortfolioHeader.read s p).capital
  let ld := minU ((loss - pb) - fd) (Leg.read s (legPtrAt p i)).lockedMm
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = pb from rfl] at h
  bd
  obtain ⟨M1, c, _, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < (PortfolioHeader.read s p).capital then loss - pb
    else (PortfolioHeader.read s p).capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, _⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < (Leg.read s (legPtrAt p i)).lockedMm then loss - pb - fd
    else (Leg.read s (legPtrAt p i)).lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, _, hL3, _⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨_, _, _, _, c, _, _, _, _, _⟩ := writeOff_unified f _ _ ab c hk
  bd
  obtain ⟨_, _, c, _, _, _, _, _, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp h
  subst hEq
  rw [c.rl, hL3]

theorem settleAndRefreshLeg_mktId_legId {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur : UInt64} {ab : Bool} {rr : UInt64} {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId := by
  refine ⟨((TypedCoreMarketIdKernels.settleAndRefreshLeg_idk pf hi cur ab).run (fun _ => room) h).2, ?_⟩
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hOpen : ((Leg.read s (legPtrAt p i)).side != SIDE_FLAT &&
      decide ((Leg.read s (legPtrAt p i)).rawBasis > 0)) = true
  · simp only [hOpen, ↓reduceIte] at h
    ctx_peel h
    generalize s.readU64 (m + if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true
      then Market.kLongOff else Market.kShortOff) = kS at h
    by_cases hGain : kS > (Leg.read s (legPtrAt p i)).entryK
    · simp only [hGain, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨_, hStep⟩ := mulDiv64Sat_spec hdPos (room.mono (by omega)) hk1
      have c := c.stackOnly f hStep.2.1
      bdn pn sB hk2
      obtain ⟨_, hSpB, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have hMid := finK_legMid pf hi (StackRoom.of_sp_eq (hStep.1.room_after room) hSpB) h
      rw [hMid, c.rl]
    · simp only [hGain, ↓reduceIte] at h
      by_cases hLoss : (Leg.read s (legPtrAt p i)).entryK > kS
      · simp only [hLoss, ↓reduceIte] at h
        bdn loss sA hk1
        obtain ⟨_, hStep⟩ := mulDiv64CeilSat_spec hdPos (room.mono (by omega)) hk1
        have c := c.stackOnly f hStep.2.1
        bdn x sB hk2
        have hFwMid := firewall_legMid pf hi hk2
        obtain ⟨hSfSp, _⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
        have hRoomB : StackRoom sB 48 := StackRoom.of_sp_eq (hStep.1.room_after room) (hSfSp _ _ _ _ _ hk2)
        by_cases hPos : x.snd > 0
        · simp only [hPos, ↓reduceIte] at h
          unfold Market.get_status Market.get_buffer at h
          replace h := SvmPeel.bind_loadU8_ok h
          replace h := SvmPeel.bind_loadU64_ok h
          split at h
          · obtain ⟨_, sC, hSt, hFin⟩ := (bind_ok_iff ..).mp h
            obtain ⟨rSt, wSt⟩ := Market.read_after_set_status m STATUS_WINDDOWN sB sC f.vm hSt
            have cSt : Ctx sB sC d m p (legPtrAt p i) _ _ _ _ :=
              (Ctx.init : Ctx sB sB d m p (legPtrAt p i) _ _ _ _).wM f (by decide) (by decide) rSt wSt
            have hMid := finK_legMid pf hi (StackRoom.of_sp_eq hRoomB (storeU8_sp hSt)) hFin
            rw [hMid, cSt.rl, hFwMid, c.rl]
          · have hMid := finK_legMid pf hi hRoomB h
            rw [hMid, hFwMid, c.rl]
        · simp only [hPos, ↓reduceIte] at h
          have hMid := finK_legMid pf hi hRoomB h
          rw [hMid, hFwMid, c.rl]
      · simp only [hLoss, ↓reduceIte] at h
        exact finK_legMid pf hi (room.mono (by omega)) h
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at h
    exact tailK_legMid pf hi (room.mono (by omega)) h

theorem creditLegRaw_mktId_legId {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {side : UInt8} {rawAdd curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : creditLegRaw m p i side rawAdd curSlot s = .ok () t) :
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold creditLegRaw at h
  ctx_peel h
  by_cases hFlat : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT
  · simp only [hFlat, beq_self_eq_true, ↓reduceIte] at h
    setL Leg.read_after_set_side
    have hSp1 := storeU8_sp hk
    ctx_peel h
    obtain ⟨_, _, _, _, cSync, _⟩ := syncLegMargins_spec pf hi curSlot _ t rfl rfl rfl rfl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.add_rawBasis, Leg.set_entryK, Market.add_activeLegs] at *
        grind only [→ storeU64_sp, → addU64AtErr_sp])) h
    exact ⟨by rw [cSync.rm, c.rm], by rw [cSync.rl, c.rl]⟩
  · have hNf : ((Leg.read s (legPtrAt p i)).side == SIDE_FLAT) = false := beq_false_of_ne hFlat
    simp only [hNf, Bool.false_eq_true, ↓reduceIte] at h
    ctx_peel h
    obtain ⟨_, _, _, _, cSync, _⟩ := syncLegMargins_spec pf hi curSlot _ t rfl rfl rfl rfl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.add_rawBasis] at *
        grind only [→ addU64AtErr_sp])) h
    exact ⟨by rw [cSync.rm, c.rm], by rw [cSync.rl, c.rl]⟩

theorem debitLegRaw_fields {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {rawSub curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : debitLegRaw m p i rawSub curSlot s = .ok () t) :
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId ∧
    (Leg.read t (legPtrAt p i)).entryK = (Leg.read s (legPtrAt p i)).entryK ∧
    ((Leg.read t (legPtrAt p i)).rawBasis = 0 → (Leg.read t (legPtrAt p i)).side = SIDE_FLAT) ∧
    ((Leg.read t (legPtrAt p i)).rawBasis ≠ 0 →
      (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold debitLegRaw at h
  ctx_peel h
  by_cases hz : ((Leg.read s (legPtrAt p i)).rawBasis - rawSub == 0) = true
  · rw [ite_eq_left hz] at h
    ctx_peel h
    obtain ⟨_, _, _, _, cSync, _⟩ := syncLegMargins_spec pf hi curSlot _ t rfl rfl rfl rfl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
        grind only [→ storeU8_sp, → storeU64_sp, → subU64At_sp])) h
    have hR0 : (Leg.read s (legPtrAt p i)).rawBasis - rawSub = 0 := beq_iff_eq.mp hz
    refine ⟨by rw [cSync.rm, c.rm], by rw [cSync.rl, c.rl], by rw [cSync.rl, c.rl],
      fun _ => by rw [cSync.rl, c.rl], fun hne => absurd (by
        rw [cSync.rl, c.rl]
        exact hR0) hne⟩
  · rw [ite_eq_right hz] at h
    obtain ⟨_, _, _, _, cSync, _⟩ := syncLegMargins_spec pf hi curSlot _ t rfl rfl rfl rfl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis] at *
        grind only [→ storeU64_sp])) h
    have hRnz : (Leg.read s (legPtrAt p i)).rawBasis - rawSub ≠ 0 := fun e => hz (beq_iff_eq.mpr e)
    refine ⟨by rw [cSync.rm, c.rm], by rw [cSync.rl, c.rl], by rw [cSync.rl, c.rl],
      fun h0 => absurd (by
        rw [cSync.rl, c.rl] at h0
        exact h0) hRnz,
      fun _ => by rw [cSync.rl, c.rl]⟩

theorem findOrAllocLegSlot_marketId {d m p key mid i : Ptr} (pf : PFrame d m p)
    {s t : SvmState} (h : findOrAllocLegSlot p key mid s = .ok i t) :
    (Leg.read t (legPtrAt p i)).marketId = mid ∧
    ((Leg.read s (legPtrAt p i)).active ≠ 0 →
      t = s ∧ (Leg.read s (legPtrAt p i)).marketId = mid) := by
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, hRes⟩ := findLegLoop_spec _ _ _ _ _ _ scan
  subst scanned
  by_cases hlt : found < MAX_LEGS
  · simp only [hlt, ↓reduceIte] at rest
    svm_peel_body rest
    subst i t
    have hMid : (Leg.read s (legPtrAt p found)).marketId = mid := by
      rcases hRes with ⟨_, _, hM, _⟩ | ⟨hEq, _⟩
      · exact hM.2
      · exact absurd (hEq ▸ hlt) (by decide)
    exact ⟨hMid, fun _ => ⟨rfl, hMid⟩⟩
  · simp only [hlt, ↓reduceIte] at rest
    obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨_, _, unused⟩ := findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    subst scanned
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have vl := (pf.leg hi).vl
    svm_symexec tail
    subst i
    have hMid : (Leg.read t (legPtrAt p empty)).marketId = mid := by svm_pres_close
    exact ⟨hMid, fun hAct => absurd (unused hi) hAct⟩

#print axioms settleAndRefreshLeg_mktId_legId
#print axioms creditLegRaw_mktId_legId
#print axioms debitLegRaw_fields
#print axioms findOrAllocLegSlot_marketId
end Percolator.Verify.TypedOpenStepTradeFields

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeFields."
