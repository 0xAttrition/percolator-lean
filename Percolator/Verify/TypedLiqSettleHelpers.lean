/-
  Sub-kernel post-state helpers for `settleAndRefreshLeg` (Issue #137):
  `winner_mfe_cap`, `SettleOut`, `tail_effect`, `fin_effect`, and `firewall_mfe`.
-/
import Percolator.Verify.TypedLiqPartialBase
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPartialBase

namespace Percolator.Verify.TypedLiqSettleHelpers

theorem winner_mfe_cap {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} {pos ret : UInt64} {s t : SvmState}
    (wo : WinnerOut s t d m p lp D M H L pos ret) :
    MarginFieldsEq M (Market.read t m) ∧
    (PortfolioHeader.read t p).capital.toNat + ret.toNat = H.capital.toNat + pos.toNat ∧
    (PortfolioHeader.read t p).totalLockedMm = H.totalLockedMm ∧
    Leg.read t lp = L ∧ (pos = 0 → ret = 0) := by
  rcases wo with ⟨rfl, c⟩ | ⟨rfl, _, D', M', H', c, hcap, _, _, _, hM⟩
  · exact ⟨c.rm.symm ▸ MarginFieldsEq.refl M, by rw [c.rh], congrArg PortfolioHeader.totalLockedMm c.rh,
      c.rl, id⟩
  · have hMfe : MarginFieldsEq M (Market.read t m) := by
      rcases hM with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
      all_goals
        rw [c.rm]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hTlm : (PortfolioHeader.read t p).totalLockedMm = H.totalLockedMm := by
      rcases hM with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      all_goals rw [c.rh]
    exact ⟨hMfe, by rw [c.rh, hcap, UInt64.toNat_zero, Nat.add_zero], hTlm, c.rl, fun _ => rfl⟩

/-- Combined post-state of `settleAndRefreshLeg`'s tail (`realizeWinnerPnl` + `posPnl` + `syncLegMargins`). -/
structure SettleOut (m p i : Ptr) (s t : SvmState) (k pp r0 sf : UInt64) : Prop where
  retEq   : sf = r0
  mfe     : MarginFieldsEq (Market.read s m) (Market.read t m)
  sideEq  : (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side
  rawEq   : (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis
  midEq   : (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId
  ekEq    : (Leg.read t (legPtrAt p i)).entryK = k
  mmEq    : (Leg.read t (legPtrAt p i)).cachedMm.toNat =
    newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m) (Market.read s m).mmBps
  totEq   : (PortfolioHeader.read t p).capital.toNat +
      (PortfolioHeader.read t p).totalLockedMm.toNat +
      (Leg.read t (legPtrAt p i)).posPnl.toNat =
    (PortfolioHeader.read s p).capital.toNat +
      (PortfolioHeader.read s p).totalLockedMm.toNat + pp.toNat
  legEq   : (PortfolioHeader.read t p).capital.toNat +
      (Leg.read t (legPtrAt p i)).lockedMm.toNat +
      (Leg.read t (legPtrAt p i)).posPnl.toNat =
    (PortfolioHeader.read s p).capital.toNat +
      (Leg.read s (legPtrAt p i)).lockedMm.toNat + pp.toNat
  zeroPnl : pp = 0 → (Leg.read t (legPtrAt p i)).posPnl = 0

theorem tail_effect {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {cur pp r0 sf : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : (do
      let pnl ← realizeWinnerPnl d m p pp
      storeU64 (legPtrAt p i) Leg.posPnlOff pnl
      syncLegMargins m p i cur
      pure r0) s = .ok sf t) :
    SettleOut m p i s t (Leg.read s (legPtrAt p i)).entryK pp r0 sf := by
  have f := pf.leg hi
  obtain ⟨pnl, s1, hRwp, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hSt, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s3, hSync, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h3
  have wo := realizeWinnerPnl_spec f pp pnl s s1 rfl rfl rfl rfl (room.mono (by decide)) hRwp
  obtain ⟨hMfe1, hCap1, hTlm1, hL1, hZero1⟩ := winner_mfe_cap wo
  have hStep1 := TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp
    (room.mono (by decide)) hRwp
  obtain ⟨hL2, hMem2⟩ := Leg.read_after_set_posPnl (legPtrAt p i) pnl s1 s2 f.vl hSt
  have hM2 : Market.read s2 m = Market.read s1 m :=
    Market.read_eq_of_memStackOr f.vm hMem2 fun _ hx hw =>
      not_inSpan_of_spansDisjoint f.ml (inFieldSpans_inSpan f.vl (by decide) hw) hx
  have hH2 : PortfolioHeader.read s2 p = PortfolioHeader.read s1 p :=
    PortfolioHeader.read_eq_of_memStackOr f.vp hMem2 fun _ hx hw =>
      not_inSpan_of_spansDisjoint f.pl (inFieldSpans_inSpan f.vl (by decide) hw) hx
  have hRoom2 : StackRoom s2 40 :=
    StackRoom.of_sp_eq (StackStep.room_after room hStep1) (storeU64_sp hSt)
  obtain ⟨newMm, _, hNewMm, _, ctx, hLock, _, _, _⟩ :=
    syncLegMargins_spec pf hi cur s2 t rfl rfl rfl rfl hRoom2 hSync
  have hMfe : MarginFieldsEq (Market.read s m) (Market.read t m) :=
    hMfe1.trans ((hM2.symm.trans ctx.rm.symm) ▸ MarginFieldsEq.refl _)
  have hSide2 : (Leg.read s2 (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side := by
    rw [hL2, hL1]
  have hRaw2 : (Leg.read s2 (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis := by
    rw [hL2, hL1]
  have hMid2 : (Leg.read s2 (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId := by
    rw [hL2, hL1]
  have hEk2 : (Leg.read s2 (legPtrAt p i)).entryK = (Leg.read s (legPtrAt p i)).entryK := by
    rw [hL2, hL1]
  have hMmEq : newMarginNat (Leg.read s2 (legPtrAt p i)) (Market.read s2 m) (Market.read s2 m).mmBps =
      newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m) (Market.read s m).mmBps := by
    rw [hM2, hMfe1.newMarginNat_eq]
    unfold newMarginNat effNat
    rw [hSide2, hRaw2]
  have hSumTot : (PortfolioHeader.read t p).capital.toNat +
      (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s2 p).capital.toNat +
      (PortfolioHeader.read s2 p).totalLockedMm.toNat := by
    rw [ctx.rh]
    exact hLock.1
  have hSumLeg : (PortfolioHeader.read t p).capital.toNat +
      (Leg.read t (legPtrAt p i)).lockedMm.toNat =
      (PortfolioHeader.read s2 p).capital.toNat + (Leg.read s2 (legPtrAt p i)).lockedMm.toNat := by
    rw [ctx.rh, ctx.rl]
    dsimp only
    have := hLock.1
    have := hLock.2
    omega
  refine ⟨hRet, hMfe, by rw [ctx.rl, hSide2], by rw [ctx.rl, hRaw2], by rw [ctx.rl, hMid2],
    by rw [ctx.rl, hEk2], by rw [ctx.rl, hNewMm, hMmEq], ?_, ?_, fun h0 => ?_⟩
  · have hP3 : (Leg.read t (legPtrAt p i)).posPnl = pnl := by rw [ctx.rl, hL2]
    rw [hP3, hSumTot, hH2, hTlm1]
    omega
  · have hP3 : (Leg.read t (legPtrAt p i)).posPnl = pnl := by rw [ctx.rl, hL2]
    have hLk2 : (Leg.read s2 (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm := by
      rw [hL2, hL1]
    rw [hP3, hSumLeg, hH2, hLk2]
    omega
  · rw [ctx.rl, hL2]
    exact hZero1 h0

theorem fin_effect {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {cur k pp r0 sf : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : (do
      Leg.set_entryK (legPtrAt p i) k
      let pnl ← realizeWinnerPnl d m p pp
      storeU64 (legPtrAt p i) Leg.posPnlOff pnl
      syncLegMargins m p i cur
      pure r0) s = .ok sf t) :
    SettleOut m p i s t k pp r0 sf := by
  have f := pf.leg hi
  obtain ⟨_, s1, hEk, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hL1, hMem1⟩ := Leg.read_after_set_entryK (legPtrAt p i) k s s1 f.vl hEk
  have hM1 : Market.read s1 m = Market.read s m :=
    Market.read_eq_of_memStackOr f.vm hMem1 fun _ hx hw =>
      not_inSpan_of_spansDisjoint f.ml (inFieldSpans_inSpan f.vl (by decide) hw) hx
  have hH1 : PortfolioHeader.read s1 p = PortfolioHeader.read s p :=
    PortfolioHeader.read_eq_of_memStackOr f.vp hMem1 fun _ hx hw =>
      not_inSpan_of_spansDisjoint f.pl (inFieldSpans_inSpan f.vl (by decide) hw) hx
  have hT := tail_effect pf hi (StackRoom.of_sp_eq room (storeU64_sp hEk)) hRest
  refine ⟨hT.retEq, hM1 ▸ hT.mfe, by rw [hT.sideEq, hL1], by rw [hT.rawEq, hL1],
    by rw [hT.midEq, hL1], by rw [hT.ekEq, hL1], ?_, by rw [hT.totEq, hH1],
    by rw [hT.legEq, hH1, hL1], hT.zeroPnl⟩
  rw [hT.mmEq, hM1, hL1]
  rfl

theorem firewall_mfe {d m p lp : Ptr} (f : Frame d m p lp) {posPnl loss : UInt64}
    {ab : Bool} {s t : SvmState} {ret : UInt64 × UInt64}
    (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret t) :
    MarginFieldsEq (Market.read s m) (Market.read t m) ∧
    (Leg.read t lp).side = (Leg.read s lp).side ∧
    (Leg.read t lp).rawBasis = (Leg.read s lp).rawBasis ∧
    (Leg.read t lp).marketId = (Leg.read s lp).marketId ∧
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      ret.1.toNat ≤
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
      posPnl.toNat ∧ (posPnl = 0 → ret.1 = 0) := by
  let pb := minU loss posPnl
  let fd := minU (loss - pb) (PortfolioHeader.read s p).capital
  let ld := minU (loss - pb - fd) (Leg.read s lp).lockedMm
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < posPnl then loss else posPnl) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < (PortfolioHeader.read s p).capital then loss - pb
    else (PortfolioHeader.read s p).capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < (Leg.read s lp).lockedMm then loss - pb - fd
    else (Leg.read s lp).lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, hH3, hL3, lockBound⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨_, _, D2, M2, c, _, hM2, _, _, _⟩ := writeOff_unified f _ _ ab c hk
  bd
  obtain ⟨D3, M3, c, _, _, hM3, _, _, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h
  have hMfe : MarginFieldsEq (Market.read s m) (Market.read t m) := by
    rw [c.rm, hM3, hM2, hM1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPb : pb.toNat = min loss.toNat posPnl.toNat := minU_toNat loss posPnl
  have hFd : fd.toNat = min (loss - pb).toNat (PortfolioHeader.read s p).capital.toNat :=
    minU_toNat _ _
  have hTlmLe : ld.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat := by
    by_cases pos : ld > 0
    · simpa only [hH2] using lockBound pos
    · rw [u64_eq_zero_of_not_pos pos]
      exact Nat.zero_le _
  have hCapLe : (PortfolioHeader.read t p).capital.toNat +
      (PortfolioHeader.read t p).totalLockedMm.toNat ≤
      (PortfolioHeader.read s p).capital.toNat +
      (PortfolioHeader.read s p).totalLockedMm.toNat := by
    rw [c.rh, hH3, hH2]
    dsimp only
    rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq hTlmLe]
    omega
  have hPnlLe : ret.1.toNat ≤ posPnl.toNat := by
    have h1 : ret.1 = posPnl - pb := congrArg Prod.fst hRet
    rw [h1, MathAuto.toNat_sub_eq (by omega)]
    omega
  refine ⟨hMfe, by rw [c.rl, hL3], by rw [c.rl, hL3], by rw [c.rl, hL3], by omega, fun h0 => ?_⟩
  have h1 : ret.1 = posPnl - pb := congrArg Prod.fst hRet
  have hpb0 : pb = 0 := by
    have : pb.toNat = 0 := by
      rw [h0, UInt64.toNat_zero] at hPb
      omega
    exact UInt64.toNat_inj.mp this
  rw [h1, h0, hpb0, UInt64.sub_zero]

end Percolator.Verify.TypedLiqSettleHelpers

#print axioms Percolator.Verify.TypedLiqSettleHelpers.tail_effect
#print axioms Percolator.Verify.TypedLiqSettleHelpers.fin_effect
#print axioms Percolator.Verify.TypedLiqSettleHelpers.firewall_mfe
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSettleHelpers."
