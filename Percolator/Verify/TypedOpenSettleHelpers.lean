import Percolator.Verify.TypedOpenEquityKernels

namespace Percolator.Verify.TypedOpenSettleHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenEquityKernels

theorem tailK_equity {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur pp r0 r : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : tailK d m p i cur pp r0 s = .ok r t) :
    r = r0 ∧
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      (Leg.read t (legPtrAt p i)).posPnl.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
        pp.toNat ∧
    (PortfolioHeader.read t p).capital.toNat + (Leg.read t (legPtrAt p i)).lockedMm.toNat +
      (Leg.read t (legPtrAt p i)).posPnl.toNat =
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        pp.toNat ∧
    MktTradeFieldsEq (Market.read t m) (Market.read s m) ∧
    (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
    (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold tailK at h
  bdn ret s1 hWin
  have wo := realizeWinnerPnl_spec f pp ret s s1 c.rd c.rm c.rh c.rl (room.mono (by omega)) hWin
  obtain ⟨_, hRwStep⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  have hStep := hRwStep pp s s1 ret (room.mono (by omega)) hWin
  obtain ⟨hRetEq, hMkt1, hTot1, hLock1, hLeg1, c1⟩ :
      (PortfolioHeader.read s1 p).capital.toNat + ret.toNat =
        (PortfolioHeader.read s p).capital.toNat + pp.toNat ∧
      MktTradeFieldsEq (Market.read s1 m) (Market.read s m) ∧
      (PortfolioHeader.read s1 p).totalLockedMm = (PortfolioHeader.read s p).totalLockedMm ∧
      (Leg.read s1 (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm ∧
      Leg.read s1 (legPtrAt p i) = Leg.read s (legPtrAt p i) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read s1 (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
    rcases wo with ⟨rfl, cw⟩ | ⟨rfl, _, D2, M2, H2, cw, hCap, _, _, _, hf⟩
    · exact ⟨by rw [cw.rh], cw.rm ▸ MktTradeFieldsEq.refl _,
        by rw [cw.rh], by rw [cw.rl], cw.rl, fun j hj ne => Ctx.other_leg pf hi hj ne.symm cw⟩
    · have hTl : H2.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm := by
        rcases hf with ⟨_, _, _, hH⟩ | ⟨_, _, hH⟩
        · rw [hH]
        · rw [hH]
      have hMt : MktTradeFieldsEq M2 (Market.read s m) := by
        rcases hf with ⟨_, _, hM, _⟩ | ⟨_, hM, _⟩
        · rw [hM]
          exact MktTradeFieldsEq.refl _
        · rw [hM]
          exact MktTradeFieldsEq.refl _
      exact ⟨by rw [cw.rh, hCap, UInt64.toNat_zero, Nat.add_zero],
        cw.rm ▸ hMt, cw.rh ▸ hTl, by rw [cw.rl], cw.rl,
        fun j hj ne => Ctx.other_leg pf hi hj ne.symm cw⟩
  obtain ⟨_, s2, hSet, hTail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rSet, wSet⟩ := Leg.read_after_set_posPnl (legPtrAt p i) ret s1 s2 f.vl hSet
  have cSet : Ctx s1 s2 d m p (legPtrAt p i) _ _ _ _ :=
    (Ctx.init : Ctx s1 s1 d m p (legPtrAt p i) _ _ _ _).wL f (by decide) (by decide) rSet wSet
  obtain ⟨_, s3, hSync, hPure⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp hPure
  have hRoom2 : StackRoom s2 40 :=
    StackRoom.of_sp_eq (hStep.room_after room) (storeU64_sp hSet)
  obtain ⟨_, eqL, totEq, pnlEq, hSyncSide, hSyncRaw, _, hMkt3, hOth3⟩ := syncLegMargins_equity pf hi hRoom2 hSync
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [totEq, pnlEq, cSet.rh, cSet.rl, hTot1]
    dsimp only
    omega
  · unfold legEquityState at eqL
    rw [eqL, cSet.rh, cSet.rl, hLock1]
    dsimp only
    omega
  · rw [hMkt3, cSet.rm]
    exact hMkt1
  · rw [hSyncSide, cSet.rl, hLeg1]
  · rw [hSyncRaw, cSet.rl, hLeg1]
  · intro j hj ne
    exact (hOth3 j hj ne).trans ((Ctx.other_leg pf hi hj ne.symm cSet).trans (c1 j hj ne))

theorem finK_equity {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur ks pp r0 r : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : finK d m p i cur ks pp r0 s = .ok r t) :
    r = r0 ∧
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      (Leg.read t (legPtrAt p i)).posPnl.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
        pp.toNat ∧
    (PortfolioHeader.read t p).capital.toNat + (Leg.read t (legPtrAt p i)).lockedMm.toNat +
      (Leg.read t (legPtrAt p i)).posPnl.toNat =
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        pp.toNat ∧
    (Leg.read t (legPtrAt p i)).entryK = ks ∧
    MktTradeFieldsEq (Market.read t m) (Market.read s m) ∧
    (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
    (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  unfold finK at h
  obtain ⟨_, s1, hEk, hTail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rEk, wEk⟩ := Leg.read_after_set_entryK (legPtrAt p i) ks s s1 f.vl hEk
  have c1 : Ctx s s1 d m p (legPtrAt p i) _ _ _ _ :=
    (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).wL f (by decide) (by decide) rEk wEk
  have hRoom1 : StackRoom s1 48 := StackRoom.of_sp_eq room (storeU64_sp hEk)
  obtain ⟨hr, hTot, hLeg, hMkt, hSideT, hRawT, hOth⟩ := tailK_equity pf hi hRoom1 hTail
  have hEkPost : (Leg.read t (legPtrAt p i)).entryK = ks := by
    unfold tailK at hTail
    obtain ⟨ret, sA, hWin, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, hRwStep⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
    have hStep := hRwStep pp s1 sA ret (hRoom1.mono (by omega)) hWin
    have hEkA : (Leg.read sA (legPtrAt p i)).entryK = ks := by
      rcases realizeWinnerPnl_spec f pp ret s1 sA rfl rfl rfl rfl (hRoom1.mono (by omega)) hWin with
        ⟨_, cw⟩ | ⟨_, _, _, _, _, cw, _⟩
      · rw [cw.rl, c1.rl]
      · rw [cw.rl, c1.rl]
    obtain ⟨_, sB, hSet, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨rSet, _⟩ := Leg.read_after_set_posPnl (legPtrAt p i) ret sA sB f.vl hSet
    obtain ⟨_, sC, hSync, hPure⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hPure
    have hSyncEk := (syncLegMargins_equity pf hi
      (StackRoom.of_sp_eq (hStep.room_after hRoom1) (storeU64_sp hSet)) hSync).2.2.2.2.2.2.1
    rw [hSyncEk, rSet]
    exact hEkA
  refine ⟨hr, ?_, ?_, hEkPost, ?_, ?_, ?_, fun j hj ne => (hOth j hj ne).trans (Ctx.other_leg pf hi hj ne.symm c1)⟩
  · rw [hTot, c1.rh]
  · rw [hLeg, c1.rh, c1.rl]
  · rw [c1.rm] at hMkt
    exact hMkt
  · rw [hSideT, c1.rl]
  · rw [hRawT, c1.rl]

theorem firewall_equity_and_mkt {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {pp loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p (legPtrAt p i) pp loss ab s = .ok ret t) :
    ret.2.toNat ≤ loss.toNat ∧
    (ret.2 ≠ 0 → ab = true) ∧
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      ret.1.toNat + (loss.toNat - ret.2.toNat) =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
        pp.toNat ∧
    (PortfolioHeader.read t p).capital.toNat + (Leg.read t (legPtrAt p i)).lockedMm.toNat +
      ret.1.toNat + (loss.toNat - ret.2.toNat) =
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        pp.toNat ∧
    MktTradeFieldsEq (Market.read t m) (Market.read s m) ∧
    (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
    (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  let pb := minU loss pp
  let fd := minU (loss - pb) (PortfolioHeader.read s p).capital
  let ld := minU ((loss - pb) - fd) (Leg.read s (legPtrAt p i)).lockedMm
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < (PortfolioHeader.read s p).capital then loss - pb
    else (PortfolioHeader.read s p).capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < (Leg.read s (legPtrAt p i)).lockedMm then loss - pb - fd
    else (Leg.read s (legPtrAt p i)).lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, hH3, hL3, hTotBound⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨hSf, hAb, D2, M2, c, _, hM2, _, _, _⟩ := writeOff_unified f _ _ ab c hk
  bd
  obtain ⟨D3, M3, c, _, _, hM3, _, _, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h
  subst hRet hSf hM3 hM2 hM1 hH3 hH2 hL3
  have hPb : pb.toNat = min loss.toNat pp.toNat := minU_toNat loss pp
  have hPbLe : pb.toNat ≤ loss.toNat ∧ pb.toNat ≤ pp.toNat := ⟨by omega, by omega⟩
  have hSub1 : (loss - pb).toNat = loss.toNat - pb.toNat := MathAuto.toNat_sub_eq hPbLe.1
  have hFd : fd.toNat = min (loss.toNat - pb.toNat) (PortfolioHeader.read s p).capital.toNat :=
    (minU_toNat _ _).trans (by rw [hSub1])
  have hFdLe : fd.toNat ≤ (loss - pb).toNat ∧ fd.toNat ≤ (PortfolioHeader.read s p).capital.toNat :=
    ⟨by omega, by omega⟩
  have hSub2 : ((loss - pb) - fd).toNat = loss.toNat - pb.toNat - fd.toNat :=
    (MathAuto.toNat_sub_eq hFdLe.1).trans (by rw [hSub1])
  have hLd : ld.toNat = min (loss.toNat - pb.toNat - fd.toNat) (Leg.read s (legPtrAt p i)).lockedMm.toNat :=
    (minU_toNat _ _).trans (by rw [hSub2])
  have hLdLe : ld.toNat ≤ ((loss - pb) - fd).toNat ∧ ld.toNat ≤ (Leg.read s (legPtrAt p i)).lockedMm.toNat :=
    ⟨by omega, by omega⟩
  have hTotLe : ld.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat := by
    by_cases pos : ld > 0
    · exact hTotBound pos
    · rw [u64_eq_zero_of_not_pos pos]
      exact Nat.zero_le _
  have hSfNat : (((loss - pb) - fd) - ld).toNat = loss.toNat - pb.toNat - fd.toNat - ld.toNat := by
    rw [MathAuto.toNat_sub_eq hLdLe.1, hSub2]
  have hPpNat : (pp - pb).toNat = pp.toNat - pb.toNat := MathAuto.toNat_sub_eq hPbLe.2
  have hCapNat : ((PortfolioHeader.read s p).capital - fd).toNat =
      (PortfolioHeader.read s p).capital.toNat - fd.toNat := MathAuto.toNat_sub_eq hFdLe.2
  have hTotNat : ((PortfolioHeader.read s p).totalLockedMm - ld).toNat =
      (PortfolioHeader.read s p).totalLockedMm.toNat - ld.toNat := MathAuto.toNat_sub_eq hTotLe
  have hLockNat : ((Leg.read s (legPtrAt p i)).lockedMm - ld).toNat =
      (Leg.read s (legPtrAt p i)).lockedMm.toNat - ld.toNat := MathAuto.toNat_sub_eq hLdLe.2
  refine ⟨?_, hAb, ?_, ?_, ?_, by rw [c.rl], by rw [c.rl], fun j hj ne => Ctx.other_leg pf hi hj ne.symm c⟩
  · dsimp only
    rw [hSfNat]
    omega
  · rw [c.rh]
    dsimp only
    rw [hCapNat, hTotNat, hPpNat, hSfNat]
    omega
  · rw [c.rh, c.rl]
    dsimp only
    rw [hCapNat, hLockNat, hPpNat, hSfNat]
    omega
  · rw [c.rm]
    exact MktTradeFieldsEq.refl _

theorem sumPosPnl_of_other_eq {s t : SvmState} {p i : Ptr} (hi : i.toNat < 8)
    (other : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    sumPosPnl t p + (Leg.read s (legPtrAt p i)).posPnl.toNat =
      sumPosPnl s p + (Leg.read t (legPtrAt p i)).posPnl.toNat := by
  have h0 := other (UInt64.ofNat 0) (by decide)
  have h1 := other (UInt64.ofNat 1) (by decide)
  have h2 := other (UInt64.ofNat 2) (by decide)
  have h3 := other (UInt64.ofNat 3) (by decide)
  have h4 := other (UInt64.ofNat 4) (by decide)
  have h5 := other (UInt64.ofNat 5) (by decide)
  have h6 := other (UInt64.ofNat 6) (by decide)
  have h7 := other (UInt64.ofNat 7) (by decide)
  unfold sumPosPnl Specs.legSum
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero]
  have hiCases : i = UInt64.ofNat 0 ∨ i = UInt64.ofNat 1 ∨ i = UInt64.ofNat 2 ∨ i = UInt64.ofNat 3 ∨
      i = UInt64.ofNat 4 ∨ i = UInt64.ofNat 5 ∨ i = UInt64.ofNat 6 ∨ i = UInt64.ofNat 7 := by
    have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
        i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h
    all_goals first
      | exact Or.inl (UInt64.toNat_inj.mp h)
      | exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
      | exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
  rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try rw [h0 (by decide)]
    try rw [h1 (by decide)]
    try rw [h2 (by decide)]
    try rw [h3 (by decide)]
    try rw [h4 (by decide)]
    try rw [h5 (by decide)]
    try rw [h6 (by decide)]
    try rw [h7 (by decide)]
    omega

#print axioms tailK_equity
#print axioms finK_equity
#print axioms firewall_equity_and_mkt
#print axioms sumPosPnl_of_other_eq
end Percolator.Verify.TypedOpenSettleHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenSettleHelpers."
