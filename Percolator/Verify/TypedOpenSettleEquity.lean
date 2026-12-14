import Percolator.Verify.TypedOpenSettleHelpers

namespace Percolator.Verify.TypedOpenSettleEquity
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleHelpers

private theorem satAddGain_add_pos_lt (a pp tp : UInt64) :
    pp.toNat + (satAddGain a pp tp).toNat < 2 ^ 64 := by
  have hpp := pp.toNat_lt
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hsub : (0xFFFFFFFFFFFFFFFF - pp).toNat = 2 ^ 64 - 1 - pp.toNat := by
    rw [MathAuto.toNat_sub_eq (by omega : pp.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat), hmax]
  unfold satAddGain
  dsimp only
  by_cases h1 : (0xFFFFFFFFFFFFFFFF : UInt64) - pp < (0xFFFFFFFFFFFFFFFF : UInt64) - tp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a < (0xFFFFFFFFFFFFFFFF : UInt64) - pp
    · simp only [h2, ↓reduceIte]
      have h2n := UInt64.lt_iff_toNat_lt.mp h2
      omega
    · simp only [h2, ↓reduceIte]
      omega
  · simp only [h1, ↓reduceIte]
    have h1n : ((0xFFFFFFFFFFFFFFFF : UInt64) - tp).toNat ≤ ((0xFFFFFFFFFFFFFFFF : UInt64) - pp).toNat :=
      Nat.le_of_not_lt fun hlt => h1 (UInt64.lt_iff_toNat_lt.mpr hlt)
    by_cases h2 : a < (0xFFFFFFFFFFFFFFFF : UInt64) - tp
    · simp only [h2, ↓reduceIte]
      have h2n := UInt64.lt_iff_toNat_lt.mp h2
      omega
    · simp only [h2, ↓reduceIte]
      omega

/-- Exact value-level mark settlement theorem for `settleAndRefreshLeg` on BOTH portfolio equity
`capital + totalLockedMm + sumPosPnl` and leg equity `capital + leg.lockedMm + leg.posPnl`. -/
theorem settleAndRefreshLeg_equity {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur : UInt64} {ab : Bool} {rr : UInt64} {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p i)) rr
      (portfolioEquityState s p) (portfolioEquityState t p) ∧
    MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p i)) rr
      (legEquityState s p i) (legEquityState t p i) ∧
    (rr ≠ 0 → ab = true) ∧
    ((Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT → (Leg.read s (legPtrAt p i)).rawBasis ≠ 0 →
      (Leg.read t (legPtrAt p i)).entryK =
        if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong
        else (Market.read s m).kShort) ∧
    MktTradeFieldsEq (Market.read t m) (Market.read s m) ∧
    (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
    (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hOpen : ((Leg.read s (legPtrAt p i)).side != SIDE_FLAT &&
      decide ((Leg.read s (legPtrAt p i)).rawBasis > 0)) = true
  · simp only [hOpen, ↓reduceIte] at h
    have hAct : ¬ ((Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨
        (Leg.read s (legPtrAt p i)).rawBasis = 0) := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.pos_iff_ne_zero] at hOpen
      exact fun bad => bad.elim hOpen.1 hOpen.2
    ctx_peel h
    have hKsEq : s.readU64 (m + if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true
        then Market.kLongOff else Market.kShortOff) =
        if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong
        else (Market.read s m).kShort := by
      by_cases hl : (Leg.read s (legPtrAt p i)).side = SIDE_LONG
      · simp only [hl, beq_self_eq_true, ↓reduceIte]
        rfl
      · simp only [hl, beq_iff_eq, ↓reduceIte]
        rfl
    generalize hKsDef : s.readU64 (m + if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true
      then Market.kLongOff else Market.kShortOff) = kS at h hKsEq
    clear hKsDef
    by_cases hGain : kS > (Leg.read s (legPtrAt p i)).entryK
    · simp only [hGain, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨hRg, hStep⟩ := mulDiv64Sat_spec hdPos (room.mono (by omega)) hk1
      have c := c.stackOnly f hStep.2.1
      bdn pn sB hk2
      obtain ⟨hPn, hSpB, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      obtain ⟨rfl, hTot, hLeg, hEk, hMkt, hSideT, hRawT, hOth⟩ := finK_equity pf hi
        (StackRoom.of_sp_eq (hStep.1.room_after room) hSpB) h
      have hAllOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
          Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
        fun j hj ne => (hOth j hj ne).trans (Ctx.other_leg pf hi hj ne.symm c)
      have hSum := sumPosPnl_of_other_eq hi hAllOth
      have hGainLt := UInt64.lt_iff_toNat_lt.mp hGain
      have hSatBound := (satAddGain_toNat rg (Leg.read s (legPtrAt p i)).posPnl (Market.read s m).totalPosPnl).2
      have hGainBound : (satAddGain rg (Leg.read s (legPtrAt p i)).posPnl (Market.read s m).totalPosPnl).toNat ≤
          (Leg.read s (legPtrAt p i)).rawBasis.toNat * (kS.toNat - (Leg.read s (legPtrAt p i)).entryK.toNat) /
            (POS_SCALE * K_SCALE).toNat := by
        have hSub := MathAuto.toNat_sub_eq (Nat.le_of_lt hGainLt)
        rw [hSub] at hRg
        omega
      have hPnAdd : pn.toNat = (Leg.read s (legPtrAt p i)).posPnl.toNat +
          (satAddGain rg (Leg.read s (legPtrAt p i)).posPnl (Market.read s m).totalPosPnl).toNat := by
        rw [hPn]
        exact MathAuto.toNat_add_eq (satAddGain_add_pos_lt rg _ _)
      have hMktB : MktTradeFieldsEq (Market.read sB m) (Market.read s m) := by
        rw [c.rm]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hMktEq : MktTradeFieldsEq (Market.read t m) (Market.read s m) := hMkt.trans hMktB
      refine ⟨?_, ?_, fun hne => (hne rfl).elim, fun _ _ => hEk.trans hKsEq, hMktEq,
        hSideT.trans (congrArg Leg.side c.rl), hRawT.trans (congrArg Leg.rawBasis c.rl), hAllOth⟩
      · unfold MarkSettleEquityRule
        dsimp only
        rw [← hKsEq, ite_eq_right hAct, ite_eq_left hGain]
        refine ⟨(satAddGain rg (Leg.read s (legPtrAt p i)).posPnl (Market.read s m).totalPosPnl).toNat, ?_, hGainBound⟩
        unfold portfolioEquityState
        rw [c.rh] at hTot
        omega
      · unfold MarkSettleEquityRule
        dsimp only
        rw [← hKsEq, ite_eq_right hAct, ite_eq_left hGain]
        refine ⟨(satAddGain rg (Leg.read s (legPtrAt p i)).posPnl (Market.read s m).totalPosPnl).toNat, ?_, hGainBound⟩
        unfold legEquityState
        rw [c.rh, c.rl] at hLeg
        omega
    · simp only [hGain, ↓reduceIte] at h
      by_cases hLoss : (Leg.read s (legPtrAt p i)).entryK > kS
      · simp only [hLoss, ↓reduceIte] at h
        bdn loss sA hk1
        obtain ⟨hLossEq, hStep⟩ := mulDiv64CeilSat_spec hdPos (room.mono (by omega)) hk1
        have c := c.stackOnly f hStep.2.1
        bdn x sB hk2
        obtain ⟨hSfLe, hAb, hFwTot, hFwLeg, hFwMkt, hFwSide, hFwRaw, hFwOth⟩ := firewall_equity_and_mkt pf hi hk2
        obtain ⟨hSfSp, _⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
        have hRoomB : StackRoom sB 48 := StackRoom.of_sp_eq (hStep.1.room_after room) (hSfSp _ _ _ _ _ hk2)
        have hFinish : ∀ {sC : SvmState},
            PortfolioHeader.read sC p = PortfolioHeader.read sB p →
            Leg.read sC (legPtrAt p i) = Leg.read sB (legPtrAt p i) →
            MktTradeFieldsEq (Market.read sC m) (Market.read sB m) →
            (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read sC (legPtrAt p j) = Leg.read sB (legPtrAt p j)) →
            StackRoom sC 48 → finK d m p i cur kS x.1 x.2 sC = .ok rr t →
            MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p i)) rr
              (portfolioEquityState s p) (portfolioEquityState t p) ∧
            MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p i)) rr
              (legEquityState s p i) (legEquityState t p i) ∧
            (rr ≠ 0 → ab = true) ∧
            ((Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT → (Leg.read s (legPtrAt p i)).rawBasis ≠ 0 →
              (Leg.read t (legPtrAt p i)).entryK =
                if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong
                else (Market.read s m).kShort) ∧
            MktTradeFieldsEq (Market.read t m) (Market.read s m) ∧
            (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
            (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis ∧
            (∀ j : UInt64, j.toNat < 8 → j ≠ i →
              Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
          intro sC hHC hLC hMC hOC hRmC hFin
          obtain ⟨rfl, hTot, hLeg, hEk, hMkt, hSideT, hRawT, hOth⟩ := finK_equity pf hi hRmC hFin
          have hAllOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
              Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
            fun j hj ne => (hOth j hj ne).trans
              ((hOC j hj ne).trans ((hFwOth j hj ne).trans (Ctx.other_leg pf hi hj ne.symm c)))
          have hSum := sumPosPnl_of_other_eq hi hAllOth
          have hLossLt := UInt64.lt_iff_toNat_lt.mp hLoss
          have hSub := MathAuto.toNat_sub_eq (Nat.le_of_lt hLossLt)
          rw [hSub, Nat.min_comm] at hLossEq
          rw [c.rh] at hFwTot hFwLeg
          rw [c.rl] at hFwLeg hFwSide hFwRaw
          rw [hHC] at hTot hLeg
          rw [hLC] at hLeg hSideT hRawT
          have hMktAll : MktTradeFieldsEq (Market.read t m) (Market.read s m) :=
            hMkt.trans (hMC.trans (hFwMkt.trans (c.rm ▸ MktTradeFieldsEq.refl _)))
          refine ⟨?_, ?_, hAb, fun _ _ => hEk.trans hKsEq, hMktAll, hSideT.trans hFwSide, hRawT.trans hFwRaw, hAllOth⟩
          · unfold MarkSettleEquityRule
            dsimp only
            rw [← hKsEq, ite_eq_right hAct, ite_eq_right hGain, ite_eq_left hLoss, ← hLossEq]
            unfold portfolioEquityState
            exact ⟨hSfLe, by omega⟩
          · unfold MarkSettleEquityRule
            dsimp only
            rw [← hKsEq, ite_eq_right hAct, ite_eq_right hGain, ite_eq_left hLoss, ← hLossEq]
            unfold legEquityState
            exact ⟨hSfLe, by omega⟩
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
            exact hFinish cSt.rh cSt.rl (cSt.rm ▸ MktTradeFieldsEq.refl _)
              (fun j hj ne => Ctx.other_leg pf hi hj ne.symm cSt)
              (StackRoom.of_sp_eq hRoomB (storeU8_sp hSt)) hFin
          · exact hFinish rfl rfl (MktTradeFieldsEq.refl _) (fun _ _ _ => rfl) hRoomB h
        · simp only [hPos, ↓reduceIte] at h
          exact hFinish rfl rfl (MktTradeFieldsEq.refl _) (fun _ _ _ => rfl) hRoomB h
      · simp only [hLoss, ↓reduceIte] at h
        obtain ⟨rfl, hTot, hLeg, hEk, hMkt, hSideT, hRawT, hOth⟩ := finK_equity pf hi (room.mono (by omega)) h
        have hSum := sumPosPnl_of_other_eq hi hOth
        refine ⟨?_, ?_, fun hne => (hne rfl).elim, fun _ _ => hEk.trans hKsEq, hMkt, hSideT, hRawT, hOth⟩
        · unfold MarkSettleEquityRule
          dsimp only
          rw [← hKsEq, ite_eq_right hAct, ite_eq_right hGain, ite_eq_right hLoss]
          unfold portfolioEquityState
          omega
        · unfold MarkSettleEquityRule
          dsimp only
          rw [← hKsEq, ite_eq_right hAct, ite_eq_right hGain, ite_eq_right hLoss]
          unfold legEquityState
          omega
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at h
    have hInact : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨
        (Leg.read s (legPtrAt p i)).rawBasis = 0 := by
      by_cases hs : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT
      · exact Or.inl hs
      · by_cases hr : (Leg.read s (legPtrAt p i)).rawBasis = 0
        · exact Or.inr hr
        · exfalso
          apply hOpen
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.pos_iff_ne_zero]
          exact ⟨hs, hr⟩
    obtain ⟨rfl, hTot, hLeg, hMkt, hSideT, hRawT, hOth⟩ := tailK_equity pf hi (room.mono (by omega)) h
    have hSum := sumPosPnl_of_other_eq hi hOth
    refine ⟨?_, ?_, fun hne => (hne rfl).elim, fun hs hr => (hInact.elim hs hr).elim, hMkt, hSideT, hRawT, hOth⟩
    · unfold MarkSettleEquityRule
      dsimp only
      rw [ite_eq_left hInact]
      unfold portfolioEquityState
      omega
    · unfold MarkSettleEquityRule
      dsimp only
      rw [ite_eq_left hInact]
      unfold legEquityState
      omega

#print axioms settleAndRefreshLeg_equity
end Percolator.Verify.TypedOpenSettleEquity

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenSettleEquity."
