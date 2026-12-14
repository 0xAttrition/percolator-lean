import Percolator.Verify.TypedOpenSettleEquity

namespace Percolator.Verify.TypedOpenStepSettleMm
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleHelpers

private theorem newMarginNat_congr {L1 L2 : Leg} {M1 M2 : Market}
    (hs : L1.side = L2.side) (hr : L1.rawBasis = L2.rawBasis)
    (hm : MktTradeFieldsEq M1 M2) (hmb : M1.mmBps = M2.mmBps) (hmin : M1.minMm = M2.minMm) :
    newMarginNat L1 M1 M1.mmBps = newMarginNat L2 M2 M2.mmBps := by
  have heff : effNat L1 M1 = effNat L2 M2 := by
    unfold effNat
    rw [hs, hr, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
  unfold newMarginNat
  rw [hs, hr, heff, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.2.2.2.2, hmb, hmin]

private theorem tailK_cachedMm {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur pp r0 r : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : tailK d m p i cur pp r0 s = .ok r t) :
    r = r0 ∧
    (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m)
      (Market.read s m).mmBps ∧
    (Market.read t m).mmBps = (Market.read s m).mmBps ∧
    (Market.read t m).minMm = (Market.read s m).minMm ∧
    (Market.read t m).liqFeeBps = (Market.read s m).liqFeeBps := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold tailK at h
  obtain ⟨ret, s1, hWin, h⟩ := (bind_ok_iff ..).mp h
  have wo := realizeWinnerPnl_spec f pp ret s s1 c.rd c.rm c.rh c.rl (room.mono (by omega)) hWin
  obtain ⟨_, hRwStep⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  have hStep := hRwStep pp s s1 ret (room.mono (by omega)) hWin
  obtain ⟨hMkt1, hMb1, hMn1, hLf1, hLeg1⟩ :
      MktTradeFieldsEq (Market.read s1 m) (Market.read s m) ∧
      (Market.read s1 m).mmBps = (Market.read s m).mmBps ∧
      (Market.read s1 m).minMm = (Market.read s m).minMm ∧
      (Market.read s1 m).liqFeeBps = (Market.read s m).liqFeeBps ∧
      Leg.read s1 (legPtrAt p i) = Leg.read s (legPtrAt p i) := by
    rcases wo with ⟨rfl, cw⟩ | ⟨rfl, _, _, M2, _, cw, _, _, _, _, hf⟩
    · exact ⟨cw.rm ▸ MktTradeFieldsEq.refl _, by rw [cw.rm], by rw [cw.rm], by rw [cw.rm], cw.rl⟩
    · rcases hf with ⟨_, _, hM, _⟩ | ⟨_, hM, _⟩
      all_goals exact ⟨cw.rm ▸ hM ▸ MktTradeFieldsEq.refl _, by rw [cw.rm, hM], by rw [cw.rm, hM],
        by rw [cw.rm, hM], cw.rl⟩
  obtain ⟨_, s2, hSet, hTail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rSet, wSet⟩ := Leg.read_after_set_posPnl (legPtrAt p i) ret s1 s2 f.vl hSet
  have cSet : Ctx s1 s2 d m p (legPtrAt p i) _ _ _ _ :=
    (Ctx.init : Ctx s1 s1 d m p (legPtrAt p i) _ _ _ _).wL f (by decide) (by decide) rSet wSet
  obtain ⟨_, s3, hSync, hPure⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp hPure
  have hRoom2 : StackRoom s2 40 := StackRoom.of_sp_eq (hStep.room_after room) (storeU64_sp hSet)
  obtain ⟨newMm, _, hMmNat, _, cSync, _⟩ := syncLegMargins_spec pf hi cur s2 t rfl rfl rfl rfl hRoom2 hSync
  have hMmEq : (Leg.read t (legPtrAt p i)).cachedMm = newMm := by rw [cSync.rl]
  have hSide2 : (Leg.read s2 (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side := by rw [cSet.rl, hLeg1]
  have hRaw2 : (Leg.read s2 (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis := by rw [cSet.rl, hLeg1]
  have hMkt2 : MktTradeFieldsEq (Market.read s2 m) (Market.read s m) := by
    rw [cSet.rm]
    exact hMkt1
  refine ⟨hr, ?_, by rw [cSync.rm, cSet.rm, hMb1], by rw [cSync.rm, cSet.rm, hMn1], by rw [cSync.rm, cSet.rm, hLf1]⟩
  rw [hMmEq, hMmNat]
  exact newMarginNat_congr hSide2 hRaw2 hMkt2 (by rw [cSet.rm, hMb1]) (by rw [cSet.rm, hMn1])

private theorem finK_cachedMm {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur kS pp r0 r : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : finK d m p i cur kS pp r0 s = .ok r t) :
    r = r0 ∧
    (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m)
      (Market.read s m).mmBps ∧
    (Market.read t m).mmBps = (Market.read s m).mmBps ∧
    (Market.read t m).minMm = (Market.read s m).minMm ∧
    (Market.read t m).liqFeeBps = (Market.read s m).liqFeeBps := by
  have f := pf.leg hi
  unfold finK at h
  obtain ⟨_, s1, hEk, hTail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rEk, wEk⟩ := Leg.read_after_set_entryK (legPtrAt p i) kS s s1 f.vl hEk
  have cEk : Ctx s s1 d m p (legPtrAt p i) _ _ _ _ :=
    (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).wL f (by decide) (by decide) rEk wEk
  obtain ⟨hr, hMm, hMb, hMn, hLf⟩ := tailK_cachedMm pf hi (StackRoom.of_sp_eq room (storeU64_sp hEk)) hTail
  refine ⟨hr, hMm.trans (newMarginNat_congr (by rw [cEk.rl]) (by rw [cEk.rl])
    (cEk.rm ▸ MktTradeFieldsEq.refl _) (by rw [cEk.rm]) (by rw [cEk.rm])),
    by rw [hMb, cEk.rm], by rw [hMn, cEk.rm], by rw [hLf, cEk.rm]⟩

theorem settleAndRefreshLeg_cachedMm {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur : UInt64} {ab : Bool} {rr : UInt64} {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m)
      (Market.read s m).mmBps ∧
    (Market.read t m).liqFeeBps = (Market.read s m).liqFeeBps ∧
    rr.toNat ≤ markLossNat (Market.read s m) (Leg.read s (legPtrAt p i)) := by
  have hFrozen : (Market.read t m).mmBps = (Market.read s m).mmBps ∧
      (Market.read t m).minMm = (Market.read s m).minMm ∧
      (Market.read t m).liqFeeBps = (Market.read s m).liqFeeBps := by
    obtain ⟨hLoss, hWin⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, _, mkt⟩, _⟩ :=
      settleAndRefreshLeg_core pf hi cur ab s t rr rfl rfl rfl rfl room hLoss hWin h
    have hk := mkt.keys
    simp only [settlementKeys, Prod.mk.injEq] at hk
    have hfr := hk.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [ctx.rm]
      exact congrArg (fun z => z.2.mmBps) hfr
    · rw [ctx.rm]
      exact congrArg (fun z => z.2.minMm) hfr
    · rw [ctx.rm]
      exact congrArg (fun z => z.2.liqFeeBps) hfr
  have hEqRule := (TypedOpenSettleEquity.settleAndRefreshLeg_equity pf hi room h).1
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hOpen : ((Leg.read s (legPtrAt p i)).side != SIDE_FLAT &&
      decide ((Leg.read s (legPtrAt p i)).rawBasis > 0)) = true
  · simp only [hOpen, ↓reduceIte] at h
    ctx_peel h
    have hKsEq : s.readU64 (m + if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true
        then Market.kLongOff else Market.kShortOff) =
        if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong else (Market.read s m).kShort := by
      by_cases hl : (Leg.read s (legPtrAt p i)).side = SIDE_LONG
      · simp only [hl, beq_self_eq_true, ↓reduceIte]
        rfl
      · simp only [hl, beq_iff_eq, ↓reduceIte]
        rfl
    generalize hks : s.readU64 (m + if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true
      then Market.kLongOff else Market.kShortOff) = kS at h
    rw [hks] at hKsEq
    by_cases hGain : kS > (Leg.read s (legPtrAt p i)).entryK
    · simp only [hGain, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨_, stepA⟩ := mulDiv64Sat_spec hdPos (room.mono (by omega)) hk1
      have cA := c.stackOnly f stepA.2.1
      bdn pn sB hk2
      obtain ⟨_, stB, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hk2
      have cAB := cA.trans cB
      obtain ⟨rfl, hMm, _, _, _⟩ := finK_cachedMm pf hi
        (StackStep.room_after (need := 48) (room.mono (by omega)) (StackStep.of_sp stepA.1 stB)) h
      have hMAB : MktTradeFieldsEq (Market.read sB m) (Market.read s m) := by
        rw [cAB.rm]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hMm.trans (newMarginNat_congr (by rw [cAB.rl]) (by rw [cAB.rl]) hMAB (by rw [cAB.rm]) (by rw [cAB.rm])),
        hFrozen.2.2, Nat.zero_le _⟩
    · simp only [hGain, ↓reduceIte] at h
      by_cases hLoss : (Leg.read s (legPtrAt p i)).entryK > kS
      · simp only [hLoss, ↓reduceIte] at h
        have hSfLe : rr.toNat ≤ markLossNat (Market.read s m) (Leg.read s (legPtrAt p i)) := by
          unfold MarkSettleEquityRule at hEqRule
          unfold markLossNat
          dsimp only at hEqRule ⊢
          have hL : (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong
              else (Market.read s m).kShort) < (Leg.read s (legPtrAt p i)).entryK := hKsEq ▸ hLoss
          have hNf : ¬ ((Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨ (Leg.read s (legPtrAt p i)).rawBasis = 0) := by
            intro bad
            rcases bad with hs | hr
            · simp [hs] at hOpen
            · simp [hr] at hOpen
          have hNg : ¬ (Leg.read s (legPtrAt p i)).entryK <
              (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong
               else (Market.read s m).kShort) := fun hgt => by
            have := UInt64.lt_iff_toNat_lt.mp hL
            have := UInt64.lt_iff_toNat_lt.mp hgt
            omega
          have hNo : ¬ ((Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨ (Leg.read s (legPtrAt p i)).rawBasis = 0 ∨
              ¬ (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong
                 else (Market.read s m).kShort) < (Leg.read s (legPtrAt p i)).entryK) :=
            fun b => b.elim (hNf ∘ Or.inl) (fun b => b.elim (hNf ∘ Or.inr) (· hL))
          rw [ite_eq_right hNo]
          rw [ite_eq_right hNf, ite_eq_right hNg, ite_eq_left hL] at hEqRule
          exact hEqRule.1
        bdn loss sA hk1
        obtain ⟨_, stepA⟩ := mulDiv64CeilSat_spec hdPos (room.mono (by omega)) hk1
        have cA := c.stackOnly f stepA.2.1
        bdn x sB hFw
        obtain ⟨hSfSp, _⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
        have hRoomB : StackRoom sB 48 := StackRoom.of_sp_eq (stepA.1.room_after room) (hSfSp _ _ _ _ _ hFw)
        obtain ⟨_, _, _, _, hMktB, hSideB, hRawB, _⟩ := firewall_equity_and_mkt pf hi hFw
        have hMA : MktTradeFieldsEq (Market.read sA m) (Market.read s m) := by
          rw [cA.rm]
          exact MktTradeFieldsEq.refl _
        have hFinish {sC : SvmState} (hRmC : StackRoom sC 48)
            (hSL : (Leg.read sC (legPtrAt p i)).side = (Leg.read sB (legPtrAt p i)).side)
            (hRL : (Leg.read sC (legPtrAt p i)).rawBasis = (Leg.read sB (legPtrAt p i)).rawBasis)
            (hMC : MktTradeFieldsEq (Market.read sC m) (Market.read sB m))
            (hFin : finK d m p i cur kS x.fst x.snd sC = .ok rr t) :
            (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m)
              (Market.read s m).mmBps ∧ (Market.read t m).liqFeeBps = (Market.read s m).liqFeeBps ∧
              rr.toNat ≤ markLossNat (Market.read s m) (Leg.read s (legPtrAt p i)) := by
          obtain ⟨_, hMm, hMb, hMn, _⟩ := finK_cachedMm pf hi hRmC hFin
          exact ⟨hMm.trans (newMarginNat_congr (hSL.trans (hSideB.trans (by rw [cA.rl])))
            (hRL.trans (hRawB.trans (by rw [cA.rl])))
            (hMC.trans (hMktB.trans hMA)) (hMb.symm.trans hFrozen.1) (hMn.symm.trans hFrozen.2.1)),
            hFrozen.2.2, hSfLe⟩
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
            exact hFinish (StackRoom.of_sp_eq hRoomB (storeU8_sp hSt)) (by rw [cSt.rl]) (by rw [cSt.rl])
              (cSt.rm ▸ MktTradeFieldsEq.refl _) hFin
          · exact hFinish hRoomB rfl rfl (MktTradeFieldsEq.refl _) h
        · simp only [hPos, ↓reduceIte] at h
          exact hFinish hRoomB rfl rfl (MktTradeFieldsEq.refl _) h
      · simp only [hLoss, ↓reduceIte] at h
        obtain ⟨rfl, hMm, _, _, _⟩ := finK_cachedMm pf hi (room.mono (by omega)) h
        exact ⟨hMm, hFrozen.2.2, Nat.zero_le _⟩
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, hMm, _, _, _⟩ := tailK_cachedMm pf hi (room.mono (by omega)) h
    exact ⟨hMm, hFrozen.2.2, Nat.zero_le _⟩

#print axioms settleAndRefreshLeg_cachedMm
end Percolator.Verify.TypedOpenStepSettleMm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepSettleMm."
