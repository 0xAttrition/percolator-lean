/-
  `settleAndRefreshLeg` post-state characterization for Issue #137:
  proves `MarginFieldsEq`, leg identity (`side`, `rawBasis`, `entryK`), settled-leg invariance
  (`entryK = sideK ⇒ sf = 0 ∧ equity preserved`), and no-gain capital/posPnl monotonicity.
-/
import Percolator.Verify.TypedLiqSettleHelpers
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleHelpers

namespace Percolator.Verify.TypedLiqSettleSpec

/-- Complete settlement effect on `MarginFieldsEq`, leg identity (`side`, `rawBasis`, `entryK`),
    settled-leg invariance (`entryK = sideK ⇒ sf = 0 ∧ equity preserved`), and no-gain
    monotonicity (`sideK ≤ entryK`). -/
theorem settleAndRefreshLeg_margin_and_settled {d m p : Ptr} (pf : PFrame d m p)
    {i cur sf : UInt64} {ab : Bool} (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok sf t) :
    let L := Leg.read s (legPtrAt p i)
    let M := Market.read s m
    MarginFieldsEq M (Market.read t m) ∧
    (Leg.read t (legPtrAt p i)).side = L.side ∧
    (Leg.read t (legPtrAt p i)).rawBasis = L.rawBasis ∧
    (L.side ≠ SIDE_FLAT → 0 < L.rawBasis.toNat → (Leg.read t (legPtrAt p i)).entryK = sideK L.side M) ∧
    (L.side ≠ SIDE_FLAT → 0 < L.rawBasis.toNat → L.entryK = sideK L.side M →
      sf = 0 ∧
      (PortfolioHeader.read t p).capital.toNat + (Leg.read t (legPtrAt p i)).lockedMm.toNat +
        (Leg.read t (legPtrAt p i)).posPnl.toNat =
        (PortfolioHeader.read s p).capital.toNat + L.lockedMm.toNat + L.posPnl.toNat ∧
      (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat L M M.mmBps) ∧
    ((L.side ≠ SIDE_FLAT → 0 < L.rawBasis.toNat → (sideK L.side M).toNat ≤ L.entryK.toNat) →
      (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
        (Leg.read t (legPtrAt p i)).posPnl.toNat ≤
        (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
        L.posPnl.toNat ∧ (L.posPnl = 0 → (Leg.read t (legPtrAt p i)).posPnl = 0)) ∧
    (Leg.read t (legPtrAt p i)).marketId = L.marketId := by
  have f := pf.leg hi
  have hSF := (TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab).1
  unfold settleAndRefreshLeg at h
  obtain ⟨side, sA, hSide, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSideEq, hSa⟩ := (Leg.get_side_ok_iff ..).mp hSide
  rw [hSa] at h1
  obtain ⟨rawB, sB, hRaw, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hRawEq, hSb⟩ := (Leg.get_rawBasis_ok_iff ..).mp hRaw
  rw [hSb] at h2
  obtain ⟨pp0, sC, hPp, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨hPpEq, hSc⟩ := (Leg.get_posPnl_ok_iff ..).mp hPp
  rw [hSc] at h3
  subst hSideEq hRawEq hPpEq
  dsimp only at h3
  by_cases hAct : ((Leg.read s (legPtrAt p i)).side != SIDE_FLAT &&
      decide ((Leg.read s (legPtrAt p i)).rawBasis > 0)) = true
  · simp only [hAct, ↓reduceIte] at h3
    obtain ⟨kSide, sK, hK, h4⟩ := (bind_ok_iff ..).mp h3
    obtain ⟨hkEq, hSk⟩ := (loadU64_ok_iff ..).mp hK
    rw [hSk] at h4
    have hkSide : kSide = sideK (Leg.read s (legPtrAt p i)).side (Market.read s m) := by
      rw [hkEq]
      unfold sideK
      by_cases hl : (Leg.read s (legPtrAt p i)).side = SIDE_LONG
      · simp [hl, Market.read]
      · simp [hl, Market.read]
    obtain ⟨entryK, sE, hEK, h5⟩ := (bind_ok_iff ..).mp h4
    obtain ⟨hEkEq, hSe⟩ := (Leg.get_entryK_ok_iff ..).mp hEK
    rw [hSe] at h5
    subst hEkEq
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hAct
    by_cases hGain : kSide > (Leg.read s (legPtrAt p i)).entryK
    · simp only [hGain, ↓reduceIte] at h5
      obtain ⟨rg, s1, hMul, h6⟩ := (bind_ok_iff ..).mp h5
      have hSt1 := (mulDiv64Sat_spec (by decide) (room.mono (by decide)) hMul).2
      have hM1 : Market.read s1 m = Market.read s m :=
        Market.read_eq_of_memStackOr f.vm hSt1.2.1 (fun _ _ hx => hx)
      have hL1 : Leg.read s1 (legPtrAt p i) = Leg.read s (legPtrAt p i) :=
        Leg.read_eq_of_memStackOr f.vl hSt1.2.1 (fun _ _ hx => hx)
      obtain ⟨pp1, s2, hCsg, h7⟩ := (bind_ok_iff ..).mp h6
      obtain ⟨_, hSp2, _, c2⟩ := creditSatGain_spec f _ _ _ _ _ rfl hM1 rfl hL1 hCsg
      have hF := fin_effect pf hi (StackRoom.of_sp_eq (StackStep.room_after room hSt1.1) hSp2) h7
      have hMfe2 : MarginFieldsEq (Market.read s m) (Market.read s2 m) := by
        rw [c2.rm]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hGt : (Leg.read s (legPtrAt p i)).entryK.toNat <
          (sideK (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat := by
        rw [← hkSide]
        exact UInt64.lt_iff_toNat_lt.mp hGain
      refine ⟨hMfe2.trans hF.mfe, by rw [hF.sideEq, c2.rl], by rw [hF.rawEq, c2.rl],
        fun _ _ => hF.ekEq.trans hkSide,
        fun _ _ hEq => absurd (congrArg UInt64.toNat hEq) (by omega), fun hNoGain => ?_,
        by rw [hF.midEq, c2.rl]⟩
      have := hNoGain hAct.1 (UInt64.lt_iff_toNat_lt.mp hAct.2)
      omega
    · simp only [hGain, ↓reduceIte] at h5
      by_cases hLoss : (Leg.read s (legPtrAt p i)).entryK > kSide
      · simp only [hLoss, ↓reduceIte] at h5
        obtain ⟨loss, s1, hMul, h6⟩ := (bind_ok_iff ..).mp h5
        have hSt1 := (mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hMul).2
        have hM1 : Market.read s1 m = Market.read s m :=
          Market.read_eq_of_memStackOr f.vm hSt1.2.1 (fun _ _ hx => hx)
        have hH1 : PortfolioHeader.read s1 p = PortfolioHeader.read s p :=
          PortfolioHeader.read_eq_of_memStackOr f.vp hSt1.2.1 (fun _ _ hx => hx)
        have hL1 : Leg.read s1 (legPtrAt p i) = Leg.read s (legPtrAt p i) :=
          Leg.read_eq_of_memStackOr f.vl hSt1.2.1 (fun _ _ hx => hx)
        obtain ⟨ret, s2, hSfl, h7⟩ := (bind_ok_iff ..).mp h6
        obtain ⟨hMfe2, hSide2, hRaw2, hMid2, hCap2, hZero2⟩ := firewall_mfe f hSfl
        rw [hM1] at hMfe2
        rw [hL1] at hSide2 hRaw2 hMid2
        rw [hH1] at hCap2
        have hRoom2 : StackRoom s2 48 :=
          StackRoom.of_sp_eq (StackStep.room_after room hSt1.1) (hSF _ _ _ _ _ hSfl)
        have hLt : (sideK (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat <
            (Leg.read s (legPtrAt p i)).entryK.toNat := by
          rw [← hkSide]
          exact UInt64.lt_iff_toNat_lt.mp hLoss
        have hFinish : ∀ {u : SvmState}, StackRoom u 48 →
            MarginFieldsEq (Market.read s m) (Market.read u m) →
            (Leg.read u (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side →
            (Leg.read u (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis →
            (Leg.read u (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId →
            PortfolioHeader.read u p = PortfolioHeader.read s2 p →
            (do Leg.set_entryK (legPtrAt p i) kSide
                let pnl ← realizeWinnerPnl d m p ret.1
                storeU64 (legPtrAt p i) Leg.posPnlOff pnl
                syncLegMargins m p i cur
                pure ret.2) u = .ok sf t →
            let L := Leg.read s (legPtrAt p i)
            let M := Market.read s m
            MarginFieldsEq M (Market.read t m) ∧
            (Leg.read t (legPtrAt p i)).side = L.side ∧
            (Leg.read t (legPtrAt p i)).rawBasis = L.rawBasis ∧
            (L.side ≠ SIDE_FLAT → 0 < L.rawBasis.toNat →
              (Leg.read t (legPtrAt p i)).entryK = sideK L.side M) ∧
            (L.side ≠ SIDE_FLAT → 0 < L.rawBasis.toNat → L.entryK = sideK L.side M →
              sf = 0 ∧
              (PortfolioHeader.read t p).capital.toNat +
                (Leg.read t (legPtrAt p i)).lockedMm.toNat +
                (Leg.read t (legPtrAt p i)).posPnl.toNat =
                (PortfolioHeader.read s p).capital.toNat + L.lockedMm.toNat + L.posPnl.toNat ∧
              (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat L M M.mmBps) ∧
            ((L.side ≠ SIDE_FLAT → 0 < L.rawBasis.toNat →
                (sideK L.side M).toNat ≤ L.entryK.toNat) →
              (PortfolioHeader.read t p).capital.toNat +
                (PortfolioHeader.read t p).totalLockedMm.toNat +
                (Leg.read t (legPtrAt p i)).posPnl.toNat ≤
                (PortfolioHeader.read s p).capital.toNat +
                (PortfolioHeader.read s p).totalLockedMm.toNat + L.posPnl.toNat ∧
              (L.posPnl = 0 → (Leg.read t (legPtrAt p i)).posPnl = 0)) ∧
            (Leg.read t (legPtrAt p i)).marketId = L.marketId := by
          intro u hRu hMfeU hSideU hRawU hMidU hHU hFin
          have hF := fin_effect pf hi hRu hFin
          refine ⟨hMfeU.trans hF.mfe, hF.sideEq.trans hSideU, hF.rawEq.trans hRawU,
            fun _ _ => hF.ekEq.trans hkSide,
            fun _ _ hEq => absurd (congrArg UInt64.toNat hEq) (by omega), fun _ => ?_,
            hF.midEq.trans hMidU⟩
          have hSumF := hF.totEq
          rw [hHU] at hSumF
          exact ⟨by omega, fun h0 => hF.zeroPnl (hZero2 h0)⟩
        split at h7
        · obtain ⟨_, sSt, hSt, h8⟩ := (bind_ok_iff ..).mp h7
          obtain ⟨_, hSst⟩ := (Market.get_status_ok_iff ..).mp hSt
          rw [hSst] at h8
          obtain ⟨_, sBuf, hBuf, h9⟩ := (bind_ok_iff ..).mp h8
          obtain ⟨_, hSbuf⟩ := (Market.get_buffer_ok_iff ..).mp hBuf
          rw [hSbuf] at h9
          split at h9
          · obtain ⟨_, s3, hW, h10⟩ := (bind_ok_iff ..).mp h9
            obtain ⟨hM3, hMem3⟩ := Market.read_after_set_status m STATUS_WINDDOWN s2 s3 f.vm hW
            have hL3 : Leg.read s3 (legPtrAt p i) = Leg.read s2 (legPtrAt p i) :=
              Leg.read_eq_of_memStackOr f.vl hMem3 fun _ hx hw =>
                not_inSpan_of_spansDisjoint f.ml hx (inFieldSpans_inSpan f.vm (by decide) hw)
            have hH3 : PortfolioHeader.read s3 p = PortfolioHeader.read s2 p :=
              PortfolioHeader.read_eq_of_memStackOr f.vp hMem3 fun _ hx hw =>
                not_inSpan_of_spansDisjoint f.mp hx (inFieldSpans_inSpan f.vm (by decide) hw)
            have hMfe3 : MarginFieldsEq (Market.read s m) (Market.read s3 m) := by
              refine hMfe2.trans ?_
              rw [hM3]
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact hFinish (StackRoom.of_sp_eq hRoom2 (storeU8_sp hW)) hMfe3
              (by rw [hL3, hSide2]) (by rw [hL3, hRaw2]) (by rw [hL3, hMid2]) hH3 h10
          · exact hFinish hRoom2 hMfe2 hSide2 hRaw2 hMid2 rfl h9
        · exact hFinish hRoom2 hMfe2 hSide2 hRaw2 hMid2 rfl h7
      · simp only [hLoss, ↓reduceIte] at h5
        have hF := fin_effect pf hi (room.mono (by decide)) h5
        exact ⟨hF.mfe, hF.sideEq, hF.rawEq, fun _ _ => hF.ekEq.trans hkSide,
          fun _ _ _ => ⟨hF.retEq, hF.legEq, hF.mmEq⟩,
          fun _ => ⟨Nat.le_of_eq hF.totEq, hF.zeroPnl⟩, hF.midEq⟩
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h3
    have hT := tail_effect pf hi (room.mono (by decide)) h3
    have hNotAct : ¬ ((Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT ∧
        0 < (Leg.read s (legPtrAt p i)).rawBasis.toNat) := by
      rintro ⟨h1, h2⟩
      apply hAct
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨h1, UInt64.lt_iff_toNat_lt.mpr h2⟩
    exact ⟨hT.mfe, hT.sideEq, hT.rawEq, fun h1 h2 => absurd ⟨h1, h2⟩ hNotAct,
      fun h1 h2 _ => absurd ⟨h1, h2⟩ hNotAct,
      fun _ => ⟨Nat.le_of_eq hT.totEq, hT.zeroPnl⟩, hT.midEq⟩

/-- Upper bound on positive PnL credited during `settleAndRefreshLeg` (`0` whenever `sideK ≤ entryK`). -/
def settleGainNat (L : Leg) (M : Market) : Nat :=
  if L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat ∧ L.entryK.toNat < (sideK L.side M).toNat then
    L.rawBasis.toNat * ((sideK L.side M).toNat - L.entryK.toNat) / (POS_SCALE * K_SCALE).toNat
  else 0

theorem settleGainNat_eq_zero {L : Leg} {M : Market}
    (h : (sideK L.side M).toNat ≤ L.entryK.toNat) : settleGainNat L M = 0 := by
  unfold settleGainNat
  have hNot : ¬ (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat ∧ L.entryK.toNat < (sideK L.side M).toNat) :=
    fun ⟨_, _, hLt⟩ => Nat.not_lt_of_ge h hLt
  simp only [hNot, ↓reduceIte]

/-- Unconditional equity bound across `settleAndRefreshLeg` including any realized settlement gain
    `settleGainNat L M` (which equals `0` whenever `sideK ≤ entryK`). -/
theorem settleAndRefreshLeg_equity_plus_gain {d m p : Ptr} (pf : PFrame d m p)
    {i cur sf : UInt64} {ab : Bool} (hi : i.toNat < 8) {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok sf t) :
    let L := Leg.read s (legPtrAt p i)
    let M := Market.read s m
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      (Leg.read t (legPtrAt p i)).posPnl.toNat ≤
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
      L.posPnl.toNat + settleGainNat L M := by
  have hMain := settleAndRefreshLeg_margin_and_settled pf hi room h
  by_cases hCond : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT ∧
      0 < (Leg.read s (legPtrAt p i)).rawBasis.toNat ∧
      (Leg.read s (legPtrAt p i)).entryK.toNat <
        (sideK (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat
  · have f := pf.leg hi
    unfold settleAndRefreshLeg at h
    obtain ⟨side, sA, hSide, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hSideEq, hSa⟩ := (Leg.get_side_ok_iff ..).mp hSide
    obtain ⟨rawB, sB, hRaw, h⟩ := (bind_ok_iff ..).mp (hSa ▸ h)
    obtain ⟨hRawEq, hSb⟩ := (Leg.get_rawBasis_ok_iff ..).mp hRaw
    obtain ⟨pp0, sC, hPp, h⟩ := (bind_ok_iff ..).mp (hSb ▸ h)
    obtain ⟨hPpEq, hSc⟩ := (Leg.get_posPnl_ok_iff ..).mp hPp
    rw [hSc] at h
    subst hSideEq hRawEq hPpEq
    have hAct : ((Leg.read s (legPtrAt p i)).side != SIDE_FLAT &&
        decide ((Leg.read s (legPtrAt p i)).rawBasis > 0)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨hCond.1, UInt64.lt_iff_toNat_lt.mpr hCond.2.1⟩
    simp only [hAct, ↓reduceIte] at h
    obtain ⟨kSide, sK, hK, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hkEq, hSk⟩ := (loadU64_ok_iff ..).mp hK
    obtain ⟨entryK, sE, hEK, h⟩ := (bind_ok_iff ..).mp (hSk ▸ h)
    obtain ⟨hEkEq, hSe⟩ := (Leg.get_entryK_ok_iff ..).mp hEK
    rw [hSe] at h
    subst hEkEq
    have hkSide : kSide = sideK (Leg.read s (legPtrAt p i)).side (Market.read s m) := by
      rw [hkEq]
      unfold sideK
      by_cases hl : (Leg.read s (legPtrAt p i)).side = SIDE_LONG
      · simp [hl, Market.read]
      · simp [hl, Market.read]
    have hGain : kSide > (Leg.read s (legPtrAt p i)).entryK :=
      UInt64.lt_iff_toNat_lt.mpr (hkSide ▸ hCond.2.2)
    simp only [hGain, ↓reduceIte] at h
    obtain ⟨rg, s1, hMul, h6⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hRgNat, hSt1⟩ := mulDiv64Sat_spec (by decide) (room.mono (by decide)) hMul
    have hM1 := Market.read_eq_of_memStackOr f.vm hSt1.2.1 (fun _ _ hx => hx)
    have hH1 := PortfolioHeader.read_eq_of_memStackOr f.vp hSt1.2.1 (fun _ _ hx => hx)
    have hL1 := Leg.read_eq_of_memStackOr f.vl hSt1.2.1 (fun _ _ hx => hx)
    obtain ⟨pp1, s2, hCsg, h7⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨hPp1Eq, hSp2, _, c2⟩ := creditSatGain_spec f _ _ _ _ _ rfl hM1 hH1 hL1 hCsg
    have hF := fin_effect pf hi (StackRoom.of_sp_eq (StackStep.room_after room hSt1.1) hSp2) h7
    have hSub : (kSide - (Leg.read s (legPtrAt p i)).entryK).toNat =
        (sideK (Leg.read s (legPtrAt p i)).side (Market.read s m)).toNat -
        (Leg.read s (legPtrAt p i)).entryK.toNat := by
      rw [MathAuto.toNat_sub_eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hGain)), hkSide]
    have hPp1Le : pp1.toNat ≤ (Leg.read s (legPtrAt p i)).posPnl.toNat + rg.toNat := by
      rw [hPp1Eq, UInt64.toNat_add]
      have hMod := Nat.mod_le ((Leg.read s (legPtrAt p i)).posPnl.toNat +
        (satAddGain rg (Leg.read s (legPtrAt p i)).posPnl (Market.read s m).totalPosPnl).toNat)
        (2 ^ 64)
      have hSat := (satAddGain_toNat rg (Leg.read s (legPtrAt p i)).posPnl
        (Market.read s m).totalPosPnl).2
      omega
    have hRgLe : rg.toNat ≤ settleGainNat (Leg.read s (legPtrAt p i)) (Market.read s m) := by
      unfold settleGainNat
      split
      · rw [hRgNat, hSub]
        exact Nat.min_le_right _ _
      · exact absurd hCond ‹_›
    have hTot := hF.totEq
    rw [c2.rh] at hTot
    omega
  · have hLe := (hMain.2.2.2.2.2.1 fun h1 h2 => Nat.le_of_not_lt fun hLt => hCond ⟨h1, h2, hLt⟩).1
    omega

end Percolator.Verify.TypedLiqSettleSpec

#print axioms Percolator.Verify.TypedLiqSettleSpec.settleAndRefreshLeg_margin_and_settled
#print axioms Percolator.Verify.TypedLiqSettleSpec.settleAndRefreshLeg_equity_plus_gain
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSettleSpec."
