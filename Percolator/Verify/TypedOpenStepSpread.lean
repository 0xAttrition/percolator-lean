import Percolator.Verify.TypedOpenStepTradeDefs

namespace Percolator.Verify.TypedOpenStepSpread
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedOpenStepTradeDefs

private theorem diff_toNat_eq_priceDistance (execPrice markP : UInt64) :
    (if execPrice > markP then execPrice - markP else markP - execPrice).toNat =
      priceDistance execPrice markP := by
  unfold priceDistance
  by_cases hgt : execPrice > markP
  · have hgtNat : markP.toNat < execPrice.toNat := UInt64.lt_iff_toNat_lt.mp hgt
    rw [ite_eq_left hgt, ite_eq_right (Nat.not_le_of_gt hgtNat), MathAuto.toNat_sub_eq (Nat.le_of_lt hgtNat)]
  · have hle : execPrice.toNat ≤ markP.toNat := Nat.le_of_not_lt fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
    rw [ite_eq_right hgt, ite_eq_left hle, MathAuto.toNat_sub_eq hle]

/-- Exact equity & frame spec for `PortfolioHeader.set_capital`. -/
theorem set_capital_equity {p : Ptr} (vp : SpanValid p PflOff.size) {c : UInt64}
    {s s' : SvmState} (h : PortfolioHeader.set_capital p c s = .ok () s') :
    portfolioEquityState s' p = c.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat + sumPosPnl s p ∧
    (∀ j : UInt64, j.toNat < 8 →
      legEquityState s' p j = c.toNat + (Leg.read s (legPtrAt p j)).lockedMm.toNat +
        (Leg.read s (legPtrAt p j)).posPnl.toNat) ∧
    MemStackOr s s' (inSpan p PflOff.size) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hOrig := h
  unfold PortfolioHeader.set_capital at h
  obtain ⟨hCap, hSw⟩ := storeU64_at_spec vp (by decide : PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat) h
  have hMemW : MemStackOr s s' (inFieldSpans p [⟨PortfolioHeader.capitalOff, 8⟩]) := hSw
  have hState : s' = s.writeU64 (p + PortfolioHeader.capitalOff) c :=
    (storeU64_ok_iff p PortfolioHeader.capitalOff c () s s').mp hOrig
  have hTot : (PortfolioHeader.read s' p).totalLockedMm = (PortfolioHeader.read s p).totalLockedMm := by
    change s'.readU64 (p + PortfolioHeader.totalLockedMmOff) = s.readU64 (p + PortfolioHeader.totalLockedMmOff)
    rw [hState]
    have hV1 := vp.2
    have hOff1 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
    have hOff2 : PortfolioHeader.capitalOff.toNat = 88 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl
    exact readU64_writeU64_field_disj s p PortfolioHeader.totalLockedMmOff PortfolioHeader.capitalOff c
      (by decide) (by omega) (by omega)
  have hLegsEq : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
    intro j hj
    have hVLeg : SpanValid (legPtrAt p j) Leg.size := by
      rw [← legLayout_ptr]
      exact Specs.legLayout.elemSpan_valid vp hj
    apply Leg.read_eq_of_memStackOr hVLeg hMemW
    intro x hx hIn
    have hElem := Specs.legLayout.elemPtr_toNat vp hj
    rw [legLayout_ptr] at hElem
    have hC := (vp.field_noWrap (by decide : PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat)).1
    rcases hIn with ⟨f, hf, hFx⟩
    have hFeq : f = ⟨PortfolioHeader.capitalOff, 8⟩ := List.mem_singleton.mp hf
    subst hFeq
    have hX1 := hx.1
    have hX2 := hFx.2
    rw [hElem] at hX1
    rw [hC] at hX2
    have hHdr144 : Specs.legLayout.hdrSize = 144 := rfl
    have h88 : PortfolioHeader.capitalOff.toNat = 88 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    dsimp only at hX2
    omega
  have hSum : sumPosPnl s' p = sumPosPnl s p :=
    sumPosPnl_eq_of_legs fun j hj => congrArg Leg.posPnl (hLegsEq j hj)
  have hSp : s'.stackSp = s.stackSp := by
    rw [hState]
    rfl
  have hSl : s'.slot = s.slot := by
    rw [hState]
    rfl
  have hRdCap : (PortfolioHeader.read s' p).capital = c := hCap
  refine ⟨?_, fun j hj => ?_, hMemW.weaken (fun _ hIn => inFieldSpans_inSpan vp (by decide) hIn), hSp, hSl⟩
  · unfold portfolioEquityState
    rw [hRdCap, hTot, hSum]
  · unfold legEquityState
    rw [hRdCap, hLegsEq j hj]

/-- Exact equity & frame spec for `PortfolioHeader.add_capital` (default overflow error). -/
theorem add_capital_equity {p : Ptr} (vp : SpanValid p PflOff.size) {amt ret : UInt64}
    {s s' : SvmState} (h : (PortfolioHeader.add_capital p amt) s = .ok ret s') :
    portfolioEquityState s' p = portfolioEquityState s p + amt.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState s' p j = legEquityState s p j + amt.toNat) ∧
    MemStackOr s s' (inSpan p PflOff.size) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  unfold PortfolioHeader.add_capital addU64AtErr at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  unfold addU64At checkedAdd64 at h
  obtain ⟨c, s1, hG, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hS1⟩ := (pure_ok_iff ..).mp hG
  subst s1
  obtain ⟨sum, s2, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hNoOv, hSum⟩ := SvmPeel.bind_require_ok hChk
  obtain ⟨rfl, hS2⟩ := (pure_ok_iff ..).mp hSum
  subst s2
  obtain ⟨_, s3, hSet, hFin⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hFin
  obtain ⟨hEq, hLegEq, hMem, hSp, hSl⟩ := set_capital_equity vp hSet
  have hGe : (PortfolioHeader.read s p).capital + amt ≥ (PortfolioHeader.read s p).capital :=
    of_decide_eq_true hNoOv
  have hAdd : ((PortfolioHeader.read s p).capital + amt).toNat =
      (PortfolioHeader.read s p).capital.toNat + amt.toNat := by
    apply MathAuto.toNat_add_eq
    exact Classical.byContradiction fun hNotLt => by
      have hGe' : 2 ^ 64 ≤ (PortfolioHeader.read s p).capital.toNat + amt.toNat := Nat.le_of_not_lt hNotLt
      have h1 := (PortfolioHeader.read s p).capital.toNat_lt
      have h2 := amt.toNat_lt
      have hWrap : ((PortfolioHeader.read s p).capital + amt).toNat < (PortfolioHeader.read s p).capital.toNat := by
        rw [UInt64.toNat_add]
        omega
      exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hGe) hWrap
  have hCapDef : s.readU64 (p + PortfolioHeader.capitalOff) = (PortfolioHeader.read s p).capital := rfl
  rw [hCapDef] at hEq hLegEq
  refine ⟨?_, fun j hj => ?_, hMem, hSp, hSl⟩
  · rw [hEq, hAdd]
    unfold portfolioEquityState
    omega
  · rw [hLegEq j hj, hAdd]
    unfold legEquityState
    omega

private theorem spread_xfer_equity {pFrom pTo : Ptr} (vFrom : SpanValid pFrom PflOff.size)
    (vTo : SpanValid pTo PflOff.size) (hDisj : spansDisjoint pFrom PflOff.size pTo PflOff.size)
    {spread : UInt64} {s s' : SvmState}
    (h : (do let c ← PortfolioHeader.get_capital pFrom
             SolanaM.require (c >= spread) PErr.insufficientFunds
             PortfolioHeader.set_capital pFrom (c - spread)
             let _ ← PortfolioHeader.add_capital pTo spread) s = .ok () s') :
    portfolioEquityState s' pFrom + spread.toNat = portfolioEquityState s pFrom ∧
    portfolioEquityState s' pTo = portfolioEquityState s pTo + spread.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState s' pFrom j + spread.toNat = legEquityState s pFrom j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState s' pTo j = legEquityState s pTo j + spread.toNat) ∧
    MemStackOr s s' (fun x => inSpan pFrom PflOff.size x ∨ inSpan pTo PflOff.size x) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain ⟨c, s1, hGet, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hS1⟩ := (pure_ok_iff ..).mp hGet
  subst s1
  obtain ⟨hGeB, h⟩ := SvmPeel.bind_require_ok h
  have hGe : (PortfolioHeader.read s pFrom).capital ≥ spread := of_decide_eq_true hGeB
  obtain ⟨_, s2, hSet, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hAdd, hFin⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hFin
  obtain ⟨hF2, hFL2, hMemF, hSp2, hSl2⟩ := set_capital_equity vFrom hSet
  obtain ⟨hT3, hTL3, hMemT, hSp3, hSl3⟩ := add_capital_equity vTo hAdd
  have hT2 (j : UInt64) (hj : j.toNat < 8) :=
    equity_eq_of_memStackOr vTo hj hMemF (fun _ hx => not_inSpan_of_spansDisjoint hDisj hx)
  have hF3 (j : UInt64) (hj : j.toNat < 8) :=
    equity_eq_of_memStackOr vFrom hj hMemT (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj) hx)
  have hSub := MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hGe)
  have hCapDef : s.readU64 (pFrom + PortfolioHeader.capitalOff) = (PortfolioHeader.read s pFrom).capital := rfl
  rw [hCapDef] at hF2 hFL2
  refine ⟨?_, by rw [hT3, (hT2 0 (by decide)).2.2.1], fun j hj => ?_, fun j hj => by rw [hTL3 j hj, (hT2 j hj).2.2.2],
    (hMemF.weaken fun _ => Or.inl).trans_same (hMemT.weaken fun _ => Or.inr),
    hSp3.trans hSp2, hSl3.trans hSl2⟩
  · rw [(hF3 0 (by decide)).2.2.1, hF2, hSub]
    unfold portfolioEquityState
    have := UInt64.le_iff_toNat_le.mp hGe
    omega
  · rw [(hF3 j hj).2.2.2, hFL2 j hj, hSub]
    unfold legEquityState
    have := UInt64.le_iff_toNat_le.mp hGe
    omega

/-- Exact value-level equity delta of `applyExecSpread` on BOTH portfolios (`fL` and `fS`) for both
`portfolioEquityState` and every `legEquityState`, preserving the market bit-for-bit. -/
theorem applyExecSpread_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {qty execPrice : UInt64} {clampSpread : Bool} {s s' : SvmState}
    (hSp : StackRoom s 48)
    (h : applyExecSpread m fL fS qty execPrice clampSpread s = .ok () s') :
    SpreadDelta (Market.read s m) qty execPrice clampSpread
      (portfolioEquityState s fL) (portfolioEquityState s' fL) ∧
    SpreadDelta (Market.read s m) qty execPrice clampSpread
      (portfolioEquityState s fS) (portfolioEquityState s' fS) ∧
    (∀ j : UInt64, j.toNat < 8 → SpreadDelta (Market.read s m) qty execPrice clampSpread
      (legEquityState s fL j) (legEquityState s' fL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → SpreadDelta (Market.read s m) qty execPrice clampSpread
      (legEquityState s fS j) (legEquityState s' fS j)) ∧
    Market.read s' m = Market.read s m ∧
    MemStackOr s s' (fun x => inSpan fL PflOff.size x ∨ inSpan fS PflOff.size x) ∧
    StackStep s s' 48 := by
  have hLo := hSp.1
  have hHi := hSp.2
  unfold applyExecSpread at h
  by_cases h0 : execPrice = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨⟨fun _ => rfl, fun hn => absurd rfl hn.1⟩, ⟨fun _ => rfl, fun hn => absurd rfl hn.1⟩,
      fun _ _ => ⟨fun _ => rfl, fun hn => absurd rfl hn.1⟩,
      fun _ _ => ⟨fun _ => rfl, fun hn => absurd rfl hn.1⟩,
      rfl, MemStackOr.refl _ _, StackStep.refl _ _⟩
  · rw [ite_eq_right (fun hc => h0 (beq_iff_eq.mp hc))] at h
    obtain ⟨markP, s1, hMk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, hS1⟩ := (pure_ok_iff ..).mp hMk
    subst s1
    have hMkDef : s.readU64 (m + Market.markPriceOff) = (Market.read s m).markPrice := rfl
    rw [hMkDef] at h
    by_cases hEq : execPrice = (Market.read s m).markPrice
    · rw [ite_eq_left (beq_iff_eq.mpr hEq)] at h
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨⟨fun _ => rfl, fun hn => absurd hEq hn.2⟩, ⟨fun _ => rfl, fun hn => absurd hEq hn.2⟩,
        fun _ _ => ⟨fun _ => rfl, fun hn => absurd hEq hn.2⟩,
        fun _ _ => ⟨fun _ => rfl, fun hn => absurd hEq hn.2⟩,
        rfl, MemStackOr.refl _ _, StackStep.refl _ _⟩
    · rw [ite_eq_right (fun hc => hEq (beq_iff_eq.mp hc))] at h
      have hBand : clampSpread = true →
          priceDistance execPrice (Market.read s m).markPrice ≤
            (Market.read s m).markPrice.toNat * ((Market.read s m).imBps - (Market.read s m).mmBps).toNat /
              BPS_DEN.toNat := by
        intro hCl
        subst hCl
        have hRun0 : applyExecSpread m fL fS qty execPrice true s = .ok () s' := by
          unfold applyExecSpread
          rw [ite_eq_right (fun hc => h0 (beq_iff_eq.mp hc))]
          exact (bind_ok_iff ..).mpr ⟨(Market.read s m).markPrice, s, rfl, by
            rw [ite_eq_right (fun hc => hEq (beq_iff_eq.mp hc))]
            exact h⟩
        rcases applyExecSpread_clamp_band m fL fS qty execPrice s s' (by omega) hRun0 with hA | hB | hC
        · exact absurd hA h0
        · exact absurd hB hEq
        · rwa [diff_toNat_eq_priceDistance] at hC
      have hSpStep : ∃ (spread : UInt64) (sSp : SvmState),
          spread.toNat =
            (qty.toNat * priceDistance execPrice (Market.read s m).markPrice + POS_SCALE.toNat - 1) /
              POS_SCALE.toNat ∧
          MemStackOr s sSp (fun _ => False) ∧ StackStep s sSp 48 ∧
          (if spread > 0 then
              if execPrice > (Market.read s m).markPrice then do
                let cL ← PortfolioHeader.get_capital fL
                SolanaM.require (cL >= spread) PErr.insufficientFunds
                PortfolioHeader.set_capital fL (cL - spread)
                let _ ← PortfolioHeader.add_capital fS spread
              else do
                let cS ← PortfolioHeader.get_capital fS
                SolanaM.require (cS >= spread) PErr.insufficientFunds
                PortfolioHeader.set_capital fS (cS - spread)
                let _ ← PortfolioHeader.add_capital fL spread
           else pure ()) sSp = .ok () s' := by
        cases clampSpread
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          svm_symexec h 8
          exact ⟨_, s₁, by rw [hmulDiv_2, diff_toNat_eq_priceDistance],
            hframe.to_memStackOr hHi, hstack.mono (by omega), h⟩
        · simp only [↓reduceIte] at h
          svm_symexec h 8
          exact ⟨_, s₂, by rw [hmulDiv_2_1, diff_toNat_eq_priceDistance],
            hframe.to_memStackOr hHi, hstack.mono (by omega), h⟩
      obtain ⟨spread, sSp, hSprNat, hPreToSp, hStkSp, hTail⟩ := hSpStep
      have hEqL0 (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfL.vp hj hPreToSp (fun _ _ b => b)
      have hEqS0 (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hPreToSp (fun _ _ b => b)
      have hNoBad : ¬ (execPrice = 0 ∨ execPrice = (Market.read s m).markPrice) := fun hb => hb.elim h0 hEq
      have hMktOfW (hW : MemStackOr s s' (fun x => inSpan fL PflOff.size x ∨ inSpan fS PflOff.size x)) :
          Market.read s' m = Market.read s m :=
        Market.read_eq_of_memStackOr qf.pfL.vm hW fun _ hx hw => hw.elim
          (not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.mp) hx)
          (not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfS.mp) hx)
      by_cases hPos : spread > 0
      · rw [ite_eq_left hPos] at hTail
        by_cases hGt : execPrice > (Market.read s m).markPrice
        · rw [ite_eq_left hGt] at hTail
          obtain ⟨hFL, hFS, hFLL, hFSL, hMemX, hSpX, _⟩ := spread_xfer_equity qf.pfL.vp qf.pfS.vp qf.disjLS hTail
          have hW := (hPreToSp.weaken fun _ b => b.elim).trans_same hMemX
          refine ⟨⟨fun hb => absurd hb hNoBad,
              fun _ => ⟨hBand, Or.inl (by rw [← hSprNat, hFL, (hEqL0 0 (by decide)).2.2.1])⟩⟩,
            ⟨fun hb => absurd hb hNoBad,
              fun _ => ⟨hBand, Or.inr (by rw [← hSprNat, hFS, (hEqS0 0 (by decide)).2.2.1])⟩⟩,
            fun j hj => ⟨fun hb => absurd hb hNoBad,
              fun _ => ⟨hBand, Or.inl (by rw [← hSprNat, hFLL j hj, (hEqL0 j hj).2.2.2])⟩⟩,
            fun j hj => ⟨fun hb => absurd hb hNoBad,
              fun _ => ⟨hBand, Or.inr (by rw [← hSprNat, hFSL j hj, (hEqS0 j hj).2.2.2])⟩⟩,
            hMktOfW hW, hW, ⟨hSpX ▸ hStkSp.1, hSpX ▸ hStkSp.2⟩⟩
        · rw [ite_eq_right hGt] at hTail
          obtain ⟨hFS, hFL, hFSL, hFLL, hMemX, hSpX, _⟩ :=
            spread_xfer_equity qf.pfS.vp qf.pfL.vp (spansDisjoint_symm qf.disjLS) hTail
          have hW := (hPreToSp.weaken fun _ b => b.elim).trans_same (hMemX.weaken fun _ hw => hw.symm)
          refine ⟨⟨fun hb => absurd hb hNoBad,
              fun _ => ⟨hBand, Or.inr (by rw [← hSprNat, hFL, (hEqL0 0 (by decide)).2.2.1])⟩⟩,
            ⟨fun hb => absurd hb hNoBad,
              fun _ => ⟨hBand, Or.inl (by rw [← hSprNat, hFS, (hEqS0 0 (by decide)).2.2.1])⟩⟩,
            fun j hj => ⟨fun hb => absurd hb hNoBad,
              fun _ => ⟨hBand, Or.inr (by rw [← hSprNat, hFLL j hj, (hEqL0 j hj).2.2.2])⟩⟩,
            fun j hj => ⟨fun hb => absurd hb hNoBad,
              fun _ => ⟨hBand, Or.inl (by rw [← hSprNat, hFSL j hj, (hEqS0 j hj).2.2.2])⟩⟩,
            hMktOfW hW, hW, ⟨hSpX ▸ hStkSp.1, hSpX ▸ hStkSp.2⟩⟩
      · rw [ite_eq_right hPos] at hTail
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hTail
        have hSprZero : spread.toNat = 0 := by
          have : ¬ (0 < spread.toNat) := fun hlt => hPos (UInt64.lt_iff_toNat_lt.mpr hlt)
          omega
        have hW := hPreToSp.weaken (w2 := fun x => inSpan fL PflOff.size x ∨ inSpan fS PflOff.size x)
          fun _ b => b.elim
        refine ⟨⟨fun hb => absurd hb hNoBad,
          fun _ => ⟨hBand, Or.inr (by rw [← hSprNat, hSprZero, Nat.add_zero, (hEqL0 0 (by decide)).2.2.1])⟩⟩,
          ⟨fun hb => absurd hb hNoBad,
          fun _ => ⟨hBand, Or.inr (by rw [← hSprNat, hSprZero, Nat.add_zero, (hEqS0 0 (by decide)).2.2.1])⟩⟩,
          fun j hj => ⟨fun hb => absurd hb hNoBad,
          fun _ => ⟨hBand, Or.inr (by rw [← hSprNat, hSprZero, Nat.add_zero, (hEqL0 j hj).2.2.2])⟩⟩,
          fun j hj => ⟨fun hb => absurd hb hNoBad,
          fun _ => ⟨hBand, Or.inr (by rw [← hSprNat, hSprZero, Nat.add_zero, (hEqS0 j hj).2.2.2])⟩⟩,
          hMktOfW hW, hW, hStkSp⟩

#print axioms applyExecSpread_equity
end Percolator.Verify.TypedOpenStepSpread

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepSpread."
