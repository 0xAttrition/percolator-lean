import Percolator.Verify.TypedOpenStepTradeCoreEq

namespace Percolator.Verify.TypedOpenStepTradeMode0Helpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeFields
open Percolator.Verify.TypedOpenStepTradeCore Percolator.Verify.TypedOpenStepTradeM01
open Percolator.Verify.TypedOpenStepTradeCoreEq

private theorem rule_of {W : Ptr → Prop} {k : Nat} {s s' : SvmState}
    (f : AccountFrameAuto.StepFrame W k s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f

private theorem postAdl_frame {q oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : postAdlRawAddU64 q oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem marginReq_frame {eff mark bps r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : computeMarginReq eff mark bps s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem sideCap_frame {oi rM rL q r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem sideCap_pos {oi rM rL q r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r t) : 0 < r.toNat := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals
    subst r
    simpa only [beq_iff_eq, UInt64.toNat_zero] using UInt64.lt_iff_toNat_lt.mp hreq_2.1.1

private theorem deriveAdl_frame' {oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : deriveAdlU64 oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [deriveAdlU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem legCloseCap_frame {rawB oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCap rawB oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [legCloseCap]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem legCloseCap_pos {rawB oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCap rawB oi raw s = .ok r t) (hGt : r > 0) : 0 < rawB.toNat := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [legCloseCap]
  · exact absurd (hret ▸ hGt) (by decide)
  · exact UInt64.lt_iff_toNat_lt.mp (hret ▸ hGt)
  · have hPos : 0 < r.toNat := UInt64.lt_iff_toNat_lt.mp hGt
    rw [hret, hmulDiv_2] at hPos
    exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hPos

theorem pure_of_symFrame {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (fr : SymExec.SymFrame (fun _ => False) s t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fL j = legEquityState s fL j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fS j = legEquityState s fS j) ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ LegsEq s t fL ∧ LegsEq s t fS ∧
    PortfolioSnap.ofState t fL = PortfolioSnap.ofState s fL ∧
    PortfolioSnap.ofState t fS = PortfolioSnap.ofState s fS := by
  have hM : MemStackOr s t (fun _ => False) := fr.to_memStackOr hHi
  obtain ⟨hL, hS, hLLe, hLSe, hMk, hLL, hLS, hSnL, hSnS⟩ := pure_step_quad qf hM
  exact ⟨hL, hS, hLLe, hLSe, hMk, hM.weaken fun _ b => b.elim, hLL, hLS, hSnL, hSnS⟩

theorem requireIm_quad_clean {d m fL fS p fc cur : Ptr} (qf : QuadFrame d m fL fS) (pf : PFrame d m p)
    {s t : SvmState} (hSp : StackRoom s 320) (h : requirePortfolioIm p fc cur s = .ok () t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fL j = legEquityState s fL j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fS j = legEquityState s fS j) ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 320 ∧
    LegsEq s t fL ∧ LegsEq s t fS := by
  obtain ⟨hL, hS, hLLe, hLSe, hM, hW, hStk⟩ := requireIm_equity qf pf hSp h
  have hFr := (TypedTradeWire3.checkAllLegsFreshLoop_stepB pf fc cur 0 true
    (hSp.mono (by decide)) (TypedTradeAndLiqSpecs.requirePortfolioIm_header h).1).1
  have hP := pure_of_symFrame qf hSp.2 ⟨hFr.2.1, hFr.1.2, hFr.2.2⟩
  exact ⟨hL, hS, hLLe, hLSe, hM, hW.weaken fun _ b => b.elim, hStk, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1⟩

theorem creditPost_congr {m1 m2 : Market} {s0 s1 s2 s3 : SvmState} {p slot : Ptr} {side : UInt8}
    (hm : MktPriceBpsKEq m1 m2) (hPre : LegsEq s0 s1 p) (hPost : LegsEq s2 s3 p) (hi : slot.toNat < 8)
    (h : CreditLegPost m1 s1 s2 p slot side) : CreditLegPost m2 s0 s3 p slot side := by
  refine ⟨(hPost slot hi).symm ▸ h.1,
    by rw [hPost slot hi, h.2.1, hPre slot hi],
    fun hFl => ?_, fun hNf => ?_,
    fun j hj hne => (hPost j hj).trans ((h.2.2.2.2 j hj hne).trans (hPre j hj))⟩
  · have ⟨hS, hE⟩ := h.2.2.1 ((congrArg Leg.side (hPre slot hi)).trans hFl)
    refine ⟨(congrArg Leg.side (hPost slot hi)).trans hS, (congrArg Leg.entryK (hPost slot hi)).trans ?_⟩
    rw [hE, hm.2.2.2.2.1, hm.2.2.2.2.2.1]
  · have ⟨hS, hE⟩ := h.2.2.2.1 (fun e => hNf ((congrArg Leg.side (hPre slot hi)).symm.trans e))
    exact ⟨(congrArg Leg.side (hPost slot hi)).trans (hS.trans (congrArg Leg.side (hPre slot hi))),
      (congrArg Leg.entryK (hPost slot hi)).trans (hE.trans (congrArg Leg.entryK (hPre slot hi)))⟩

private theorem mode0_tail_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS oiL' oiS' rL' rS' adlL' adlS' rawAddL rawAddS curSlot freshCtx : UInt64}
    {s t : SvmState} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (hActL : (Leg.read s (legPtrAt fL slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt fS slotS)).active ≠ 0)
    (hPosL : 0 < (Leg.read s (legPtrAt fL slotL)).rawBasis.toNat + rawAddL.toNat)
    (hPosS : 0 < (Leg.read s (legPtrAt fS slotS)).rawBasis.toNat + rawAddS.toNat)
    (hRm : StackRoom s 736)
    (h : (do
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m fL slotL SIDE_LONG rawAddL curSlot
      creditLegRaw m fS slotS SIDE_SHORT rawAddS curSlot
      requirePortfolioIm fL freshCtx curSlot
      requirePortfolioIm fS freshCtx curSlot) s = .ok () t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    legEquityState t fL slotL = legEquityState s fL slotL ∧
    legEquityState t fS slotS = legEquityState s fS slotS ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ StackStep s t 736 ∧
    (InactiveLegsZeroPnl s fL → InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s fS → InactiveLegsZeroPnl t fS) ∧
    CreditLegPost (Market.read s m) s t fL slotL SIDE_LONG ∧
    CreditLegPost (Market.read s m) s t fS slotS SIDE_SHORT := by
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s8, h6, h⟩ := (bind_ok_iff ..).mp h
  have hMkt6 : (do Market.set_oiLong m oiL'
                   Market.set_oiShort m oiS'
                   Market.set_rawBasisLong m rL'
                   Market.set_rawBasisShort m rS'
                   Market.set_adlLong m adlL'
                   Market.set_adlShort m adlS') s = .ok () s8 :=
    (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2, (bind_ok_iff ..).mpr ⟨(), s3, h3,
      (bind_ok_iff ..).mpr ⟨(), s4, h4, (bind_ok_iff ..).mpr ⟨(), s5, h5, h6⟩⟩⟩⟩⟩
  obtain ⟨hEqL8, hEqS8, hLgL8, hLgS8, hM8, hW8, hSp8, hLL8, hLS8⟩ := mkt6_equity qf hMkt6
  have hRm8 : StackRoom s8 736 := StackRoom.of_sp_eq hRm hSp8
  obtain ⟨_, s9, hCrL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s10, hCrS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s11, hImL, hImS⟩ := (bind_ok_iff ..).mp h
  have hActL8 : (Leg.read s8 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL8 slotL hiL]
    exact hActL
  obtain ⟨hEqL9, hEqS9, hLgL9, hLgS9, hM9, hW9, hStk9, hCL9, hLS9, hCrPostL⟩ :=
    creditLegRaw_quad_equity qf hiL hActL8 (hRm8.mono (by omega)) hCrL
  have hRm9 : StackRoom s9 696 := hStk9.room_after hRm8
  have hActS9 : (Leg.read s9 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS9 slotS hiS, hLS8 slotS hiS]
    exact hActS
  obtain ⟨hEqS10, hEqL10, hLgS10, hLgL10, hM10, hW10s, hStk10, hCS10, hLL10, hCrPostS⟩ :=
    creditLegRaw_quad_equity qf.swap hiS hActS9 (hRm9.mono (by omega)) hCrS
  have hRm10 : StackRoom s10 656 := hStk10.room_after hRm9
  obtain ⟨hEqL11, hEqS11, hLgL11, hLgS11, hM11, hW11, hStk11, hLL11, hLS11⟩ :=
    requireIm_quad_clean qf qf.pfL (hRm10.mono (by omega)) hImL
  have hRm11 : StackRoom s11 336 := hStk11.room_after hRm10
  obtain ⟨hEqL12, hEqS12, hLgL12, hLgS12, hM12, hW12, hStk12, hLL12, hLS12⟩ :=
    requireIm_quad_clean qf qf.pfS (hRm11.mono (by omega)) hImS
  have hPosL8 : 0 < (Leg.read s8 (legPtrAt fL slotL)).rawBasis.toNat + rawAddL.toNat := by
    rw [hLL8 slotL hiL]
    exact hPosL
  have hPosS9 : 0 < (Leg.read s9 (legPtrAt fS slotS)).rawBasis.toNat + rawAddS.toNat := by
    rw [hLS9 slotS hiS, hLS8 slotS hiS]
    exact hPosS
  exact ⟨by rw [hEqL12, hEqL11, hEqL10, hEqL9, hEqL8], by rw [hEqS12, hEqS11, hEqS10, hEqS9, hEqS8],
    by rw [hLgL12 slotL hiL, hLgL11 slotL hiL, hLgL10 slotL hiL, hLgL9, hLgL8 slotL hiL],
    by rw [hLgS12 slotS hiS, hLgS11 slotS hiS, hLgS10, hLgS9 slotS hiS, hLgS8 slotS hiS],
    hM12 ▸ hM11 ▸ hM10.trans (hM9.trans hM8),
    (((hW8.trans_same hW9).trans_same (quadWall_swap hW10s)).trans_same hW11).trans_same hW12,
    ((StackStep.of_sp_eq 0 hSp8).trans (hStk9.trans (hStk10.trans (hStk11.trans hStk12)))).mono (by omega),
    fun hCL => ((hCL9 hPosL8 (hCL.of_legs_eq hLL8)).of_legs_eq hLL10).of_legs_eq (hLL11.trans hLL12),
    fun hCS => (hCS10 hPosS9 ((hCS.of_legs_eq hLS8).of_legs_eq hLS9)).of_legs_eq (hLS11.trans hLS12),
    creditPost_congr hM8 hLL8 ((LegsEq.trans hLL10 hLL11).trans hLL12) hiL hCrPostL,
    creditPost_congr (hM9.trans hM8) (hLS8.trans hLS9) (hLS11.trans hLS12) hiS hCrPostS⟩

theorem mode0_mid_fee {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS qty px curSlot freshCtx : UInt64} {s5 t : SvmState}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (hActL : (Leg.read s5 (legPtrAt fL slotL)).active ≠ 0)
    (hActS : (Leg.read s5 (legPtrAt fS slotS)).active ≠ 0)
    (hRm5 : StackRoom s5 856)
    (h : (do
      let oiL ← Market.get_oiLong m
      let oiS ← Market.get_oiShort m
      let rL  ← Market.get_rawBasisLong m
      let rS  ← Market.get_rawBasisShort m
      let maxOi ← Market.get_maxOi m
      let oiL' ← checkedAdd64 oiL qty
      let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← Market.get_markPrice m
      let maxOi' := if oiL' > oiS' then oiL' else oiS'
      let openNot ← mulDiv64Ceil maxOi' markP POS_SCALE
      SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← postAdlRawAddU64 qty oiL rL
      let rawAddS ← postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL
      let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let adlL' ← deriveAdlU64 oiL' rL'
      let adlS' ← deriveAdlU64 oiS' rS'
      let newRawL ← checkedAdd64 (← Leg.get_rawBasis (legPtrAt fL slotL)) rawAddL
      let newRawS ← checkedAdd64 (← Leg.get_rawBasis (legPtrAt fS slotS)) rawAddS
      SolanaM.require ((← legCloseCap newRawL oiL' rL') > 0 &&
                       (← legCloseCap newRawS oiS' rS') > 0) PErr.invalidParams
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cL ← PortfolioHeader.get_capital fL
        let cS ← PortfolioHeader.get_capital fS
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital fL (cL - fee)
        PortfolioHeader.set_capital fS (cS - fee)
        creditTradeFee d m (← checkedAdd64 fee fee)
        updatePremiumEwma m qty px markP maxOi'
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m fL slotL SIDE_LONG rawAddL curSlot
      creditLegRaw m fS slotS SIDE_SHORT rawAddS curSlot
      requirePortfolioIm fL freshCtx curSlot
      requirePortfolioIm fS freshCtx curSlot) s5 = .ok () t) :
    let f := tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps
    portfolioEquityState t fL + f = portfolioEquityState s5 fL ∧
    portfolioEquityState t fS + f = portfolioEquityState s5 fS ∧
    legEquityState t fL slotL + f = legEquityState s5 fL slotL ∧
    legEquityState t fS slotS + f = legEquityState s5 fS slotS ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s5 m) ∧
    MemStackOr s5 t (QuadWall d m fL fS) ∧ StackStep s5 t 856 ∧
    (InactiveLegsZeroPnl s5 fL → InactiveLegsZeroPnl t fL) ∧
    (InactiveLegsZeroPnl s5 fS → InactiveLegsZeroPnl t fS) ∧
    CreditLegPost (Market.read s5 m) s5 t fL slotL SIDE_LONG ∧
    CreditLegPost (Market.read s5 m) s5 t fS slotS SIDE_SHORT := by
  svm_symexec h 13 using [postAdl_frame]
  svm_symexec h 10 using [postAdl_frame, deriveAdl_frame']
  obtain ⟨hEqL5a0, hEqS5a0, hLgL5a0, hLgS5a0, hM5a0, hW5a0, hLL5a0, hLS5a0, _, _⟩ := pure_of_symFrame qf hRm5.2 hframe
  have hRm5a0 : StackRoom s5₅ 816 := hstack.room_after (need := 816) (hRm5.mono (by omega))
  obtain ⟨capL, s5₆, hCapL, h⟩ := (bind_ok_iff ..).mp h
  have hPosCL := legCloseCap_pos (hRm5a0.mono (by decide)).1 hRm5a0.2 hCapL
  obtain ⟨hFrCL, hStkCL⟩ := legCloseCap_frame (hRm5a0.mono (by decide)).1 hRm5a0.2 hCapL
  have hRm5₆ : StackRoom s5₆ 808 := hStkCL.room_after hRm5a0
  obtain ⟨capS, s5₇, hCapS, h⟩ := (bind_ok_iff ..).mp h
  have hPosCS := legCloseCap_pos (hRm5₆.mono (by decide)).1 hRm5₆.2 hCapS
  obtain ⟨hFrCS, hStkCS⟩ := legCloseCap_frame (hRm5₆.mono (by decide)).1 hRm5₆.2 hCapS
  obtain ⟨hCapPosB, h⟩ := SvmPeel.bind_require_ok h
  have hCapPos : capL > 0 ∧ capS > 0 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCapPosB
    exact hCapPosB
  obtain ⟨hEqL5b, hEqS5b, hLgL5b, hLgS5b, hM5b, hW5b, hLL5b, hLS5b, _, _⟩ := pure_of_symFrame qf hRm5a0.2 hFrCL
  obtain ⟨hEqL5c, hEqS5c, hLgL5c, hLgS5c, hM5c, hW5c, hLL5c, hLS5c, _, _⟩ := pure_of_symFrame qf hRm5₆.2 hFrCS
  have hEqL5a : portfolioEquityState s5₇ fL = portfolioEquityState s5 fL := hEqL5c.trans (hEqL5b.trans hEqL5a0)
  have hEqS5a : portfolioEquityState s5₇ fS = portfolioEquityState s5 fS := hEqS5c.trans (hEqS5b.trans hEqS5a0)
  have hLgL5a : ∀ j : UInt64, j.toNat < 8 → legEquityState s5₇ fL j = legEquityState s5 fL j :=
    fun j hj => (hLgL5c j hj).trans ((hLgL5b j hj).trans (hLgL5a0 j hj))
  have hLgS5a : ∀ j : UInt64, j.toNat < 8 → legEquityState s5₇ fS j = legEquityState s5 fS j :=
    fun j hj => (hLgS5c j hj).trans ((hLgS5b j hj).trans (hLgS5a0 j hj))
  have hM5a : Market.read s5₇ m = Market.read s5 m := hM5c.trans (hM5b.trans hM5a0)
  have hW5a : MemStackOr s5 s5₇ (QuadWall d m fL fS) := (hW5a0.trans_same hW5b).trans_same hW5c
  have hLL5a : LegsEq s5 s5₇ fL := (hLL5a0.trans hLL5b).trans hLL5c
  have hLS5a : LegsEq s5 s5₇ fS := (hLS5a0.trans hLS5b).trans hLS5c
  have hStk5a : StackStep s5 s5₇ 56 := (hstack.trans (hStkCL.trans hStkCS)).mono (by omega)
  have hRm5a : StackRoom s5₇ 800 := hStk5a.room_after (need := 800) (hRm5.mono (by omega))
  have hSp5a := hRm5a.1
  obtain ⟨bps, sBps, hRdBps, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hSbps⟩ := (loadU64_ok_iff ..).mp hRdBps
  subst sBps
  obtain ⟨fee, s6, hFeeC, h⟩ := (bind_ok_iff ..).mp h
  have hFeeVal : fee.toNat = tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps := by
    have hF := fee_eq_tradeFeeNat (by omega) hFeeC
    change fee.toNat = tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5₇ m).tradeFeeBps at hF
    rw [hM5a] at hF
    exact hF
  obtain ⟨hFr6, hStk6⟩ := marginReq_frame (by omega) hRm5a.2 hFeeC
  obtain ⟨hEqL6, hEqS6, hLgL6, hLgS6, hM6, hW6, hLL6, hLS6, _, _⟩ := pure_of_symFrame qf hRm5a.2 hFr6
  have hRm6 : StackRoom s6 784 := hStk6.room_after hRm5a
  have hFeeStep : ∃ s7, (do
        Market.set_oiLong m (s5.readU64 (m + Market.oiLongOff) + qty)
        Market.set_oiShort m (s5.readU64 (m + Market.oiShortOff) + qty)
        Market.set_rawBasisLong m (s5.readU64 (m + Market.rawBasisLongOff) + rawAddL)
        Market.set_rawBasisShort m (s5.readU64 (m + Market.rawBasisShortOff) + rawAddS)
        Market.set_adlLong m adlL'
        Market.set_adlShort m adlS'
        creditLegRaw m fL slotL SIDE_LONG rawAddL curSlot
        creditLegRaw m fS slotS SIDE_SHORT rawAddS curSlot
        requirePortfolioIm fL freshCtx curSlot
        requirePortfolioIm fS freshCtx curSlot) s7 = .ok () t ∧
      portfolioEquityState s7 fL + fee.toNat = portfolioEquityState s6 fL ∧
      portfolioEquityState s7 fS + fee.toNat = portfolioEquityState s6 fS ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState s7 fL j + fee.toNat = legEquityState s6 fL j) ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState s7 fS j + fee.toNat = legEquityState s6 fS j) ∧
      MktPriceBpsKEq (Market.read s7 m) (Market.read s6 m) ∧
      MemStackOr s6 s7 (QuadWall d m fL fS) ∧ StackStep s6 s7 48 ∧
      LegsEq s6 s7 fL ∧ LegsEq s6 s7 fS := by
    by_cases hPos : fee > 0
    · rw [ite_eq_left hPos] at h
      exact mode0_fee_pos_block qf (hRm6.mono (by omega)) h
    · rw [ite_eq_right hPos] at h
      have hZ : fee.toNat = 0 := by
        have : ¬ (0 < fee.toNat) := fun hlt => hPos (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega
      exact ⟨s6, h, by rw [hZ, Nat.add_zero], by rw [hZ, Nat.add_zero],
        fun _ _ => by rw [hZ, Nat.add_zero], fun _ _ => by rw [hZ, Nat.add_zero],
        MktPriceBpsKEq.refl _, MemStackOr.refl _ _, StackStep.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s7, h, hEqL7, hEqS7, hLgL7, hLgS7, hM7, hW7, hStk7, hLL7, hLS7⟩ := hFeeStep
  have hRm7 : StackRoom s7 736 := hStk7.room_after hRm6
  have hLL57 : LegsEq s5 s7 fL := (hLL5a.trans hLL6).trans hLL7
  have hLS57 : LegsEq s5 s7 fS := (hLS5a.trans hLS6).trans hLS7
  have hActL7 : (Leg.read s7 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hLL57 slotL hiL]
    exact hActL
  have hActS7 : (Leg.read s7 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hLS57 slotS hiS]
    exact hActS
  have hPosNew : 0 < (Leg.read s7 (legPtrAt fL slotL)).rawBasis.toNat + rawAddL.toNat ∧
      0 < (Leg.read s7 (legPtrAt fS slotS)).rawBasis.toNat + rawAddS.toNat := by
    have hPosL' := hPosCL hCapPos.1
    have hPosS' := hPosCS hCapPos.2
    rw [MathAuto.toNat_add_eq hadd_4] at hPosL'
    rw [MathAuto.toNat_add_eq hadd_5] at hPosS'
    have hL55 : s5₅.readU64 (legPtrAt fL slotL + Leg.rawBasisOff) = (Leg.read s5 (legPtrAt fL slotL)).rawBasis :=
      congrArg Leg.rawBasis (hLL5a0 slotL hiL)
    have hS55 : s5₅.readU64 (legPtrAt fS slotS + Leg.rawBasisOff) = (Leg.read s5 (legPtrAt fS slotS)).rawBasis :=
      congrArg Leg.rawBasis (hLS5a0 slotS hiS)
    rw [hLL57 slotL hiL, hLS57 slotS hiS]
    rw [hL55] at hPosL'
    rw [hS55] at hPosS'
    exact ⟨hPosL', hPosS'⟩
  obtain ⟨hEqL8, hEqS8, hLgL8, hLgS8, hM8, hW8, hStk8, hCL8, hCS8, hCrL8, hCrS8⟩ :=
    mode0_tail_equity qf hiL hiS hActL7 hActS7 hPosNew.1 hPosNew.2 hRm7 h
  have hM75 : MktPriceBpsKEq (Market.read s7 m) (Market.read s5 m) :=
    hM7.trans (hM6 ▸ hM5a ▸ MktPriceBpsKEq.refl _)
  have hEqLF : portfolioEquityState t fL +
      tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps = portfolioEquityState s5 fL := by
    rw [← hFeeVal, hEqL8, ← hEqL5a, ← hEqL6]
    exact hEqL7
  have hEqSF : portfolioEquityState t fS +
      tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps = portfolioEquityState s5 fS := by
    rw [← hFeeVal, hEqS8, ← hEqS5a, ← hEqS6]
    exact hEqS7
  have hLgLF : legEquityState t fL slotL +
      tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps = legEquityState s5 fL slotL := by
    rw [← hFeeVal, hLgL8, ← hLgL5a slotL hiL, ← hLgL6 slotL hiL]
    exact hLgL7 slotL hiL
  have hLgSF : legEquityState t fS slotS +
      tradeFeeNat qty (Market.read s5 m).markPrice (Market.read s5 m).tradeFeeBps = legEquityState s5 fS slotS := by
    rw [← hFeeVal, hLgS8, ← hLgS5a slotS hiS, ← hLgS6 slotS hiS]
    exact hLgS7 slotS hiS
  exact ⟨hEqLF, hEqSF, hLgLF, hLgSF, hM8.trans hM75,
    ((hW5a.trans_same hW6).trans_same hW7).trans_same hW8,
    (hStk5a.trans (hStk6.trans (hStk7.trans hStk8))).mono (by omega),
    fun hCL5 => hCL8 (hCL5.of_legs_eq hLL57), fun hCS5 => hCS8 (hCS5.of_legs_eq hLS57),
    creditPost_congr hM75 hLL57 (fun _ _ => rfl) hiL hCrL8,
    creditPost_congr hM75 hLS57 (fun _ _ => rfl) hiS hCrS8⟩

#print axioms mode0_mid_fee
#print axioms creditPost_congr
end Percolator.Verify.TypedOpenStepTradeMode0Helpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeMode0Helpers."
