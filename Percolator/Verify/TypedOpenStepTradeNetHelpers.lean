import Percolator.Verify.TypedOpenStepTradeMode23

namespace Percolator.Verify.TypedOpenStepTradeNetHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeCore
open Percolator.Verify.TypedOpenStepTradeM01 Percolator.Verify.TypedOpenStepTradeCoreEq
open Percolator.Verify.TypedOpenStepTradeMode0Helpers Percolator.Verify.TypedOpenStepTradeMode01
open Percolator.Verify.TypedOpenStepTradeMode23Helpers Percolator.Verify.TypedOpenStepTradeMode23

private theorem rule_of {W : Ptr → Prop} {k : Nat} {s s' : SvmState}
    (f : AccountFrameAuto.StepFrame W k s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f

private theorem findLeg_rule {s s' : SvmState} {β : Type} {p mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, FirstRes (LegMatch s p mid) 0 v ∧ f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, hv⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, hv, e ▸ h2⟩

theorem legCloseCapU64_frame {m p mid : Ptr} {side : UInt8} {r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCapU64 m p mid side s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem readU64_eq_of_memBelowSpOr {d m fL fS sub : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMem : SymExec.MemBelowSpOr s t (QuadWall d m fL fS)) :
    (TradeArgs.read t sub).execPrice = (TradeArgs.read s sub).execPrice := by
  have hDisj : ∀ x : Ptr, inSpanNat (sub + TradeArgs.execPriceOff) 8 x →
      ¬ (x.toNat < s.stackSp.toNat ∨ QuadWall d m fL fS x) := by
    intro x hx hbad
    have hOff : (sub + TradeArgs.execPriceOff).toNat = sub.toNat + 24 := by
      have h24 : TradeArgs.execPriceOff.toNat = 24 := rfl
      have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      rw [UInt64.toNat_add, h24, Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    rcases hbad with hlt | hq
    · omega
    · have hHi := qf.pfL.vd.1
      have hHm := qf.pfL.vm.1
      have hHl := qf.pfL.vp.1
      have hHs := qf.pfS.vp.1
      rcases hq with hd | hm | hl | hs
      · exact absurd hd.1 (by omega)
      · exact absurd hm.1 (by omega)
      · exact absurd hl.1 (by omega)
      · exact absurd hs.1 (by omega)
  exact readU64_eq_of_mem_agree (by
    have h24 : TradeArgs.execPriceOff.toNat = 24 := rfl
    have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rw [UInt64.toNat_add, h24, Nat.mod_eq_of_lt (by omega)]
    omega) (fun x hx => hMem x (hDisj x hx))

theorem tradeCore_preserves_subPx {d m fL fS sub : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 3368)
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (h : tradeCore d m fL fS sub s = .ok () t) :
    (TradeArgs.read t sub).execPrice = (TradeArgs.read s sub).execPrice := by
  have hDisp : (if (0 : UInt8) == 4 then tradeNettedCore d m (cond true fL fS) (cond true fS fL) sub
      else tradeCore d m (cond true fL fS) (cond true fS fL) sub) s = .ok () t := by
    simpa only [show ((0 : UInt8) == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.cond_true] using h
  have hTs := (tradeDispatch_spec true qf hSp hDisp).1
  exact readU64_eq_of_memBelowSpOr qf hSubLo hSubHi hTs.frame.mem

theorem netted_sub_eq {d m f1 f2 sub : Ptr} (qf : QuadFrame d m f1 f2)
    {md : UInt8} {q px : UInt64} {cl : Bool} {k : Unit → SolanaM Unit} {s t : SvmState}
    (hMd : md = 0 ∨ md = 2 ∨ md = 3)
    (hSp : StackRoom s 3368) (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hPx : (TradeArgs.read s sub).execPrice = px)
    (h : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m f1 f2 sub >>= k) s = .ok () t) :
    ∃ s', k () s' = .ok () t ∧
      (InactiveLegsZeroPnl s f1 →
        TradeFillEquityRule (Market.read s m) px cl 1 q.toNat
          (PortfolioSnap.ofState s f1) (PortfolioSnap.ofState s' f1) ∧
        InactiveLegsZeroPnl s' f1) ∧
      (InactiveLegsZeroPnl s f2 →
        TradeFillEquityRule (Market.read s m) px cl 1 q.toNat
          (PortfolioSnap.ofState s f2) (PortfolioSnap.ofState s' f2) ∧
        InactiveLegsZeroPnl s' f2) ∧
      MktPriceBpsKEq (Market.read s' m) (Market.read s m) ∧
      MemStackOr s s' (QuadWall d m f1 f2) ∧ StackStep s s' 1056 ∧
      (TradeArgs.read s' sub).execPrice = px := by
  have hHi := hSp.2
  svm_symexec h 2
  obtain ⟨_, s', hc, hK⟩ := (bind_ok_iff ..).mp h
  have hSubMem : MemStackOr s s₂ (fun _ => False) := by
    have hM : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₂ (fun _ => False) := by
      change SymExec.MemBelowBoundOr _ _ _ _
      svm_frame_close
    exact hM.to_memStackOr (Nat.le_refl _)
  obtain ⟨_, _, _, _, hMk, hL1, hL2, hSnap1, hSnap2⟩ := pure_step_quad qf hSubMem
  have hW0 : MemStackOr s s₂ (QuadWall d m f1 f2) := hSubMem.weaken fun _ b => b.elim
  have hSpEq : s₂.stackSp = s.stackSp := UInt64.toNat_inj.mp (by
    have h1 := hstack.1
    have h2 := hstack.2
    omega)
  have hRm2 : StackRoom s₂ 3368 := StackRoom.of_sp_eq hSp hSpEq
  have hPx2 : (TradeArgs.read s₂ sub).execPrice = px := by
    have hEq : s₂.readU64 (sub + TradeArgs.execPriceOff) = s.readU64 (sub + TradeArgs.execPriceOff) := by
      svm_frame_close
    exact hEq.trans hPx
  have hQ2 : (TradeArgs.read s₂ sub).qty = q := by
    change s₂.readU64 (sub + TradeArgs.qtyOff) = q
    svm_frame_close
  have hMd2 : (TradeArgs.read s₂ sub).mode = md := by
    change s₂.readU8 (sub + TradeArgs.modeOff) = md
    svm_frame_close
  have hSubPx' : (TradeArgs.read s' sub).execPrice = px :=
    (tradeCore_preserves_subPx qf hRm2 (hSpEq ▸ hSubLo) hSubHi hc).trans hPx2
  have hCore : (InactiveLegsZeroPnl s₂ f1 →
        TradeFillEquityRule (Market.read s₂ m) px true 1 q.toNat
          (PortfolioSnap.ofState s₂ f1) (PortfolioSnap.ofState s' f1) ∧ InactiveLegsZeroPnl s' f1) ∧
      (InactiveLegsZeroPnl s₂ f2 →
        TradeFillEquityRule (Market.read s₂ m) px true 1 q.toNat
          (PortfolioSnap.ofState s₂ f2) (PortfolioSnap.ofState s' f2) ∧ InactiveLegsZeroPnl s' f2) ∧
      MktPriceBpsKEq (Market.read s' m) (Market.read s₂ m) ∧
      MemStackOr s₂ s' (QuadWall d m f1 f2) ∧ StackStep s₂ s' 1056 := by
    rcases hMd with rfl | h23
    · have h0 := tradeCore_mode0_equity qf (hRm2.mono (by omega)) hMd2 hc
      rw [hPx2, hQ2] at h0
      exact h0
    · have h23' := tradeCore_mode23_equity qf (hRm2.mono (by omega))
        (h23.imp (fun e => hMd2.trans e) (fun e => hMd2.trans e)) hc
      rw [hPx2, hQ2] at h23'
      exact h23'
  obtain ⟨hF1, hF2, hM', hW', hStk'⟩ := hCore
  rw [hMk, hSnap1] at hF1
  rw [hMk, hSnap2] at hF2
  exact ⟨s', hK, fun hc => ⟨TradeFillEquityRule.of_clamp_true (hF1 (hc.of_legs_eq hL1)).1, (hF1 (hc.of_legs_eq hL1)).2⟩,
    fun hc => ⟨TradeFillEquityRule.of_clamp_true (hF2 (hc.of_legs_eq hL2)).1, (hF2 (hc.of_legs_eq hL2)).2⟩,
    hMk ▸ hM', hW0.trans_same hW', ⟨hSpEq ▸ hStk'.1, hSpEq ▸ hStk'.2⟩, hSubPx'⟩

theorem netted_sub_m1 {d m fB fS sub : Ptr} (qf : QuadFrame d m fB fS)
    {aw : UInt8} {q px : UInt64} {k : Unit → SolanaM Unit} {s t : SvmState}
    (hSp : StackRoom s 3368) (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hPx : (TradeArgs.read s sub).execPrice = px)
    (h : (TradeArgs.set_mode sub 1 >>= fun _ => TradeArgs.set_allowWideClose sub aw >>= fun _ =>
      TradeArgs.set_qty sub q >>= fun _ => tradeCore d m fS fB sub >>= k) s = .ok () t) :
    ∃ s', k () s' = .ok () t ∧
      (InactiveLegsZeroPnl s fB →
        TradeFillEquityRule (Market.read s m) px (aw == 0) 1 q.toNat
          (PortfolioSnap.ofState s fB) (PortfolioSnap.ofState s' fB) ∧ InactiveLegsZeroPnl s' fB) ∧
      (InactiveLegsZeroPnl s fS →
        TradeFillEquityRule (Market.read s m) px (aw == 0) 1 q.toNat
          (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState s' fS) ∧ InactiveLegsZeroPnl s' fS) ∧
      MktPriceBpsKEq (Market.read s' m) (Market.read s m) ∧
      MemStackOr s s' (QuadWall d m fB fS) ∧ StackStep s s' 1056 ∧
      (TradeArgs.read s' sub).execPrice = px := by
  have hHi := hSp.2
  svm_symexec h 3
  obtain ⟨_, s', hc, hK⟩ := (bind_ok_iff ..).mp h
  have hSubMem : MemStackOr s s₃ (fun _ => False) := by
    have hM : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₃ (fun _ => False) := by
      change SymExec.MemBelowBoundOr _ _ _ _
      svm_frame_close
    exact hM.to_memStackOr (Nat.le_refl _)
  obtain ⟨_, _, _, _, hMk, hLB, hLS, hSnapB, hSnapS⟩ := pure_step_quad qf hSubMem
  have hW0 : MemStackOr s s₃ (QuadWall d m fB fS) := hSubMem.weaken fun _ b => b.elim
  have hSpEq : s₃.stackSp = s.stackSp := UInt64.toNat_inj.mp (by
    have h1 := hstack.1
    have h2 := hstack.2
    omega)
  have hRm3 : StackRoom s₃ 3368 := StackRoom.of_sp_eq hSp hSpEq
  have hPx3 : (TradeArgs.read s₃ sub).execPrice = px := by
    have hEq : s₃.readU64 (sub + TradeArgs.execPriceOff) = s.readU64 (sub + TradeArgs.execPriceOff) := by
      svm_frame_close
    exact hEq.trans hPx
  have hAw3 : (TradeArgs.read s₃ sub).allowWideClose = aw := by
    change s₃.readU8 (sub + TradeArgs.allowWideCloseOff) = aw
    svm_frame_close
  have hQ3 : (TradeArgs.read s₃ sub).qty = q := by
    change s₃.readU64 (sub + TradeArgs.qtyOff) = q
    svm_frame_close
  have hMd3 : (TradeArgs.read s₃ sub).mode = 1 := by
    change s₃.readU8 (sub + TradeArgs.modeOff) = 1
    svm_frame_close
  have hSubPx' : (TradeArgs.read s' sub).execPrice = px :=
    (tradeCore_preserves_subPx qf.swap hRm3 (hSpEq ▸ hSubLo) hSubHi hc).trans hPx3
  obtain ⟨hFS, hFB, hMc, hWcs, hStkc⟩ := tradeCore_mode1_equity qf.swap (hRm3.mono (by omega)) hMd3 hc
  rw [hPx3, hAw3, hQ3, hMk, hSnapB] at hFB
  rw [hPx3, hAw3, hQ3, hMk, hSnapS] at hFS
  exact ⟨s', hK, fun hc => hFB (hc.of_legs_eq hLB), fun hc => hFS (hc.of_legs_eq hLS),
    hMk ▸ hMc, hW0.trans_same (quadWall_swap hWcs), ⟨hSpEq ▸ hStkc.1, hSpEq ▸ hStkc.2⟩, hSubPx'⟩

#print axioms netted_sub_eq
#print axioms netted_sub_m1
end Percolator.Verify.TypedOpenStepTradeNetHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeNetHelpers."