import Percolator.Verify.TypedOpenSettleEquity
import Percolator.Verify.TypedLiqMode1Helpers2
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedOpenOwnerScopedNi

namespace Percolator.Verify.TypedOpenStepTradeDefs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenOwnerScopedNi

/-- Exact trade-fee formula matching `computeMarginReq_exact`. -/
def tradeFeeNat (qty markPrice bps : UInt64) : Nat :=
  if qty = 0 then 0
  else (((qty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * bps.toNat +
    BPS_DEN.toNat - 1) / BPS_DEN.toNat

/-- Market fields governing settlement, spread clamping, and trade fees. -/
def MktPriceBpsKEq (m1 m2 : Market) : Prop :=
  m1.markPrice = m2.markPrice ∧ m1.imBps = m2.imBps ∧ m1.mmBps = m2.mmBps ∧
  m1.tradeFeeBps = m2.tradeFeeBps ∧ m1.kLong = m2.kLong ∧ m1.kShort = m2.kShort

theorem MktPriceBpsKEq.refl (m : Market) : MktPriceBpsKEq m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem MktPriceBpsKEq.trans {a b c : Market} (h1 : MktPriceBpsKEq a b) (h2 : MktPriceBpsKEq b c) :
    MktPriceBpsKEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

/-- Value-level spread transfer rule for `applyExecSpread`: equity changes by `±spread` where
`spread = ⌈qty * |execPrice - markP| / POS_SCALE⌉`, and when `clampSpread = true`,
`|execPrice - markP| ≤ ⌊markP * (imBps - mmBps) / BPS_DEN⌋`. -/
def SpreadDelta (m : Market) (qty execPrice : UInt64) (clampSpread : Bool) (ePre ePost : Nat) : Prop :=
  (execPrice = 0 ∨ execPrice = m.markPrice → ePost = ePre) ∧
  (execPrice ≠ 0 ∧ execPrice ≠ m.markPrice →
    (clampSpread = true →
      priceDistance execPrice m.markPrice ≤
        m.markPrice.toNat * (m.imBps - m.mmBps).toNat / BPS_DEN.toNat) ∧
    let spread := (qty.toNat * priceDistance execPrice m.markPrice + POS_SCALE.toNat - 1) / POS_SCALE.toNat
    ePost + spread = ePre ∨ ePost = ePre + spread)

/-- Value-level equity rule for one `tradeCore` sub-step on market `m` with settled leg `L`:
mark settlement at `m`, followed by `±spread` (`SpreadDelta`), followed by `-fee` (`0` or `tradeFeeNat`). -/
def TradeSubStepEquityRule (m : Market) (L : Leg) (qty execPrice : UInt64) (clampSpread : Bool)
    (ePre ePost : Nat) : Prop :=
  ∃ (eSet eSpr fee : Nat),
    (eSet = ePre ∨ MarkSettleEquityRule m L 0 ePre eSet) ∧
    SpreadDelta m qty execPrice clampSpread eSet eSpr ∧
    (fee = 0 ∨ fee = tradeFeeNat qty m.markPrice m.tradeFeeBps) ∧
    ePost + fee = eSpr

/-- Value-level equity rule for a `tradeCore` or netted `tradeNettedCore` fill on market `m`:
a finite chain of `TradeSubStepEquityRule`s whose quantities sum to `qty`. Every open/hand-off
sub-step enforces `clampSpread = true` while close sub-steps inherit `clampClose`. -/
inductive TradeFillEquityRule (m : Market) (execPrice : UInt64) (clampClose : Bool) :
    Nat → Nat → Nat → Prop where
  | nil (e : Nat) : TradeFillEquityRule m execPrice clampClose 0 e e
  | cons {q1 q2 e0 e1 e2 : Nat} {L : Leg} {qty1 : UInt64} {clamp : Bool}
      (hq1 : qty1.toNat = q1) (hClamp : clamp = true ∨ clamp = clampClose)
      (hStep : TradeSubStepEquityRule m L qty1 execPrice clamp e0 e1)
      (hRest : TradeFillEquityRule m execPrice clampClose q2 e1 e2) :
      TradeFillEquityRule m execPrice clampClose (q1 + q2) e0 e2

theorem TradeSubStepEquityRule.congr_mkt {m1 m2 : Market} {L : Leg} {qty execPrice : UInt64}
    {cl : Bool} {a b : Nat} (hm : MktPriceBpsKEq m1 m2)
    (h : TradeSubStepEquityRule m1 L qty execPrice cl a b) :
    TradeSubStepEquityRule m2 L qty execPrice cl a b := by
  obtain ⟨eSet, eSpr, fee, hSet, hSpr, hFee, hEq⟩ := h
  refine ⟨eSet, eSpr, fee, ?_, ?_, ?_, hEq⟩
  · rcases hSet with rfl | hM
    · exact Or.inl rfl
    · right
      unfold MarkSettleEquityRule at hM ⊢
      rw [← hm.2.2.2.2.1, ← hm.2.2.2.2.2]
      exact hM
  · unfold SpreadDelta at hSpr ⊢
    rw [← hm.1, ← hm.2.1, ← hm.2.2.1]
    exact hSpr
  · unfold tradeFeeNat at hFee ⊢
    rw [← hm.1, ← hm.2.2.2.1]
    exact hFee

theorem TradeFillEquityRule.congr_mkt {m1 m2 : Market} {execPrice : UInt64} {cl : Bool}
    {q a b : Nat} (hm : MktPriceBpsKEq m1 m2)
    (h : TradeFillEquityRule m1 execPrice cl q a b) :
    TradeFillEquityRule m2 execPrice cl q a b := by
  induction h with
  | nil e => exact .nil e
  | cons hq1 hCl hSt _ ih => exact .cons hq1 hCl (hSt.congr_mkt hm) ih

theorem TradeFillEquityRule.single {m : Market} {L : Leg} {qty execPrice : UInt64}
    {cl cl0 : Bool} {a b : Nat}
    (hCl : cl = true ∨ cl = cl0) (hSt : TradeSubStepEquityRule m L qty execPrice cl a b) :
    TradeFillEquityRule m execPrice cl0 qty.toNat a b := by
  have h := TradeFillEquityRule.cons (q2 := 0) (e2 := b) rfl hCl hSt (.nil b)
  rwa [Nat.add_zero] at h

#print axioms TradeFillEquityRule.congr_mkt
end Percolator.Verify.TypedOpenStepTradeDefs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeDefs."
