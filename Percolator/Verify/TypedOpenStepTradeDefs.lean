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

/-- Market fields governing settlement, spread clamping, trade fees, and leg matching. -/
def MktPriceBpsKEq (m1 m2 : Market) : Prop :=
  m1.markPrice = m2.markPrice ∧ m1.imBps = m2.imBps ∧ m1.mmBps = m2.mmBps ∧
  m1.tradeFeeBps = m2.tradeFeeBps ∧ m1.kLong = m2.kLong ∧ m1.kShort = m2.kShort ∧
  m1.marketId = m2.marketId

theorem MktPriceBpsKEq.refl (m : Market) : MktPriceBpsKEq m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem MktPriceBpsKEq.trans {a b c : Market} (h1 : MktPriceBpsKEq a b) (h2 : MktPriceBpsKEq b c) :
    MktPriceBpsKEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
    h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2⟩

/-- Snapshot of a portfolio header and all 8 leg slots, bridging `SvmState` and `ChainAcct`. -/
structure PortfolioSnap where
  hdr : PortfolioHeader
  legs : Fin 8 → Leg

def PortfolioSnap.ofState (s : SvmState) (p : Ptr) : PortfolioSnap where
  hdr := PortfolioHeader.read s p
  legs j := Leg.read s (legPtrAt p (UInt64.ofNat j.val))

def PortfolioSnap.ofAcct (a : ChainAcct) : PortfolioSnap where
  hdr := pflOf a
  legs j := legOf a j.val

def PortfolioSnap.sumPosPnl (p : PortfolioSnap) : Nat :=
  ((List.range 8).map fun j =>
    if h : j < 8 then (p.legs ⟨j, h⟩).posPnl.toNat else 0).sum

def PortfolioSnap.portfolioEquity (p : PortfolioSnap) : Nat :=
  p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat + p.sumPosPnl

def PortfolioSnap.legEquity (p : PortfolioSnap) (j : Fin 8) : Nat :=
  p.hdr.capital.toNat + (p.legs j).lockedMm.toNat + (p.legs j).posPnl.toNat

theorem PortfolioSnap.ofState_portfolioEquity (s : SvmState) (p : Ptr) :
    (PortfolioSnap.ofState s p).portfolioEquity = portfolioEquityState s p := by
  unfold PortfolioSnap.portfolioEquity PortfolioSnap.sumPosPnl portfolioEquityState
    TypedOpenEquityKernels.sumPosPnl Specs.legSum
  have hMap : (List.range 8).map (fun j =>
      if h : j < 8 then ((PortfolioSnap.ofState s p).legs ⟨j, h⟩).posPnl.toNat else 0) =
      (List.range 8).map (fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat) :=
    List.map_congr_left fun j hj => by
      simp [List.mem_range.mp hj, PortfolioSnap.ofState]
  rw [hMap]
  rfl

theorem PortfolioSnap.ofState_legEquity (s : SvmState) (p : Ptr) (j : Fin 8) :
    (PortfolioSnap.ofState s p).legEquity j = legEquityState s p (UInt64.ofNat j.val) := rfl

theorem PortfolioSnap.ofAcct_portfolioEquity (a : ChainAcct) :
    (PortfolioSnap.ofAcct a).portfolioEquity = TypedOpenEquityKernels.portfolioEquity a := by
  unfold PortfolioSnap.portfolioEquity PortfolioSnap.sumPosPnl TypedOpenEquityKernels.portfolioEquity sumLegPosPnl
  have hMap : (List.range 8).map (fun j =>
      if h : j < 8 then ((PortfolioSnap.ofAcct a).legs ⟨j, h⟩).posPnl.toNat else 0) =
      (List.range 8).map (fun j => (legOf a j).posPnl.toNat) :=
    List.map_congr_left fun j hj => by
      simp [List.mem_range.mp hj, PortfolioSnap.ofAcct]
  rw [hMap]
  rfl

theorem PortfolioSnap.ofAcct_legEquity (a : ChainAcct) (j : Fin 8) :
    (PortfolioSnap.ofAcct a).legEquity j = TypedOpenEquityKernels.legEquity a j.val := rfl

theorem PortfolioSnap.ofState_eq_of_parts {s t : SvmState} {p : Ptr}
    (hHdr : PortfolioHeader.read t p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PortfolioSnap.ofState t p = PortfolioSnap.ofState s p := by
  unfold PortfolioSnap.ofState
  congr 1
  funext j
  exact hLegs (UInt64.ofNat j.val) (Specs.ofNat_lt8 j.isLt)

/-- A leg is settled against market `m` (zero unrealized mark PnL at `m`'s current `kLong`/`kShort`). -/
def LegSettledAt (m : Market) (L : Leg) : Prop :=
  L.active = 0 ∨ L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
  L.entryK = if L.side = SIDE_LONG then m.kLong else m.kShort

theorem LegSettledAt.congr_mkt {m1 m2 : Market} {L : Leg} (hm : MktPriceBpsKEq m1 m2)
    (h : LegSettledAt m1 L) : LegSettledAt m2 L := by
  unfold LegSettledAt at h ⊢
  rw [← hm.2.2.2.2.1, ← hm.2.2.2.2.2.1]
  exact h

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

/-- Value-level equity rule for ONE `tradeCore` sub-step of strictly positive quantity `qty` on
market `m`, transitioning `pPre` to `pPost` on a concrete leg slot `slot : Fin 8`:
- Mark settlement uses exclusively the real pre-state leg `pPre.legs slot` (no-op when inactive,
  exact `MarkSettleEquityRule` on `pPre.legs slot` with `marketId = m.marketId` when active).
- `SpreadDelta` and `-fee` (`0` or `tradeFeeNat`) apply identically to BOTH `portfolioEquity` AND
  `legEquity slot`.
- Post-step: `pPost.legs slot` is `LegSettledAt m` (with `marketId = m.marketId` if active), and
  every sibling leg slot `j ≠ slot` is unchanged (`pPost.legs j = pPre.legs j`). -/
def TradeSubStepEquityRule (m : Market) (qty execPrice : UInt64) (clampSpread : Bool)
    (pPre pPost : PortfolioSnap) : Prop :=
  0 < qty.toNat ∧
  ∃ (slot : Fin 8) (eSet eSpr legSet legSpr fee : Nat),
    (((pPre.legs slot).active = 0 ∧ eSet = pPre.portfolioEquity ∧ legSet = pPre.hdr.capital.toNat) ∨
     ((pPre.legs slot).active ≠ 0 ∧ (pPre.legs slot).marketId = m.marketId ∧
       MarkSettleEquityRule m (pPre.legs slot) 0 pPre.portfolioEquity eSet ∧
       MarkSettleEquityRule m (pPre.legs slot) 0 (pPre.legEquity slot) legSet)) ∧
    SpreadDelta m qty execPrice clampSpread eSet eSpr ∧
    SpreadDelta m qty execPrice clampSpread legSet legSpr ∧
    (fee = 0 ∨ fee = tradeFeeNat qty m.markPrice m.tradeFeeBps) ∧
    pPost.portfolioEquity + fee = eSpr ∧
    pPost.legEquity slot + fee = legSpr ∧
    LegSettledAt m (pPost.legs slot) ∧
    ((pPost.legs slot).active ≠ 0 → (pPost.legs slot).marketId = m.marketId) ∧
    (∀ j : Fin 8, j ≠ slot → pPost.legs j = pPre.legs j)

/-- Bounded value-level equity rule for a `tradeCore` (`maxSteps = 1`) or netted `tradeNettedCore`
(`maxSteps = 3`) fill on market `m`: a bounded chain of strictly positive-quantity
`TradeSubStepEquityRule`s summing to `q` over real `PortfolioSnap` states. -/
inductive TradeFillEquityRule (m : Market) (execPrice : UInt64) (clampClose : Bool) :
    Nat → Nat → PortfolioSnap → PortfolioSnap → Prop where
  | nil (steps : Nat) (p : PortfolioSnap) :
      TradeFillEquityRule m execPrice clampClose steps 0 p p
  | cons {steps q1 q2 : Nat} {p0 p1 p2 : PortfolioSnap} {qty1 : UInt64} {clamp : Bool}
      (hq1 : qty1.toNat = q1) (hPos : 0 < q1)
      (hClamp : clamp = true ∨ clamp = clampClose)
      (hStep : TradeSubStepEquityRule m qty1 execPrice clamp p0 p1)
      (hRest : TradeFillEquityRule m execPrice clampClose steps q2 p1 p2) :
      TradeFillEquityRule m execPrice clampClose (steps + 1) (q1 + q2) p0 p2

theorem TradeSubStepEquityRule.congr_mkt {m1 m2 : Market} {qty execPrice : UInt64}
    {cl : Bool} {pPre pPost : PortfolioSnap} (hm : MktPriceBpsKEq m1 m2)
    (h : TradeSubStepEquityRule m1 qty execPrice cl pPre pPost) :
    TradeSubStepEquityRule m2 qty execPrice cl pPre pPost := by
  obtain ⟨hPos, slot, eSet, eSpr, legSet, legSpr, fee, hSet, hSprP, hSprL, hFee, hPostP, hPostL,
    hSett, hMid, hOth⟩ := h
  refine ⟨hPos, slot, eSet, eSpr, legSet, legSpr, fee, ?_, ?_, ?_, ?_, hPostP, hPostL,
    hSett.congr_mkt hm, fun ha => (hMid ha).trans hm.2.2.2.2.2.2, hOth⟩
  · rcases hSet with hInact | ⟨hAct, hMidPre, hMP, hML⟩
    · exact Or.inl hInact
    · right
      refine ⟨hAct, hMidPre.trans hm.2.2.2.2.2.2, ?_, ?_⟩
      · unfold MarkSettleEquityRule at hMP ⊢
        rw [← hm.2.2.2.2.1, ← hm.2.2.2.2.2.1]
        exact hMP
      · unfold MarkSettleEquityRule at hML ⊢
        rw [← hm.2.2.2.2.1, ← hm.2.2.2.2.2.1]
        exact hML
  · unfold SpreadDelta at hSprP ⊢
    rw [← hm.1, ← hm.2.1, ← hm.2.2.1]
    exact hSprP
  · unfold SpreadDelta at hSprL ⊢
    rw [← hm.1, ← hm.2.1, ← hm.2.2.1]
    exact hSprL
  · unfold tradeFeeNat at hFee ⊢
    rw [← hm.1, ← hm.2.2.2.1]
    exact hFee

theorem TradeFillEquityRule.congr_mkt {m1 m2 : Market} {execPrice : UInt64} {cl : Bool}
    {steps q : Nat} {pPre pPost : PortfolioSnap} (hm : MktPriceBpsKEq m1 m2)
    (h : TradeFillEquityRule m1 execPrice cl steps q pPre pPost) :
    TradeFillEquityRule m2 execPrice cl steps q pPre pPost := by
  induction h with
  | nil st p => exact .nil st p
  | cons hq1 hPos hCl hSt _ ih => exact .cons hq1 hPos hCl (hSt.congr_mkt hm) ih

theorem TradeFillEquityRule.mono_steps {m : Market} {execPrice : UInt64} {cl : Bool}
    {s1 s2 q : Nat} {pPre pPost : PortfolioSnap} (hle : s1 ≤ s2)
    (h : TradeFillEquityRule m execPrice cl s1 q pPre pPost) :
    TradeFillEquityRule m execPrice cl s2 q pPre pPost := by
  induction h generalizing s2 with
  | nil _ p => exact .nil s2 p
  | cons hq1 hPos hCl hSt _ ih =>
    cases s2 with
    | zero => omega
    | succ s2' => exact .cons hq1 hPos hCl hSt (ih (by omega))

theorem TradeFillEquityRule.single {m : Market} {qty execPrice : UInt64}
    {cl cl0 : Bool} {p0 p1 : PortfolioSnap}
    (hCl : cl = true ∨ cl = cl0) (hSt : TradeSubStepEquityRule m qty execPrice cl p0 p1) :
    TradeFillEquityRule m execPrice cl0 1 qty.toNat p0 p1 := by
  have h := TradeFillEquityRule.cons (steps := 0) (q2 := 0) (p2 := p1) rfl hSt.1 hCl hSt (.nil 0 p1)
  rwa [Nat.add_zero] at h

theorem TradeFillEquityRule.append {m : Market} {px : UInt64} {cl : Bool}
    {s1 s2 q1 q2 : Nat} {p0 p1 p2 : PortfolioSnap}
    (h1 : TradeFillEquityRule m px cl s1 q1 p0 p1)
    (h2 : TradeFillEquityRule m px cl s2 q2 p1 p2) :
    TradeFillEquityRule m px cl (s1 + s2) (q1 + q2) p0 p2 := by
  induction h1 with
  | nil k =>
    simpa only [Nat.zero_add] using h2.mono_steps (Nat.le_add_left s2 k)
  | @cons st _ _ _ _ _ _ _ hq1 hPos hCl hSt _ ih =>
    have h := TradeFillEquityRule.cons hq1 hPos hCl hSt (ih h2)
    rwa [show st + s2 + 1 = st + 1 + s2 by omega, ← Nat.add_assoc] at h

theorem TradeFillEquityRule.of_clamp_true {m : Market} {px : UInt64} {cl : Bool}
    {steps q : Nat} {p0 p1 : PortfolioSnap}
    (h : TradeFillEquityRule m px true steps q p0 p1) :
    TradeFillEquityRule m px cl steps q p0 p1 := by
  induction h with
  | nil st p => exact .nil st p
  | cons hq1 hPos hCl hSt _ ih =>
    exact .cons hq1 hPos (Or.inl (hCl.elim id id)) hSt ih

/-- Soundness witness against arbitrary equity transitions: when every pre-state leg is settled at
`m`, `execPrice = m.markPrice`, and `m.tradeFeeBps = 0`, any `TradeSubStepEquityRule` preserves
`portfolioEquity` identically and maintains `LegSettledAt m` on all 8 slots. -/
theorem TradeSubStepEquityRule.settled_zero_delta {m : Market} {qty execPrice : UInt64} {cl : Bool}
    {pPre pPost : PortfolioSnap}
    (hSett : ∀ j : Fin 8, LegSettledAt m (pPre.legs j))
    (hPx : execPrice = m.markPrice) (hBps : m.tradeFeeBps = 0)
    (h : TradeSubStepEquityRule m qty execPrice cl pPre pPost) :
    pPost.portfolioEquity = pPre.portfolioEquity ∧
    (∀ j : Fin 8, LegSettledAt m (pPost.legs j)) := by
  obtain ⟨_, slot, eSet, eSpr, _, _, fee, hSet, hSprP, _, hFee, hPostP, _, hSettPost, _, hOth⟩ := h
  have hESet : eSet = pPre.portfolioEquity := by
    rcases hSet with ⟨_, hEq, _⟩ | ⟨hAct, _, hMP, _⟩
    · exact hEq
    · unfold MarkSettleEquityRule at hMP
      rcases hSett slot with h0 | hFl | hR0 | hEk
      · exact absurd h0 hAct
      · simpa only [hFl, true_or, ↓reduceIte] using hMP
      · simpa only [hR0, or_true, ↓reduceIte] using hMP
      · dsimp only at hMP
        by_cases hfr : (pPre.legs slot).side = SIDE_FLAT ∨ (pPre.legs slot).rawBasis = 0
        · simpa only [hfr, ↓reduceIte] using hMP
        · rw [ite_eq_right hfr, hEk] at hMP
          have hIr : ¬ ((if (pPre.legs slot).side = SIDE_LONG then m.kLong else m.kShort) <
              (if (pPre.legs slot).side = SIDE_LONG then m.kLong else m.kShort)) :=
            fun hlt => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hlt)
          simpa only [hIr, ↓reduceIte] using hMP
  have hESpr : eSpr = eSet := hSprP.1 (Or.inr hPx)
  have hFee0 : fee = 0 := by
    rcases hFee with rfl | rfl
    · rfl
    · unfold tradeFeeNat
      by_cases hq : qty = 0
      · simp [hq]
      · simp [hq, hBps, BPS_DEN]
  refine ⟨by omega, fun j => ?_⟩
  by_cases hjs : j = slot
  · subst hjs
    exact hSettPost
  · rw [hOth j hjs]
    exact hSett j

/-- Soundness witness for `TradeFillEquityRule`: no arbitrary `a → b` equity transition is
derivable, since settled portfolios at zero spread and zero fee preserve `portfolioEquity`. -/
theorem TradeFillEquityRule.settled_zero_delta {m : Market} {execPrice : UInt64} {cl : Bool}
    {steps q : Nat} {pPre pPost : PortfolioSnap}
    (hSett : ∀ j : Fin 8, LegSettledAt m (pPre.legs j))
    (hPx : execPrice = m.markPrice) (hBps : m.tradeFeeBps = 0)
    (h : TradeFillEquityRule m execPrice cl steps q pPre pPost) :
    pPost.portfolioEquity = pPre.portfolioEquity := by
  induction h with
  | nil => rfl
  | cons _ _ _ hSt _ ih =>
    obtain ⟨hEq, hS1⟩ := hSt.settled_zero_delta hSett hPx hBps
    exact (ih hS1).trans hEq

#print axioms TradeFillEquityRule.congr_mkt
#print axioms TradeFillEquityRule.settled_zero_delta
end Percolator.Verify.TypedOpenStepTradeDefs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeDefs."
