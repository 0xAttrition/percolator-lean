/-
  Percolator.Verify.TypedLiqMultiLegExists
  Closes Issue #103: constructive multi-leg liquidation existence directly tied to Core's own
  portfolio equity < maintenance margin computation (`equity < totalMm` across all 8 leg slots).
-/
import Percolator.Verify.TypedLiquidationExists
import Percolator.Verify.TypedLiqMode1Exists
import Percolator.Verify.TypedLiqMode1Chain
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedCoreExactRules

namespace Percolator.Verify.TypedLiqMultiLegExists

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Helpers Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto

/-! ### 1. Exact Core Portfolio Margin, Equity, & Maintenance-Breach Trigger -/

/-- A leg slot holds an active open position with strictly positive raw basis. -/
def legIsOpen (l : Leg) : Bool :=
  l.active != 0 && l.side != SIDE_FLAT && decide (0 < l.rawBasis.toNat)

/-- Number of active open leg slots (`0..7`) on a portfolio account. -/
def activeLegCount (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat j))) then 1 else 0).sum

/-- Total pending positive PnL across all 8 leg slots (`0..7`). -/
def sumPosPnl (s : SvmState) (p : Ptr) : Nat :=
  legSum Leg.posPnl s p

/-- Exact Core portfolio margin coherence across all 8 leg slots (`0..7`):
`totalLockedMm`, `totalMm`, and `totalIm` equal the sums of the 8 legs' fields,
and inactive, flat, or zero-basis legs carry zero locked and cached margins. -/
structure PortfolioMarginCoherent (s : SvmState) (p : Ptr) : Prop where
  lockExact : PflMmExactRead s p
  mmExact : (PortfolioHeader.read s p).totalMm.toNat = sumCachedMm s p
  imExact : (PortfolioHeader.read s p).totalIm.toNat = sumCachedIm s p
  inactiveZero : ∀ j : UInt64, j.toNat < 8 →
    let l := Leg.read s (legPtrAt p j)
    l.active = 0 ∨ l.side = SIDE_FLAT ∨ l.rawBasis = 0 →
    l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0

/-- Portfolio equity as Core aggregates collateral and pending leg PnL:
`capital + totalLockedMm + sumPosPnl`. -/
def portfolioEquityNat (s : SvmState) (p : Ptr) : Nat :=
  (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
    sumPosPnl s p

/-- Portfolio maintenance margin requirement summed across all active legs (`totalMm`). -/
def portfolioMmNat (s : SvmState) (p : Ptr) : Nat :=
  (PortfolioHeader.read s p).totalMm.toNat

/-- Saturating mark-to-market loss computed by `Core.Kernels.settleAndRefreshLeg`
for leg `L` against live market `M`. -/
def legLossNat (L : Leg) (M : Market) : Nat :=
  if kSideOf L M < L.entryK then
    min (2 ^ 64 - 1) ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
      (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)
  else 0

/-- Portfolio equity net of leg `i`'s unsettled mark-to-market loss against `M`. -/
def portfolioEquityWithLossInt (s : SvmState) (p : Ptr) (i : UInt64) (M : Market) : Int :=
  (portfolioEquityNat s p : Int) - (legLossNat (Leg.read s (legPtrAt p i)) M : Int)

/-- Exact maintenance-breach check executed by `Core.TradeAndLiqOps.handleLiquidate`
after `settleAndRefreshLeg` and `checkAllLegsFreshLoop`. -/
def coreIsLiquidatableCheck (freeCap legLock posPnl legMm shortfall : UInt64) : SolanaM Unit := do
  let availCap ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 availCap posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy

private theorem list_sum_map_le_of_all_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem exists_lt_of_sum_lt {α : Type} (l : List α) (f g : α → Nat)
    (h : (l.map f).sum < (l.map g).sum) : ∃ x ∈ l, f x < g x :=
  Classical.byContradiction fun hnone =>
    have hle : ∀ x ∈ l, g x ≤ f x := fun x hx =>
      Nat.le_of_not_lt (fun hlt => hnone ⟨x, hx, hlt⟩)
    Nat.not_lt_of_ge (list_sum_map_le_of_all_le l g f hle) h

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_split_mem (l : List Nat) (nd : l.Nodup) (f : Nat → Nat)
    {k : Nat} (hk : k ∈ l) :
    (l.map f).sum = f k + ((l.erase k).map f).sum := by
  induction l with
  | nil => cases hk
  | cons a t ih =>
    rcases List.mem_cons.mp hk with rfl | ht
    · simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have ne : a ≠ k := fun h => (List.nodup_cons.mp nd).1 (h ▸ ht)
      have er : (a :: t).erase k = a :: t.erase k := by
        simp [List.erase_cons_tail, beq_iff_eq, ne]
      rw [er]
      simp only [List.map_cons, List.sum_cons]
      have hrec := ih (List.nodup_cons.mp nd).2 ht
      omega

private theorem list_sum_map_one_le (l : List Nat) (f : Nat → Nat)
    {k : Nat} (hk : k ∈ l) (hpos : 1 ≤ f k) : 1 ≤ (l.map f).sum := by
  induction l with
  | nil => cases hk
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hk with rfl | ht
    · omega
    · have := ih ht
      omega

private theorem list_sum_map_ind_le_len (l : List Nat) (f : Nat → Nat)
    (hle : ∀ x ∈ l, f x ≤ 1) : (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hle a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    omega

theorem activeLegCount_le_8 (s : SvmState) (p : Ptr) : activeLegCount s p ≤ 8 := by
  unfold activeLegCount
  have hle := list_sum_map_ind_le_len (List.range 8)
    (fun j => if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat j))) then 1 else 0)
    (fun _ _ => by
      split
      · exact Nat.le_refl 1
      · exact Nat.zero_le 1)
  simpa only [List.length_range] using hle

theorem activeLegCount_pos_of_open {s : SvmState} {p : Ptr} {i : UInt64}
    (hi : i.toNat < 8) (hopen : legIsOpen (Leg.read s (legPtrAt p i)) = true) :
    1 ≤ activeLegCount s p := by
  unfold activeLegCount
  apply list_sum_map_one_le (List.range 8) _ (List.mem_range.mpr hi)
  simp only [UInt64.ofNat_toNat, hopen, ↓reduceIte, Nat.le_refl]

theorem legIsOpen_of_pos_cachedMm {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) {i : UInt64} (hi : i.toNat < 8)
    (hpos : 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat) :
    legIsOpen (Leg.read s (legPtrAt p i)) = true :=
  Classical.byContradiction fun hnot => by
    have hdisj : (Leg.read s (legPtrAt p i)).active = 0 ∨
        (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨
        (Leg.read s (legPtrAt p i)).rawBasis = 0 := by
      by_cases ha : (Leg.read s (legPtrAt p i)).active = 0
      · exact Or.inl ha
      · by_cases hs : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT
        · exact Or.inr (Or.inl hs)
        · by_cases hr : (Leg.read s (legPtrAt p i)).rawBasis = 0
          · exact Or.inr (Or.inr hr)
          · exfalso
            have hrPos : 0 < (Leg.read s (legPtrAt p i)).rawBasis.toNat :=
              UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr hr)
            have hop : legIsOpen (Leg.read s (legPtrAt p i)) = true := by
              simp only [legIsOpen, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
              exact ⟨⟨ha, hs⟩, hrPos⟩
            exact hnot hop
    have hz := (coh.inactiveZero i hi hdisj).2.1
    rw [hz] at hpos
    exact Nat.lt_irrefl 0 hpos

theorem legIsOpen_iff_parts (l : Leg) :
    legIsOpen l = true ↔ l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat := by
  simp only [legIsOpen, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, and_assoc]

/-- Under exact portfolio margin coherence and zero free capital, any portfolio-level maintenance
breach (`equity < totalMm` across all 8 legs) guarantees the existence of an active open leg `i`
whose isolated locked margin plus pending PnL is strictly below its maintenance requirement. -/
theorem portfolio_breach_implies_underwater_leg {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) (hcap : (PortfolioHeader.read s p).capital = 0)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  let f : Nat → Nat := fun j =>
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat +
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat
  let g : Nat → Nat := fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat
  have hsum : ((List.range 8).map f).sum < ((List.range 8).map g).sum := by
    have h1 : portfolioEquityNat s p =
        ((List.range 8).map fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat).sum +
        ((List.range 8).map fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat).sum := by
      unfold portfolioEquityNat sumPosPnl
      rw [hcap, UInt64.toNat_zero, Nat.zero_add, coh.lockExact]
      rfl
    have h2 : portfolioMmNat s p = ((List.range 8).map g).sum := coh.mmExact
    rw [list_sum_map_add]
    omega
  obtain ⟨j, hjMem, hlt⟩ := exists_lt_of_sum_lt (List.range 8) f g hsum
  have hj8 : j < 8 := List.mem_range.mp hjMem
  have hi8 : (UInt64.ofNat j).toNat < 8 := Specs.ofNat_lt8 hj8
  have hpos : 0 < (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat := by
    dsimp only [f, g] at hlt
    omega
  refine ⟨UInt64.ofNat j, hi8, legIsOpen_of_pos_cachedMm coh hi8 hpos, hpos, ?_⟩
  rw [hcap, UInt64.toNat_zero, Nat.zero_add]
  exact hlt

/-- When sibling legs `j ≠ i` cover their own cached maintenance margins, a portfolio-level
maintenance breach (`equity < totalMm` across all 8 legs, even with `capital > 0` and
`lockedMm > 0`) implies target leg `i` is strictly underwater on its own check. -/
theorem target_breach_of_portfolio_equity_lt_mm {s : SvmState} {p : Ptr} {i : UInt64}
    (coh : PortfolioMarginCoherent s p) (hi : i.toNat < 8)
    (hsib : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤
        (Leg.read s (legPtrAt p j)).lockedMm.toNat + (Leg.read s (legPtrAt p j)).posPnl.toNat)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) :
    legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat ∧
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat +
        (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
  let f : Nat → Nat := fun j =>
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat +
    (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat
  let g : Nat → Nat := fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).cachedMm.toNat
  have hsumL : ((List.range 8).map f).sum = f i.toNat + (((List.range 8).erase i.toNat).map f).sum :=
    list_sum_map_split_mem (List.range 8) List.nodup_range f (List.mem_range.mpr hi)
  have hsumR : ((List.range 8).map g).sum = g i.toNat + (((List.range 8).erase i.toNat).map g).sum :=
    list_sum_map_split_mem (List.range 8) List.nodup_range g (List.mem_range.mpr hi)
  have hSibLe : (((List.range 8).erase i.toNat).map g).sum ≤
      (((List.range 8).erase i.toNat).map f).sum := by
    apply list_sum_map_le_of_all_le
    intro j hj
    have hnd : (List.range 8).Nodup := List.nodup_range
    have hjMem : j ∈ List.range 8 := List.mem_of_mem_erase hj
    have hjNe : j ≠ i.toNat := by
      intro eq
      subst eq
      exact (List.Nodup.not_mem_erase hnd) hj
    have hj8 : j < 8 := List.mem_range.mp hjMem
    exact hsib (UInt64.ofNat j) (Specs.ofNat_lt8 hj8) (Specs.ofNat_ne hj8 hjNe)
  have hEq : portfolioEquityNat s p =
      (PortfolioHeader.read s p).capital.toNat + ((List.range 8).map f).sum := by
    unfold portfolioEquityNat sumPosPnl
    have hl := coh.lockExact
    unfold PflMmExactRead legSumRead sumLockedMm Specs.legSum at hl
    unfold Specs.legSum
    rw [hl, Nat.add_assoc]
    exact congrArg ((PortfolioHeader.read s p).capital.toNat + ·)
      (list_sum_map_add (List.range 8)
        (fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat)
        (fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).posPnl.toNat)).symm
  have hMm : portfolioMmNat s p = ((List.range 8).map g).sum := coh.mmExact
  rw [hEq, hMm, hsumL, hsumR] at hbreach
  have hlt : (PortfolioHeader.read s p).capital.toNat + f i.toNat < g i.toNat := by omega
  have hlt' : (PortfolioHeader.read s p).capital.toNat +
      (Leg.read s (legPtrAt p i)).lockedMm.toNat +
      (Leg.read s (legPtrAt p i)).posPnl.toNat < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by
    dsimp only [f, g] at hlt
    simp only [UInt64.ofNat_toNat] at hlt
    omega
  have hpos : 0 < (Leg.read s (legPtrAt p i)).cachedMm.toNat := by omega
  exact ⟨legIsOpen_of_pos_cachedMm coh hi hpos, hpos, hlt'⟩

/-- Core's exact liquidatability check in `Core.TradeAndLiqOps.handleLiquidate` evaluates to
`.ok () s` whenever `0 < shortfall` or `freeCap + legLock + posPnl < legMm`. -/
theorem core_isLiquidatable_check_true (freeCap legLock posPnl legMm shortfall : UInt64) (s : SvmState)
    (hfit : freeCap.toNat + legLock.toNat + posPnl.toNat < 2 ^ 64)
    (hbreach : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) :
    coreIsLiquidatableCheck freeCap legLock posPnl legMm shortfall s = .ok () s := by
  unfold coreIsLiquidatableCheck
  refine bind_step (checkedAdd64_succeeds freeCap legLock s (by omega)) ?_
  have h12 : (freeCap + legLock).toNat = freeCap.toNat + legLock.toNat :=
    u64_add_toNat_noWrap (by omega)
  refine bind_step (checkedAdd64_succeeds (freeCap + legLock) posPnl s (by omega)) ?_
  have h123 : (freeCap + legLock + posPnl).toNat = freeCap.toNat + legLock.toNat + posPnl.toNat :=
    u64_add_toNat_noWrap (by omega) |>.trans (by rw [h12])
  have hcond : (shortfall > 0 || (freeCap + legLock + posPnl) < legMm) = true := by
    rcases hbreach with hsf | hlt
    · have hsfU : (0 : UInt64) < shortfall := UInt64.lt_iff_toNat_lt.mpr (by simpa using hsf)
      simp only [Bool.or_eq_true, decide_eq_true hsfU, true_or]
    · have hltU : freeCap + legLock + posPnl < legMm := UInt64.lt_iff_toNat_lt.mpr (by omega)
      simp only [Bool.or_eq_true, decide_eq_true hltU, or_true]
  exact guard hcond

/-- Direct link between Core's portfolio-level `equity < totalMm` (summed across all 8 legs)
and Core's `coreIsLiquidatableCheck` in `TradeAndLiqOps.handleLiquidate`. -/
theorem core_isLiquidatable_of_portfolio_breach {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) (hcap : (PortfolioHeader.read s p).capital = 0)
    (hfit : ∀ j : UInt64, j.toNat < 8 →
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p j)).lockedMm.toNat +
        (Leg.read s (legPtrAt p j)).posPnl.toNat < 2 ^ 64)
    (hbreach : portfolioEquityNat s p < portfolioMmNat s p) (shortfall : UInt64) :
    ∃ i : UInt64, i.toNat < 8 ∧ legIsOpen (Leg.read s (legPtrAt p i)) = true ∧
      coreIsLiquidatableCheck (PortfolioHeader.read s p).capital
        (Leg.read s (legPtrAt p i)).lockedMm (Leg.read s (legPtrAt p i)).posPnl
        (Leg.read s (legPtrAt p i)).cachedMm shortfall s = .ok () s := by
  obtain ⟨i, hi, hopen, -, hlt⟩ := portfolio_breach_implies_underwater_leg coh hcap hbreach
  exact ⟨i, hi, hopen, core_isLiquidatable_check_true _ _ _ _ shortfall s (hfit i hi) (Or.inr hlt)⟩

/-! ### 2. Multi-Leg Freshness Loop (`checkAllLegsFreshLoop`) Across All 8 Slots (`0..7`) -/

private theorem verifyLegMktFresh_stepFrame {p lp ctx slot : Ptr} {s t : SvmState}
    (hSp : StackRoom s 24) (hok : verifyLegMktFresh p lp ctx slot false s = .ok () t) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s t := by
  unfold verifyLegMktFresh verifyLegFreshAgainstMkt at hok
  svm_symexec +split hok using [TypedTradeAndLiqSpecs.findMktInArrLoop_pure,
    TypedTradeAndLiqSpecs.findMktInTrailLoop_readback, effQtyCeil, Specs.margin_frame,
    Specs.ceilSat_frame]
  all_goals
    subst_vars
    first
    | exact by svm_step_compose
    | exact AccountFrameAuto.StepFrame.refl _ _ _

/-- Any successful `verifyLegMktFresh` call preserves all stack cells at or above `s.stackSp`
and all account memory (`Below s t (fun _ => False)`). -/
theorem verifyLegMktFresh_belowSp {p lp ctx slot : Ptr} {s t : SvmState}
    (hSp : StackRoom s 24) (hok : verifyLegMktFresh p lp ctx slot false s = .ok () t) :
    Below s t (fun _ => False) := by
  have sf := verifyLegMktFresh_stepFrame hSp hok
  exact ⟨sf.mem, sf.spLe⟩

/-- Generalized `freshSetup_reads` reading all six stack-allocated `freshSetup` cells. -/
theorem freshSetup_reads_gen (mkt pid trail count : Ptr) (t : SvmState) (room : StackRoom t 208) :
    let a := freshSetupState mkt pid trail count t
    a.readU64 a.stackSp = pid ∧ a.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
    a.readU64 (a.stackSp + 16) = 1 ∧ a.readU64 (a.stackSp + 24) = trail ∧
    a.readU64 (a.stackSp + 32) = count ∧ a.readU64 (t.stackSp - 8) = mkt := by
  let arr := t.stackSp - 8
  let ctx := arr - 40
  have lo := room.1
  have hi := room.2
  change t.stackSp.toNat ≤ 12884901888 at hi
  have an : arr.toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ t.stackSp.toNat
    omega)
  have cn : ctx.toNat = arr.toNat - 40 := u64_sub_toNat_noWrap (by
    change 40 ≤ arr.toNat
    omega)
  have off (n : UInt64) (hn : n.toNat ≤ 40) : (ctx + n).toNat = ctx.toNat + n.toNat :=
    u64_add_toNat_noWrap (by omega)
  have disj (s : SvmState) (v : UInt64) (x y : UInt64)
      (hx : x.toNat ≤ 32) (hy : y.toNat ≤ 40)
      (ne : x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat) :
      (s.writeU64 (ctx + x) v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    apply readU64_writeU64_disjoint_span
    · rw [off x (by omega)]
      omega
    · rw [off y hy]
      omega
    · change (ctx + x).toNat + 8 ≤ (ctx + y).toNat ∨ (ctx + y).toNat + 8 ≤ (ctx + x).toNat
      rw [off x (by omega), off y hy]
      omega
  have arrEq : arr = ctx + 40 := UInt64.toNat_inj.mp (by
    rw [off 40 (by decide)]
    change arr.toNat = ctx.toNat + 40
    omega)
  let b := { ({ t with stackSp := arr }).writeU64 arr mkt with stackSp := ctx }
  let a := ((((b.writeU64 ctx pid).writeU64 (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64
    (ctx + 24) trail).writeU64 (ctx + 32) count
  dsimp only
  rw [show (freshSetupState mkt pid trail count t).stackSp = t.stackSp - 8 - 40 by
    simp only [freshSetupState, writeU64_stackSp]]
  change a.readU64 ctx = pid ∧ a.readU64 (ctx + 8) = arr ∧ a.readU64 (ctx + 16) = 1 ∧
    a.readU64 (ctx + 24) = trail ∧ a.readU64 (ctx + 32) = count ∧ a.readU64 arr = mkt
  have readZero (s : SvmState) (v x : UInt64) (hx : x.toNat ≤ 32) (ne : 8 ≤ x.toNat) :
      (s.writeU64 (ctx + x) v).readU64 ctx = s.readU64 ctx := by
    simpa only [u64_add_0] using disj s v x 0 hx (by decide) (Or.inr ne)
  have skipZero (s : SvmState) (v y : UInt64) (hy : y.toNat ≤ 40) (ne : 8 ≤ y.toNat) :
      (s.writeU64 ctx v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    simpa only [u64_add_0] using disj s v 0 y (by decide) hy (Or.inl ne)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a]
    rw [readZero _ _ 32 (by decide) (by decide), readZero _ _ 24 (by decide) (by decide),
      readZero _ _ 16 (by decide) (by decide), readZero _ _ 8 (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [a]
    rw [disj _ _ 32 8 (by decide) (by decide) (by decide),
      disj _ _ 24 8 (by decide) (by decide) (by decide),
      disj _ _ 16 8 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [a]
    rw [disj _ _ 32 16 (by decide) (by decide) (by decide),
      disj _ _ 24 16 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [a]
    rw [disj _ _ 32 24 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _
  · rw [arrEq]
    dsimp only [a]
    rw [disj _ _ 32 40 (by decide) (by decide) (by decide),
      disj _ _ 24 40 (by decide) (by decide) (by decide),
      disj _ _ 16 40 (by decide) (by decide) (by decide),
      disj _ _ 8 40 (by decide) (by decide) (by decide), skipZero _ _ 40 (by decide) (by decide)]
    rw [← arrEq]
    exact SvmState.readU64_writeU64_same _ _ _

private theorem findMktInArrLoop_one_eq (arr lpKey mkt : Ptr) (s : SvmState)
    (hhead : s.readU64 arr = mkt)
    (heq : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    findMktInArrLoop arr lpKey 0 1 s = .ok mkt s := by
  rw [findMktInArrLoop]
  simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
  refine bind_step (a := mkt) (t := s) ?_ ?_
  · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using
      congrArg (fun x => SvmStep.ok x s) hhead
  · exact bind_step (fwd_pubkeyEq_true _ _ s heq).run rfl

private theorem findMktInArrLoop_one_ne (arr lpKey mkt : Ptr) (s : SvmState)
    (hhead : s.readU64 arr = mkt)
    (hne : readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s lpKey) :
    findMktInArrLoop arr lpKey 0 1 s = .ok 0 s := by
  rw [findMktInArrLoop]
  simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
  refine bind_step (a := mkt) (t := s) ?_ ?_
  · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using
      congrArg (fun x => SvmStep.ok x s) hhead
  · have hfalse : pubkeyEq (AccountView.keyPtr mkt) lpKey s = .ok false s :=
      (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_false hne).symm, rfl⟩
    refine bind_step hfalse ?_
    simp only [Bool.false_eq_true, ↓reduceIte, UInt64.zero_add]
    rw [findMktInArrLoop]
    simp only [show ¬ ((1 : UInt64) < 1) from by decide, ↓reduceDIte]
    rfl

/-- Trailing account cursors stay above `STACK_MEM_HI`, do not wrap `UInt64`, and have headers
disjoint from `Wall`. -/
def TrailCursorsSafe (s : SvmState) (Wall : Ptr → Prop) : Ptr → Nat → Prop
  | _, 0 => True
  | cur, r + 1 =>
    STACK_MEM_HI.toNat ≤ cur.toNat ∧ cur.toNat + 88 ≤ 2 ^ 64 ∧
    (∀ x, inSpan cur 88 x → ¬ Wall x) ∧
    ∃ nxt, AccountView.nextCursor cur s = .ok nxt s ∧ TrailCursorsSafe s Wall nxt r

theorem nextCursor_congr {s t : SvmState} {Wall : Ptr → Prop}
    (hfr : MemStackOr s t Wall) {cur nxt : Ptr}
    (hlo : STACK_MEM_HI.toNat ≤ cur.toNat) (hnw : cur.toNat + 88 ≤ 2 ^ 64)
    (hdisj : ∀ x, inSpan cur 88 x → ¬ Wall x)
    (hrun : AccountView.nextCursor cur s = .ok nxt s) :
    AccountView.nextCursor cur t = .ok nxt t := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hmem : ∀ x, inSpan cur 88 x → t.mem x = s.mem x := by
    intro x hx
    have h1 : cur.toNat ≤ x.toNat := hx.1
    have hge : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hlo h1
    exact hfr x (not_or_intro (Nat.not_lt.mpr hge) (hdisj x hx))
  have hb0 : t.mem cur = s.mem cur := hmem cur ⟨Nat.le_refl _, by omega⟩
  have h80 : t.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
    have h80v : ABI.accDataLenOffset.toNat = 80 := rfl
    have hdl : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    apply readU64_eq_of_memEqRange (by omega)
    intro x hx
    have hx1 : (cur + ABI.accDataLenOffset).toNat ≤ x.toNat := hx.1
    have hx2 : x.toNat < (cur + ABI.accDataLenOffset).toNat + 8 := hx.2
    apply hmem x
    exact ⟨by omega, by omega⟩
  unfold AccountView.nextCursor at hrun ⊢
  obtain ⟨dup, s1, hdup, hrest⟩ := (bind_ok_iff ..).mp hrun
  have hr0 : rawLoadU8 cur s = .ok (s.mem cur) s := rfl
  rw [hr0] at hdup
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hdup
  have ht0 : rawLoadU8 cur t = .ok (s.mem cur) t := hb0 ▸ rfl
  refine bind_step ht0 ?_
  by_cases hd : (s.mem cur == ABI.nonDupMarker) = true
  · simp only [hd, ↓reduceIte] at hrest ⊢
    obtain ⟨dlen, s2, hdlen, hret⟩ := (bind_ok_iff ..).mp hrest
    have hr1 : rawLoadU64 (cur + ABI.accDataLenOffset) s =
        .ok (s.readU64 (cur + ABI.accDataLenOffset)) s := rfl
    rw [hr1] at hdlen
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hdlen
    have ht1 : rawLoadU64 (cur + ABI.accDataLenOffset) t =
        .ok (s.readU64 (cur + ABI.accDataLenOffset)) t := h80 ▸ rfl
    refine bind_step ht1 ?_
    obtain ⟨hv, _⟩ := (pure_ok_iff ..).mp hret
    rw [hv]
    rfl
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
    obtain ⟨hv, _⟩ := (pure_ok_iff ..).mp hrest
    rw [hv]
    rfl

private theorem findMktInTrailLoop_congr {s t : SvmState} {Wall : Ptr → Prop}
    (hfr : MemStackOr s t Wall) (cur lpKey m : Ptr) (rem : UInt64)
    (hsafe : TrailCursorsSafe s Wall cur rem.toNat)
    (hlpLo : STACK_MEM_HI.toNat ≤ lpKey.toNat) (hlpNW : lpKey.toNat + 32 ≤ 2 ^ 64)
    (hlpDisj : ∀ x, inSpan lpKey 32 x → ¬ Wall x)
    (hrun : findMktInTrailLoop cur lpKey rem s = .ok m s) :
    findMktInTrailLoop cur lpKey rem t = .ok m t := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  induction hn : rem.toNat generalizing cur rem with
  | zero =>
    have hrem : ¬ rem > 0 := by
      intro hgt
      have h1 := UInt64.lt_iff_toNat_lt.mp hgt
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
    rw [findMktInTrailLoop, dite_eq_right hrem] at hrun ⊢
    obtain ⟨hv, _⟩ := (pure_ok_iff ..).mp hrun
    rw [hv]
    rfl
  | succ r ih =>
    have hpos : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsub : (rem - 1).toNat = r := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    rw [hn] at hsafe
    obtain ⟨hlo, hnw, hdisj, nxt, hnxt, hsafeNxt⟩ := hsafe
    have hmemCur : t.mem cur = s.mem cur :=
      hfr cur (not_or_intro (Nat.not_lt.mpr hlo) (hdisj cur ⟨Nat.le_refl _, by omega⟩))
    have hkeyCur : readPubkey t (AccountView.keyPtr cur) = readPubkey s (AccountView.keyPtr cur) := by
      have hk8v : ABI.accKeyOffset.toNat = 8 := rfl
      have hk8 : (AccountView.keyPtr cur).toNat = cur.toNat + 8 := u64_add_toNat_noWrap (by
        change cur.toNat + ABI.accKeyOffset.toNat < 2 ^ 64
        omega)
      apply readPubkey_eq_of_memEqRange (by omega)
      intro x hx
      have hx1 : (AccountView.keyPtr cur).toNat ≤ x.toNat := hx.1
      have hx2 : x.toNat < (AccountView.keyPtr cur).toNat + 32 := hx.2
      have hge : STACK_MEM_HI.toNat ≤ x.toNat := by omega
      apply hfr x (not_or_intro (Nat.not_lt.mpr hge) (hdisj x ?_))
      exact ⟨by omega, by omega⟩
    have hkeyLp : readPubkey t lpKey = readPubkey s lpKey := by
      apply readPubkey_eq_of_memEqRange hlpNW
      intro x hx
      have hx1 : lpKey.toNat ≤ x.toNat := hx.1
      exact hfr x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans hlpLo hx1)) (hlpDisj x hx))
    have hnxtT := nextCursor_congr hfr hlo hnw hdisj hnxt
    rw [findMktInTrailLoop, dite_eq_left hpos] at hrun ⊢
    obtain ⟨_, s1, hr0, hrest⟩ := (bind_ok_iff ..).mp hrun
    have hmem0 : rawLoadU8 cur s = .ok (s.mem cur) s := rfl
    rw [hmem0] at hr0
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hr0
    have hr0T : rawLoadU8 cur t = .ok (s.mem cur) t := hmemCur ▸ rfl
    refine bind_step hr0T ?_
    by_cases hd : (s.mem cur == ABI.nonDupMarker) = true
    · simp only [hd, ↓reduceIte] at hrest ⊢
      obtain ⟨eqb, s2, hpeq, hrest2⟩ := (bind_ok_iff ..).mp hrest
      by_cases hpeqB : readPubkey s (AccountView.keyPtr cur) = readPubkey s lpKey
      · have hpeqS : pubkeyEq (AccountView.keyPtr cur) lpKey s = .ok true s :=
          (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true hpeqB).symm, rfl⟩
        rw [hpeqS] at hpeq
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hpeq
        simp only [↓reduceIte] at hrest2 ⊢
        obtain ⟨hv, _⟩ := (pure_ok_iff ..).mp hrest2
        rw [hv]
        exact bind_step ((pubkeyEq_ok_iff _ _ _ _ _).mpr
          ⟨(decide_eq_true (hkeyCur.trans (hpeqB.trans hkeyLp.symm))).symm, rfl⟩) rfl
      · have hpneS : pubkeyEq (AccountView.keyPtr cur) lpKey s = .ok false s :=
          (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_false hpeqB).symm, rfl⟩
        rw [hpneS] at hpeq
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hpeq
        simp only [Bool.false_eq_true, ↓reduceIte] at hrest2 ⊢
        obtain ⟨nxt', s3, hnxt', hrest3⟩ := (bind_ok_iff ..).mp hrest2
        rw [hnxt] at hnxt'
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hnxt'
        have hpneT : pubkeyEq (AccountView.keyPtr cur) lpKey t = .ok false t :=
          (pubkeyEq_ok_iff _ _ _ _ _).mpr
            ⟨(decide_eq_false (fun eq : readPubkey t (AccountView.keyPtr cur) = readPubkey t lpKey =>
              hpeqB (hkeyCur.symm.trans (eq.trans hkeyLp)))).symm, rfl⟩
        refine bind_step hpneT ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bind_step hnxtT (ih nxt (rem - 1) (hsub ▸ hsafeNxt) hrest3 hsub)
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      obtain ⟨nxt', s3, hnxt', hrest3⟩ := (bind_ok_iff ..).mp hrest
      rw [hnxt] at hnxt'
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hnxt'
      exact bind_step hnxtT (ih nxt (rem - 1) (hsub ▸ hsafeNxt) hrest3 hsub)

theorem legPtrAt_disj_op17Wall {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i) {x : Ptr}
    (hx : inSpan (legPtrAt p j) Leg.size x) : ¬ Op17Wall d m p (legPtrAt p i) x := by
  intro hw
  rcases hw with hd | hm | hh | hl
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hd
      (TypedTradeWire3.legPtrAt_inSpan_pfl pf hj hx)
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hm
      (TypedTradeWire3.legPtrAt_inSpan_pfl pf hj hx)
  · have h1 := (pf.leg hj).vl.2
    have hlpJ := legPtrAt_toNat pf hj
    have h44 : PortfolioHeader.size.toNat = 144 := rfl
    have h104 : Leg.size.toNat = 104 := rfl
    change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 144 at hh
    change (legPtrAt p j).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p j).toNat + 104 at hx
    omega
  · have hlpI := legPtrAt_toNat pf hi
    have hlpJ := legPtrAt_toNat pf hj
    have hneN : j.toNat ≠ i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    change (legPtrAt p i).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p i).toNat + 104 at hl
    change (legPtrAt p j).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p j).toNat + 104 at hx
    omega

/-- Market resolution & liveness data for an active open sibling leg `j ≠ i` on a multi-leg
portfolio. Covers sibling legs on the target market `mkt` as well as sibling legs on separate
markets supplied in trailing accounts (`trailStart, trailCnt`). -/
structure SiblingMarketAt (d m p : Ptr) (mkt : AccountView) (pid slot trailStart trailCnt : UInt64)
    (i j : UInt64) (s : SvmState) where
  mkt_j : AccountView
  nz : mkt_j ≠ 0
  route : (mkt_j = mkt ∧ readPubkey s (AccountView.keyPtr mkt) =
      readPubkey s (legPtrAt p j + Leg.marketOff)) ∨
    (mkt_j ≠ mkt ∧ readPubkey s (AccountView.keyPtr mkt) ≠
      readPubkey s (legPtrAt p j + Leg.marketOff) ∧ 0 < trailCnt.toNat ∧
      findMktInTrailLoop trailStart (legPtrAt p j + Leg.marketOff) trailCnt s = .ok mkt_j s ∧
      TrailCursorsSafe s (Op17Wall d m p (legPtrAt p i)) trailStart trailCnt.toNat ∧
      ∀ x, (inSpan (AccountView.dataPtr mkt_j) Market.size x ∨
        inSpan (AccountView.keyPtr mkt_j) 32 x ∨
        inSpan (AccountView.ownerPtr mkt_j) 32 x ∨
        inSpan (mkt_j + ABI.accDataLenOffset) 8 x) →
        ¬ Op17Wall d m p (legPtrAt p i) x)
  mktValid : SpanValid (AccountView.dataPtr mkt_j) Market.size
  keyValid : SpanValid (AccountView.keyPtr mkt_j) 32
  ownValid : SpanValid (AccountView.ownerPtr mkt_j) 32
  lenValid : SpanValid (mkt_j + ABI.accDataLenOffset) 8
  stamp : (Leg.read s (legPtrAt p j)).lastRefreshSlot = slot
  facts : LiveMarketFacts p (legPtrAt p j) mkt_j pid slot s
  cachedImEq : (Leg.read s (legPtrAt p j)).cachedIm.toNat =
    newMarginNat (Leg.read s (legPtrAt p j)) (Market.read s (AccountView.dataPtr mkt_j))
      (Market.read s (AccountView.dataPtr mkt_j)).imBps

/-- Any `SiblingMarketAt` from entry `sIn` remains valid and yields a `SuppliedLiveLeg` at `u`
whenever `u` differs from `sIn` by an `Op17Wall` mutation on `(d, m, p, leg_i)` followed by
`freshSetup` and pure-stack checks (`Below a u (fun _ => False)`). -/
theorem sibling_supplied_at {d m p : Ptr} (pf : PFrame d m p) {mkt : AccountView}
    {pid slot trailStart trailCnt i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i)
    {sIn t u : SvmState} (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (wT : MemStackOr sIn t (Op17Wall d m p (legPtrAt p i)))
    (hb : Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False))
    (roomT : StackRoom t 208)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
      ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
    (mktFactsPost : hsib.mkt_j = mkt →
      LiveMarketFacts p (legPtrAt p j) mkt pid slot u)
    (tImFit : hsib.mkt_j ≠ mkt →
      let Lj := Leg.read sIn (legPtrAt p j)
      let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
      let Hu := PortfolioHeader.read u p
      (if Hu.totalMm ≥ Lj.cachedMm then Hu.totalMm - Lj.cachedMm else 0).toNat +
        newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
      (if Hu.totalIm ≥ Lj.cachedIm then Hu.totalIm - Lj.cachedIm else 0).toNat +
        newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
      Lj.lockedMm.toNat ≤ Hu.totalLockedMm.toNat ∧
      Hu.capital.toNat + Hu.totalLockedMm.toNat < 2 ^ 64) :
    Nonempty (SuppliedLiveLeg p (legPtrAt p j)
      (freshSetupState mkt pid trailStart trailCnt t).stackSp slot u) ∧
    (Leg.read u (legPtrAt p j)).lastRefreshSlot = slot := by
  let a := freshSetupState mkt pid trailStart trailCnt t
  have aeq : freshSetupState mkt pid trailStart trailCnt t = a := rfl
  obtain ⟨-, -, -, amem⟩ := freshSetup_exists mkt pid trailStart trailCnt t (roomT.mono (by omega))
  rw [aeq] at amem
  have nq : ∀ x : Ptr, x.toNat < STACK_MEM_HI.toNat → ¬ (fun _ : Ptr => False) x := fun _ _ h => h
  have hsp : (freshSetupState mkt pid trailStart trailCnt t).stackSp = t.stackSp - 8 - 40 := by
    simp only [freshSetupState, writeU64_stackSp]
  have hbelowMem : MemStackOr a u (fun _ => False) := by
    have hsp1 : (freshSetupState mkt pid trailStart trailCnt t).stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have := (freshSetup_exists mkt pid trailStart trailCnt t (roomT.mono (by omega))).2.2.1.2
      have r2 := roomT.2
      change t.stackSp.toNat ≤ 12884901888 at r2
      change (freshSetupState mkt pid trailStart trailCnt t).stackSp.toNat ≤ 12884901888
      omega
    exact MemBelowSpOr.to_memStackOr (aeq ▸ hb.1) (aeq ▸ hsp1)
  have wallAll : MemStackOr sIn u (Op17Wall d m p (legPtrAt p i)) :=
    (wT.trans_same (amem.weaken fun _ => False.elim)).trans_same (hbelowMem.weaken fun _ hf => hf.elim)
  have hLegU : Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl wallAll fun _ hx =>
      legPtrAt_disj_op17Wall pf hi hj hne hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h104 : Leg.size.toNat = 104 := rfl
  have hLegKeySub : ∀ x, inSpan (legPtrAt p j + Leg.marketOff) 32 x →
      inSpan (legPtrAt p j) Leg.size x := by
    intro x hx
    have hvl := (pf.leg hj).vl
    have hfit : Leg.marketOff.toNat + 32 ≤ 104 := by decide
    have hno : (legPtrAt p j + Leg.marketOff).toNat = (legPtrAt p j).toNat + Leg.marketOff.toNat :=
      u64_add_toNat_noWrap (by
        have := hvl.2
        omega)
    change (legPtrAt p j + Leg.marketOff).toNat ≤ x.toNat ∧
      x.toNat < (legPtrAt p j + Leg.marketOff).toNat + 32 at hx
    change (legPtrAt p j).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p j).toNat + 104
    omega
  have hLegKeyDisj : ∀ x, inSpan (legPtrAt p j + Leg.marketOff) 32 x →
      ¬ Op17Wall d m p (legPtrAt p i) x := fun x hx =>
    legPtrAt_disj_op17Wall pf hi hj hne (hLegKeySub x hx)
  have hLegKeyValid : SpanValid (legPtrAt p j + Leg.marketOff) 32 := by
    have hvl := (pf.leg hj).vl
    have hfit : Leg.marketOff.toNat + 32 ≤ 104 := by decide
    have hno : (legPtrAt p j + Leg.marketOff).toNat = (legPtrAt p j).toNat + Leg.marketOff.toNat :=
      u64_add_toNat_noWrap (by
        have := hvl.2
        omega)
    exact ⟨by
      have := hvl.1
      omega, by
      have := hvl.2
      omega⟩
  have hLegKeyNW : (legPtrAt p j + Leg.marketOff).toNat + 32 ≤ 2 ^ 64 :=
    Nat.le_of_lt hLegKeyValid.2
  have hLegKeyEq : readPubkey u (legPtrAt p j + Leg.marketOff) =
      readPubkey sIn (legPtrAt p j + Leg.marketOff) :=
    congrArg Leg.market hLegU
  obtain ⟨rpid, rarr, rcnt, rtrail, rtcnt, rhead⟩ := freshSetup_reads_gen mkt pid trailStart trailCnt t roomT
  rw [aeq] at rpid rarr rcnt rtrail rtcnt
  have hspA : a.stackSp = t.stackSp - 8 - 40 := aeq ▸ hsp
  have r1 : 208 ≤ t.stackSp.toNat := roomT.1
  have r2 : t.stackSp.toNat ≤ 12884901888 := roomT.2
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have arr_lo : a.stackSp.toNat ≤ (t.stackSp - 8).toNat := by
    have h1 : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
    have h2 : a.stackSp.toNat = (t.stackSp - 8).toNat - 40 := by
      rw [hspA]
      exact u64_sub_toNat_noWrap (by omega)
    omega
  have arr_hi : (t.stackSp - 8).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have h1 : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
    change _ ≤ 12884901888
    omega
  have ctx_hi : a.stackSp.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have h1 : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
    have h2 : a.stackSp.toNat = (t.stackSp - 8).toNat - 40 := by
      rw [hspA]
      exact u64_sub_toNat_noWrap (by omega)
    change _ ≤ 12884901888
    omega
  have cellU (o : UInt64) (ho : o.toNat + 8 ≤ 40) : u.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) := by
    have had : (a.stackSp + o).toNat = a.stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by
      change a.stackSp.toNat + o.toNat < 2 ^ 64
      have : STACK_MEM_HI.toNat = 12884901888 := rfl
      omega)
    exact cell_eq (aeq ▸ hb) (by omega) (by omega) nq
  have u0 := (cellU 0 (by decide)).trans (by simpa only [u64_add_0] using rpid)
  rw [u64_add_0] at u0
  have u8 := (cellU 8 (by decide)).trans rarr
  have u16 := (cellU 16 (by decide)).trans rcnt
  have u24 := (cellU 24 (by decide)).trans rtrail
  have u32 := (cellU 32 (by decide)).trans rtcnt
  have uhead := (cell_eq (aeq ▸ hb) arr_lo arr_hi nq).trans rhead
  have hmktKeyU : readPubkey u (AccountView.keyPtr mkt) = readPubkey sIn (AccountView.keyPtr mkt) := by
    have h1 := mktHdrValid.1.1
    have h2 := mktHdrValid.1.2
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      wallAll x (not_or_intro (Nat.not_lt.mpr (by
        have : (AccountView.keyPtr mkt).toNat ≤ x.toNat := hx.1
        change STACK_MEM_HI.toNat ≤ x.toNat
        omega)) (mktHdr _ (Or.inl hx)))
  refine ⟨?_, (congrArg Leg.lastRefreshSlot hLegU).trans hsib.stamp⟩
  rcases hsib.route with ⟨hmEq, hkeySame⟩ | ⟨hneM, hkeyDiff, hcntPos, htrail, htrailSafe, htrailDisj⟩
  · have hkeyU : readPubkey u (AccountView.keyPtr mkt) =
        readPubkey u (legPtrAt p j + Leg.marketOff) :=
      hmktKeyU.trans (hkeySame.trans hLegKeyEq.symm)
    refine ⟨⟨mkt, mkt, ?_, Or.inl ⟨hmEq ▸ hsib.nz, rfl⟩, hmEq ▸ hsib.nz, ?_⟩⟩
    · rw [aeq, u16, u8, ite_eq_left (by decide)]
      exact findMktInArrLoop_one_eq (t.stackSp - 8) (legPtrAt p j + Leg.marketOff) mkt u uhead hkeyU
    · rw [aeq, u0]
      exact mktFactsPost hmEq
  · have hkeyNeU : readPubkey u (AccountView.keyPtr mkt) ≠
        readPubkey u (legPtrAt p j + Leg.marketOff) := by
      intro eq
      exact hkeyDiff (hmktKeyU.symm.trans (eq.trans hLegKeyEq))
    have hTrailU : findMktInTrailLoop trailStart (legPtrAt p j + Leg.marketOff) trailCnt u =
        .ok hsib.mkt_j u :=
      findMktInTrailLoop_congr wallAll trailStart (legPtrAt p j + Leg.marketOff) hsib.mkt_j trailCnt
        htrailSafe hLegKeyValid.1 hLegKeyNW hLegKeyDisj htrail
    have hMktJU : Market.read u (AccountView.dataPtr hsib.mkt_j) =
        Market.read sIn (AccountView.dataPtr hsib.mkt_j) :=
      Market.read_eq_of_memStackOr hsib.mktValid wallAll fun _ hx => htrailDisj _ (Or.inl hx)
    have hOwnU : readPubkey u (AccountView.ownerPtr hsib.mkt_j) =
        readPubkey sIn (AccountView.ownerPtr hsib.mkt_j) := by
      have h1 := hsib.ownValid.1
      have h2 := hsib.ownValid.2
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        wallAll x (not_or_intro (Nat.not_lt.mpr (by
          have : (AccountView.ownerPtr hsib.mkt_j).toNat ≤ x.toNat := hx.1
          change STACK_MEM_HI.toNat ≤ x.toNat
          omega)) (htrailDisj _ (Or.inr (Or.inr (Or.inl hx)))))
    have hPidU : readPubkey u pid = readPubkey sIn pid := by
      have h1 := mktHdrValid.2.2.2.1
      have h2 := mktHdrValid.2.2.2.2
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        wallAll x (not_or_intro (Nat.not_lt.mpr (by
          have : pid.toNat ≤ x.toNat := hx.1
          change STACK_MEM_HI.toNat ≤ x.toNat
          omega)) (mktHdr _ (Or.inr (Or.inr (Or.inr hx)))))
    have hLenU : u.readU64 (hsib.mkt_j + ABI.accDataLenOffset) =
        sIn.readU64 (hsib.mkt_j + ABI.accDataLenOffset) := by
      have h1 := hsib.lenValid.1
      have h2 := hsib.lenValid.2
      exact readU64_eq_of_memEqRange (by omega) fun x hx =>
        wallAll x (not_or_intro (Nat.not_lt.mpr (by
          have : (hsib.mkt_j + ABI.accDataLenOffset).toNat ≤ x.toNat := hx.1
          change STACK_MEM_HI.toNat ≤ x.toNat
          omega)) (htrailDisj _ (Or.inr (Or.inr (Or.inr hx)))))
    have hcntPosU : trailCnt > 0 := UInt64.lt_iff_toNat_lt.mpr hcntPos
    refine ⟨⟨hsib.mkt_j, 0, ?_, Or.inr ⟨rfl, ?_, ?_⟩, hsib.nz, ?_⟩⟩
    · rw [aeq, u16, u8, ite_eq_left (by decide)]
      exact findMktInArrLoop_one_ne (t.stackSp - 8) (legPtrAt p j + Leg.marketOff) mkt u uhead hkeyNeU
    · rw [aeq, u32]
      exact hcntPosU
    · rw [aeq, u24, u32]
      exact hTrailU
    · rw [aeq, u0]
      obtain ⟨vl, own, sz, magic, os, pos, bk, entry, oracle, post, mm, fits⟩ := hsib.facts
      obtain ⟨f1, f2, f3, f4⟩ := tImFit hneM
      refine ⟨vl, ?_, hLenU.trans sz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hOwnU.trans (own.trans hPidU.symm)
      · rw [hMktJU]
        exact magic
      · rw [hLegU]
        exact os
      · rw [hLegU]
        exact pos
      · rw [hLegU]
        exact bk
      · rw [hLegU, hMktJU]
        exact entry
      · rw [hMktJU]
        exact oracle
      · rw [hMktJU, hLegU]
        exact post
      · rw [hLegU, hMktJU]
        exact mm
      · rw [hLegU, hMktJU]
        exact ⟨fits.1, fits.2.1, fits.2.2.1, fits.2.2.2.1, fits.2.2.2.2.1, f1, f2, f3, f4⟩

/-- Multi-leg freshness scan over ALL 8 leg slots (`0..7`), succeeding for any valid mix of
active open target/sibling legs on `mkt` and trailing markets while preserving `Ctx`, `Below`,
and stack headroom. -/
theorem checkAllLegsFreshLoop_multiLeg_exists {d m p : Ptr} (pf : PFrame d m p)
    {mkt : AccountView} {pid slot trailStart trailCnt i : UInt64} (hi : i.toNat < 8)
    {s0 sIn t : SvmState} {D : Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (ct : Ctx s0 t d m p (legPtrAt p i) D M' H' L')
    (wT : MemStackOr sIn t (Op17Wall d m p (legPtrAt p i)))
    {rem : Nat} (roomT : StackRoom t (256 + rem))
    (targetStamp : L'.lastRefreshSlot = slot)
    (targetSupplied : ∀ u, Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False) →
      Nonempty (SuppliedLiveLeg p (legPtrAt p i)
        (freshSetupState mkt pid trailStart trailCnt t).stackSp slot u))
    (siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      let lj := Leg.read sIn (legPtrAt p j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (sibSameMkt : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      ∀ (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn),
      hsib.mkt_j = mkt → ∀ u,
      Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False) →
      LiveMarketFacts p (legPtrAt p j) mkt pid slot u)
    (sibTrailFit : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      ∀ (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn),
      hsib.mkt_j ≠ mkt →
      let Lj := Leg.read sIn (legPtrAt p j)
      let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
      (if H'.totalMm ≥ Lj.cachedMm then H'.totalMm - Lj.cachedMm else 0).toNat +
        newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
      (if H'.totalIm ≥ Lj.cachedIm then H'.totalIm - Lj.cachedIm else 0).toNat +
        newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
      Lj.lockedMm.toNat ≤ H'.totalLockedMm.toNat ∧
      H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
      ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32) :
    let a := freshSetupState mkt pid trailStart trailCnt t
    ∃ b, checkAllLegsFreshLoop p a.stackSp slot 0 false a = .ok () b ∧
      Ctx s0 b d m p (legPtrAt p i) D M' H' L' ∧ Below a b (fun _ => False) ∧
      StackRoom b rem := by
  let a := freshSetupState mkt pid trailStart trailCnt t
  have aeq : freshSetupState mkt pid trailStart trailCnt t = a := rfl
  obtain ⟨_, nz, ast, amem⟩ := freshSetup_exists mkt pid trailStart trailCnt t (roomT.mono (by omega))
  rw [aeq] at nz ast amem
  have aroom : StackRoom a (208 + rem) :=
    StackStep.room_after (need := 208 + rem) (k := 48) (roomT.mono (by omega)) ast
  have ca := ct.stackOnly (pf.leg hi) (amem.weaken fun _ => False.elim)
  let P (n : Nat) (u : SvmState) : Prop :=
    Ctx s0 u d m p (legPtrAt p i) D M' H' L' ∧ Below a u (fun _ => False) ∧
    StackRoom u (208 + rem - n * 24)
  have initial : P 0 a := ⟨ca, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩, by
    simpa only [Nat.zero_mul, Nat.sub_zero] using aroom⟩
  have stepRoom (j : UInt64) (u : SvmState) (hj : j.toNat < 8) (hu : P j.toNat u) :
      StackRoom u 40 := by
    have hle : j.toNat ≤ 7 := by omega
    exact hu.2.2.mono (by omega)
  have hdrEq (j : UInt64) (u : SvmState) (hu : P j.toNat u) :
      PortfolioHeader.read u p = H' := hu.1.rh
  obtain ⟨b, run, post⟩ := checkAllLegsFreshLoop_live_exists p a.stackSp slot 0 a P initial nz
    (fun j u _ hj hu => ⟨hu.1, hu.2.1, hu.2.2.mono (by omega)⟩)
    (fun j u _ hj hu => stepRoom j u hj hu)
    (fun j u _ hj hu ha hs => by
      by_cases jeq : j = i
      · subst jeq
        exact hu.1.rl ▸ targetStamp
      · have hLegU : Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) := by
          have wU := (wT.trans_same (amem.weaken fun _ => False.elim)).trans_same
            ((MemBelowSpOr.to_memStackOr hu.2.1.1 aroom.2).weaken fun _ hf => hf.elim)
          exact Leg.read_eq_of_memStackOr (pf.leg hj).vl wU fun _ hx =>
            legPtrAt_disj_op17Wall pf hi hj jeq hx
        rw [hLegU] at ha hs ⊢
        exact (siblings j hj jeq ha hs).stamp)
    (fun j u _ hj hu ha hs => by
      by_cases jeq : j = i
      · subst jeq
        exact targetSupplied u hu.2.1
      · have hLegU : Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) := by
          have wU := (wT.trans_same (amem.weaken fun _ => False.elim)).trans_same
            ((MemBelowSpOr.to_memStackOr hu.2.1.1 aroom.2).weaken fun _ hf => hf.elim)
          exact Leg.read_eq_of_memStackOr (pf.leg hj).vl wU fun _ hx =>
            legPtrAt_disj_op17Wall pf hi hj jeq hx
        have haIn : (Leg.read sIn (legPtrAt p j)).active ≠ 0 := hLegU ▸ ha
        have hsIn : (Leg.read sIn (legPtrAt p j)).side ≠ SIDE_FLAT := hLegU ▸ hs
        have hsib := siblings j hj jeq haIn hsIn
        refine (sibling_supplied_at pf hi hj jeq hsib wT hu.2.1 (roomT.mono (by omega))
          mktHdr mktHdrValid (fun h => sibSameMkt j hj jeq hsib h u hu.2.1) ?_).1
        intro hneM
        rw [hdrEq j u hu]
        exact sibTrailFit j hj jeq hsib hneM)
    (fun j u v _ hj hu run step => by
      have hbelow := verifyLegMktFresh_belowSp ((stepRoom j u hj hu).mono (by omega)) run
      have hmem : MemStackOr u v (fun _ => False) := step.2.1
      refine ⟨hu.1.stackOnly (pf.leg hi) hmem, hu.2.1.trans hbelow, ?_⟩
      have hsp := StackStep.room_after (need := 208 + rem - (j.toNat + 1) * 24)
        (k := 24) (hu.2.2.mono (by omega)) step.1
      exact hsp)
  simp only [UInt64.toNat_zero, Nat.max_eq_right (Nat.zero_le 8)] at post
  exact ⟨b, run, post.1, post.2.1, post.2.2.mono (by omega)⟩

/-! ### 3. Multi-Leg Mode 0 Constructive Liquidation (`mode = 0`) -/

private theorem ctx_set_Market_status {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt8) :
    ∃ s', Market.set_status m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with status := v } H L := by
  obtain ⟨rd, wr⟩ := Market.read_after_set_status m v s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) wr⟩

private theorem ctx_set_Market_cumRepaid {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Market.set_cumRepaid m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with cumRepaid := v } H L := by
  obtain ⟨rd, wr⟩ := Market.read_after_set_cumRepaid m v s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) wr⟩

private theorem ctx_set_Market_cumBadDebtPaid {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Market.set_cumBadDebtPaid m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with cumBadDebtPaid := v } H L := by
  obtain ⟨rd, wr⟩ := Market.read_after_set_cumBadDebtPaid m v s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) wr⟩

private theorem ctx_sub_Market_insFronted {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : v.toNat ≤ M.insFronted.toNat) :
    ∃ r s', Market.sub_insFronted m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with insFronted := M.insFronted - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.insFrontedOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_insFronted _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_add_Market_insurance {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : M.insurance.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Market.add_insurance m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with insurance := M.insurance + v } H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.insuranceOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_add_insurance _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_add_Market_realizedPool {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : M.realizedPool.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Market.add_realizedPool m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with realizedPool := M.realizedPool + v } H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.realizedPoolOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_add_realizedPool _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_sub_Market_buffer {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : v.toNat ≤ M.buffer.toNat) :
    ∃ r s', Market.sub_buffer m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with buffer := M.buffer - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.bufferOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_buffer _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_sub_Market_totalPosPnl {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : v.toNat ≤ M.totalPosPnl.toNat) :
    ∃ r s', Market.sub_totalPosPnl m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with totalPosPnl := M.totalPosPnl - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.totalPosPnlOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_add_Dex_totalInsurance {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : D.totalInsurance.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Dex.add_totalInsurance d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalInsurance := D.totalInsurance + v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalInsuranceOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

private theorem ctx_add_Dex_totalResidual {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : D.totalResidual.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Dex.add_totalResidual d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalResidual := D.totalResidual + v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalResidualOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_add_totalResidual _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

private theorem ctx_sub_Dex_totalBuffer {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : v.toNat ≤ D.totalBuffer.toNat) :
    ∃ r s', Dex.sub_totalBuffer d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalBuffer := D.totalBuffer - v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalBufferOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalBuffer _ _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

private theorem ctx_sub_Dex_totalCapital {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64) (hv : v.toNat ≤ D.totalCapital.toNat) :
    ∃ r s', Dex.sub_totalCapital d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalCapital := D.totalCapital - v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalCapitalOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl,
    c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

/-- Market record after `creditMarketFromLoser d m capDeb`. -/
def creditMkt (M : Market) (capDeb : UInt64) : Market :=
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  { M with insFronted := M.insFronted - repay
           insurance := M.insurance + repay
           cumRepaid := if repay > 0 then M.cumRepaid + repay else M.cumRepaid
           realizedPool := M.realizedPool + toR }

/-- DEX record after `creditMarketFromLoser d m capDeb`. -/
def creditDex (D : Dex) (M : Market) (capDeb : UInt64) : Dex :=
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  { D with totalInsurance := D.totalInsurance + repay
           totalResidual := D.totalResidual + toR }

private theorem creditMkt_zero (M : Market) : creditMkt M 0 = M := by
  have hr : (if (0 : UInt64) < M.insFronted then (0 : UInt64) else M.insFronted) = 0 := by
    split
    · rfl
    · exact u64_eq_zero_of_not_pos ‹_›
  simp [creditMkt, hr]

private theorem creditDex_zero (D : Dex) (M : Market) : creditDex D M 0 = D := by
  have hr : (if (0 : UInt64) < M.insFronted then (0 : UInt64) else M.insFronted) = 0 := by
    split
    · rfl
    · exact u64_eq_zero_of_not_pos ‹_›
  simp [creditDex, hr]

private theorem creditMarketFromLoser_exists {d m p lp : Ptr} (f : Frame d m p lp)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (capDeb : UInt64)
    (hIns : M.insurance.toNat + capDeb.toNat < 2 ^ 64)
    (hDIns : D.totalInsurance.toNat + capDeb.toNat < 2 ^ 64)
    (hReal : M.realizedPool.toNat + capDeb.toNat < 2 ^ 64)
    (hDRes : D.totalResidual.toNat + capDeb.toNat < 2 ^ 64) :
    ∃ s', creditMarketFromLoser d m capDeb s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditDex D M capDeb) (creditMkt M capDeb) H L := by
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  have hmin : repay.toNat = min capDeb.toNat M.insFronted.toNat := by
    change (minU capDeb M.insFronted).toNat = _
    exact minU_toNat capDeb M.insFronted
  have hrepay : repay.toNat ≤ capDeb.toNat ∧ repay.toNat ≤ M.insFronted.toNat := by
    rw [hmin]
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  have htoR : toR.toNat = capDeb.toNat - repay.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrepay.1)
  have htoREq : capDeb - repay = toR := rfl
  by_cases hrp : repay > 0
  · obtain ⟨_, s1, h1, hsp1, c1⟩ := ctx_sub_Market_insFronted f c repay hrepay.2
    obtain ⟨_, s2, h2, hsp2, c2⟩ := ctx_add_Market_insurance f c1 repay
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrepay.1 _) hIns)
    obtain ⟨_, s3, h3, hsp3, c3⟩ := ctx_add_Dex_totalInsurance f c2 repay
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrepay.1 _) hDIns)
    obtain ⟨s4, h4, hsp4, c4⟩ := ctx_set_Market_cumRepaid f c3 (M.cumRepaid + repay)
    by_cases htr : toR > 0
    · obtain ⟨_, s5, h5, hsp5, c5⟩ := ctx_add_Market_realizedPool f c4 toR
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hReal)
      obtain ⟨_, s6, h6, hsp6, c6⟩ := ctx_add_Dex_totalResidual f c5 toR
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hDRes)
      refine ⟨s6, ?_, by rw [hsp6, hsp5, hsp4, hsp3, hsp2, hsp1], ?_⟩
      · unfold creditMarketFromLoser
        refine bind_step (fieldRun Market.insFronted c.rm) ?_
        rw [show (if capDeb < M.insFronted then capDeb else M.insFronted) = repay from rfl,
          ite_eq_left hrp]
        refine bind_step h1 (bind_step h2 (bind_step h3
          (bind_step (fieldRun Market.cumRepaid c3.rm) (bind_step h4 ?_))))
        rw [htoREq, ite_eq_left htr]
        exact bind_step h5 (bind_step h6 rfl)
      · exact c6.cc (by simp [creditDex, repay, toR])
          (by simp [creditMkt, repay, toR, hrp]) rfl rfl
    · have htrZ : toR = 0 := u64_eq_zero_of_not_pos htr
      refine ⟨s4, ?_, by rw [hsp4, hsp3, hsp2, hsp1], ?_⟩
      · unfold creditMarketFromLoser
        refine bind_step (fieldRun Market.insFronted c.rm) ?_
        rw [show (if capDeb < M.insFronted then capDeb else M.insFronted) = repay from rfl,
          ite_eq_left hrp]
        refine bind_step h1 (bind_step h2 (bind_step h3
          (bind_step (fieldRun Market.cumRepaid c3.rm) (bind_step h4 ?_))))
        rw [htoREq, ite_eq_right htr]
        rfl
      · exact c4.cc (by simp [creditDex, repay, htoREq, htrZ])
          (by simp [creditMkt, repay, htoREq, htrZ, hrp]) rfl rfl
  · have hrpZ : repay = 0 := u64_eq_zero_of_not_pos hrp
    by_cases htr : toR > 0
    · obtain ⟨_, s5, h5, hsp5, c5⟩ := ctx_add_Market_realizedPool f c toR
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hReal)
      obtain ⟨_, s6, h6, hsp6, c6⟩ := ctx_add_Dex_totalResidual f c5 toR
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hDRes)
      refine ⟨s6, ?_, by rw [hsp6, hsp5], ?_⟩
      · unfold creditMarketFromLoser
        refine bind_step (fieldRun Market.insFronted c.rm) ?_
        rw [show (if capDeb < M.insFronted then capDeb else M.insFronted) = repay from rfl,
          ite_eq_right hrp, htoREq, ite_eq_left htr]
        exact bind_step h5 (bind_step h6 rfl)
      · exact c6.cc (by simp [creditDex, repay, toR, hrpZ])
          (by simp [creditMkt, repay, toR, hrpZ]) rfl rfl
    · have htrZ : toR = 0 := u64_eq_zero_of_not_pos htr
      have hcapZ : capDeb = 0 := by simpa [toR, hrpZ] using htrZ
      refine ⟨s, ?_, rfl, ?_⟩
      · unfold creditMarketFromLoser
        refine bind_step (fieldRun Market.insFronted c.rm) ?_
        rw [show (if capDeb < M.insFronted then capDeb else M.insFronted) = repay from rfl,
          ite_eq_right hrp, htoREq, ite_eq_right htr]
        rfl
      · subst hcapZ
        exact c.cc (creditDex_zero D M).symm (creditMkt_zero M).symm rfl rfl

private theorem cmaf_ok_pub (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he]⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 :=
    hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl)⟩

private theorem effQtyCeil_ok_pub (rawB oi raw : UInt64) {s : SvmState} (hSp : StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl⟩
  split
  · exact ⟨_, _, rfl⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s
    (by simpa using ‹¬ (raw == 0) = true›)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, s', h⟩

private theorem afterSet_pub {set : SolanaM Unit} {k : Unit → SolanaM α} {C : SvmState → Prop}
    {Q : α → SvmState → Prop} {s : SvmState}
    (write : ∃ t, set s = .ok () t ∧ t.stackSp = s.stackSp ∧ C t)
    (next : ∀ t, C t → ExecAuto.ExecOk (k ()) t Q) : ExecAuto.ExecOk (set >>= k) s Q :=
  match write with | ⟨t, run, _, post⟩ => ExecAuto.ExecOk.bind_of_eq run (next t post)

private theorem sync_act_pub {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ s', syncLegMargins m p i curSlot s = .ok () s' := by
  obtain ⟨hE1, _, hDm, _, hDi, hMm, hIm, hlock, hcap⟩ := hF
  have f := pf.leg hi
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let rawB := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, sA, hEffRun⟩ := effQtyCeil_ok_pub L.rawBasis oi rawB (hSp.mono (by omega))
  obtain ⟨hEffVal, hEffStep⟩ := effQtyCeil_spec (hSp.mono (by omega)) hEffRun
  have hEffNat : eff.toNat = effNat L M := by
    simp [hEffVal, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, rawB]
  have roomA : StackRoom sA 16 := StackStep.room_after (need := 16) (k := 8) (hSp.mono (by omega)) hEffStep.1
  obtain ⟨n0, sB, hCm1⟩ := cmaf_ok_pub eff oi rawB M.markPrice M.mmBps M.minMm roomA
    (hEffNat ▸ hE1) (hEffNat ▸ hDm)
  obtain ⟨mVal, hCm1S⟩ := computeMarginWithAdlFloor_spec roomA hCm1
  have roomB : StackRoom sB 16 :=
    StackStep.room_after (need := 16) (k := 24) hSp (hEffStep.trans hCm1S).1
  obtain ⟨n1, sC, hCm2⟩ := cmaf_ok_pub eff oi rawB M.markPrice M.imBps M.minMm roomB
    (hEffNat ▸ hE1) (hEffNat ▸ hDi)
  obtain ⟨iVal, hCm2S⟩ := computeMarginWithAdlFloor_spec roomB hCm2
  have mm := newMargin_toNat hEffNat mVal rfl
  have im := newMargin_toNat hEffNat iVal rfl
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  have res : ∃ b s', syncLegMargins m p i curSlot s = .ok b s' ∧ True := by
    unfold syncLegMargins
    refine bind_totP _ (fieldRun Leg.cachedMm c.rl) (bind_totP _ (fieldRun Leg.cachedIm c.rl) ?_)
    refine bind_totP _ (fieldRun Leg.side c.rl) (bind_totP _ (fieldRun Leg.rawBasis c.rl) ?_)
    refine bind_totP _ (TypedMultiMarketOutageExit.load_sideSel s m L.side Market.oiLongOff
      Market.oiShortOff M.oiLong M.oiShort (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)) ?_
    refine bind_totP _ (TypedMultiMarketOutageExit.load_sideSel s m L.side Market.rawBasisLongOff
      Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort
      (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
    refine bind_totP eff ((congrFun (ite_eq_left hact) s).trans hEffRun) ?_
    have c := c.stackOnly f hEffStep.2.1
    refine bind_totP _ (fieldRun Market.markPrice c.rm) (bind_totP _ (fieldRun Market.minMm c.rm)
      (bind_totP _ (fieldRun Market.mmBps c.rm) ?_))
    refine bind_totP n0 hCm1 ?_
    have c := c.stackOnly f hCm1S.2.1
    refine bind_totP _ (fieldRun Market.imBps c.rm) (bind_totP n1 hCm2 ?_)
    have c := c.stackOnly f hCm2S.2.1
    refine bind_totP _ (fieldRun PortfolioHeader.totalMm c.rh)
      (bind_totP _ (fieldRun PortfolioHeader.totalIm c.rh) ?_)
    generalize (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
      then M.minMm else n0) = nM at mm ⊢
    generalize (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
      then M.minMm else n1) = nI at im ⊢
    refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
    refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
    refine afterSet_pub (ctx_set_PortfolioHeader_totalMm f c _) fun _ c => ?_
    refine afterSet_pub (ctx_set_PortfolioHeader_totalIm f c _) fun _ c => ?_
    refine afterSet_pub (ctx_set_Leg_cachedMm f c nM) fun _ c => ?_
    refine afterSet_pub (ctx_set_Leg_cachedIm f c nI) fun _ c => ?_
    refine afterSet_pub (ctx_set_Leg_lastRefreshSlot f c curSlot) fun _ c => ?_
    refine afterSet_pub (ctx_set_Leg_bankruptMark f c 0) fun _ c => ?_
    refine bind_totP _ (fieldRun Market.lastOracleSlot c.rm) ?_
    refine afterSet_pub (ctx_set_Leg_postOracle f c _) fun _ c => ?_
    refine bind_totP _ (fieldRun Leg.lockedMm c.rl) ?_
    by_cases hA : L.lockedMm > nM
    · simp only [hA, ↓reduceIte]
      have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
      refine afterSet_pub (ctx_set_Leg_lockedMm f c nM) fun _ c => ?_
      obtain ⟨r1, s9, h9, -, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
        (show _ ≤ H.totalLockedMm.toNat by omega)
      obtain ⟨r2, s10, h10, -, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
        (show H.capital.toNat + _ < 2 ^ 64 by omega)
      exact bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩)
    · simp only [hA, ↓reduceIte]
      by_cases hB : nM > L.lockedMm
      · simp only [hB, ↓reduceIte]
        refine bind_totP _ (fieldRun PortfolioHeader.capital c.rh) ?_
        generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
        have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ ld_le _ _
        by_cases hT : tu > 0
        · simp only [hT, ↓reduceIte]
          refine afterSet_pub (ctx_set_PortfolioHeader_capital f c _) fun _ c => ?_
          obtain ⟨r1, s9, h9, -, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
            (show H.totalLockedMm.toNat + _ < 2 ^ 64 by omega)
          obtain ⟨s10, h10, -, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
          exact bind_totP r1 h9 ⟨(), s10, h10, trivial⟩
        · simp only [hT, ↓reduceIte]
          exact ⟨(), _, rfl, trivial⟩
      · simp only [hB, ↓reduceIte]
        exact ⟨(), _, rfl, trivial⟩
  obtain ⟨_, s', run, _⟩ := res
  exact ⟨s', run⟩

private theorem floor_run_pub {s : SvmState} {a b d : UInt64} (room : StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  have value : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)
  exact ⟨t, value ▸ run, memStackOr_false_of_stack mem, stack⟩

private theorem deriveAdl_run_pub (oi r : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) := by
  by_cases stop : r = 0 ∨ oi ≥ r
  · simp only [Core.Kernels.deriveAdlU64, wdAdl, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      stop, ↓reduceIte]
    exact ⟨s, rfl, MemStackOr.refl _ _⟩
  · have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr (fun h => stop (Or.inr h))))
    have product := Nat.mul_le_mul_right ADL_ONE.toNat le
    rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at product
    obtain ⟨t, run, mem, _⟩ := floor_run_pub room (fun h => stop (Or.inl h))
      (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul product) ADL_ONE.toNat_lt)
    exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩

private theorem oiRed_run_pub (oi r rawB : UInt64) {s : SvmState} (room : StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  · split
    · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
    · have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
      have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
      obtain ⟨t, run, mem, stack⟩ := floor_run_pub room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
      exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩

private theorem close_wd_run_pub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (hSp : StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
          Market.adlShortOff rawB true) s = .ok () s' ∧
      StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := oiRed_run_pub oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi := TypedMultiMarketOutageExit.load_sideSel s m side Market.oiLongOff Market.oiShortOff _ _
    (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)
  have readRaw := TypedMultiMarketOutageExit.load_sideSel s m side Market.rawBasisLongOff
    Market.rawBasisShortOff _ _ (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  change _ = SvmStep.ok oi s at readOi
  change _ = SvmStep.ok raw s at readRaw
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp1, c1⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp2, c2⟩ := ctx_set_Market_rawBasisLong f c1 (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp1, c1⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp2, c2⟩ := ctx_set_Market_rawBasisShort f c1 (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp2.trans sp1)
    obtain ⟨_, adl, fw⟩ := deriveAdl_run_pub (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c2.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      unfold Core.Kernels.closeSingleLegSide
      refine bind_step readOi (bind_step readRaw ?_)
      rw [ite_eq_right (by decide)]
      refine bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post

/-- DEX record after Mode 0 loss settlement (`settleFirewallLoss`). -/
def lossDex (D : Dex) (M : Market) (c capDeb : UInt64) : Dex :=
  let D1 := { D with totalBuffer := D.totalBuffer - c }
  let M1 := { M with buffer := M.buffer - c }
  let D2 := creditDex D1 M1 c
  let M2 := creditMkt M1 c
  let D3 := { D2 with totalCapital := D2.totalCapital - capDeb }
  creditDex D3 M2 capDeb

/-- Market record after Mode 0 loss settlement (`settleFirewallLoss` + status flip on empty buffer). -/
def lossMkt (M : Market) (pnlBurned c capDeb : UInt64) (toWd : Bool) : Market :=
  let M0 := { M with totalPosPnl := M.totalPosPnl - pnlBurned, buffer := M.buffer - c,
                     cumBadDebtPaid := if c > 0 then M.cumBadDebtPaid + c else M.cumBadDebtPaid }
  let M1 := creditMkt M0 c
  let M2 := creditMkt M1 capDeb
  if toWd then { M2 with status := STATUS_WINDDOWN } else M2

private theorem lossMkt_margin_fields (M : Market) (pnlBurned c capDeb : UInt64) (toWd : Bool) :
    let M' := lossMkt M pnlBurned c capDeb toWd
    M'.magic = M.magic ∧ M'.marketId = M.marketId ∧ M'.dex = M.dex ∧
    M'.markPrice = M.markPrice ∧ M'.lastOracleSlot = M.lastOracleSlot ∧
    M'.maxStaleness = M.maxStaleness ∧ M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧
    M'.liqFeeBps = M.liqFeeBps ∧ M'.minMm = M.minMm ∧
    M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
    M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧ M'.activeLegs = M.activeLegs ∧
    M'.status = (if toWd then STATUS_WINDDOWN else M.status) := by
  unfold lossMkt creditMkt
  dsimp only
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem creditMkt_margin_fields (M : Market) (capDeb : UInt64) :
    let M' := creditMkt M capDeb
    M'.magic = M.magic ∧ M'.marketId = M.marketId ∧ M'.dex = M.dex ∧
    M'.markPrice = M.markPrice ∧ M'.lastOracleSlot = M.lastOracleSlot ∧
    M'.maxStaleness = M.maxStaleness ∧ M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧
    M'.liqFeeBps = M.liqFeeBps ∧ M'.minMm = M.minMm ∧
    M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
    M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧ M'.activeLegs = M.activeLegs ∧
    M'.status = M.status ∧ M'.buffer = M.buffer := by
  unfold creditMkt
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hdr_set_cap_eq (H : PortfolioHeader) (hc : H.capital = 0) :
    H = { H with capital := 0 } := by
  cases H
  simp_all

private theorem leg_set_lock_eq (L : Leg) (hl : L.lockedMm = 0) :
    L = { L with lockedMm := 0 } := by
  cases L
  simp_all

/-- Generalized Mode 0 loss settlement (`settleAndRefreshLeg`) allowing arbitrary `L.posPnl`,
`H.capital`, `L.lockedMm`, and `M.buffer` (requiring only `L.posPnl + H.capital + L.lockedMm < loss`
so `shortfall > 0`). Only leg `i`'s isolated firewall is debited, sibling legs are untouched. -/
theorem multiLeg_settleAndRefreshLeg_loss_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : kSideOf L M < L.entryK) (ha : M.status = STATUS_ACTIVE) (fits : SyncFits L M H)
    (hshort : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < legLossNat L M)
    (hTotPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
    (hLock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hCapD : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat)
    (hBufD : M.buffer.toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hDIns : D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hReal : M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
    (hDRes : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64) :
    ∃ sf t nM nI,
      settleAndRefreshLeg d m p i curSlot true s = .ok sf t ∧ 0 < sf.toNat ∧
      sf.toNat = legLossNat L M - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat) ∧
      let chg := minU sf M.buffer
      let capDeb := H.capital + L.lockedMm
      let toWd := decide (M.buffer.toNat ≤ sf.toNat)
      Ctx s0 t d m p (legPtrAt p i) (lossDex D M chg capDeb) (lossMkt M L.posPnl chg capDeb toWd)
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := 0
                 totalLockedMm := H.totalLockedMm - L.lockedMm }
        { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                 lockedMm := 0, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if M.lastOracleSlot == curSlot then 1 else 0 } ∧
      StackStep s t 56 ∧ nM.toNat = newMarginNat L M M.mmBps ∧
      nI.toNat = newMarginNat L M M.imBps := by
  have f := pf.leg hi
  obtain ⟨loss, s1, hLossRun, hLossVal, hLossStep⟩ := mulDiv64CeilSat_exists L.rawBasis
    (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  have hLossNat : loss.toNat = legLossNat L M := by
    rw [hLossVal, legLossNat, ite_eq_left hk]
  clear hLossVal
  have c1 := c.stackOnly f hLossStep.2.1
  have room1 : StackRoom s1 48 := hLossStep.1.room_after (room.mono (by omega))
  have hltPnlNat : L.posPnl.toNat < loss.toNat := by omega
  have hltPnl : L.posPnl < loss := UInt64.lt_iff_toNat_lt.mpr hltPnlNat
  have hnotPnl : ¬ loss < L.posPnl := fun h => Nat.lt_asymm hltPnlNat (UInt64.lt_iff_toNat_lt.mp h)
  have hrem1 : (loss - L.posPnl).toNat = loss.toNat - L.posPnl.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltPnl)
  have hltCapNat : H.capital.toNat < (loss - L.posPnl).toNat := by omega
  have hltCap : H.capital < loss - L.posPnl := UInt64.lt_iff_toNat_lt.mpr hltCapNat
  have hnotCap : ¬ loss - L.posPnl < H.capital :=
    fun h => Nat.lt_asymm hltCapNat (UInt64.lt_iff_toNat_lt.mp h)
  have hrem2 : (loss - L.posPnl - H.capital).toNat =
      loss.toNat - L.posPnl.toNat - H.capital.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltCap), hrem1]
  have hltLockNat : L.lockedMm.toNat < (loss - L.posPnl - H.capital).toNat := by omega
  have hltLock : L.lockedMm < loss - L.posPnl - H.capital := UInt64.lt_iff_toNat_lt.mpr hltLockNat
  have hnotLock : ¬ loss - L.posPnl - H.capital < L.lockedMm :=
    fun h => Nat.lt_asymm hltLockNat (UInt64.lt_iff_toNat_lt.mp h)
  let sf := loss - L.posPnl - H.capital - L.lockedMm
  have hsfNat : sf.toNat = loss.toNat - L.posPnl.toNat - H.capital.toNat - L.lockedMm.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hltLock), hrem2]
  have hsfPosNat : 0 < sf.toNat := by omega
  have hsfNe : (sf == 0) = false := beq_eq_false_iff_ne.mpr
    (fun h => Nat.ne_of_gt hsfPosNat (congrArg UInt64.toNat h))
  -- Burn posPnl (continuation-passing with first-order `kRest` to match `do` join points)
  obtain ⟨s2, hBurnK, hsp2, c2⟩ : ∃ s2, (∀ {β : Type} (kRest : SolanaM β) {b : β} {u : SvmState},
        kRest s2 = .ok b u →
        (if L.posPnl > 0 then (Market.sub_totalPosPnl m L.posPnl Err.arithmeticOverflow >>= fun _ => kRest)
         else kRest) s1 = .ok b u) ∧
      s2.stackSp = s1.stackSp ∧
      Ctx s0 s2 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl } H L := by
    by_cases hp : L.posPnl > 0
    · obtain ⟨_, s2, hsub, hsp, c2⟩ := ctx_sub_Market_totalPosPnl f c1 L.posPnl hTotPnl
      refine ⟨s2, fun {β} kRest {b u} hk => ?_, hsp, c2⟩
      simp only [hp, ↓reduceIte]
      exact bind_step hsub hk
    · have hpZ : L.posPnl = 0 := u64_eq_zero_of_not_pos hp
      refine ⟨s1, fun {β} kRest {b u} hk => ?_, rfl, by simpa only [hpZ, UInt64.sub_zero] using c1⟩
      simp only [hp, ↓reduceIte]
      exact hk
  -- Debit free capital
  obtain ⟨s3, hFreeK, hsp3, c3⟩ : ∃ s3, (∀ {β : Type} (kRest : SolanaM β) {b : β} {u : SvmState},
        kRest s3 = .ok b u →
        (if H.capital > 0 then (PortfolioHeader.set_capital p (H.capital - H.capital) >>= fun _ => kRest)
         else kRest) s2 = .ok b u) ∧ s3.stackSp = s2.stackSp ∧
      Ctx s0 s3 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl }
        { H with capital := 0 } L := by
    by_cases hc : H.capital > 0
    · obtain ⟨s3, hset, hsp, c3⟩ := ctx_set_PortfolioHeader_capital f c2 0
      refine ⟨s3, fun {β} kRest {b u} hk => ?_, hsp, c3⟩
      simp only [hc, UInt64.sub_self, ↓reduceIte]
      exact bind_step hset hk
    · have hcZ : H.capital = 0 := u64_eq_zero_of_not_pos hc
      refine ⟨s2, fun {β} kRest {b u} hk => ?_, rfl, c2.cc rfl rfl (hdr_set_cap_eq H hcZ) rfl⟩
      simp only [hc, ↓reduceIte]
      exact hk
  -- Debit lockedMm
  obtain ⟨s4, hLockK, hsp4, c4⟩ : ∃ s4, (∀ {β : Type} (kRest : SolanaM β) {b : β} {u : SvmState},
        kRest s4 = .ok b u →
        (if L.lockedMm > 0 then (do
          Leg.set_lockedMm (legPtrAt p i) (L.lockedMm - L.lockedMm)
          let _ ← PortfolioHeader.sub_totalLockedMm p L.lockedMm
          kRest)
         else kRest) s3 = .ok b u) ∧ s4.stackSp = s3.stackSp ∧
      Ctx s0 s4 d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl - L.posPnl }
        { H with capital := 0, totalLockedMm := H.totalLockedMm - L.lockedMm }
        { L with lockedMm := 0 } := by
    by_cases hl : L.lockedMm > 0
    · obtain ⟨s3a, hsetL, hsp3a, c3a⟩ := ctx_set_Leg_lockedMm f c3 0
      obtain ⟨_, s4, hsubL, hsp4, c4⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c3a L.lockedMm hLock
      refine ⟨s4, fun {β} kRest {b u} hk => ?_, hsp4.trans hsp3a, c4⟩
      simp only [hl, UInt64.sub_self, ↓reduceIte]
      exact bind_step hsetL (bind_step hsubL hk)
    · have hlZ : L.lockedMm = 0 := u64_eq_zero_of_not_pos hl
      refine ⟨s3, fun {β} kRest {b u} hk => ?_, rfl, c3.cc rfl rfl (by simp [hlZ]) (leg_set_lock_eq L hlZ)⟩
      simp only [hl, ↓reduceIte]
      exact hk
  -- Write off shortfall against buffer
  let chg := minU sf M.buffer
  have hchgEq : (if sf < M.buffer then sf else M.buffer) = chg := rfl
  have hchgLe : chg.toNat ≤ sf.toNat ∧ chg.toNat ≤ M.buffer.toNat := by
    have hm := minU_toNat sf M.buffer
    change chg.toNat = min sf.toNat M.buffer.toNat at hm
    omega
  let D1 := { D with totalBuffer := D.totalBuffer - chg }
  let M1 := { M with totalPosPnl := M.totalPosPnl - L.posPnl, buffer := M.buffer - chg,
                     cumBadDebtPaid := if chg > 0 then M.cumBadDebtPaid + chg else M.cumBadDebtPaid }
  let D2 := creditDex D1 M1 chg
  let M2 := creditMkt M1 chg
  let H4 := { H with capital := 0, totalLockedMm := H.totalLockedMm - L.lockedMm }
  let L4 := { L with lockedMm := 0 }
  obtain ⟨s5, hBufRun, hsp5, c5⟩ : ∃ s5, writeOffShortfall d m sf true s4 = .ok sf s5 ∧
      s5.stackSp = s4.stackSp ∧ Ctx s0 s5 d m p (legPtrAt p i) D2 M2 H4 L4 := by
    by_cases hcp : chg > 0
    · obtain ⟨_, s4a, h4a, hsp4a, c4a⟩ := ctx_sub_Market_buffer f c4 chg hchgLe.2
      obtain ⟨_, s4b, h4b, hsp4b, c4b⟩ := ctx_sub_Dex_totalBuffer f c4a chg (Nat.le_trans hchgLe.2 hBufD)
      obtain ⟨s4c, h4c, hsp4c, c4c⟩ := ctx_set_Market_cumBadDebtPaid f c4b (M.cumBadDebtPaid + chg)
      have c4c' : Ctx s0 s4c d m p (legPtrAt p i) D1 M1 H4 L4 :=
        c4c.cc rfl (by simp [M1, hcp]) rfl rfl
      obtain ⟨s5, hcr, hsp5, c5⟩ := creditMarketFromLoser_exists f c4c' chg (by
          dsimp [M1]
          omega)
        (by
          dsimp [D1]
          omega)
        (by
          dsimp [M1]
          omega)
        (by
          dsimp [D1]
          omega)
      refine ⟨s5, ?_, by rw [hsp5, hsp4c, hsp4b, hsp4a], c5⟩
      unfold writeOffShortfall
      simp only [hsfNe, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      refine bind_step (fieldRun Market.buffer c4.rm) ?_
      rw [hchgEq]
      simp only [hcp, ↓reduceIte]
      exact bind_step h4a (bind_step h4b (bind_step (fieldRun Market.cumBadDebtPaid c4b.rm)
        (bind_step h4c (bind_step hcr rfl))))
    · have hchgZ : chg = 0 := u64_eq_zero_of_not_pos hcp
      refine ⟨s4, ?_, rfl, ?_⟩
      · unfold writeOffShortfall
        simp only [hsfNe, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
        refine bind_step (fieldRun Market.buffer c4.rm) ?_
        rw [hchgEq]
        simp only [hcp, ↓reduceIte]
        rfl
      · exact c4.cc (by simp [D2, D1, hchgZ, creditDex_zero])
          (by simp [M2, M1, hchgZ, creditMkt_zero]) rfl rfl
  -- Debit capital + lockedMm from Dex totalCapital and credit market
  let capDeb := H.capital + L.lockedMm
  have hcapDebNat : capDeb.toNat = H.capital.toNat + L.lockedMm.toNat :=
    u64_add_toNat_noWrap (by
      have := D.totalCapital.toNat_lt
      omega)
  let D3 := creditDex { D2 with totalCapital := D2.totalCapital - capDeb } M2 capDeb
  let M3 := creditMkt M2 capDeb
  obtain ⟨s6, hCapK, hsp6, c6⟩ : ∃ s6, (∀ {β : Type} (kRest : SolanaM β) {b : β} {u : SvmState},
        kRest s6 = .ok b u →
        (if capDeb > 0 then (do
          let _ ← Dex.sub_totalCapital d capDeb
          creditMarketFromLoser d m capDeb
          kRest)
         else kRest) s5 = .ok b u) ∧ s6.stackSp = s5.stackSp ∧
      Ctx s0 s6 d m p (legPtrAt p i) D3 M3 H4 L4 := by
    have hm := minU_toNat chg M1.insFronted
    change (if chg < M1.insFronted then chg else M1.insFronted).toNat = _ at hm
    have hrepayLe : (if chg < M1.insFronted then chg else M1.insFronted).toNat ≤ chg.toNat := by omega
    have htoRLe : (chg - if chg < M1.insFronted then chg else M1.insFronted).toNat ≤ chg.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrepayLe)]
      omega
    have hM2Ins : M2.insurance.toNat ≤ M.insurance.toNat + chg.toNat := by
      dsimp only [M2, creditMkt]
      have hfit : M.insurance.toNat +
          (if chg < M1.insFronted then chg else M1.insFronted).toNat < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap hfit]
      change M.insurance.toNat + _ ≤ _
      omega
    have hM2Real : M2.realizedPool.toNat ≤ M.realizedPool.toNat + chg.toNat := by
      dsimp only [M2, creditMkt]
      have hfit : M.realizedPool.toNat +
          (chg - if chg < M1.insFronted then chg else M1.insFronted).toNat < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap hfit]
      change M.realizedPool.toNat + _ ≤ _
      omega
    have hD2Ins : D2.totalInsurance.toNat ≤ D.totalInsurance.toNat + chg.toNat := by
      dsimp only [D2, creditDex]
      have hfit : D.totalInsurance.toNat +
          (if chg < M1.insFronted then chg else M1.insFronted).toNat < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap hfit]
      change D.totalInsurance.toNat + _ ≤ _
      omega
    have hD2Res : D2.totalResidual.toNat ≤ D.totalResidual.toNat + chg.toNat := by
      dsimp only [D2, creditDex]
      have hfit : D.totalResidual.toNat +
          (chg - if chg < M1.insFronted then chg else M1.insFronted).toNat < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap hfit]
      change D.totalResidual.toNat + _ ≤ _
      omega
    have hD2Cap : D2.totalCapital = D.totalCapital := rfl
    by_cases hcd : capDeb > 0
    · obtain ⟨_, s5a, h5a, hsp5a, c5a⟩ := ctx_sub_Dex_totalCapital f c5 capDeb (by
        rw [hD2Cap, hcapDebNat]
        exact hCapD)
      obtain ⟨s6, h6, hsp6, c6⟩ := creditMarketFromLoser_exists f c5a capDeb
        (by
          rw [hcapDebNat]
          omega)
        (by
          change D2.totalInsurance.toNat + capDeb.toNat < 2 ^ 64
          rw [hcapDebNat]
          omega)
        (by
          rw [hcapDebNat]
          omega)
        (by
          change D2.totalResidual.toNat + capDeb.toNat < 2 ^ 64
          rw [hcapDebNat]
          omega)
      refine ⟨s6, fun {β} kRest {b u} hk => ?_, by rw [hsp6, hsp5a], c6⟩
      simp only [hcd, ↓reduceIte]
      exact bind_step h5a (bind_step h6 hk)
    · have hcdZ : capDeb = 0 := u64_eq_zero_of_not_pos hcd
      refine ⟨s5, fun {β} kRest {b u} hk => ?_, rfl,
          c5.cc (by simp [D3, hcdZ, creditDex_zero]) (by simp [M3, hcdZ, creditMkt_zero]) rfl rfl⟩
      simp only [hcd, ↓reduceIte]
      exact hk
  -- Conditional wind-down status flip if buffer became 0
  let toWd := decide (M.buffer.toNat ≤ sf.toNat)
  have hBufZero : (M3.buffer == 0) = toWd := by
    have hbuf3 : M3.buffer = M.buffer - chg := by simp [M3, M2, M1, creditMkt]
    rw [hbuf3]
    by_cases hle : M.buffer.toNat ≤ sf.toNat
    · have hnl : ¬ sf < M.buffer := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr hle)
      have hchgE : chg = M.buffer := ite_eq_right hnl
      simp [toWd, hle, hchgE]
    · have hlt : sf < M.buffer := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have hchgE : chg = sf := ite_eq_left hlt
      have hnz : (M.buffer - sf).toNat > 0 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)]
        omega
      have hne : M.buffer - sf ≠ 0 := fun h => Nat.ne_of_gt hnz (congrArg UInt64.toNat h)
      simp [toWd, hle, hchgE, hne]
  have hSt3 : M3.status = STATUS_ACTIVE := by
    simpa [M3, M2, M1, creditMkt] using ha
  let M4 := if toWd then { M3 with status := STATUS_WINDDOWN } else M3
  obtain ⟨s7, hWdK, hsp7, c7⟩ : ∃ s7, (∀ {β : Type} (kRest : SolanaM β) {b : β} {u : SvmState},
        kRest s7 = .ok b u →
        (do
          if (← Market.get_status m) == STATUS_ACTIVE &&
             (← Market.get_buffer m) == 0 then
            Market.set_status m STATUS_WINDDOWN
            kRest
          else kRest) s6 = .ok b u) ∧
      s7.stackSp = s6.stackSp ∧ Ctx s0 s7 d m p (legPtrAt p i) D3 M4 H4 L4 := by
    by_cases hwd : toWd = true
    · obtain ⟨s7, h7, hsp7, c7⟩ := ctx_set_Market_status f c6 STATUS_WINDDOWN
      refine ⟨s7, fun {β} kRest {b u} hk => ?_, hsp7, c7.cc rfl (by simp [M4, hwd]) rfl rfl⟩
      refine bind_step (fieldRun Market.status c6.rm) ?_
      simp only [hSt3, beq_self_eq_true, Bool.true_and]
      refine bind_step (fieldRun Market.buffer c6.rm) ?_
      simp only [hBufZero, hwd, ↓reduceIte]
      exact bind_step h7 hk
    · refine ⟨s6, fun {β} kRest {b u} hk => ?_, rfl, c6.cc rfl (by simp [M4, hwd]) rfl rfl⟩
      refine bind_step (fieldRun Market.status c6.rm) ?_
      simp only [hSt3, beq_self_eq_true, Bool.true_and]
      refine bind_step (fieldRun Market.buffer c6.rm) ?_
      simp only [hBufZero, Bool.eq_false_iff.mpr hwd, Bool.false_eq_true, ↓reduceIte]
      exact hk
  -- Set entryK, skip realizeWinnerPnl (0), set posPnl = 0
  obtain ⟨s8, hEkRun, hsp8, c8⟩ := ctx_set_Leg_entryK f c7 (kSideOf L M)
  obtain ⟨s9, hPpRun, hsp9, c9⟩ := ctx_set_Leg_posPnl f c8 0
  have hspAll : s9.stackSp = s1.stackSp := by rw [hsp9, hsp8, hsp7, hsp6, hsp5, hsp4, hsp3, hsp2]
  have room9 : StackRoom s9 40 := (room1.mono (by omega)).of_sp_eq hspAll
  -- Run syncLegMargins on c9
  let L9 := { L4 with entryK := kSideOf L M, posPnl := 0 }
  have hM4fields :
      M4.markPrice = M.markPrice ∧ M4.lastOracleSlot = M.lastOracleSlot ∧
      M4.imBps = M.imBps ∧ M4.mmBps = M.mmBps ∧ M4.minMm = M.minMm ∧
      M4.oiLong = M.oiLong ∧ M4.oiShort = M.oiShort ∧
      M4.rawBasisLong = M.rawBasisLong ∧ M4.rawBasisShort = M.rawBasisShort := by
    unfold creditMkt at *
    dsimp only [M4, M3, M2, M1]
    split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heff9 : effNat L9 M4 = effNat L M := by
    simp [effNat, L9, L4, hM4fields.2.2.2.2.2.1, hM4fields.2.2.2.2.2.2.1,
      hM4fields.2.2.2.2.2.2.2.1, hM4fields.2.2.2.2.2.2.2.2]
  have hnew9 (b : UInt64) : newMarginNat L9 M4 b = newMarginNat L M b := by
    simp [newMarginNat, heff9, L9, L4, hM4fields.1, hM4fields.2.2.2.2.1, hM4fields.2.2.2.2.2.1,
      hM4fields.2.2.2.2.2.2.1, hM4fields.2.2.2.2.2.2.2.1, hM4fields.2.2.2.2.2.2.2.2]
  have fits9 : SyncFits L9 M4 H4 := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, f9⟩ := fits
    have hSide9 : L9.side = L.side := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_⟩
    · rw [heff9, hM4fields.1]
      exact f1
    · rw [heff9, hM4fields.1, hM4fields.2.2.2.1]
      exact f2
    · rw [heff9, hM4fields.1, hM4fields.2.2.2.1, hSide9, hM4fields.2.2.2.2.2.1,
        hM4fields.2.2.2.2.2.2.1, hM4fields.2.2.2.2.2.2.2.1, hM4fields.2.2.2.2.2.2.2.2]
      exact f3
    · rw [heff9, hM4fields.1, hM4fields.2.2.1]
      exact f4
    · rw [heff9, hM4fields.1, hM4fields.2.2.1, hSide9, hM4fields.2.2.2.2.2.1,
        hM4fields.2.2.2.2.2.2.1, hM4fields.2.2.2.2.2.2.2.1, hM4fields.2.2.2.2.2.2.2.2]
      exact f5
    · simpa [hnew9, H4, L9, L4, hM4fields.2.2.2.1] using f6
    · simpa [hnew9, H4, L9, L4, hM4fields.2.2.1] using f7
    · dsimp only [H4]
      rw [UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLock)]
      omega
  obtain ⟨t, hSyncRun⟩ := sync_act_pub pf hi curSlot c9 room9 hs hr fits9
  obtain ⟨nM, nI, hnM, hnI, cSync, -, -⟩ := syncLegMargins_spec pf hi curSlot s9 t c9.rd c9.rm c9.rh c9.rl
    room9 hSyncRun
  have hlockZ : ∀ nm tlm : UInt64, lockRebal 0 nm 0 tlm = (0, 0, tlm) := by
    intro nm tlm
    unfold lockRebal minU
    by_cases hgt : nm > 0
    · simp [hgt]
    · simp [hgt]
  have hkSide : loadU64 m (if L.side == SIDE_LONG then Market.kLongOff else Market.kShortOff) s =
      .ok (TypedGeneralLiveness.kSideOf L M) s := by
    by_cases hL : L.side = SIDE_LONG
    · simpa [hL, TypedGeneralLiveness.kSideOf] using
        (loadU64_ok_iff m Market.kLongOff M.kLong s s).mpr ⟨congrArg Market.kLong c.rm.symm, rfl⟩
    · simpa [hL, TypedGeneralLiveness.kSideOf] using
        (loadU64_ok_iff m Market.kShortOff M.kShort s s).mpr ⟨congrArg Market.kShort c.rm.symm, rfl⟩
  have hRunFull : settleAndRefreshLeg d m p i curSlot true s = .ok sf t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
      simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
    rw [ite_eq_left hact]
    refine bind_step hkSide (bind_step (fieldRun Leg.entryK c.rl) ?_)
    have hnk : ¬ (kSideOf L M > L.entryK) := Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp hk)
    rw [ite_eq_right (by simpa [UInt64.lt_iff_toNat_lt] using hnk)]
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using hk)]
    refine bind_step hLossRun ?_
    -- Unfold settleFirewallLoss cleanly via continuation helpers
    have hSfl : settleFirewallLoss d m p (legPtrAt p i) L.posPnl loss true s1 = .ok (0, sf) s6 := by
      unfold settleFirewallLoss
      rw [show (if loss < L.posPnl then loss else L.posPnl) = L.posPnl from ite_eq_right hnotPnl,
        UInt64.sub_self]
      dsimp only
      refine hBurnK _ ?_
      refine bind_step (fieldRun PortfolioHeader.capital c2.rh) ?_
      rw [show (if loss - L.posPnl < H.capital then loss - L.posPnl else H.capital) = H.capital from
        ite_eq_right hnotCap]
      refine hFreeK _ ?_
      refine bind_step (fieldRun Leg.lockedMm c3.rl) ?_
      rw [show (if loss - L.posPnl - H.capital < L.lockedMm then
          loss - L.posPnl - H.capital else L.lockedMm) = L.lockedMm from ite_eq_right hnotLock]
      refine hLockK _ ?_
      refine bind_step hBufRun ?_
      exact hCapK _ rfl
    refine bind_step hSfl ?_
    dsimp only
    have hsfPos : (0 : UInt64) < sf := UInt64.lt_iff_toNat_lt.mpr hsfPosNat
    rw [ite_eq_left hsfPos]
    refine hWdK _ ?_
    exact bind_step hEkRun (bind_step (rfl : realizeWinnerPnl d m p 0 s8 = .ok 0 s8)
      (bind_step hPpRun (bind_step hSyncRun rfl)))
  have hStep := ((TypedTradeWire1.settle_idk pf hi curSlot true).run (fun _ => room) hRunFull).1
  refine ⟨sf, t, nM, nI, hRunFull, hsfPosNat, ?_, ?_, hStep,
    hnM.trans (by
      rw [hM4fields.2.2.2.1]
      exact hnew9 M.mmBps),
    hnI.trans (by
      rw [hM4fields.2.2.1]
      exact hnew9 M.imBps)⟩
  · rw [hsfNat, hLossNat]
    omega
  exact (c9.trans cSync).cc rfl rfl
    (by
      dsimp only [L9]
      simp [H4, L4, hlockZ])
    (by
      dsimp only [L9]
      simp [L4, H4, hlockZ, hM4fields.2.1])

/-- Generalized `debitFreeK` allowing arbitrary `L.lockedMm ≤ H.totalLockedMm`. Flattens leg `i`,
decrements `activeLegs`, releases `L.lockedMm` back to `H.capital`, frees leg `i` to `zeroLeg`,
and preserves all 7 sibling leg slots `j ≠ i` identically. -/
theorem multiLeg_debitFreeK_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (active : L.active ≠ 0)
    (pnl : L.posPnl = 0) (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (count : 1 ≤ M.activeLegs.toNat)
    (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, TypedLiqPhases.debitFreeK m p i L.rawBasis curSlot s = .ok () t ∧
      Dex.read t d = D ∧ Market.read t m = { M with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read t p =
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
                 capital := H.capital + L.lockedMm
                 totalLockedMm := H.totalLockedMm - L.lockedMm } ∧
      Leg.read t (legPtrAt p i) = zeroLeg ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨b, raw, spb, cb⟩ := ctx_set_Leg_rawBasis f c 0
  obtain ⟨e, side, spe, ce⟩ := ctx_set_Leg_side f cb SIDE_FLAT
  obtain ⟨_, v, debit, spv, cv⟩ := ctx_sub_Market_activeLegs f ce 1 count
  have roomV : StackRoom v 40 := room.of_sp_eq (spv.trans (spe.trans spb))
  obtain ⟨u, nM, nI, sync, _, _, _, flat, cu, _⟩ :=
    sync_run pf hi curSlot cv roomV (Or.inl rfl) mm im hlock cap
  obtain ⟨rfl, rfl⟩ := flat rfl
  have hReb : lockRebal L.lockedMm 0 H.capital H.totalLockedMm =
      (0, H.capital + L.lockedMm, H.totalLockedMm - L.lockedMm) := by
    unfold lockRebal
    by_cases hgt : L.lockedMm > 0
    · simp only [hgt, UInt64.sub_zero, ↓reduceIte]
    · have hz : L.lockedMm = 0 := u64_eq_zero_of_not_pos hgt
      simp only [hz, UInt64.add_zero, UInt64.sub_zero]
      have hn : ¬ (0 : UInt64) > 0 := by decide
      simp only [hn, ↓reduceIte]
  obtain ⟨t, free⟩ := op17_freeLeg_total p i u
  obtain ⟨writes, zero, _, other, hdr, dex, mkt⟩ := freeLegIfEmpty_spec pf i hi u t free
  have z : Leg.read t (legPtrAt p i) = zeroLeg :=
    zero (cu.rl ▸ by simp [active, pnl, hReb])
  refine ⟨t, ?_, dex.trans cu.rd, mkt.trans cu.rm, ?_, z, fun j hj ne => ?_, ?_⟩
  · have db : debitLegRaw m p i L.rawBasis curSlot s = .ok () u := by
      unfold debitLegRaw
      refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
      simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
      exact bind_step raw (bind_step side (bind_step debit sync))
    exact bind_step db free
  · rw [hdr, cu.rh]
    simp [hReb]
  · rw [other j hj ne]
    exact Ctx.other_leg pf hi hj (Ne.symm ne) cu
  · exact (op17_wall_of_ctx f cu).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes)

private theorem proportionalOiForRawU64_run_pub (rawClose oiSide rawSide : UInt64)
    {s : SvmState} (room : StackRoom s 8) (_hoi : oiSide.toNat ≤ rawSide.toNat)
    (hrc : rawClose.toNat ≤ rawSide.toNat) :
    ∃ eff t, proportionalOiForRawU64 rawClose oiSide rawSide s = .ok eff t ∧
      eff.toNat ≤ oiSide.toNat ∧
      (0 < oiSide.toNat → 0 < rawSide.toNat →
        rawClose.toNat * oiSide.toNat ≤ eff.toNat * rawSide.toNat) ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  unfold proportionalOiForRawU64
  by_cases hz : (oiSide == 0 || rawSide == 0) = true
  · rw [ite_eq_left hz]
    refine ⟨0, s, rfl, Nat.zero_le _, ?_, MemStackOr.refl _ _, StackStep.refl _ _⟩
    intro ho hr
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with h1 | h2
    · exact absurd (congrArg UInt64.toNat h1) (Nat.ne_of_gt ho)
    · exact absurd (congrArg UInt64.toNat h2) (Nat.ne_of_gt hr)
  · rw [ite_eq_right hz]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
    have hoiPos : 0 < oiSide.toNat := Nat.pos_of_ne_zero (fun e => hz.1 (UInt64.toNat_inj.mp e))
    have hrawPos : 0 < rawSide.toNat := Nat.pos_of_ne_zero (fun e => hz.2 (UInt64.toNat_inj.mp e))
    by_cases heq : oiSide = rawSide
    · rw [ite_eq_left (beq_iff_eq.mpr heq)]
      let eff := if rawClose < oiSide then rawClose else oiSide
      refine ⟨eff, s, rfl, ?_, ?_, MemStackOr.refl _ _, StackStep.refl _ _⟩
      · dsimp only [eff]
        split
        · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
        · exact Nat.le_refl _
      · intro _ _
        have hr1 : eff.toNat = rawClose.toNat := by
          dsimp only [eff]
          split
          · rfl
          · have hge := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›)
            have hrc' : rawClose.toNat ≤ oiSide.toNat := heq ▸ hrc
            have he2 : rawClose.toNat = oiSide.toNat := by omega
            exact he2.symm
        rw [hr1, heq]
        exact Nat.le_refl _
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
      have hceilLe : (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) / rawSide.toNat ≤ oiSide.toNat := by
        have hmul := Nat.mul_le_mul_right oiSide.toNat hrc
        have hmul2 : (oiSide.toNat + 1) * rawSide.toNat = rawSide.toNat * oiSide.toNat + rawSide.toNat := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        have hlt : rawClose.toNat * oiSide.toNat + rawSide.toNat - 1 < (oiSide.toNat + 1) * rawSide.toNat := by
          omega
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hrawPos).mpr hlt)
      have fit : (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) / rawSide.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt hceilLe oiSide.toNat_lt
      obtain ⟨q, t, run, eq, _, step, mem, _⟩ :=
        mulDiv64Ceil_succeeds_full rawClose oiSide rawSide s (fun e => hz.2 e) fit room
      let c1 := if q == 0 then (1 : UInt64) else q
      let eff := if c1 < oiSide then c1 else oiSide
      have hqMul : rawClose.toNat * oiSide.toNat ≤ q.toNat * rawSide.toNat := by
        unfold ceilMulDiv ceilDiv at eq
        rw [eq]
        have hmod := Nat.div_add_mod (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) rawSide.toNat
        have hrem := Nat.mod_lt (rawClose.toNat * oiSide.toNat + rawSide.toNat - 1) hrawPos
        rw [Nat.mul_comm rawSide.toNat _] at hmod
        omega
      have hc1Le : c1.toNat ≤ oiSide.toNat := by
        dsimp only [c1]
        split
        · exact hoiPos
        · exact eq ▸ hceilLe
      have hc1Ge : q.toNat ≤ c1.toNat := by
        dsimp only [c1]
        split
        · rename_i hq0
          simp [beq_iff_eq.mp hq0]
        · exact Nat.le_refl _
      have heffEq : eff = c1 := by
        dsimp only [eff]
        split
        · rfl
        · exact UInt64.toNat_inj.mp (Nat.le_antisymm hc1Le (UInt64.not_lt.mp ‹_›)).symm
      refine ⟨eff, t, bind_step run rfl, ?_, ?_, memStackOr_false_of_stack mem, step⟩
      · rw [heffEq]
        exact hc1Le
      · intro _ _
        rw [heffEq]
        exact Nat.le_trans hqMul (Nat.mul_le_mul_right _ hc1Ge)

/-- Pure predicate mirroring `TypedLiqPhases.adlActive`'s `belowFloor` check. -/
def adlBelowFloor (M : Market) (side : UInt8) (rawClose eff : UInt64) : Bool :=
  let minOi := if M.oiLong < M.oiShort then M.oiLong else M.oiShort
  let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
  let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
  let remOi := minOi - eff
  let sameSideRem := if side = SIDE_LONG then rL' else rS'
  (eff == minOi && decide (sameSideRem > 0)) || (decide (eff < minOi) &&
    ((decide (rL' > 0) && decide (wdAdl remOi rL' < ADL_MIN)) ||
     (decide (rS' > 0) && decide (wdAdl remOi rS' < ADL_MIN))))

/-- Exact market record produced by `TypedLiqPhases.adlActive`. -/
def adlActiveM (M : Market) (side : UInt8) (rawClose eff : UInt64) : Market :=
  if adlBelowFloor M side rawClose eff then
    closeWdM { M with status := STATUS_WINDDOWN } side rawClose
  else
    let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
    let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
    let oiL' := M.oiLong - eff
    let oiS' := M.oiShort - eff
    { M with oiLong := oiL'
             oiShort := oiS'
             rawBasisLong := rL'
             rawBasisShort := rS'
             adlLong := wdAdl oiL' rL'
             adlShort := wdAdl oiS' rS' }

private theorem adlActiveM_fields (M : Market) (side : UInt8) (rawClose eff : UInt64)
    (hs : side = SIDE_LONG ∨ side = SIDE_SHORT) :
    let M' := adlActiveM M side rawClose eff
    M'.activeLegs = M.activeLegs ∧ M'.minMm = M.minMm ∧
    (if side = SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort) =
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) - rawClose := by
  unfold adlActiveM closeWdM
  split
  all_goals rcases hs with rfl | rfl
  all_goals simp [SIDE_LONG, SIDE_SHORT]

/-- Constructive `adlActive` execution on any active balanced-OI market (`M.oiLong = M.oiShort`),
supporting both the ADL haircut path and the `ADL_MIN`-floor wind-down transition. -/
theorem multiLeg_adlActive_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 48)
    (side : UInt8) (hs : side = SIDE_LONG ∨ side = SIDE_SHORT) (rawClose : UInt64)
    (hr : rawClose.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hBal : M.oiLong = M.oiShort) (hOiL : M.oiLong.toNat ≤ M.rawBasisLong.toNat)
    (hOiS : M.oiShort.toNat ≤ M.rawBasisShort.toNat) :
    ∃ eff t, TypedLiqPhases.adlActive m side rawClose s = .ok () t ∧
      Ctx s0 t d m p (legPtrAt p i) D (adlActiveM M side rawClose eff) H L ∧
      StackStep s t 48 := by
  have f := pf.leg hi
  have hMinOi : (if M.oiLong < M.oiShort then M.oiLong else M.oiShort) = M.oiLong := by
    rw [hBal]
    simp
  have hOiSide : (if side = SIDE_LONG then M.oiLong else M.oiShort) = M.oiLong := by
    rcases hs with rfl | rfl
    · simp
    · simp [hBal]
  have hOiLeRaw : (if side = SIDE_LONG then M.oiLong else M.oiShort).toNat ≤
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat := by
    rcases hs with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact hOiL
    · rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT]),
        ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])]
      exact hOiS
  obtain ⟨effProp, s1, hPropRun, hEffLe, hEffMul, hPropMem, hPropStep⟩ :=
    proportionalOiForRawU64_run_pub rawClose
      (if side = SIDE_LONG then M.oiLong else M.oiShort)
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort)
      (room.mono (by omega)) hOiLeRaw hr
  have c1 := c.stackOnly f hPropMem
  have room1 : StackRoom s1 40 := hPropStep.room_after (room.mono (by omega))
  let eff := if effProp < M.oiLong then effProp else M.oiLong
  have hEffEq : eff = effProp := by
    dsimp only [eff]
    rw [hOiSide] at hEffLe
    split
    · rfl
    · exact UInt64.toNat_inj.mp (Nat.le_antisymm hEffLe (UInt64.not_lt.mp ‹_›)).symm
  have hEffLeOi : eff.toNat ≤ M.oiLong.toNat := by
    rw [hEffEq, hOiSide] at *
    exact hEffLe
  let rL' := M.rawBasisLong - if side = SIDE_LONG then rawClose else 0
  let rS' := M.rawBasisShort - if side = SIDE_SHORT then rawClose else 0
  have hrL : (if side = SIDE_LONG then rawClose else 0).toNat ≤ M.rawBasisLong.toNat := by
    rcases hs with rfl | rfl
    · rw [ite_eq_left rfl]
      exact hr
    · rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])]
      exact Nat.zero_le _
  have hrS : (if side = SIDE_SHORT then rawClose else 0).toNat ≤ M.rawBasisShort.toNat := by
    rcases hs with rfl | rfl
    · rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])]
      exact Nat.zero_le _
    · rw [ite_eq_left rfl]
      rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])] at hr
      exact hr
  have hrL' : rL'.toNat = M.rawBasisLong.toNat - (if side = SIDE_LONG then rawClose else 0).toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrL)
  have hrS' : rS'.toNat = M.rawBasisShort.toNat - (if side = SIDE_SHORT then rawClose else 0).toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrS)
  let remOi := M.oiLong - eff
  have hRemOi : remOi.toNat = M.oiLong.toNat - eff.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hEffLeOi)
  let sameSideRem := if side = SIDE_LONG then rL' else rS'
  let bf := adlBelowFloor M side rawClose eff
  have hBfEq : bf = ((eff == M.oiLong && decide (sameSideRem > 0)) ||
      (decide (eff < M.oiLong) &&
        ((decide (rL' > 0) && decide (wdAdl remOi rL' < ADL_MIN)) ||
         (decide (rS' > 0) && decide (wdAdl remOi rS' < ADL_MIN))))) := by
    dsimp only [bf, adlBelowFloor, sameSideRem, rL', rS', remOi]
    rw [hMinOi]
  obtain ⟨s2, hAdlL, hMemL⟩ := deriveAdl_run_pub remOi rL' (room1.mono (by omega))
  obtain ⟨_, _, hStepL, _⟩ := deriveAdlU64_spec (room1.mono (by omega)) hAdlL
  have room2 : StackRoom s2 32 := hStepL.room_after (room1.mono (by omega))
  obtain ⟨sB, hAdlS, hMemS⟩ := deriveAdl_run_pub remOi rS' (room2.mono (by omega))
  obtain ⟨_, _, hStepS, _⟩ := deriveAdlU64_spec (room2.mono (by omega)) hAdlS
  have hStepB : StackStep s1 sB 16 := hStepL.trans hStepS
  have cB := (c1.stackOnly f hMemL).stackOnly f hMemS
  have roomB : StackRoom sB 24 := hStepB.room_after (room1.mono (by omega))
  have hrSubL : (if (side == SIDE_LONG) = true then rawClose else 0) =
      (if side = SIDE_LONG then rawClose else 0) := by simp
  have hrSubS : (if (side == SIDE_SHORT) = true then rawClose else 0) =
      (if side = SIDE_SHORT then rawClose else 0) := by simp
  -- Prefix up to `if belowFloor then ...`
  have evalPrefix : ∀ {u : SvmState},
      (if bf = true then do
        Market.set_status m STATUS_WINDDOWN
        if (side == SIDE_LONG) = true then
          closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else
          closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      else do
        SolanaM.require
          (decide (M.oiLong - eff ≤ rL') && decide (M.oiShort - eff ≤ rS'))
          PErr.invalidParams
        Market.set_oiLong m (M.oiLong - eff)
        Market.set_oiShort m (M.oiShort - eff)
        Market.set_rawBasisLong m rL'
        Market.set_rawBasisShort m rS'
        let __do_lift ← deriveAdlU64 (M.oiLong - eff) rL'
        Market.set_adlLong m __do_lift
        let __do_lift_1 ← deriveAdlU64 (M.oiShort - eff) rS'
        Market.set_adlShort m __do_lift_1) sB = .ok () u →
      TypedLiqPhases.adlActive m side rawClose s = .ok () u := by
    intro u htail
    unfold TypedLiqPhases.adlActive
    refine bind_step (fieldRun Market.oiLong c.rm) (bind_step (fieldRun Market.oiShort c.rm)
      (bind_step (fieldRun Market.rawBasisLong c.rm) (bind_step (fieldRun Market.rawBasisShort c.rm) ?_)))
    rw [hMinOi]
    have hOiSel : (if (side == SIDE_LONG) = true then M.oiLong else M.oiShort) =
        (if side = SIDE_LONG then M.oiLong else M.oiShort) := by simp
    have hRawSel : (if (side == SIDE_LONG) = true then M.rawBasisLong else M.rawBasisShort) =
        (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by simp
    rw [hOiSel, hRawSel]
    refine bind_step hPropRun ?_
    change (checkedSub64 M.rawBasisLong (if (side == SIDE_LONG) = true then rawClose else 0) >>= fun rL'1 =>
      checkedSub64 M.rawBasisShort (if (side == SIDE_SHORT) = true then rawClose else 0) >>= fun rS'1 =>
      _) s1 = _
    rw [hrSubL, hrSubS]
    refine bind_step (checkedSub64_succeeds M.rawBasisLong _ _ s1 hrL)
      (bind_step (checkedSub64_succeeds M.rawBasisShort _ _ s1 hrS) ?_)
    dsimp only
    rw [show (if effProp < M.oiLong then effProp else M.oiLong) = eff from rfl,
      show (if (side == SIDE_LONG) = true then rL' else rS') = sameSideRem by simp [sameSideRem]]
    refine bind_step hAdlL (bind_step hAdlS ?_)
    rw [← hBfEq]
    exact htail
  by_cases hbf : bf = true
  · obtain ⟨s4, hWd, hsp4, c4⟩ := ctx_set_Market_status f cB STATUS_WINDDOWN
    have room4 : StackRoom s4 16 := (roomB.mono (by omega)).of_sp_eq hsp4
    have hrC4 : rawClose.toNat ≤ (if side = SIDE_LONG then { M with status := STATUS_WINDDOWN }.rawBasisLong
        else { M with status := STATUS_WINDDOWN }.rawBasisShort).toNat := by
      simpa using hr
    obtain ⟨t, hClose, hCloseStep, ct⟩ := close_wd_run_pub f c4 side rawClose room4 hrC4
    have hStepEnd : StackStep sB t 16 :=
      (StackStep.of_sp (StackStep.refl sB 0) hsp4).trans hCloseStep
    refine ⟨eff, t, evalPrefix ?_, ?_, ((hPropStep.trans hStepB).trans hStepEnd).mono (by omega)⟩
    · simp only [hbf, ↓reduceIte]
      exact bind_step hWd hClose
    · exact ct.cc rfl (by simp [adlActiveM, bf, hbf]) rfl rfl
  · have hbfF : bf = false := Bool.eq_false_iff.mpr hbf
    have hoiL' : (M.oiLong - eff).toNat ≤ rL'.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hEffLeOi), hrL']
      by_cases h0 : M.oiLong.toNat = 0
      · simp [h0]
      · rcases hs with rfl | rfl
        · have hRPos : 0 < M.rawBasisLong.toNat := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hOiL
          have hMul := hEffMul (Nat.pos_of_ne_zero h0) hRPos
          simp only [↓reduceIte, hEffEq] at hMul ⊢
          have hSub1 := Nat.sub_mul M.oiLong.toNat effProp.toNat M.rawBasisLong.toNat
          have hSub2 := Nat.mul_sub_left_distrib M.oiLong.toNat M.rawBasisLong.toNat rawClose.toNat
          have hMul2 := Nat.mul_le_mul_right (M.rawBasisLong.toNat - rawClose.toNat) hOiL
          have hComm : rawClose.toNat * M.oiLong.toNat = M.oiLong.toNat * rawClose.toNat :=
            Nat.mul_comm _ _
          have hleMul : (M.oiLong.toNat - effProp.toNat) * M.rawBasisLong.toNat ≤
              (M.rawBasisLong.toNat - rawClose.toNat) * M.rawBasisLong.toNat := by
            rw [Nat.mul_comm (M.rawBasisLong.toNat - rawClose.toNat) M.rawBasisLong.toNat]
            omega
          exact Nat.le_of_mul_le_mul_right hleMul hRPos
        · rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])]
          simp only [UInt64.toNat_zero, Nat.sub_zero]
          omega
    have hoiS' : (M.oiShort - eff).toNat ≤ rS'.toNat := by
      have hEffLeOiS : eff.toNat ≤ M.oiShort.toNat := hBal ▸ hEffLeOi
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hEffLeOiS), hrS']
      by_cases h0 : M.oiShort.toNat = 0
      · simp [h0]
      · rcases hs with rfl | rfl
        · rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])]
          simp only [UInt64.toNat_zero, Nat.sub_zero]
          omega
        · rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])] at hr
          have hRPos : 0 < M.rawBasisShort.toNat := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hOiS
          have hMul := hEffMul (by simpa [hBal] using Nat.pos_of_ne_zero h0) (by
            rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])]
            exact hRPos)
          rw [ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT]),
            ite_eq_right (by simp [SIDE_LONG, SIDE_SHORT])] at hMul
          rw [hEffEq, ← hBal] at *
          have hSub1 := Nat.sub_mul M.oiLong.toNat effProp.toNat M.rawBasisShort.toNat
          have hSub2 := Nat.mul_sub_left_distrib M.oiLong.toNat M.rawBasisShort.toNat rawClose.toNat
          have hOiL' : M.oiLong.toNat ≤ M.rawBasisShort.toNat := hBal ▸ hOiS
          have hMul2 := Nat.mul_le_mul_right (M.rawBasisShort.toNat - rawClose.toNat) hOiL'
          have hComm : rawClose.toNat * M.oiLong.toNat = M.oiLong.toNat * rawClose.toNat :=
            Nat.mul_comm _ _
          have hleMul : (M.oiLong.toNat - effProp.toNat) * M.rawBasisShort.toNat ≤
              (M.rawBasisShort.toNat - rawClose.toNat) * M.rawBasisShort.toNat := by
            rw [Nat.mul_comm (M.rawBasisShort.toNat - rawClose.toNat) M.rawBasisShort.toNat]
            omega
          exact Nat.le_of_mul_le_mul_right hleMul hRPos
    have hReq : (M.oiLong - eff <= rL' && M.oiShort - eff <= rS') = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      exact ⟨hoiL', hoiS'⟩
    obtain ⟨s4, h4, hsp4, c4⟩ := ctx_set_Market_oiLong f cB (M.oiLong - eff)
    obtain ⟨s5, h5, hsp5, c5⟩ := ctx_set_Market_oiShort f c4 (M.oiShort - eff)
    obtain ⟨s6, h6, hsp6, c6⟩ := ctx_set_Market_rawBasisLong f c5 rL'
    obtain ⟨s7, h7, hsp7, c7⟩ := ctx_set_Market_rawBasisShort f c6 rS'
    have room7 : StackRoom s7 16 := (roomB.mono (by omega)).of_sp_eq (by rw [hsp7, hsp6, hsp5, hsp4])
    obtain ⟨s8, hAdl1, hMem1⟩ := deriveAdl_run_pub (M.oiLong - eff) rL' (room7.mono (by omega))
    obtain ⟨_, _, hStep1, _⟩ := deriveAdlU64_spec (room7.mono (by omega)) hAdl1
    have c8 := c7.stackOnly f hMem1
    obtain ⟨s9, h9, hsp9, c9⟩ := ctx_set_Market_adlLong f c8 (wdAdl (M.oiLong - eff) rL')
    have room9 : StackRoom s9 8 := (hStep1.room_after (room7.mono (by omega))).of_sp_eq hsp9
    obtain ⟨s10, hAdl2, hMem2⟩ := deriveAdl_run_pub (M.oiShort - eff) rS' room9
    obtain ⟨_, _, hStep2, _⟩ := deriveAdlU64_spec room9 hAdl2
    have c10 := c9.stackOnly f hMem2
    obtain ⟨t, h11, hsp11, ct⟩ := ctx_set_Market_adlShort f c10 (wdAdl (M.oiShort - eff) rS')
    have hStepEnd : StackStep sB t 16 := by
      have st7 : StackStep sB s7 0 := StackStep.of_sp (StackStep.refl sB 0) (by rw [hsp7, hsp6, hsp5, hsp4])
      have st9 : StackStep s7 s9 8 := hStep1.trans (StackStep.of_sp (StackStep.refl s8 0) hsp9)
      have st10 : StackStep s7 s10 16 := st9.trans hStep2
      exact (st7.trans st10).trans (StackStep.of_sp (StackStep.refl s10 0) hsp11)
    refine ⟨eff, t, evalPrefix ?_, ?_, ((hPropStep.trans hStepB).trans hStepEnd).mono (by omega)⟩
    · simp only [hbfF, Bool.false_eq_true, ↓reduceIte]
      exact bind_step (guard hReq) (bind_step h4 (bind_step h5 (bind_step h6 (bind_step h7
        (bind_step hAdl1 (bind_step h9 (bind_step hAdl2 h11)))))))
    · exact ct.cc rfl (by simp [adlActiveM, bf, hbfF, rL', rS']) rfl rfl

theorem coherent_single_le_totals {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) {i : UInt64} (hi : i.toNat < 8) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedMm.toNat ≤ (PortfolioHeader.read s p).totalMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedIm.toNat ≤ (PortfolioHeader.read s p).totalIm.toNat := by
  have h1 := list_sum_map_split_mem (List.range 8) List.nodup_range
    (fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).lockedMm.toNat) (List.mem_range.mpr hi)
  have h2 := list_sum_map_split_mem (List.range 8) List.nodup_range
    (fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).cachedMm.toNat) (List.mem_range.mpr hi)
  have h3 := list_sum_map_split_mem (List.range 8) List.nodup_range
    (fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).cachedIm.toNat) (List.mem_range.mpr hi)
  simp only [UInt64.ofNat_toNat] at h1 h2 h3
  have hl : (PortfolioHeader.read s p).totalLockedMm.toNat =
      ((List.range 8).map fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).lockedMm.toNat).sum :=
    coh.lockExact
  have hm : (PortfolioHeader.read s p).totalMm.toNat =
      ((List.range 8).map fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).cachedMm.toNat).sum :=
    coh.mmExact
  have hiSum : (PortfolioHeader.read s p).totalIm.toNat =
      ((List.range 8).map fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).cachedIm.toNat).sum :=
    coh.imExact
  omega

theorem coherent_leg_le_totals {s : SvmState} {p : Ptr}
    (coh : PortfolioMarginCoherent s p) {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8)
    (hne : j ≠ i) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat +
      (Leg.read s (legPtrAt p j)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedMm.toNat +
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤ (PortfolioHeader.read s p).totalMm.toNat ∧
    (Leg.read s (legPtrAt p i)).cachedIm.toNat +
      (Leg.read s (legPtrAt p j)).cachedIm.toNat ≤ (PortfolioHeader.read s p).totalIm.toNat := by
  have hjNe : j.toNat ≠ i.toNat := fun eq => hne (UInt64.toNat_inj.mp eq)
  have hjMem : j.toNat ∈ (List.range 8).erase i.toNat :=
    List.mem_erase_of_ne hjNe |>.mpr (List.mem_range.mpr hj)
  have hnd : ((List.range 8).erase i.toNat).Nodup := List.Nodup.erase i.toNat List.nodup_range
  have split2 (f : Nat → Nat) (hs : ∃ tot, tot = ((List.range 8).map f).sum) :
      f i.toNat + f j.toNat ≤ ((List.range 8).map f).sum := by
    obtain ⟨_, _⟩ := hs
    have a := list_sum_map_split_mem (List.range 8) List.nodup_range f (List.mem_range.mpr hi)
    have b := list_sum_map_split_mem ((List.range 8).erase i.toNat) hnd f hjMem
    omega
  have sL := split2 (fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).lockedMm.toNat)
    ⟨_, coh.lockExact⟩
  have sM := split2 (fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).cachedMm.toNat)
    ⟨_, coh.mmExact⟩
  have sI := split2 (fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).cachedIm.toNat)
    ⟨_, coh.imExact⟩
  simp only [UInt64.ofNat_toNat] at sL sM sI
  have hl : (PortfolioHeader.read s p).totalLockedMm.toNat =
      ((List.range 8).map fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).lockedMm.toNat).sum :=
    coh.lockExact
  have hm : (PortfolioHeader.read s p).totalMm.toNat =
      ((List.range 8).map fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).cachedMm.toNat).sum :=
    coh.mmExact
  have hiSum : (PortfolioHeader.read s p).totalIm.toNat =
      ((List.range 8).map fun k => (Leg.read s (legPtrAt p (UInt64.ofNat k))).cachedIm.toNat).sum :=
    coh.imExact
  omega

theorem activeLegCount_after_zero {s sPost : SvmState} {p : Ptr} {i : UInt64}
    (hi : i.toNat < 8) (hopen : legIsOpen (Leg.read s (legPtrAt p i)) = true)
    (hzero : Leg.read sPost (legPtrAt p i) = zeroLeg)
    (hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      Leg.read sPost (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLegCount sPost p + 1 = activeLegCount s p := by
  let fS : Nat → Nat := fun k =>
    if legIsOpen (Leg.read s (legPtrAt p (UInt64.ofNat k))) then 1 else 0
  let fP : Nat → Nat := fun k =>
    if legIsOpen (Leg.read sPost (legPtrAt p (UInt64.ofNat k))) then 1 else 0
  have spS := list_sum_map_split_mem (List.range 8) List.nodup_range fS (List.mem_range.mpr hi)
  have spP := list_sum_map_split_mem (List.range 8) List.nodup_range fP (List.mem_range.mpr hi)
  have hS : fS i.toNat = 1 := by
    dsimp only [fS]
    simp [UInt64.ofNat_toNat, hopen]
  have hP : fP i.toNat = 0 := by
    dsimp only [fP]
    simp only [UInt64.ofNat_toNat, hzero]
    have hfz : legIsOpen zeroLeg = false := by decide
    simp [hfz]
  have hEr : (((List.range 8).erase i.toNat).map fP).sum =
      (((List.range 8).erase i.toNat).map fS).sum := by
    have h1 := list_sum_map_le_of_all_le ((List.range 8).erase i.toNat) fP fS fun k hk => by
      have hkMem := List.mem_of_mem_erase hk
      have hk8 : k < 8 := List.mem_range.mp hkMem
      have hkNe : k ≠ i.toNat := by
        intro eq
        subst eq
        exact (List.Nodup.not_mem_erase List.nodup_range) hk
      have heq := hoth (UInt64.ofNat k) (Specs.ofNat_lt8 hk8) (Specs.ofNat_ne hk8 hkNe)
      dsimp only [fP, fS]
      rw [heq]
      exact Nat.le_refl _
    have h2 := list_sum_map_le_of_all_le ((List.range 8).erase i.toNat) fS fP fun k hk => by
      have hkMem := List.mem_of_mem_erase hk
      have hk8 : k < 8 := List.mem_range.mp hkMem
      have hkNe : k ≠ i.toNat := by
        intro eq
        subst eq
        exact (List.Nodup.not_mem_erase List.nodup_range) hk
      have heq := hoth (UInt64.ofNat k) (Specs.ofNat_lt8 hk8) (Specs.ofNat_ne hk8 hkNe)
      dsimp only [fP, fS]
      rw [heq]
      exact Nat.le_refl _
    omega
  change ((List.range 8).map fP).sum + 1 = ((List.range 8).map fS).sum
  omega

theorem multiLeg_sibFacts_of_settled {d m p : Ptr} (pf : PFrame d m p)
    {mkt : AccountView} {pid slot trailStart trailCnt i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i)
    {s0 sIn u : SvmState} {D : Dex} {M M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (cu : Ctx s0 u d m p (legPtrAt p i) D M' H' L')
    (wU : MemStackOr sIn u (Op17Wall d m p (legPtrAt p i)))
    (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (hmData : m = AccountView.dataPtr mkt)
    (hmEq : hsib.mkt_j = mkt)
    (hmFields : M'.magic = M.magic ∧ M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧
      M'.lastOracleSlot = M.lastOracleSlot ∧ M'.maxStaleness = M.maxStaleness ∧
      M'.markPrice = M.markPrice ∧ M'.imBps = M.imBps ∧ M'.mmBps = M.mmBps ∧
      M'.minMm = M.minMm ∧ M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
      M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort)
    (hmIn : Market.read sIn m = M)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
      ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
    (hMmB : (Leg.read sIn (legPtrAt p j)).cachedMm.toNat ≤ H'.totalMm.toNat)
    (hImB : (Leg.read sIn (legPtrAt p j)).cachedIm.toNat ≤ H'.totalIm.toNat)
    (hLkB : (Leg.read sIn (legPtrAt p j)).lockedMm.toNat ≤ H'.totalLockedMm.toNat)
    (hCapB : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    LiveMarketFacts p (legPtrAt p j) mkt pid slot u := by
  obtain ⟨vl, own, sz, magic, os, pos, bk, entry, oracle, post, mm, fits⟩ := hsib.facts
  have hmktU : Market.read u (AccountView.dataPtr mkt) = M' := hmData ▸ cu.rm
  have hmIn' : Market.read sIn (AccountView.dataPtr mkt) = M := hmData ▸ hmIn
  have hLegU : Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl wU fun _ hx =>
      legPtrAt_disj_op17Wall pf hi hj hne hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOwnU : readPubkey u (AccountView.ownerPtr mkt) = readPubkey sIn (AccountView.ownerPtr mkt) := by
    have h1 := mktHdrValid.2.1.1
    have h2 := mktHdrValid.2.1.2
    exact readPubkey_eq_of_memEqRange (Nat.le_of_lt (h32 ▸ h2)) fun x hx =>
      wU x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans h1 hx.1)) (mktHdr _ (Or.inr (Or.inl hx))))
  have hPidU : readPubkey u pid = readPubkey sIn pid := by
    have h1 := mktHdrValid.2.2.2.1
    have h2 := mktHdrValid.2.2.2.2
    exact readPubkey_eq_of_memEqRange (Nat.le_of_lt (h32 ▸ h2)) fun x hx =>
      wU x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans h1 hx.1)) (mktHdr _ (Or.inr (Or.inr (Or.inr hx)))))
  have hLenU : u.readU64 (mkt + ABI.accDataLenOffset) = sIn.readU64 (mkt + ABI.accDataLenOffset) := by
    have h1 := mktHdrValid.2.2.1.1
    have h2 := mktHdrValid.2.2.1.2
    exact readU64_eq_of_memEqRange (Nat.le_of_lt (h8 ▸ h2)) fun x hx =>
      wU x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans h1 hx.1)) (mktHdr _ (Or.inr (Or.inr (Or.inl hx)))))
  rw [hmEq] at own sz magic entry oracle post mm fits
  have hcachedIm := hsib.cachedImEq
  rw [hmEq, hmIn'] at hcachedIm
  have hmEff : effNat (Leg.read sIn (legPtrAt p j)) M' = effNat (Leg.read sIn (legPtrAt p j)) M := by
    simp [effNat, hmFields.2.2.2.2.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.2.2.1,
      hmFields.2.2.2.2.2.2.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.2.2.2.2]
  have hmNew (b : UInt64) : newMarginNat (Leg.read sIn (legPtrAt p j)) M' b =
      newMarginNat (Leg.read sIn (legPtrAt p j)) M b := by
    simp [newMarginNat, hmEff, hmFields.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.1,
      hmFields.2.2.2.2.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.2.2.1,
      hmFields.2.2.2.2.2.2.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.2.2.2.2]
  refine ⟨vl, hOwnU.trans (own.trans hPidU.symm), hLenU.trans sz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmktU, hmFields.1, ← hmIn']
    exact magic
  · rw [hLegU]
    exact os
  · rw [hLegU]
    exact pos
  · rw [hLegU]
    exact bk
  · rw [hLegU, hmktU]
    have hK : TypedGeneralLiveness.kSideOf (Leg.read sIn (legPtrAt p j)) M' =
        TypedGeneralLiveness.kSideOf (Leg.read sIn (legPtrAt p j)) M := by
      simp [TypedGeneralLiveness.kSideOf, hmFields.2.1, hmFields.2.2.1]
    rw [hK, ← hmIn']
    exact entry
  · dsimp only
    rw [hmktU, hmFields.2.2.2.1, hmFields.2.2.2.2.1, ← hmIn']
    exact oracle
  · rw [hLegU, hmktU, hmFields.2.2.2.1, ← hmIn']
    exact post
  · rw [hLegU, hmktU, hmNew, hmFields.2.2.2.2.2.2.2.1, ← hmIn']
    exact mm
  · rw [hLegU, hmktU, cu.rh]
    obtain ⟨f1, f2, f3, f4, f5, _, _, _, _⟩ := fits
    rw [hmIn'] at f1 f2 f3 f4 f5 mm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hLkB, hCapB⟩
    · simpa only [hmEff, hmFields.2.2.2.2.2.1] using f1
    · simpa only [hmEff, hmFields.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.1] using f2
    · simpa only [hmEff, hmFields.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.1,
        hmFields.2.2.2.2.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.2.2.1,
        hmFields.2.2.2.2.2.2.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.2.2.2.2] using f3
    · simpa only [hmEff, hmFields.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.1] using f4
    · simpa only [hmEff, hmFields.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.1,
        hmFields.2.2.2.2.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.2.2.1,
        hmFields.2.2.2.2.2.2.2.2.2.2.2.1, hmFields.2.2.2.2.2.2.2.2.2.2.2.2] using f5
    · rw [hmNew, hmFields.2.2.2.2.2.2.2.1, ← mm]
      have hge : H'.totalMm ≥ (Leg.read sIn (legPtrAt p j)).cachedMm :=
        UInt64.le_iff_toNat_le.mpr hMmB
      rw [ite_eq_left hge, UInt64.toNat_sub_of_le _ _ hge]
      have hlt : H'.totalMm.toNat < 2 ^ 64 := H'.totalMm.toNat_lt
      omega
    · rw [hmNew, hmFields.2.2.2.2.2.2.1, ← hcachedIm]
      have hge : H'.totalIm ≥ (Leg.read sIn (legPtrAt p j)).cachedIm :=
        UInt64.le_iff_toNat_le.mpr hImB
      rw [ite_eq_left hge, UInt64.toNat_sub_of_le _ _ hge]
      have hlt : H'.totalIm.toNat < 2 ^ 64 := H'.totalIm.toNat_lt
      omega

theorem multiLeg_sibTrailFit_of_settled {d m p : Ptr}
    {mkt : AccountView} {pid slot trailStart trailCnt i j : UInt64}
    {sIn : SvmState} {H' : PortfolioHeader}
    (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (hMmB : (Leg.read sIn (legPtrAt p j)).cachedMm.toNat ≤ H'.totalMm.toNat)
    (hImB : (Leg.read sIn (legPtrAt p j)).cachedIm.toNat ≤ H'.totalIm.toNat)
    (hLkB : (Leg.read sIn (legPtrAt p j)).lockedMm.toNat ≤ H'.totalLockedMm.toNat)
    (hCapB : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    let Lj := Leg.read sIn (legPtrAt p j)
    let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
    (if H'.totalMm ≥ Lj.cachedMm then H'.totalMm - Lj.cachedMm else 0).toNat +
      newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
    (if H'.totalIm ≥ Lj.cachedIm then H'.totalIm - Lj.cachedIm else 0).toNat +
      newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
    Lj.lockedMm.toNat ≤ H'.totalLockedMm.toNat ∧
    H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64 := by
  have hmm := hsib.facts.mm
  have him := hsib.cachedImEq
  have hgeM : H'.totalMm ≥ (Leg.read sIn (legPtrAt p j)).cachedMm := UInt64.le_iff_toNat_le.mpr hMmB
  have hgeI : H'.totalIm ≥ (Leg.read sIn (legPtrAt p j)).cachedIm := UInt64.le_iff_toNat_le.mpr hImB
  refine ⟨?_, ?_, hLkB, hCapB⟩
  · rw [ite_eq_left hgeM, UInt64.toNat_sub_of_le _ _ hgeM, ← hmm]
    have := H'.totalMm.toNat_lt
    omega
  · rw [ite_eq_left hgeI, UInt64.toNat_sub_of_le _ _ hgeI, ← him]
    have := H'.totalIm.toNat_lt
    omega

/-- Mode 0 freshness prefix with arbitrary trailing accounts (`nAcc ≥ 7`). -/
def multiLegMode0Setup (mkt : AccountView) (pid : Ptr) (tokProg : AccountView)
    (nAcc : UInt64) : SolanaM Ptr := do
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let tc := if nAcc > 7 then nAcc - 7 else 0
  let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pid
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 ts
  storeU64 freshCtx 32 tc
  pure freshCtx

private theorem multiLeg_mode0_setup {mkt : AccountView} {pid : Ptr} {tp : AccountView}
    {nAcc trailStart : UInt64} {t : SvmState} (room : StackRoom t 49)
    (hcur : ∀ X, MemStackOr t X (fun _ => False) →
      (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then AccountView.nextCursor tp else pure 0) X =
        .ok trailStart X) :
    multiLegMode0Setup mkt pid tp nAcc t =
      .ok (freshSetupState mkt pid trailStart (if nAcc > 7 then nAcc - 7 else 0) t).stackSp
        (freshSetupState mkt pid trailStart (if nAcc > 7 then nAcc - 7 else 0) t) := by
  have lo := room.1
  have hi := room.2
  change t.stackSp.toNat ≤ 12884901888 at hi
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  have mem : MemStackOr t (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt)
      (fun _ => False) :=
    LeanSVM.Verify.WireAuto.CpiBufAuto.stackOnly_writeU64 (s := t) (a := t.stackSp - 8) mkt (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega)
  have c1 := hcur _ mem
  unfold multiLegMode0Setup
  have a8 := TypedLiqMode1Exists.alloc_ok t 8 8 (by decide)
  have a40 := TypedLiqMode1Exists.alloc_ok
    (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt) 40 40 (by decide)
  have st (s : SvmState) (q o v : UInt64) : storeU64 q o v s = .ok () (s.writeU64 (q + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step a8 (bind_step (st _ _ 0 _) ?_)
  dsimp only
  rw [u64_add_0]
  by_cases htc : (if nAcc > 7 then nAcc - 7 else 0) > 0
  · simp only [htc, ↓reduceIte] at c1 ⊢
    refine bind_step c1 (bind_step a40 ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0,
      writeU64_stackSp]
  · simp only [htc, ↓reduceIte] at c1 ⊢
    refine bind_step c1 (bind_step a40 ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0,
      writeU64_stackSp]

/-- Multi-leg Mode 0 liquidation preconditions directly tied to Core's `equity < mm`
(`portfolioEquityNat < portfolioMmNat` across all 8 leg slots) under `PortfolioMarginCoherent`.
Supports arbitrary active legs (`1 ≤ activeLegCount ≤ 8`), trailing markets (`nAcc ≥ 7`),
pending PnL, capital, locked margin, market buffer, and liquidation fee bps. -/
structure MultiLegMode0Conditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  i : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 0 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
  idx : i.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  room : StackRoom sIn 512
  trailRun : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then AccountView.nextCursor tokProg else pure 0) u =
      .ok trailStart u
  pubkeys : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
    u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    readPubkey u (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
    inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
    ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) x
  mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
    SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32
  activeMarket : M.status = STATUS_ACTIVE
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim)
  equityBreach : portfolioEquityNat sIn (AccountView.dataPtr victim) <
    portfolioMmNat sIn (AccountView.dataPtr victim)
  sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedMm.toNat ≤
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).lockedMm.toNat +
        (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).posPnl.toNat
  loss : kSideOf L M < L.entryK
  lossCoversMm : L.cachedMm.toNat ≤ legLossNat L M
  fits : SyncFits L M H
  totPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  capDex : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat
  bufDex : M.buffer.toNat ≤ D.totalBuffer.toNat
  insMktFit : M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  insDexFit : D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  realMktFit : M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  resDexFit : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64
  feeLe : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  balOi : M.oiLong = M.oiShort
  oiLongLe : M.oiLong.toNat ≤ M.rawBasisLong.toNat
  oiShortLe : M.oiShort.toNat ≤ M.rawBasisShort.toNat
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      mkt pid slot trailStart (if nAcc > 7 then nAcc - 7 else 0) i j sIn
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12

/-- Exact multi-leg Mode 0 outcome, including strict reduction of `rawBasis` and portfolio
`totalMm`, exact DEX/market/header updates, and preservation of all 7 sibling leg slots. -/
def MultiLegMode0Post {input : Ptr} {s : SvmState} (h : MultiLegMode0Conditions input s)
    (t : SvmState) : Prop :=
  let p := AccountView.dataPtr h.victim
  let sf := UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat))
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let mSettled := lossMkt h.M h.L.posPnl chg capDeb toWd
  1 ≤ activeLegCount h.sIn p ∧ activeLegCount h.sIn p ≤ 8 ∧
  activeLegCount t p + 1 = activeLegCount h.sIn p ∧
  Dex.read t (AccountView.dataPtr h.dex) = lossDex h.D h.M chg capDeb ∧
  (∃ eff, Market.read t (AccountView.dataPtr h.mkt) =
    { (if toWd then closeWdM mSettled h.L.side h.L.rawBasis
       else adlActiveM mSettled h.L.side h.L.rawBasis eff) with
      activeLegs := h.M.activeLegs - 1 }) ∧
  PortfolioHeader.read t p =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
               capital := 0
               totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } ∧
  (PortfolioHeader.read t p).totalMm.toNat < h.H.totalMm.toNat ∧
  Leg.read t (legPtrAt p h.i) = zeroLeg ∧
  (Leg.read t (legPtrAt p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read t (legPtrAt p j) = Leg.read h.sIn (legPtrAt p j))

private theorem multiLeg_mode0_wire_prefix {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s)
    {sf : UInt64} {t post : SvmState} {D' : Dex} {M' : Market} {nM nI : UInt64}
    (positive : sf > 0)
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot true h.sIn = .ok sf t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) D' M'
      { h.H with totalMm := (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM
                 totalIm := (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI
                 capital := 0
                 totalLockedMm := h.H.totalLockedMm - h.L.lockedMm }
      { h.L with entryK := kSideOf h.L h.M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                 lockedMm := 0, lastRefreshSlot := h.slot, bankruptMark := 0,
                 postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0 })
    (next : (do
      let ctx ← multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc
      checkAllLegsFreshLoop (AccountView.dataPtr h.victim) ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt (AccountView.dataPtr h.victim) h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
          h.i h.L.side h.L.rawBasis h.slot)) t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sfBool := decide_eq_true positive
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have sideBool := bne_iff_ne.mpr sideNe
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have idxBool : decide (h.i < MAX_LEGS) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
    (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  have oiBool : decide ((if h.L.side = SIDE_LONG then h.M.oiLong else h.M.oiShort) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode ?_))
  refine bind_step (guard (by decide)) (bind_step h.qty (bind_step h.checks ?_))
  refine bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct ?_)))
  refine bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle ?_)))
  refine bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard idxBool) ?_))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step oiRun (bind_step (guard oiBool) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  simp only [sfBool, Bool.true_or, ↓reduceIte, UInt64.sub_self,
    (show ((0 : UInt8) == 1) = false from rfl), Bool.false_eq_true]
  refine (Eq.mp ?_ next)
  congr 1
  simp only [multiLegMode0Setup, TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen,
    TypedLiqPhases.mode0Phase, TypedLiqPhases.adlActive, bind_assoc, pure_bind, sfBool,
    Bool.true_or, ↓reduceIte, (show ((0 : UInt8) == 1) = false from rfl),
    (show ¬ (0 : UInt64) > 0 by decide), TypedLiqPhases.ite_bind_solana]
  all_goals rfl

/-- Constructive multi-leg Mode 0 liquidation (`mode = 0`) with explicit `Op17Wall` frame. -/
theorem multiLeg_mode0_constructive_framed {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0Post h sPost ∧
      MemStackOr h.sIn sPost (Op17Wall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)) := by
  let d := AccountView.dataPtr h.dex
  let m := AccountView.dataPtr h.mkt
  let p := AccountView.dataPtr h.victim
  let tc := if h.nAcc > 7 then h.nAcc - 7 else 0
  have f := h.frame.leg h.idx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have hSingleLe := coherent_single_le_totals h.coherent h.idx
  have hLockLe : h.L.lockedMm.toNat ≤ h.H.totalLockedMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.1
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.1
  have hImLe : h.L.cachedIm.toNat ≤ h.H.totalIm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.2
  have hTargetBreach := target_breach_of_portfolio_equity_lt_mm h.coherent h.idx h.sibCovered h.equityBreach
  have hPosCachedMm : 0 < h.L.cachedMm.toNat := h.reads.rl ▸ hTargetBreach.2.1
  have hUnderMm : h.H.capital.toNat + h.L.lockedMm.toNat + h.L.posPnl.toNat < h.L.cachedMm.toNat :=
    h.reads.rh ▸ h.reads.rl ▸ hTargetBreach.2.2
  have hShortfallPos : h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat < legLossNat h.L h.M := by
    have hcov := h.lossCoversMm
    omega
  obtain ⟨sf, t, nM, nI, settle, posSf, valSf, ct, stepSettle, valM, valI⟩ :=
    multiLeg_settleAndRefreshLeg_loss_exists h.frame h.idx h.slot h.reads (h.room.mono (by omega))
      sideNe h.risk h.loss h.activeMarket h.fits hShortfallPos h.totPnl hLockLe
      h.capDex h.bufDex h.insMktFit h.insDexFit h.realMktFit h.resDexFit
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let D1 := lossDex h.D h.M chg capDeb
  let M1 := lossMkt h.M h.L.posPnl chg capDeb toWd
  let H1 : PortfolioHeader :=
    { h.H with totalMm := (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM
               totalIm := (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI
               capital := 0
               totalLockedMm := h.H.totalLockedMm - h.L.lockedMm }
  let L1 : Leg :=
    { h.L with entryK := kSideOf h.L h.M, posPnl := 0, cachedMm := nM, cachedIm := nI,
               lockedMm := 0, lastRefreshSlot := h.slot, bankruptMark := 0,
               postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0 }
  have roomT : StackRoom t 456 := stepSettle.room_after (h.room.mono (by omega))
  let a := freshSetupState h.mkt h.pid h.trailStart tc t
  obtain ⟨setup0, nzA, stepA, memA⟩ := freshSetup_exists h.mkt h.pid h.trailStart tc t
    (roomT.mono (by omega))
  have wT : MemStackOr h.sIn t (Op17Wall d m p (legPtrAt p h.i)) := op17_wall_of_ctx f ct
  have setupM : multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc t = .ok a.stackSp a :=
    multiLeg_mode0_setup (roomT.mono (by omega)) fun X hX =>
      h.trailRun X (wT.trans_same (hX.weaken fun _ => False.elim))
  have ca := ct.stackOnly f (memA.weaken fun _ => False.elim)
  have roomA : StackRoom a 408 := stepA.room_after (roomT.mono (by omega))
  obtain ⟨rpid, rarr, rcnt, -, -, rhead⟩ :=
    freshSetup_reads_gen h.mkt h.pid h.trailStart tc t (roomT.mono (by omega))
  have hmFields :
      M1.magic = h.M.magic ∧ M1.marketId = h.M.marketId ∧ M1.dex = h.M.dex ∧
      M1.markPrice = h.M.markPrice ∧ M1.lastOracleSlot = h.M.lastOracleSlot ∧
      M1.maxStaleness = h.M.maxStaleness ∧ M1.imBps = h.M.imBps ∧ M1.mmBps = h.M.mmBps ∧
      M1.liqFeeBps = h.M.liqFeeBps ∧ M1.minMm = h.M.minMm ∧
      M1.oiLong = h.M.oiLong ∧ M1.oiShort = h.M.oiShort ∧
      M1.rawBasisLong = h.M.rawBasisLong ∧ M1.rawBasisShort = h.M.rawBasisShort ∧
      M1.kLong = h.M.kLong ∧ M1.kShort = h.M.kShort ∧ M1.activeLegs = h.M.activeLegs ∧
      M1.status = (if toWd then STATUS_WINDDOWN else h.M.status) :=
    lossMkt_margin_fields h.M h.L.posPnl chg capDeb toWd
  obtain ⟨hMagic, hMid, hDexF, hMark, hSlot, hStale, hImBps, hMmBps, hFeeBps, hMinMm,
    hOiL, hOiS, hRawL, hRawS, hKL, hKS, hLegs, hSt⟩ := hmFields
  have hEffL1 : effNat L1 M1 = effNat h.L h.M := by
    dsimp only [effNat, L1]
    rw [hOiL, hOiS, hRawL, hRawS]
  have hNewL1 (b : UInt64) : newMarginNat L1 M1 b = newMarginNat h.L h.M b := by
    dsimp only [newMarginNat]
    rw [hEffL1, hMark, hMinMm, hOiL, hOiS, hRawL, hRawS]
  have hfmFit : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
      nM.toNat < 2 ^ 64 := by
    rw [valM]
    exact h.fits.2.2.2.2.2.1
  have hfiFit : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
      nI.toNat < 2 ^ 64 := by
    rw [valI]
    exact h.fits.2.2.2.2.2.2.1
  have hfitT : SyncFits L1 M1 H1 := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, _⟩ := h.fits
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_⟩
    · simpa only [hEffL1, hMark] using f1
    · simpa only [hEffL1, hMark, hMmBps] using f2
    · simpa only [hEffL1, hMark, hMmBps, L1, hOiL, hOiS, hRawL, hRawS] using f3
    · simpa only [hEffL1, hMark, hImBps] using f4
    · simpa only [hEffL1, hMark, hImBps, L1, hOiL, hOiS, hRawL, hRawS] using f5
    · rw [hNewL1, hMmBps]
      dsimp only [H1, L1]
      rw [tot_back _ nM hfmFit]
      exact f6
    · rw [hNewL1, hImBps]
      dsimp only [H1, L1]
      rw [tot_back _ nI hfiFit]
      exact f7
    · dsimp only [H1]
      rw [UInt64.toNat_zero, Nat.zero_add]
      exact H1.totalLockedMm.toNat_lt
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt p j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt p j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt p j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    have h2 := coherent_leg_le_totals h.coherent h.idx hj hne
    have h2l : h.L.lockedMm.toNat + (Leg.read h.sIn (legPtrAt p j)).lockedMm.toNat ≤
        h.H.totalLockedMm.toNat := by
      simpa only [p, h.reads.rl, h.reads.rh] using h2.1
    have h2m : h.L.cachedMm.toNat + (Leg.read h.sIn (legPtrAt p j)).cachedMm.toNat ≤
        h.H.totalMm.toNat := by
      simpa only [p, h.reads.rl, h.reads.rh] using h2.2.1
    have h2i : h.L.cachedIm.toNat + (Leg.read h.sIn (legPtrAt p j)).cachedIm.toNat ≤
        h.H.totalIm.toNat := by
      simpa only [p, h.reads.rl, h.reads.rh] using h2.2.2
    have hgm : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hgi : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hfm : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
        nM.toNat < 2 ^ 64 := by
      rw [valM]
      exact h.fits.2.2.2.2.2.1
    have hfi : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
        nI.toNat < 2 ^ 64 := by
      rw [valI]
      exact h.fits.2.2.2.2.2.2.1
    dsimp only [H1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfm, ite_eq_left hgm, UInt64.toNat_sub_of_le _ _ hgm]
      omega
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfi, ite_eq_left hgi, UInt64.toNat_sub_of_le _ _ hgi]
      omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLockLe)]
      omega
    · rw [UInt64.toNat_zero, Nat.zero_add]
      exact (h.H.totalLockedMm - h.L.lockedMm).toNat_lt
  have hTargetSup : ∀ u, Below a u (fun _ => False) →
      Nonempty (SuppliedLiveLeg p (legPtrAt p h.i) a.stackSp h.slot u) := by
    intro u hb
    have aspLt : a.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have r2 := roomA.2
      change a.stackSp.toNat ≤ 12884901888 at r2
      exact r2
    have wAu : MemStackOr a u (fun _ => False) := MemBelowSpOr.to_memStackOr hb.1 aspLt
    have wU : MemStackOr h.sIn u (Op17Wall d m p (legPtrAt p h.i)) :=
      (wT.trans_same (memA.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
    have cu := ca.stackOnly f wAu
    obtain ⟨own, sz, mkey⟩ := h.pubkeys u wU
    have r1A : 208 ≤ t.stackSp.toNat := (roomT.mono (by omega)).1
    have r2A : t.stackSp.toNat ≤ 12884901888 := roomT.2
    have aspEq : a.stackSp = t.stackSp - 8 - 40 := by simp only [a, freshSetupState, writeU64_stackSp]
    have tsp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
      change 8 ≤ _
      omega)
    have aspN : a.stackSp.toNat = t.stackSp.toNat - 48 := by
      have h1 : (t.stackSp - 8 - 40).toNat = (t.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap (by
        change 40 ≤ (t.stackSp - 8).toNat
        omega)
      rw [aspEq, h1]
      omega
    have cell (o : UInt64) (ho : o.toNat ≤ 40) : u.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) := by
      have add : (a.stackSp + o).toNat = a.stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by
        change _ + _ < 2 ^ 64
        omega)
      exact cell_eq hb (by omega) (by
        change _ + 8 ≤ 12884901888
        omega) (fun _ _ hf => hf)
    have c0 := cell 0 (by decide)
    rw [u64_add_0] at c0
    have c8 := cell 8 (by decide)
    have c16 := cell 16 (by decide)
    have cHead : u.readU64 (t.stackSp - 8) = h.mkt :=
      (cell_eq hb (by omega) (by
        change (t.stackSp - 8).toNat + 8 ≤ 12884901888
        omega) (fun _ _ hf => hf)).trans rhead
    have hEntryT : L1.entryK = TypedGeneralLiveness.kSideOf L1 M1 := by
      dsimp only [L1, TypedGeneralLiveness.kSideOf]
      rw [hKL, hKS]
    have hFreshT : (if h.slot ≥ M1.lastOracleSlot then h.slot - M1.lastOracleSlot else 0) ≤
        M1.maxStaleness := by
      rw [hSlot, hStale]
      exact h.fresh
    have hPostT : L1.postOracle = if M1.lastOracleSlot == h.slot then 1 else 0 := by
      dsimp only [L1]
      rw [hSlot]
    have hMmT : L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps := by
      dsimp only [L1]
      rw [hNewL1, hMmBps]
      exact valM
    have hMktEq : readPubkey u (AccountView.keyPtr h.mkt) = readPubkey u (legPtrAt p h.i + Leg.marketOff) := by
      rw [mkey]
      exact congrArg Leg.market cu.rl.symm
    have hOwnU' : readPubkey u (AccountView.ownerPtr h.mkt) = readPubkey u (u.readU64 a.stackSp) := by
      rw [c0, rpid]
      exact own
    have hMag' : M1.magic = MAGIC_MARKET := by
      rw [hMagic]
      exact h.magic
    have factsT := liveFacts cu f.vl (pid := u.readU64 a.stackSp) (slot := h.slot)
      hOwnU' sz hMag' (by simpa [L1] using sideNe) (by simpa [L1] using h.risk) (by rfl) hEntryT
      hPostT hFreshT hMmT hfitT
    exact ⟨suppliedOf h.mkt h.nonzero factsT (c16.trans rcnt) (c8.trans rarr) cHead hMktEq⟩
  obtain ⟨b, freshRun, cb, hb, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists h.frame h.idx ct
    wT (roomT := roomT.mono (by omega)) (rem := 152) (by rfl) hTargetSup h.siblings
    (fun j hj hne hsib hmEq u hbu => by
      have aspLt : a.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        have r2 := roomA.2
        change a.stackSp.toNat ≤ 12884901888 at r2
        exact r2
      have wAu : MemStackOr a u (fun _ => False) := MemBelowSpOr.to_memStackOr hbu.1 aspLt
      have wU : MemStackOr h.sIn u (Op17Wall d m p (legPtrAt p h.i)) :=
        (wT.trans_same (memA.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
      have hcu : Ctx h.sIn u d m p (legPtrAt p h.i) D1 M1 H1 L1 :=
        ca.stackOnly f wAu
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibFacts_of_settled h.frame h.idx hj hne hcu wU hsib rfl hmEq
        ⟨hMagic, hKL, hKS, hSlot, hStale, hMark, hImBps, hMmBps, hMinMm, hOiL, hOiS, hRawL, hRawS⟩
        h.reads.rm h.mktHdr h.mktHdrValid hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    (fun j hj hne hsib _ => by
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibTrailFit_of_settled hsib hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    h.mktHdr h.mktHdrValid
  obtain ⟨effFee, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm L1 sideNe h.risk
    (roomB.mono (by omega))
  have ce := cb.stackOnly f effStep.2.1
  have roomE : StackRoom e 144 := effStep.1.room_after (roomB.mono (by omega))
  have effVal' : effFee.toNat = effNat h.L h.M := hEffL1 ▸ effVal
  have hNotFit : (effFee.toNat * M1.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 := by
    rw [effVal', hMark]
    exact h.fits.1
  obtain ⟨notional, v, notRun, -, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full effFee M1.markPrice POS_SCALE e (by decide) hNotFit
      (roomE.mono (by omega))
  have cv := ce.stackOnly f (memStackOr_false_of_stack notMem)
  have roomV : StackRoom v 136 := notStep.room_after (roomE.mono (by omega))
  have hFeeProd : notional.toNat * M1.liqFeeBps.toNat / BPS_DEN.toNat < 2 ^ 64 := by
    rw [hFeeBps]
    have hmul : notional.toNat * h.M.liqFeeBps.toNat ≤ BPS_DEN.toNat * notional.toNat := by
      rw [Nat.mul_comm BPS_DEN.toNat notional.toNat]
      exact Nat.mul_le_mul_left notional.toNat h.feeLe
    have hdiv : notional.toNat * h.M.liqFeeBps.toNat / BPS_DEN.toNat ≤ notional.toNat :=
      Nat.div_le_of_le_mul hmul
    have hnotLt : notional.toNat < 2 ^ 64 := notional.toNat_lt
    omega
  obtain ⟨maxFee, vf, feeRun, _, _, feeStep, feeMem, _⟩ :=
    mulDiv64_succeeds_full notional M1.liqFeeBps BPS_DEN v (by decide) hFeeProd (roomV.mono (by omega))
  have cvf := cv.stackOnly f (memStackOr_false_of_stack feeMem)
  have roomVf : StackRoom vf 128 := feeStep.room_after (roomV.mono (by omega))
  have hLiqFeeZero : (if maxFee < 0 then maxFee else 0) = 0 := by
    rw [ite_eq_right (fun hn => Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp hn))]
  have hM1Raw : L1.rawBasis.toNat ≤ (if L1.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat := by
    simpa only [L1, hRawL, hRawS] using h.rawFits
  have hM1Cnt : 1 ≤ M1.activeLegs.toNat := by
    rw [hLegs]
    exact h.count
  have hMmDrop : H1.totalMm.toNat - nM.toNat + M1.minMm.toNat < 2 ^ 64 := by
    have htm : H1.totalMm.toNat = (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
        nM.toNat := by
      dsimp only [H1]
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfmFit]
    rw [htm, hMinMm]
    have h1 := h.mm
    omega
  have hImDrop : H1.totalIm.toNat - nI.toNat + M1.minMm.toNat < 2 ^ 64 := by
    have hti : H1.totalIm.toNat = (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
        nI.toNat := by
      dsimp only [H1]
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfiFit]
    rw [hti, hMinMm]
    have h1 := h.im
    omega
  obtain ⟨effAdl, mClosed, sMid, phaseRun, cMid, hClosedEq, stepMid⟩ : ∃ effAdl mClosed sMid,
      (if M1.status == STATUS_WINDDOWN then
         if h.L.side == SIDE_LONG then
           closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff h.L.rawBasis true
         else
           closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff h.L.rawBasis true
       else TypedLiqPhases.adlActive m h.L.side h.L.rawBasis) vf = .ok () sMid ∧
      Ctx h.sIn sMid d m p (legPtrAt p h.i) D1 mClosed H1 L1 ∧
      mClosed = (if toWd then closeWdM M1 h.L.side h.L.rawBasis else adlActiveM M1 h.L.side h.L.rawBasis effAdl) ∧
      StackStep vf sMid 48 := by
    by_cases hwd : toWd = true
    · have hstWd : M1.status = STATUS_WINDDOWN := by
        rw [hSt, hwd]
        rfl
      obtain ⟨sMid, hClose, hStepC, cMid⟩ :=
        close_wd_run_pub f cvf h.L.side h.L.rawBasis (roomVf.mono (by omega)) hM1Raw
      refine ⟨0, closeWdM M1 h.L.side h.L.rawBasis, sMid, ?_, cMid, by simp [hwd], hStepC.mono (by omega)⟩
      rw [hstWd, ite_eq_left (by decide)]
      exact hClose
    · have hwdF : toWd = false := Bool.eq_false_iff.mpr hwd
      have hstAct : M1.status = STATUS_ACTIVE := by
        rw [hSt]
        simp [hwdF, h.activeMarket]
      have hNotWd : ¬ (M1.status == STATUS_WINDDOWN) = true := by
        rw [hstAct]
        decide
      have hM1Bal : M1.oiLong = M1.oiShort := by
        rw [hOiL, hOiS]
        exact h.balOi
      have hM1OiL : M1.oiLong.toNat ≤ M1.rawBasisLong.toNat := by
        rw [hOiL, hRawL]
        exact h.oiLongLe
      have hM1OiS : M1.oiShort.toNat ≤ M1.rawBasisShort.toNat := by
        rw [hOiS, hRawS]
        exact h.oiShortLe
      obtain ⟨effAdl, sMid, hAdl, cMid, hStepA⟩ := multiLeg_adlActive_exists h.frame h.idx cvf
        (roomVf.mono (by omega)) h.L.side h.openLeg h.L.rawBasis hM1Raw hM1Bal hM1OiL hM1OiS
      refine ⟨effAdl, adlActiveM M1 h.L.side h.L.rawBasis effAdl, sMid, ?_, cMid, by simp [hwdF], hStepA⟩
      rw [ite_eq_right hNotWd]
      exact hAdl
  have roomMid : StackRoom sMid 80 := stepMid.room_after (roomVf.mono (by omega))
  have hmClosedFields : mClosed.activeLegs = M1.activeLegs ∧ mClosed.minMm = M1.minMm := by
    rw [hClosedEq]
    split
    · unfold closeWdM
      split
      all_goals exact ⟨rfl, rfl⟩
    · exact ⟨(adlActiveM_fields M1 h.L.side h.L.rawBasis effAdl h.openLeg).1,
        (adlActiveM_fields M1 h.L.side h.L.rawBasis effAdl h.openLeg).2.1⟩
  have hDebMm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0).toNat +
      mClosed.minMm.toNat < 2 ^ 64 := by
    rw [hmClosedFields.2, hMinMm]
    dsimp only [H1, L1]
    rw [tot_back _ nM hfmFit]
    exact h.mm
  have hDebIm : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0).toNat +
      mClosed.minMm.toNat < 2 ^ 64 := by
    rw [hmClosedFields.2, hMinMm]
    dsimp only [H1, L1]
    rw [tot_back _ nI hfiFit]
    exact h.im
  obtain ⟨sPost, debRun, dexPost, mktPost, hdrPost, legPost, othPost, wallPost⟩ :=
    multiLeg_debitFreeK_exists h.frame h.idx h.slot cMid (roomMid.mono (by omega)) h.activeLeg rfl
      (Nat.zero_le _) (hmClosedFields.1 ▸ hM1Cnt) hDebMm hDebIm
      (by simpa only [H1, UInt64.toNat_zero, Nat.zero_add] using H1.totalLockedMm.toNat_lt)
  have sfPos : sf > 0 := UInt64.lt_iff_toNat_lt.mpr posSf
  have sfBool : decide (sf > 0) = true := decide_eq_true sfPos
  have mode0Run : TypedLiqPhases.mode0Phase m p h.i h.L.side h.L.rawBasis h.slot vf = .ok () sPost := by
    unfold TypedLiqPhases.mode0Phase
    unfold TypedLiqPhases.debitFreeK at debRun
    refine bind_step (fieldRun Market.status cvf.rm) ?_
    rw [← TypedLiqPhases.ite_bind_solana, ← TypedLiqPhases.ite_bind_solana]
    refine bind_step phaseRun ?_
    exact debRun
  have after : (do
      let ctx ← multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc
      checkAllLegsFreshLoop p ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt p h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase m p h.i h.L.side h.L.rawBasis h.slot)) t = .ok () sPost := by
    refine bind_step setupM (bind_step freshRun ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 0 b (by decide))
      (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)
    simp only [UInt64.add_zero, sfBool, Bool.true_or]
    refine bind_step (guard rfl) (bind_step (guard rfl) (bind_step (fieldRun Market.markPrice cb.rm) ?_))
    refine bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm)
      (bind_step feeRun ?_)))
    rw [hLiqFeeZero]
    simp only [↓reduceIte, (show ¬ (0 : UInt64) > 0 by decide)]
    unfold TypedLiqPhases.liqFeeThen
    simp only [(show ¬ (0 : UInt64) > 0 by decide), ↓reduceIte]
    exact mode0Run
  have run := multiLeg_mode0_wire_prefix h sfPos settle ct after
  have disp : Core.dispatch input s = .ok () sPost := by
    rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact run
  have hBackMm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := by
    dsimp only [H1, L1]
    exact tot_back _ nM hfmFit
  have hBackIm : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := by
    dsimp only [H1, L1]
    exact tot_back _ nI hfiFit
  have hHdrEq : PortfolioHeader.read sPost p =
      { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
                 totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
                 capital := 0
                 totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } := by
    rw [hdrPost, hBackMm, hBackIm]
    simp only [H1, L1, UInt64.zero_add, UInt64.sub_zero]
  have hMmDropStrict : (PortfolioHeader.read sPost p).totalMm.toNat < h.H.totalMm.toNat := by
    rw [hHdrEq]
    have hge := UInt64.le_iff_toNat_le.mpr hMmLe
    rw [ite_eq_left hge, UInt64.toNat_sub_of_le _ _ hge]
    omega
  have hRawDropStrict : (Leg.read sPost (legPtrAt p h.i)).rawBasis.toNat < h.L.rawBasis.toNat := by
    rw [legPost]
    exact h.risk
  have hOpenIn : legIsOpen (Leg.read h.sIn (legPtrAt p h.i)) = true := by
    rw [legIsOpen_iff_parts, h.reads.rl]
    exact ⟨h.activeLeg, sideNe, h.risk⟩
  have hCnt1 : 1 ≤ activeLegCount h.sIn p := activeLegCount_pos_of_open h.idx hOpenIn
  have hCnt8 : activeLegCount h.sIn p ≤ 8 := activeLegCount_le_8 h.sIn p
  have hCntDrop : activeLegCount sPost p + 1 = activeLegCount h.sIn p :=
    activeLegCount_after_zero h.idx hOpenIn legPost othPost
  have hSfLt : legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat) < 2 ^ 64 :=
    valSf ▸ sf.toNat_lt
  have hSfEq : sf = UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat)) :=
    UInt64.toNat_inj.mp (valSf.trans (Nat.mod_eq_of_lt hSfLt).symm)
  refine ⟨sPost, run, disp, ⟨hCnt1, hCnt8, hCntDrop, ?_, ⟨effAdl, ?_⟩, hHdrEq, hMmDropStrict, legPost,
    hRawDropStrict, othPost⟩, wallPost⟩
  · rw [dexPost, ← hSfEq]
  · rw [mktPost, hmClosedFields.1, hLegs, hClosedEq, ← hSfEq]

/-- Multi-leg Mode 0 constructive liquidation (`handleLiquidate` + `Core.dispatch`). -/
theorem multiLeg_mode0_constructive {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode0Post h sPost := by
  obtain ⟨t, handler, disp, post, _⟩ := multiLeg_mode0_constructive_framed h
  exact ⟨t, handler, disp, post⟩

theorem u64_cases8 {j : UInt64} (hj : j.toNat < 8) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  have h : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
      j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))

/-! ### 4. Non-Vacuity: Concrete Two-Market, Two-Leg Underwater Mode 0 Chain Witness -/

section TwoLegWitness
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.FrameAuto (slotSize)
open Percolator.Verify.TypedLiqChainCommit

def witSlot : UInt64 := 100
private def witPid : Pubkey := ⟨10, 0, 0, 0⟩
private def witDexKey : Pubkey := ⟨1, 0, 0, 0⟩
private def witM0Key : Pubkey := ⟨2, 0, 0, 0⟩
private def witPflKey : Pubkey := ⟨3, 0, 0, 0⟩
private def witLiqTokKey : Pubkey := ⟨4, 0, 0, 0⟩
private def witMintKey : Pubkey := ⟨5, 0, 0, 0⟩
private def witVaultKey : Pubkey := ⟨6, 0, 0, 0⟩
private def witM1Key : Pubkey := ⟨8, 0, 0, 0⟩
private def witOwnerKey : Pubkey := ⟨9, 0, 0, 0⟩

def witSparseBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

theorem witSparseBytes_size (n : Nat) (cells : List (Nat × UInt8)) :
    (witSparseBytes n cells).size = n := by
  simp [witSparseBytes, ByteArray.size]

def witU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

def witU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

def witPubkey (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  witU64 off k.w0 ++ witU64 (off + 8) k.w1 ++ witU64 (off + 16) k.w2 ++ witU64 (off + 24) k.w3

private def witDexData : ByteArray :=
  witSparseBytes 136 (
    witU32 Dex.magicOff.toNat MAGIC_DEX ++
    witPubkey Dex.quoteMintOff.toNat witMintKey ++
    witPubkey Dex.vaultPdaOff.toNat witVaultKey ++
    witU64 Dex.totalCapitalOff.toNat 200 ++
    witU64 Dex.totalBufferOff.toNat 10)

private def witMktData (mid : UInt64) : ByteArray :=
  witSparseBytes 464 (
    witU32 Market.magicOff.toNat MAGIC_MARKET ++
    witU64 Market.marketIdOff.toNat mid ++
    witPubkey Market.dexOff.toNat witDexKey ++
    witU64 Market.markPriceOff.toNat 10000 ++
    witU64 Market.lastOracleSlotOff.toNat witSlot ++
    witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++
    witU64 Market.mmBpsOff.toNat 100 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++
    witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++
    witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++
    witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.kLongOff.toNat K_SCALE ++
    witU64 Market.kShortOff.toNat K_SCALE ++
    witU64 Market.activeLegsOff.toNat 1 ++
    witU64 Market.minMmOff.toNat 100 ++
    witU64 Market.bufferOff.toNat 10)

private def witPflData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 150 ++
    witPubkey PortfolioHeader.dexOff.toNat witDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat witOwnerKey ++
    witU64 PortfolioHeader.capitalOff.toNat 0 ++
    witU64 PortfolioHeader.totalMmOff.toNat 200 ++
    witU64 PortfolioHeader.totalImOff.toNat 400 ++
    [(144 + Leg.activeOff.toNat, 1),
     (144 + Leg.sideOff.toNat, SIDE_LONG),
     (144 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (144 + Leg.marketIdOff.toNat) 1 ++
    witPubkey (144 + Leg.marketOff.toNat) witM0Key ++
    witU64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (144 + Leg.entryKOff.toNat) (1001 * K_SCALE) ++
    witU64 (144 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (144 + Leg.cachedImOff.toNat) 200 ++
    witU64 (144 + Leg.lastRefreshSlotOff.toNat) witSlot ++
    witU64 (144 + Leg.lockedMmOff.toNat) 50 ++
    [(248 + Leg.activeOff.toNat, 1),
     (248 + Leg.sideOff.toNat, SIDE_SHORT),
     (248 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (248 + Leg.marketIdOff.toNat) 2 ++
    witPubkey (248 + Leg.marketOff.toNat) witM1Key ++
    witU64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (248 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (248 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (248 + Leg.cachedImOff.toNat) 200 ++
    witU64 (248 + Leg.lastRefreshSlotOff.toNat) witSlot ++
    witU64 (248 + Leg.lockedMmOff.toNat) 100)

private def witDexAcct : ChainAcct :=
  { key := witDexKey, owner := witPid, lamports := 1, data := witDexData, executable := false }
private def witM0Acct : ChainAcct :=
  { key := witM0Key, owner := witPid, lamports := 1, data := witMktData 1, executable := false }
private def witM1Acct : ChainAcct :=
  { key := witM1Key, owner := witPid, lamports := 1, data := witMktData 2, executable := false }
private def witPflAcct : ChainAcct :=
  { key := witPflKey, owner := witPid, lamports := 1, data := witPflData, executable := false }
private def witEmptyAcct (k : Pubkey) : ChainAcct :=
  { key := k, owner := splTokenProgId, lamports := 1, data := ByteArray.empty, executable := false }

abbrev witMetas : List TxAccMeta :=
  [⟨witDexKey, true⟩, ⟨witM0Key, true⟩, ⟨witPflKey, true⟩, ⟨witLiqTokKey, true⟩,
   ⟨witMintKey, false⟩, ⟨witVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨witM1Key, false⟩]

def witChain : Chain :=
  { slot := witSlot
    accts := fun k =>
      if k = witDexKey then some witDexAcct
      else if k = witM0Key then some witM0Acct
      else if k = witPflKey then some witPflAcct
      else if k = witLiqTokKey then some (witEmptyAcct witLiqTokKey)
      else if k = witMintKey then some (witEmptyAcct witMintKey)
      else if k = witVaultKey then some (witEmptyAcct witVaultKey)
      else if k = splTokenProgId then some (witEmptyAcct splTokenProgId)
      else if k = witM1Key then some witM1Acct
      else none
    keysConsistent := fun k a h => by
      split at h
      · rename_i h0
        rw [Option.some.inj h.symm, h0]
        rfl
      split at h
      · rename_i h1
        rw [Option.some.inj h.symm, h1]
        rfl
      split at h
      · rename_i h2
        rw [Option.some.inj h.symm, h2]
        rfl
      split at h
      · rename_i h3
        rw [Option.some.inj h.symm, h3]
        rfl
      split at h
      · rename_i h4
        rw [Option.some.inj h.symm, h4]
        rfl
      split at h
      · rename_i h5
        rw [Option.some.inj h.symm, h5]
        rfl
      split at h
      · rename_i h6
        rw [Option.some.inj h.symm, h6]
        rfl
      split at h
      · rename_i h7
        rw [Option.some.inj h.symm, h7]
        rfl
      cases h }

private theorem witDex_size : witDexData.size = Dex.size.toNat := by
  simp [witDexData, witSparseBytes_size, Dex.size]
private theorem witMkt_size (mid : UInt64) : (witMktData mid).size = Market.size.toNat := by
  simp [witMktData, witSparseBytes_size, Market.size]
private theorem witPfl_size : witPflData.size = portfolioLayout.totalSize.toNat := by
  have hTot : portfolioLayout.totalSize.toNat = 976 := rfl
  rw [hTot]
  exact witSparseBytes_size 976 _

private theorem witAccts_0 : witChain.accts witDexKey = some witDexAcct := by
  simp [witChain]
private theorem witAccts_1 : witChain.accts witM0Key = some witM0Acct := by
  simp [witChain, (by decide : witM0Key ≠ witDexKey)]
private theorem witAccts_2 : witChain.accts witPflKey = some witPflAcct := by
  simp [witChain, (by decide : witPflKey ≠ witDexKey), (by decide : witPflKey ≠ witM0Key)]
private theorem witAccts_3 : witChain.accts witLiqTokKey = some (witEmptyAcct witLiqTokKey) := by
  simp [witChain, (by decide : witLiqTokKey ≠ witDexKey), (by decide : witLiqTokKey ≠ witM0Key),
    (by decide : witLiqTokKey ≠ witPflKey)]
private theorem witAccts_4 : witChain.accts witMintKey = some (witEmptyAcct witMintKey) := by
  simp [witChain, (by decide : witMintKey ≠ witDexKey), (by decide : witMintKey ≠ witM0Key),
    (by decide : witMintKey ≠ witPflKey), (by decide : witMintKey ≠ witLiqTokKey)]
private theorem witAccts_5 : witChain.accts witVaultKey = some (witEmptyAcct witVaultKey) := by
  simp [witChain, (by decide : witVaultKey ≠ witDexKey), (by decide : witVaultKey ≠ witM0Key),
    (by decide : witVaultKey ≠ witPflKey), (by decide : witVaultKey ≠ witLiqTokKey),
    (by decide : witVaultKey ≠ witMintKey)]
private theorem witAccts_6 : witChain.accts splTokenProgId = some (witEmptyAcct splTokenProgId) := by
  simp [witChain, (by decide : splTokenProgId ≠ witDexKey), (by decide : splTokenProgId ≠ witM0Key),
    (by decide : splTokenProgId ≠ witPflKey), (by decide : splTokenProgId ≠ witLiqTokKey),
    (by decide : splTokenProgId ≠ witMintKey), (by decide : splTokenProgId ≠ witVaultKey)]
private theorem witAccts_7 : witChain.accts witM1Key = some witM1Acct := by
  simp [witChain, (by decide : witM1Key ≠ witDexKey), (by decide : witM1Key ≠ witM0Key),
    (by decide : witM1Key ≠ witPflKey), (by decide : witM1Key ≠ witLiqTokKey),
    (by decide : witM1Key ≠ witMintKey), (by decide : witM1Key ≠ witVaultKey),
    (by decide : witM1Key ≠ splTokenProgId)]

theorem witSetup : LocalTxSetup witChain witMetas [] liqMode0Ix witPid :=
  LocalTxSetup.ofLookups
    (fun m hm => by
      have hmCases : m = ⟨witDexKey, true⟩ ∨ m = ⟨witM0Key, true⟩ ∨ m = ⟨witPflKey, true⟩ ∨
          m = ⟨witLiqTokKey, true⟩ ∨ m = ⟨witMintKey, false⟩ ∨ m = ⟨witVaultKey, true⟩ ∨
          m = ⟨splTokenProgId, false⟩ ∨ m = ⟨witM1Key, false⟩ := by
        simpa only [witMetas, List.mem_cons, List.mem_nil_iff, or_false] using hm
      have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
      rw [hMax]
      rcases hmCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only
        rw [witAccts_0]
        intro a ha
        cases Option.some.inj ha
        have hSz : witDexAcct.data.size = 136 := witDex_size
        omega
      · dsimp only
        rw [witAccts_1]
        intro a ha
        cases Option.some.inj ha
        have hSz : witM0Acct.data.size = 464 := witMkt_size 1
        omega
      · dsimp only
        rw [witAccts_2]
        intro a ha
        cases Option.some.inj ha
        have hSz : witPflAcct.data.size = 976 := witPfl_size
        omega
      · dsimp only
        rw [witAccts_3]
        intro a ha
        cases Option.some.inj ha
        have hSz : (witEmptyAcct witLiqTokKey).data.size = 0 := rfl
        omega
      · dsimp only
        rw [witAccts_4]
        intro a ha
        cases Option.some.inj ha
        have hSz : (witEmptyAcct witMintKey).data.size = 0 := rfl
        omega
      · dsimp only
        rw [witAccts_5]
        intro a ha
        cases Option.some.inj ha
        have hSz : (witEmptyAcct witVaultKey).data.size = 0 := rfl
        omega
      · dsimp only
        rw [witAccts_6]
        intro a ha
        cases Option.some.inj ha
        have hSz : (witEmptyAcct splTokenProgId).data.size = 0 := rfl
        omega
      · dsimp only
        rw [witAccts_7]
        intro a ha
        cases Option.some.inj ha
        have hSz : witM1Acct.data.size = 464 := witMkt_size 2
        omega)
    (by decide) (by decide) (by decide)

private theorem op17Wall_in_slotSpans (S : LocalTxSetup witChain witMetas [] liqMode0Ix witPid)
    (pf : PFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2))
    {x : Ptr} (hx : Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) x) :
    ∃ j : Fin 8, j.val < 3 ∧ inSpan (S.slots.dataPtr j.val) (UInt64.ofNat (S.slots.acct j).data.size) x := by
  have d0 : (S.slots.acct 0).data.size = Dex.size.toNat := by
    have ha := S.acct_eq 0 witDexKey rfl
    rw [ha]
    unfold Chain.acctOrEmpty
    rw [witAccts_0]
    exact witDex_size
  have d1 : (S.slots.acct 1).data.size = Market.size.toNat := by
    have ha := S.acct_eq 1 witM0Key rfl
    rw [ha]
    unfold Chain.acctOrEmpty
    rw [witAccts_1]
    exact witMkt_size 1
  have d2 : (S.slots.acct 2).data.size = portfolioLayout.totalSize.toNat := by
    have ha := S.acct_eq 2 witPflKey rfl
    rw [ha]
    unfold Chain.acctOrEmpty
    rw [witAccts_2]
    exact witPfl_size
  rcases hx with hd | hm | hp | hl
  · refine ⟨0, by decide, ?_⟩
    simpa only [d0, show (0 : Fin 8).val = 0 from rfl,
      show UInt64.ofNat Dex.size.toNat = Dex.size from rfl] using hd
  · refine ⟨1, by decide, ?_⟩
    simpa only [d1, show (1 : Fin 8).val = 1 from rfl,
      show UInt64.ofNat Market.size.toNat = Market.size from rfl] using hm
  · refine ⟨2, by decide, ?_⟩
    have hp' : inSpan (S.slots.dataPtr 2) portfolioLayout.totalSize x :=
      inSpan_mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) hp
    simpa only [d2, show (2 : Fin 8).val = 2 from rfl,
      show UInt64.ofNat portfolioLayout.totalSize.toNat = portfolioLayout.totalSize from rfl] using hp'
  · refine ⟨2, by decide, ?_⟩
    have hl' : inSpan (S.slots.dataPtr 2) portfolioLayout.totalSize x := by
      have hlp := legPtrAt_toNat pf (by decide : (0 : UInt64).toNat < 8)
      have h0n : (0 : UInt64).toNat = 0 := rfl
      have hLeg : Leg.size.toNat = 104 := rfl
      have hTot : portfolioLayout.totalSize.toNat = 976 := rfl
      change (legPtrAt (S.slots.dataPtr 2) 0).toNat ≤ x.toNat ∧
        x.toNat < (legPtrAt (S.slots.dataPtr 2) 0).toNat + Leg.size.toNat at hl
      change (S.slots.dataPtr 2).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 2).toNat + portfolioLayout.totalSize.toNat
      omega
    simpa only [d2, show (2 : Fin 8).val = 2 from rfl,
      show UInt64.ofNat portfolioLayout.totalSize.toNat = portfolioLayout.totalSize from rfl] using hl'

private theorem op17Wall_disj_hdr (S : LocalTxSetup witChain witMetas [] liqMode0Ix witPid)
    (pf : PFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2))
    {k : Fin 8} {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88)
    {x : Ptr} (hx : inSpan (S.slots.slotPtr k.val + off) w x)
    (hwl : Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) x) : False := by
  have hkFacts := S.facts k.val k.isLt
  have h88v : ABI.accDataOffset.toNat = 88 := rfl
  have h88u : (88 : UInt64).toNat = 88 := rfl
  have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hkFitNat := hkFacts.fits
  have hnw : (S.slots.slotPtr k.val + off).toNat = (S.slots.slotPtr k.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hxHdr : inSpan (S.slots.slotPtr k.val) 88 x := by
    change (S.slots.slotPtr k.val + off).toNat ≤ x.toNat ∧
      x.toNat < (S.slots.slotPtr k.val + off).toNat + w.toNat at hx
    change (S.slots.slotPtr k.val).toNat ≤ x.toNat ∧
      x.toNat < (S.slots.slotPtr k.val).toNat + (88 : UInt64).toNat
    omega
  obtain ⟨j, -, hjData⟩ := op17Wall_in_slotSpans S pf hwl
  have hjFacts := S.facts j.val j.isLt
  have hjFitNat : (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hjFacts.fits
  have hdnw : (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 := by
    change (AccountView.dataPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 88
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by omega), h88v]
  have hjFit : (UInt64.ofNat (S.slots.acct j).data.size).toNat ≤ (S.slots.acct j).data.size :=
    Nat.mod_le _ _
  by_cases he : k = j
  · subst he
    change (S.slots.dataPtr k.val).toNat ≤ x.toNat ∧ _ at hjData
    exact absurd hxHdr.2 (Nat.not_lt.mpr (by omega))
  · have hfitJ : 88 + (S.slots.acct j).data.size < 2 ^ 64 := by omega
    have hd := S.slotSpanDisjoint he
      (show (88 : UInt64).toNat ≤ slotSize S.slots k by
        unfold slotSize
        omega)
      (show (UInt64.ofNat (88 + (S.slots.acct j).data.size)).toNat ≤ slotSize S.slots j by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfitJ]
        unfold slotSize
        omega)
    have hxJ : inSpan (S.slots.slotPtr j.val) (UInt64.ofNat (88 + (S.slots.acct j).data.size)) x := by
      change (S.slots.dataPtr j.val).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr j.val).toNat + (UInt64.ofNat (S.slots.acct j).data.size).toNat at hjData
      change (S.slots.slotPtr j.val).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr j.val).toNat + (UInt64.ofNat (88 + (S.slots.acct j).data.size)).toNat
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfitJ]
      omega
    exact not_inSpan_of_spansDisjoint hd hxJ hxHdr

private theorem op17Wall_disj_data (S : LocalTxSetup witChain witMetas [] liqMode0Ix witPid)
    (pf : PFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2))
    {k : Fin 8} (hk : 3 ≤ k.val) {w : UInt64} (hw : w.toNat ≤ (S.slots.acct k).data.size)
    {x : Ptr} (hx : inSpan (S.slots.dataPtr k.val) w x)
    (hwl : Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) x) : False := by
  obtain ⟨j, hj3, hjData⟩ := op17Wall_in_slotSpans S pf hwl
  have hne : k ≠ j := fun e => by
    subst e
    omega
  have hjFit : (0 : UInt64).toNat + (UInt64.ofNat (S.slots.acct j).data.size).toNat ≤
      (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
    rw [UInt64.toNat_zero, Nat.zero_add]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _)
  have hkFit : (0 : UInt64).toNat + w.toNat ≤
      (S.slots.acct k).data.size + ABI.maxPermittedDataIncrease.toNat := by
    rw [UInt64.toNat_zero, Nat.zero_add]
    exact Nat.le_trans hw (Nat.le_add_right _ _)
  have hd := S.dataDisjoint (oi := 0) (oj := 0) hne hkFit hjFit
  simp only [u64_add_0] at hd
  exact not_inSpan_of_spansDisjoint hd hjData hx

private theorem op17Wall_disj_progId (S : LocalTxSetup witChain witMetas [] liqMode0Ix witPid)
    (pf : PFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2))
    {x : Ptr} (hx : inSpan S.slots.progIdPtr 32 x)
    (hwl : Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) x) : False := by
  obtain ⟨j, -, hjData⟩ := op17Wall_in_slotSpans S pf hwl
  have h88v : ABI.accDataOffset.toNat = 88 := rfl
  have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hjFitNat := (S.facts j.val j.isLt).fits
  have hdnw : (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 := by
    change (AccountView.dataPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 88
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by omega), h88v]
  have hdp := S.slots.disj_progId (S.nonDup j)
  have hmod : (UInt64.ofNat (S.slots.acct j).data.size).toNat ≤ (S.slots.acct j).data.size :=
    Nat.mod_le _ _
  change (S.slots.dataPtr j.val).toNat ≤ x.toNat ∧
    x.toNat < (S.slots.dataPtr j.val).toNat + (UInt64.ofNat (S.slots.acct j).data.size).toNat at hjData
  change S.slots.progIdPtr.toNat ≤ x.toNat ∧ _ at hx
  omega

private theorem witSlotHdrSpan (b : TxSlotBundle witChain witMetas [] liqMode0Ix witPid 8)
    (facts : ∀ j : Fin 8, SlotFacts b j.val j.isLt) (j : Fin 8)
    {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88) :
    SpanValid (b.slotPtr j.val + off) w := by
  have hf := (facts j).fits
  have ha := (facts j).above
  have hSt : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
  have hnw : (b.slotPtr j.val + off).toNat = (b.slotPtr j.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩

private def witDVal : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0,
    quoteMint := witMintKey, vaultPda := witVaultKey, nextMarketId := 0, nextPortfolioId := 0,
    vaultBalance := 0, totalCapital := 200, totalInsurance := 0, totalResidual := 0,
    totalRewards := 0, totalBuffer := 10 }

private def witMVal (mid : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := mid,
    dex := witDexKey, oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 10000, lastOracleSlot := witSlot,
    windDownSlot := 0, exitWindow := 0, maxStaleness := 10, imBps := 200, mmBps := 100,
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0, maxOi := 0, realizedPool := 0,
    insurance := 0, totalPosPnl := 0, totalInsShares := 0, oiLong := POS_SCALE,
    oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE,
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_SCALE, kShort := K_SCALE,
    resolvedNum := 0, resolvedDen := 0, activeLegs := 1, minMm := 100, rewardAccrued := 0,
    rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0, insFronted := 0,
    insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 10, bufferAuth := ⟨0, 0, 0, 0⟩,
    cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

private def witHVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 150,
    dex := witDexKey, owner := witOwnerKey, capital := 0, totalMm := 200, totalIm := 400,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

private def witL0Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1,
    market := witM0Key, rawBasis := POS_SCALE, entryK := 1001 * K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := witSlot, lockedMm := 50 }

private def witL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 2,
    market := witM1Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := witSlot, lockedMm := 100 }

private theorem witDex_read_eq : Dex.readBytes witDexData = witDVal := by decide +kernel
private theorem witM0_read_eq : Market.readBytes (witMktData 1) = witMVal 1 := by decide +kernel
private theorem witM1_read_eq : Market.readBytes (witMktData 2) = witMVal 2 := by decide +kernel
private theorem witH_read_eq : PortfolioHeader.readBytes witPflData = witHVal := by decide +kernel
private theorem witL0_read_eq : portfolioLayout.readSlotBytes witPflData 0 = witL0Val := by decide +kernel
private theorem witL1_read_eq : portfolioLayout.readSlotBytes witPflData 1 = witL1Val := by decide +kernel
private theorem witL2_read_eq : portfolioLayout.readSlotBytes witPflData 2 = zeroLeg := by decide +kernel
private theorem witL3_read_eq : portfolioLayout.readSlotBytes witPflData 3 = zeroLeg := by decide +kernel
private theorem witL4_read_eq : portfolioLayout.readSlotBytes witPflData 4 = zeroLeg := by decide +kernel
private theorem witL5_read_eq : portfolioLayout.readSlotBytes witPflData 5 = zeroLeg := by decide +kernel
private theorem witL6_read_eq : portfolioLayout.readSlotBytes witPflData 6 = zeroLeg := by decide +kernel
private theorem witL7_read_eq : portfolioLayout.readSlotBytes witPflData 7 = zeroLeg := by decide +kernel

private theorem market_get_status_of_read {p : Ptr} {s : SvmState} {M : Market}
    (hr : Market.read s p = M) : Market.get_status p s = .ok M.status s :=
  fieldRun Market.status hr (action := Market.get_status p)

/-- End-to-end non-vacuity witness: concrete 2-market, 2-leg active cross-margined portfolio
(`activeLegCount = 2`, `equity = 150 < 200 = totalMm`) satisfying all `MultiLegMode0Conditions`,
on which compiled `Core.TradeAndLiqOps.handleLiquidate` and `Core.dispatch` succeed, drop
`activeLegCount` from `2` to `1`, strictly reduce `totalMm` and leg 0 `rawBasis`, and preserve
the healthy sibling leg on market 2 identically. -/
theorem multiLeg_two_leg_mode0_witness :
    Nonempty (MultiLegMode0Conditions ACC_MEM_LO witSetup.slots.sPre) ∧
    ∃ (clk sPost : SvmState),
      let b := witSetup.slots
      Core.Kernels.getClockSlot b.sPre = .ok witSlot clk ∧
      activeLegCount clk (b.dataPtr 2) = 2 ∧
      PortfolioMarginCoherent clk (b.dataPtr 2) ∧
      portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      activeLegCount sPost (b.dataPtr 2) = 1 ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
        (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
        (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read clk (legPtrAt (b.dataPtr 2) j)) := by
  let S := witSetup
  let b : TxSlotBundle witChain witMetas [] liqMode0Ix witPid 8 := S.slots
  let b7 : TxSlotBundle witChain witMetas [] liqMode0Ix witPid 7 :=
    mkCanonBundle (k := 7) S.bounds (by decide)
  have nd : ∀ j : Fin 8, b.nonDup j = true := fun j => S.nonDup j
  have hml : witMetas.length = 8 := rfl
  have nd7 : ∀ j : Fin 7, b7.nonDup j = true := fun j => by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup witChain _ [] S.keys j.val (by omega)
  have hd := witAccts_0
  have hm := witAccts_1
  have hf := witAccts_2
  have hm1 := witAccts_7
  have hdSlot : witChain.accts (b.key 0) = some witDexAcct := hd
  have hmSlot : witChain.accts (b.key 1) = some witM0Acct := hm
  have hfSlot : witChain.accts (b.key 2) = some witPflAcct := hf
  have hm1Slot : witChain.accts (b.key 7) = some witM1Acct := hm1
  have ad := slot_acct b (i := 0) hdSlot
  have am := slot_acct b (i := 1) hmSlot
  have af := slot_acct b (i := 2) hfSlot
  have am1 := slot_acct b (i := 7) hm1Slot
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by simp only [ad, witDexAcct, witDex_size, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by
    simp only [am, witM0Acct, witMkt_size 1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    simp only [af, witPflAcct, witPfl_size, Nat.le_refl]
  have ms1 : Market.size.toNat ≤ (b.acct 7).data.size := by
    simp only [am1, witM1Acct, witMkt_size 2, Nat.le_refl]
  have ds7 : Dex.size.toNat ≤ (b7.acct 0).data.size := by
    have hk : b7.key 0 = witDexKey := rfl
    rw [slot_acct b7 (i := 0) (hk ▸ hd)]
    exact Nat.le_of_eq witDex_size.symm
  have ms7 : Market.size.toNat ≤ (b7.acct 1).data.size := by
    have hk : b7.key 1 = witM0Key := rfl
    rw [slot_acct b7 (i := 1) (hk ▸ hm)]
    exact Nat.le_of_eq (witMkt_size 1).symm
  have fs7 : portfolioLayout.totalSize.toNat ≤ (b7.acct 2).data.size := by
    have hk : b7.key 2 = witPflKey := rfl
    rw [slot_acct b7 (i := 2) (hk ▸ hf)]
    exact Nat.le_of_eq witPfl_size.symm
  have pf7 : PFrame (b7.dataPtr 0) (b7.dataPtr 1) (b7.dataPtr 2) :=
    mode0_bundle_frame b7 nd7 ds7 ms7 fs7
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := pf7
  have facts (j : Fin 8) := S.facts j.val j.isLt
  have above6 : STACK_MEM_HI.toNat ≤ (b.slotPtr 6).toNat := (facts 6).above
  have fits6 : (b.slotPtr 6).toNat + 88 + (b.acct 6).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (facts 6).fits
  have above7 : STACK_MEM_HI.toNat ≤ (b.slotPtr 7).toNat := (facts 7).above
  have fits7 : (b.slotPtr 7).toNat + 88 + (b.acct 7).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (facts 7).fits
  have rd0 := (facts 0).readStruct (svm_codec Dex) ds
  have rm0 := (facts 1).readStruct (svm_codec Market) ms
  have rh0 := (facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  have rm1_0 := (facts 7).readStruct (svm_codec Market) ms1
  have rd : Dex.read b.sPre (b.dataPtr 0) = witDVal := by
    change Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (b.acct 0).data at rd0
    rw [ad] at rd0
    exact rd0.trans witDex_read_eq
  have rm : Market.read b.sPre (b.dataPtr 1) = witMVal 1 := by
    change Market.read b.sPre (b.dataPtr 1) = Market.readBytes (b.acct 1).data at rm0
    rw [am] at rm0
    exact rm0.trans witM0_read_eq
  have rh : PortfolioHeader.read b.sPre (b.dataPtr 2) = witHVal := by
    change PortfolioHeader.read b.sPre (b.dataPtr 2) = PortfolioHeader.readBytes (b.acct 2).data at rh0
    rw [af] at rh0
    exact rh0.trans witH_read_eq
  have rm1 : Market.read b.sPre (b.dataPtr 7) = witMVal 2 := by
    change Market.read b.sPre (b.dataPtr 7) = Market.readBytes (b.acct 7).data at rm1_0
    rw [am1] at rm1_0
    exact rm1_0.trans witM1_read_eq
  have legPre (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes witPflData j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      witDVal (witMVal 1) witHVal witL0Val :=
    let l0p : Leg.read b.sPre (legPtrAt (b.dataPtr 2) 0) = witL0Val :=
      (legPre 0 (by decide)).trans witL0_read_eq
    let c0 : Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        witDVal (witMVal 1) witHVal witL0Val :=
      ⟨rd, rm, rh, l0p, MemStackOr.refl _ _⟩
    let c1 := c0.stackOnly (pf.leg (by decide)) clockFrame
    ⟨c1.rd, c1.rm, c1.rh, c1.rl, MemStackOr.refl clk _⟩
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes witPflData j.toNat :=
    (leg_read_of_frame pf.vp hj clockFrame).trans (legPre j hj)
  have leg0Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 0) = witL0Val := ctx.rl
  have leg1Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 1) = witL1Val :=
    (legs 1 (by decide)).trans witL1_read_eq
  have legZ (j : UInt64) (hj : j.toNat < 8) (h2 : 2 ≤ j.toNat) :
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg := by
    rw [legs j hj]
    rcases (by omega : j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨
        j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7) with e | e | e | e | e | e
    all_goals rw [e]
    · exact witL2_read_eq
    · exact witL3_read_eq
    · exact witL4_read_eq
    · exact witL5_read_eq
    · exact witL6_read_eq
    · exact witL7_read_eq
  have spM1 : SpanValid (b.dataPtr 7) Market.size :=
    (facts 7).dataSpan.mono (by
      change Market.size.toNat ≤ (UInt64.ofNat (b.acct 7).data.size).toNat
      rw [am1]
      have hSz : witM1Acct.data.size = 464 := witMkt_size 2
      have hM : Market.size.toNat = 464 := rfl
      rw [hSz, hM, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)]
      exact Nat.le_refl _)
  have mkt1Clk : Market.read clk (b.dataPtr 7) = witMVal 2 :=
    (Market.read_eq_of_memStackOr spM1 clockFrame (by simp)).trans rm1
  have wr7 : ∀ j : Fin 7, j.val < 3 → metaIsWritable witMetas (b7.key j) = true := by
    intro j hj
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b7.hLen)
    match j with
    | 0 | 1 | 2 => rfl
    | 3 | 4 | 5 | 6 => exact absurd hj (by decide)
  have key (j : Fin 8) := b.lift_read_keyPtr (i := j) (nd j)
  have hchecks7 := mode0_bundle_checks b7 nd7 wr7 hd hm hf
    ⟨rfl, rfl, rfl⟩ ⟨witDex_size, witMkt_size 1, witPfl_size⟩
    ⟨witDex_read_eq.symm ▸ rfl, witM0_read_eq.symm ▸ rfl, witH_read_eq.symm ▸ rfl⟩
  have hvault7 := mode0_bundle_vault b7 nd7 rd rfl rfl rfl
    (by decide : (b7.acct 4).owner = b7.key 6) (by decide : (b7.acct 5).owner = b7.key 6)
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have hLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88v : ABI.accDataOffset.toNat = 88 := rfl
  have keyU (j : Fin 8) {u : SvmState}
      (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
        (legPtrAt (b.dataPtr 2) 0))) :
      readPubkey u (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := by
    have hall := (clockFrame.weaken fun _ hf => hf.elim).trans_same hu
    have hkSpan := witSlotHdrSpan b facts j (off := ABI.accKeyOffset) (w := 32) (by decide)
    have hdisj : ∀ x, inSpan (AccountView.keyPtr (b.slotPtr j.val)) 32 x →
        ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x := by
      intro x hx hwl
      exact op17Wall_disj_hdr S pf (k := j) (off := ABI.accKeyOffset) (w := 32) (by decide) hx hwl
    have hr := hall.readPubkey_outside hkSpan (off := 0) (by decide)
      (fun x hx => hdisj x (by rwa [u64_add_0] at hx))
    rw [u64_add_0] at hr
    exact hr.trans (key j)
  have ownU (j : Fin 8) {u : SvmState}
      (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
        (legPtrAt (b.dataPtr 2) 0))) :
      readPubkey u (AccountView.ownerPtr (b.slotPtr j.val)) = (b.acct j).owner := by
    have hall := (clockFrame.weaken fun _ hf => hf.elim).trans_same hu
    have hoSpan := witSlotHdrSpan b facts j (off := ABI.accOwnerOffset) (w := 32) (by decide)
    have hdisj : ∀ x, inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x →
        ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x := by
      intro x hx hwl
      exact op17Wall_disj_hdr S pf (k := j) (off := ABI.accOwnerOffset) (w := 32) (by decide) hx hwl
    have hr := hall.readPubkey_outside hoSpan (off := 0) (by decide)
      (fun x hx => hdisj x (by rwa [u64_add_0] at hx))
    rw [u64_add_0] at hr
    exact hr.trans (facts j).owner
  have lenU (j : Fin 8) {u : SvmState}
      (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
        (legPtrAt (b.dataPtr 2) 0))) :
      u.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size := by
    have hall := (clockFrame.weaken fun _ hf => hf.elim).trans_same hu
    have hlSpan := witSlotHdrSpan b facts j (off := ABI.accDataLenOffset) (w := 8) (by decide)
    have hdisj : ∀ x, inSpan (b.slotPtr j.val + ABI.accDataLenOffset) 8 x →
        ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x := by
      intro x hx hwl
      exact op17Wall_disj_hdr S pf (k := j) (off := ABI.accDataLenOffset) (w := 8) (by decide) hx hwl
    have hr := hall.readU64_outside hlSpan (off := 0) (by decide)
      (fun x hx => hdisj x (by rwa [u64_add_0] at hx))
    rw [u64_add_0] at hr
    exact hr.trans (facts j).dataLen
  have pidU {u : SvmState}
      (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
        (legPtrAt (b.dataPtr 2) 0))) :
      readPubkey u b.progIdPtr = witPid := by
    have hall := (clockFrame.weaken fun _ hf => hf.elim).trans_same hu
    have hpSpan : SpanValid b.progIdPtr 32 := by
      have hdp := b.disj_progId (nd 0)
      have hds := (b.disj_stack (nd 0)).1
      have h88 : 88 + (b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat ≥ 88 := by omega
      exact ⟨by omega, hdp.2⟩
    have hr := hall.readPubkey_outside hpSpan (off := 0) (by decide)
      (fun x hx => op17Wall_disj_progId S pf (by rwa [u64_add_0] at hx))
    rw [u64_add_0] at hr
    exact hr.trans b.lift_progId
  have hRange8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hcoh : PortfolioMarginCoherent clk (b.dataPtr 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold PflMmExactRead legSumRead sumLockedMm Specs.legSum
      rw [ctx.rh, hRange8]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
        legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
        legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
        legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
      decide
    · unfold sumCachedMm Specs.legSum
      rw [ctx.rh, hRange8]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
        legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
        legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
        legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
      decide
    · unfold sumCachedIm Specs.legSum
      rw [ctx.rh, hRange8]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
        legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
        legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
        legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
      decide
    · intro j hj
      dsimp only
      intro hdisj
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso
        rw [leg0Eq] at hdisj
        exact (by decide : ¬ (witL0Val.active = 0 ∨ witL0Val.side = SIDE_FLAT ∨
          witL0Val.rawBasis = 0)) hdisj
      · exfalso
        rw [leg1Eq] at hdisj
        exact (by decide : ¬ (witL1Val.active = 0 ∨ witL1Val.side = SIDE_FLAT ∨
          witL1Val.rawBasis = 0)) hdisj
      all_goals
        rw [legZ _ (by decide) (by decide)]
        decide
  have hbreach : portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) := by
    unfold portfolioEquityNat portfolioMmNat sumPosPnl Specs.legSum
    rw [ctx.rh, hRange8]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
      legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
      legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
      legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
    decide
  have hcnt : activeLegCount clk (b.dataPtr 2) = 2 := by
    unfold activeLegCount
    rw [hRange8]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, leg0Eq, leg1Eq,
      legZ (UInt64.ofNat 2) (by decide) (by decide), legZ (UInt64.ofNat 3) (by decide) (by decide),
      legZ (UInt64.ofNat 4) (by decide) (by decide), legZ (UInt64.ofNat 5) (by decide) (by decide),
      legZ (UInt64.ofNat 6) (by decide) (by decide), legZ (UInt64.ofNat 7) (by decide) (by decide)]
    decide
  have hsib : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      let lj := Leg.read clk (legPtrAt (b.dataPtr 2) j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      SiblingMarketAt (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.slotPtr 1)
        b.progIdPtr witSlot (b.slotPtr 7) (if (8 : UInt64) > 7 then (8 : UInt64) - 7 else 0) 0 j clk := by
    intro j hj hne lj hact hside
    by_cases h0 : j = 0
    · exact absurd h0 hne
    by_cases h1 : j = 1
    · subst h1
      have hnz7 : b.slotPtr 7 ≠ 0 := by
        have hs0 : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
        exact fun e => by
          rw [e] at above7
          omega
      have hkEq1 : readPubkey clk (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) = witM1Key :=
        congrArg Leg.market leg1Eq
      have hkM0 : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = witM0Key :=
        keyU 1 (MemStackOr.refl clk _)
      have hkM1 : readPubkey clk (AccountView.keyPtr (b.slotPtr 7)) = witM1Key :=
        keyU 7 (MemStackOr.refl clk _)
      have hFind1 : findMktInTrailLoop (b.slotPtr 7) (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) 1 clk =
          .ok (b.slotPtr 7) clk := by
        unfold findMktInTrailLoop
        simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
        have hm7 : clk.mem (b.slotPtr 7) = ABI.nonDupMarker :=
          (clockFrame (b.slotPtr 7) (not_or_intro (Nat.not_lt.mpr above7) (fun hf => hf))).trans
            (facts 7).marker
        have hraw : rawLoadU8 (b.slotPtr 7) clk = .ok ABI.nonDupMarker clk :=
          congrArg (fun x => SvmStep.ok x clk) hm7
        refine bind_step hraw ?_
        simp only [beq_self_eq_true, ↓reduceIte]
        exact bind_step (fwd_pubkeyEq_true _ _ clk (hkM1.trans hkEq1.symm)).run rfl
      have hNc7 : AccountView.nextCursor (b.slotPtr 7) clk = .ok (b.slotPtr 8) clk :=
        nextCursor_congr clockFrame above7 (by
          have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          omega) (fun _ _ hf => hf) ((nextCursor_chain_ok b).1 7 (by decide))
      have hSafe1 : TrailCursorsSafe clk
          (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))
          (b.slotPtr 7) 1 := by
        refine ⟨above7, by
          have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          omega, fun x hx hwl => op17Wall_disj_hdr S pf (k := 7) (off := 0) (w := 88) (by decide)
            (by
              rw [u64_add_0]
              exact hx) hwl, b.slotPtr 8, hNc7, trivial⟩
      have hDisj7 : ∀ x, (inSpan (AccountView.dataPtr (b.slotPtr 7)) Market.size x ∨
          inSpan (AccountView.keyPtr (b.slotPtr 7)) 32 x ∨
          inSpan (AccountView.ownerPtr (b.slotPtr 7)) 32 x ∨
          inSpan (b.slotPtr 7 + ABI.accDataLenOffset) 8 x) →
          ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x := by
        intro x hx hwl
        rcases hx with hd7 | hk7 | ho7 | hl7
        · exact op17Wall_disj_data S pf (k := 7) (by decide) ms1 hd7 hwl
        · exact op17Wall_disj_hdr S pf (k := 7) (off := ABI.accKeyOffset) (w := 32) (by decide) hk7 hwl
        · exact op17Wall_disj_hdr S pf (k := 7) (off := ABI.accOwnerOffset) (w := 32) (by decide) ho7 hwl
        · exact op17Wall_disj_hdr S pf (k := 7) (off := ABI.accDataLenOffset) (w := 8) (by decide) hl7 hwl
      have hKeyV7 : SpanValid (AccountView.keyPtr (b.slotPtr 7)) 32 :=
        witSlotHdrSpan b facts 7 (off := ABI.accKeyOffset) (w := 32) (by decide)
      have hOwnV7 : SpanValid (AccountView.ownerPtr (b.slotPtr 7)) 32 :=
        witSlotHdrSpan b facts 7 (off := ABI.accOwnerOffset) (w := 32) (by decide)
      have hLenV7 : SpanValid (b.slotPtr 7 + ABI.accDataLenOffset) 8 :=
        witSlotHdrSpan b facts 7 (off := ABI.accDataLenOffset) (w := 8) (by decide)
      have hFits1 : SyncFits witL1Val (witMVal 2) witHVal := by
        unfold SyncFits effNat newMarginNat marginAdlFloorNat
        decide
      have hMm1Wit : witL1Val.cachedMm.toNat = newMarginNat witL1Val (witMVal 2) (witMVal 2).mmBps := by
        unfold newMarginNat effNat marginAdlFloorNat
        decide
      have hIm1 : (Leg.read clk (legPtrAt (b.dataPtr 2) 1)).cachedIm.toNat =
          newMarginNat (Leg.read clk (legPtrAt (b.dataPtr 2) 1))
            (Market.read clk (b.dataPtr 7)) (Market.read clk (b.dataPtr 7)).imBps := by
        rw [leg1Eq, mkt1Clk]
        unfold newMarginNat effNat marginAdlFloorNat
        decide
      have hLen7 : clk.readU64 (b.slotPtr 7 + ABI.accDataLenOffset) = Market.size := by
        have hl := lenU 7 (MemStackOr.refl clk _)
        have hSz : witM1Acct.data.size = 464 := witMkt_size 2
        rw [am1, hSz] at hl
        exact hl.trans rfl
      have hEntry1 : witL1Val.entryK = TypedGeneralLiveness.kSideOf witL1Val (witMVal 2) := by
        unfold TypedGeneralLiveness.kSideOf
        decide
      have hFacts1 : LiveMarketFacts (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 1)
          (b.slotPtr 7) b.progIdPtr witSlot clk := by
        have hc1 : Ctx clk clk (b.dataPtr 0) (b.dataPtr 7) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 1)
            witDVal (witMVal 2) witHVal witL1Val :=
          ⟨ctx.rd, mkt1Clk, ctx.rh, leg1Eq, MemStackOr.refl _ _⟩
        exact liveFacts hc1 (pf.leg (by decide)).vl
          ((ownU 7 (MemStackOr.refl clk _)).trans (pidU (MemStackOr.refl clk _)).symm)
          hLen7 (by decide) (by decide) (by decide) (by decide)
          hEntry1 (by decide) (by decide) hMm1Wit hFits1
      refine ⟨b.slotPtr 7, hnz7, Or.inr ⟨fun e => ?_, fun e => ?_, by decide, hFind1, hSafe1, hDisj7⟩,
        spM1, hKeyV7, hOwnV7, hLenV7, ?_, hFacts1, hIm1⟩
      · have hek := congrArg (fun p => readPubkey clk (AccountView.keyPtr p)) e
        rw [hkM1, hkM0] at hek
        exact (by decide : witM1Key ≠ witM0Key) hek
      · rw [hkM0, hkEq1] at e
        exact (by decide : witM0Key ≠ witM1Key) e
      · rw [leg1Eq]
        decide
    · exfalso
      have hj2 : 2 ≤ j.toNat := by
        have hjn0 : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
        have hjn1 : j.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
        omega
      dsimp only [lj] at hact
      rw [legZ j hj hj2] at hact
      exact hact rfl
  have hNum : b.sPre.readU64 ACC_MEM_LO = 8 := (b.validInput.numAccsEq).trans rfl
  have hOp : b.sPre.readU8 (ixSlice b).ptr = 12 := by
    have hb0 := readIxByte b 0 (by decide)
    have hr0 : byteArrayRead liqMode0Ix 0 = 12 := rfl
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hr0] at hb0
    exact hb0
  have hStatus : Market.get_status (b.dataPtr 1) b.sPre = .ok STATUS_ACTIVE b.sPre :=
    market_get_status_of_read rm
  let hCond : MultiLegMode0Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0
    mkt := b.slotPtr 1
    victim := b.slotPtr 2
    liqTok := b.slotPtr 3
    mint := b.slotPtr 4
    vault := b.slotPtr 5
    tokProg := b.slotPtr 6
    ix := ixSlice b
    pid := b.progIdPtr
    sIn := clk
    nAcc := 8
    trailStart := b.slotPtr 7
    D := witDVal
    M := witMVal 1
    H := witHVal
    L := witL0Val
    i := 0
    slot := witSlot
    unpack := bind_step (fwd_unpack7 b7 PErr.aliasedAccounts (by decide) (fun j _ => nd7 j)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre) hNum
    mode := by
      unfold loadOptU8
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := by
      unfold loadOptU64
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := hchecks7
    marketDex := (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans ((by decide : (witMVal 1).dex = witDexKey).trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans ((by decide : witHVal.dex = witDexKey).trans (key 0).symm), rfl⟩
    vaultMint := hvault7
    distinct := (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (by decide : (3 : Fin 8) ≠ 5) (nd 3) (nd 5)
        ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := hStatus
    clock := clock
    oracle := by
      unfold checkOracleFresh
      refine bind_step (fieldRun Market.lastOracleSlot ctx.rm)
        (bind_step (fieldRun Market.maxStaleness ctx.rm) (guard ?_))
      decide
    scan := find_leg_from_slots (by decide : (0 : UInt64).toNat < 8) legs
      (fun j hj => absurd hj (Nat.not_lt_zero j))
      ⟨by
        simp only [show (0 : UInt64).toNat = 0 from rfl, witL0_read_eq]
        decide, by
        simp only [show (0 : UInt64).toNat = 0 from rfl, witL0_read_eq]
        decide⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market ctx.rl).trans ((by decide : witL0Val.market = witM0Key).trans
        (keyU 1 (MemStackOr.refl clk _)).symm), rfl⟩
    frame := pf
    idx := by decide
    reads := ctx
    room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    trailRun := fun u hu => by
      have hEqSetup : (if (if (8 : UInt64) > 7 then (8 : UInt64) - 7 else 0) > 0
          then AccountView.nextCursor (b.slotPtr 6) else pure 0) =
          AccountView.nextCursor (b.slotPtr 6) := rfl
      rw [hEqSetup]
      exact nextCursor_congr ((clockFrame.weaken fun _ hf => hf.elim).trans_same hu) above6 (by
        have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega) (fun x hx => op17Wall_disj_hdr S pf (k := 6) (off := 0) (w := 88) (by decide)
          (by
            rw [u64_add_0]
            exact hx)) ((nextCursor_chain_ok b).1 6 (by decide))
    pubkeys := fun u hu => by
      have hLenEq1 : u.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
        have hr1 := lenU 1 hu
        rw [am] at hr1
        have hSz : witM0Acct.data.size = 464 := witMkt_size 1
        have hM : Market.size = UInt64.ofNat 464 := rfl
        rw [hSz] at hr1
        exact hr1.trans hM.symm
      exact ⟨(ownU 1 hu).trans (pidU hu).symm, hLenEq1, (keyU 1 hu).trans rfl⟩
    nonzero := by
      have ha : STACK_MEM_HI.toNat ≤ (b.slotPtr 1).toNat := (facts 1).above
      have hs0 : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
      exact fun e => by
        rw [e] at ha
        omega
    mktHdr := fun x hx hwl => by
      rcases hx with hk1 | ho1 | hl1 | hp
      · exact op17Wall_disj_hdr S pf (k := 1) (off := ABI.accKeyOffset) (w := 32) (by decide) hk1 hwl
      · exact op17Wall_disj_hdr S pf (k := 1) (off := ABI.accOwnerOffset) (w := 32) (by decide) ho1 hwl
      · exact op17Wall_disj_hdr S pf (k := 1) (off := ABI.accDataLenOffset) (w := 8) (by decide) hl1 hwl
      · exact op17Wall_disj_progId S pf hp hwl
    mktHdrValid := ⟨witSlotHdrSpan b facts 1 (off := ABI.accKeyOffset) (w := 32) (by decide),
      witSlotHdrSpan b facts 1 (off := ABI.accOwnerOffset) (w := 32) (by decide),
      witSlotHdrSpan b facts 1 (off := ABI.accDataLenOffset) (w := 8) (by decide),
      ⟨by
        have ha := (facts 0).above
        have hds := (b.disj_stack (nd 0)).1
        have hdp := b.disj_progId (nd 0)
        omega, (b.disj_progId (nd 0)).2⟩⟩
    activeMarket := rfl
    magic := rfl
    fresh := by decide
    activeLeg := by decide
    openLeg := Or.inl rfl
    risk := by decide
    liveOi := by decide
    coherent := hcoh
    equityBreach := hbreach
    sibCovered := fun j hj hne => by
      change (Leg.read clk (legPtrAt (b.dataPtr 2) j)).cachedMm.toNat ≤
        (Leg.read clk (legPtrAt (b.dataPtr 2) j)).lockedMm.toNat +
          (Leg.read clk (legPtrAt (b.dataPtr 2) j)).posPnl.toNat
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [leg1Eq]
        decide
      all_goals
        rw [legZ _ (by decide) (by decide)]
        decide
    loss := by
      unfold TypedGeneralLiveness.kSideOf
      decide
    lossCoversMm := by
      unfold legLossNat TypedGeneralLiveness.kSideOf
      decide
    fits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat
      decide
    totPnl := by decide
    capDex := by decide
    bufDex := by decide
    insMktFit := by decide
    insDexFit := by decide
    realMktFit := by decide
    resDexFit := by decide
    feeLe := by decide
    rawFits := by decide
    balOi := rfl
    oiLongLe := by decide
    oiShortLe := by decide
    count := by decide
    mm := by decide
    im := by decide
    siblings := hsib
    parse := parseIxOnly_ok b
    ixLen := by
      rw [S.ixLen]
      decide
    opcode := hOp }
  obtain ⟨sPost, hHandler, hDisp, hPost⟩ := multiLeg_mode0_constructive hCond
  have hCntPost : activeLegCount sPost (b.dataPtr 2) = 1 := by
    have hc : activeLegCount sPost (b.dataPtr 2) + 1 = activeLegCount clk (b.dataPtr 2) := hPost.2.2.1
    omega
  have hMmDrop : (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
      (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat := by
    rw [ctx.rh]
    exact hPost.2.2.2.2.2.2.1
  have hRawDrop : (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
      (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat := by
    rw [ctx.rl]
    exact hPost.2.2.2.2.2.2.2.2.1
  exact ⟨⟨hCond⟩, clk, sPost, clock, hcnt, hcoh, hbreach, hHandler, hDisp, hCntPost,
    hMmDrop, hRawDrop, hPost.2.2.2.2.2.2.2.2.2⟩

end TwoLegWitness

end Percolator.Verify.TypedLiqMultiLegExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMultiLegExists."
