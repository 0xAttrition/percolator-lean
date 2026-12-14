import Percolator.Verify.TypedPortfolioSumsT2
import Percolator.Verify.TypedOpenOwnerScopedNi

namespace Percolator.Verify.TypedOpenEquityKernels
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedKernelInvPfl

/-- Sum of `posPnl` across all 8 leg slots in an SVM state. -/
def sumPosPnl (s : SvmState) (p : Ptr) : Nat := Specs.legSum Leg.posPnl s p

/-- Sum of `posPnl` across all 8 leg slots of a committed portfolio account. -/
def sumLegPosPnl (a : ChainAcct) : Nat :=
  ((List.range 8).map fun j => (legOf a j).posPnl.toNat).sum

/-- Total portfolio equity: `capital + totalLockedMm + sumPosPnl`. -/
def portfolioEquityState (s : SvmState) (p : Ptr) : Nat :=
  (PortfolioHeader.read s p).capital.toNat +
    (PortfolioHeader.read s p).totalLockedMm.toNat + sumPosPnl s p

/-- Single-leg equity: `capital + leg.lockedMm + leg.posPnl`. -/
def legEquityState (s : SvmState) (p : Ptr) (i : UInt64) : Nat :=
  (PortfolioHeader.read s p).capital.toNat +
    (Leg.read s (legPtrAt p i)).lockedMm.toNat + (Leg.read s (legPtrAt p i)).posPnl.toNat

/-- Total portfolio equity on a committed account. -/
def portfolioEquity (a : ChainAcct) : Nat :=
  (pflOf a).capital.toNat + (pflOf a).totalLockedMm.toNat + sumLegPosPnl a

/-- Single-leg equity on a committed account. -/
def legEquity (a : ChainAcct) (j : Nat) : Nat :=
  (pflOf a).capital.toNat + (legOf a j).lockedMm.toNat + (legOf a j).posPnl.toNat

/-- Market OI, rawBasis, ADL, k-indices, and mark price equality. -/
def MktTradeFieldsEq (m1 m2 : Market) : Prop :=
  m1.oiLong = m2.oiLong ∧ m1.oiShort = m2.oiShort ∧
  m1.rawBasisLong = m2.rawBasisLong ∧ m1.rawBasisShort = m2.rawBasisShort ∧
  m1.adlLong = m2.adlLong ∧ m1.adlShort = m2.adlShort ∧
  m1.kLong = m2.kLong ∧ m1.kShort = m2.kShort ∧
  m1.markPrice = m2.markPrice

theorem MktTradeFieldsEq.refl (m : Market) : MktTradeFieldsEq m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem MktTradeFieldsEq.trans {a b c : Market}
    (h1 : MktTradeFieldsEq a b) (h2 : MktTradeFieldsEq b c) : MktTradeFieldsEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
    h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2⟩

/-- Exact ceiling mark-to-market loss of leg `L` against market `M` (0 if flat or not losing). -/
def markLossNat (M : Market) (L : Leg) : Nat :=
  let kSide := if L.side = SIDE_LONG then M.kLong else M.kShort
  if L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨ ¬ kSide < L.entryK then 0
  else
    let num := L.rawBasis.toNat * (L.entryK.toNat - kSide.toNat)
    let den := (POS_SCALE * K_SCALE).toNat
    min ((num + den - 1) / den) (2 ^ 64 - 1)

/-- Mark-to-market settlement value rule for `capital + lockedMm + posPnl` at real market `M`. -/
def MarkSettleEquityRule (M : Market) (L : Leg) (shortfall : UInt64)
    (eqBefore eqAfter : Nat) : Prop :=
  let kSide := if L.side = SIDE_LONG then M.kLong else M.kShort
  if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then eqAfter = eqBefore
  else if L.entryK < kSide then
    ∃ gain : Nat, eqAfter = eqBefore + gain ∧
      gain ≤ L.rawBasis.toNat * (kSide.toNat - L.entryK.toNat) / (POS_SCALE * K_SCALE).toNat
  else if kSide < L.entryK then
    let num := L.rawBasis.toNat * (L.entryK.toNat - kSide.toNat)
    let den := (POS_SCALE * K_SCALE).toNat
    let loss := min ((num + den - 1) / den) (2 ^ 64 - 1)
    shortfall.toNat ≤ loss ∧ eqAfter + (loss - shortfall.toNat) = eqBefore
  else eqAfter = eqBefore

theorem sumLegPosPnl_eq_sumPosPnl {a : ChainAcct} {s : SvmState} {p : Ptr}
    (legs : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    sumLegPosPnl a = sumPosPnl s p := by
  unfold sumLegPosPnl sumPosPnl Specs.legSum
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    congrArg (fun l => l.posPnl.toNat) (legs j (List.mem_range.mp hj)))

theorem portfolioEquity_of_read {a : ChainAcct} {s : SvmState} {p : Ptr}
    (hdr : pflOf a = PortfolioHeader.read s p)
    (legs : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    portfolioEquity a = portfolioEquityState s p := by
  simp only [portfolioEquity, portfolioEquityState, hdr, sumLegPosPnl_eq_sumPosPnl legs]

theorem sumPosPnl_update {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s t d m p (legPtrAt p i) D M H L) :
    sumPosPnl t p + (Leg.read s (legPtrAt p i)).posPnl.toNat =
      sumPosPnl s p + L.posPnl.toNat := by
  have u := legSum_upd Leg.posPnl pf hi c
  rw [c.rl] at u
  exact u

theorem sumPosPnl_of_ctx_same_pnl {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s t d m p (legPtrAt p i) D M H L)
    (same : L.posPnl = (Leg.read s (legPtrAt p i)).posPnl) :
    sumPosPnl t p = sumPosPnl s p := by
  have u := sumPosPnl_update pf hi c
  rw [same] at u
  omega

theorem sumPosPnl_eq_of_legs {s t : SvmState} {p : Ptr}
    (eq : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl) :
    sumPosPnl t p = sumPosPnl s p := by
  unfold sumPosPnl Specs.legSum
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hlt : j < 8 := List.mem_range.mp hj
  have hto : (UInt64.ofNat j).toNat < 8 := Nat.lt_of_le_of_lt (Nat.mod_le j _) hlt
  exact congrArg UInt64.toNat (eq (UInt64.ofNat j) hto)

theorem syncLegMargins_equity {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (run : syncLegMargins m p i curSlot s = .ok () t) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    legEquityState t p i = legEquityState s p i ∧
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (Leg.read t (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl ∧
    (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
    (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis ∧
    (Leg.read t (legPtrAt p i)).entryK = (Leg.read s (legPtrAt p i)).entryK ∧
    Market.read t m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨_, _, _, _, c, lock, _⟩ := syncLegMargins_spec pf hi curSlot s t rfl rfl rfl rfl room run
  have pnlSum := sumPosPnl_of_ctx_same_pnl pf hi c rfl
  have lockEq : (PortfolioHeader.read t p).capital.toNat + (Leg.read t (legPtrAt p i)).lockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat := by
    rw [c.rh, c.rl]
    dsimp only
    have h1 := lock.1
    have h2 := lock.2
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, c.rm, fun j hj ne => Ctx.other_leg pf hi hj ne.symm c⟩
  · unfold portfolioEquityState
    rw [c.rh, pnlSum]
    have h1 := lock.1
    dsimp only at h1 ⊢
    omega
  · unfold legEquityState
    rw [c.rl] at lockEq ⊢
    dsimp only at lockEq ⊢
    omega
  · rw [c.rh]
    exact lock.1
  · rw [c.rl]
  · rw [c.rl]
  · rw [c.rl]
  · rw [c.rl]

theorem freeLegIfEmpty_equity {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (run : freeLegIfEmpty p i s = .ok () t) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    legEquityState t p i = legEquityState s p i ∧
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    Market.read t m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨_, hClear, hKeep, hOther, hH, _, hM⟩ := freeLegIfEmpty_spec pf i hi s t run
  by_cases cond : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0
  · have hZero := hClear cond
    have pnlEq : (Leg.read t (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl := by
      rw [hZero, cond.2.2.2.1]
      rfl
    have lockEq : (Leg.read t (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm := by
      rw [hZero, cond.2.2.2.2]
      rfl
    have pnlSum := sumPosPnl_eq_of_legs (p := p) fun j hj => by
      by_cases hji : j = i
      · exact hji ▸ pnlEq
      · exact congrArg Leg.posPnl (hOther j hj hji)
    exact ⟨by simp [portfolioEquityState, hH, pnlSum],
      by simp [legEquityState, hH, pnlEq, lockEq], hH, hM, hOther⟩
  · have same := hKeep cond
    subst same
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem creditLegRaw_equity_and_fields {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {side : UInt8} {rawAdd curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : creditLegRaw m p i side rawAdd curSlot s = .ok () t) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    legEquityState t p i = legEquityState s p i ∧
    (Leg.read t (legPtrAt p i)).rawBasis.toNat =
      (Leg.read s (legPtrAt p i)).rawBasis.toNat + rawAdd.toNat ∧
    ((Leg.read s (legPtrAt p i)).side = SIDE_FLAT →
      (Leg.read t (legPtrAt p i)).side = side ∧
      (Leg.read t (legPtrAt p i)).entryK =
        (if side = SIDE_LONG then (Market.read s m).kLong else (Market.read s m).kShort)) ∧
    ((Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT →
      (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
      (Leg.read t (legPtrAt p i)).entryK = (Leg.read s (legPtrAt p i)).entryK) ∧
    MktTradeFieldsEq (Market.read t m) (Market.read s m) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold creditLegRaw at h
  ctx_peel h
  by_cases hFlat : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT
  · simp only [hFlat, beq_self_eq_true, ↓reduceIte] at h
    setL Leg.read_after_set_side
    have hSp1 := storeU8_sp hk
    have hKVal : ∀ {u : SvmState}, Market.read u m = Market.read s m →
        u.readU64 (m + if (side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
        if side = SIDE_LONG then (Market.read s m).kLong else (Market.read s m).kShort := by
      intro u rm
      by_cases hl : side = SIDE_LONG
      · simp only [hl, beq_self_eq_true, ↓reduceIte]
        exact congrArg Market.kLong rm
      · simp only [hl, beq_iff_eq, ↓reduceIte]
        exact congrArg Market.kShort rm
    have hK := hKVal c.rm
    ctx_peel h
    obtain ⟨eqP, eqL, _, _, hSide, hRaw, hEk, hMkt, hOth⟩ :=
      syncLegMargins_equity pf hi (StackRoom.of_sp_eq room (by
        simp only [Leg.add_rawBasis, Leg.set_entryK, Market.add_activeLegs] at *
        grind only [→ storeU64_sp, → addU64AtErr_sp])) h
    have pnlEq := sumPosPnl_of_ctx_same_pnl pf hi c rfl
    have hAdd : ((Leg.read s (legPtrAt p i)).rawBasis + rawAdd).toNat =
        (Leg.read s (legPtrAt p i)).rawBasis.toNat + rawAdd.toNat := MathAuto.toNat_add_eq (by assumption)
    refine ⟨?_, ?_, ?_, fun _ => ⟨by rw [hSide, c.rl], ?_⟩, fun hne => (hne hFlat).elim,
      ?_, fun j hj ne => (hOth j hj ne).trans (Ctx.other_leg pf hi hj ne.symm c)⟩
    · rw [eqP]
      simp only [portfolioEquityState, c.rh, pnlEq]
    · rw [eqL]
      simp only [legEquityState, c.rh, c.rl]
    · rw [hRaw, c.rl]
      exact hAdd
    · rw [hEk, c.rl]
      exact hK
    · rw [hMkt, c.rm]
      exact MktTradeFieldsEq.refl _
  · have hNotFlat : ((Leg.read s (legPtrAt p i)).side == SIDE_FLAT) = false := beq_false_of_ne hFlat
    simp only [hNotFlat, Bool.false_eq_true, ↓reduceIte] at h
    ctx_peel h
    obtain ⟨eqP, eqL, _, _, hSide, hRaw, hEk, hMkt, hOth⟩ :=
      syncLegMargins_equity pf hi (StackRoom.of_sp_eq room (by
        simp only [Leg.add_rawBasis] at *
        grind only [→ addU64AtErr_sp])) h
    have pnlEq := sumPosPnl_of_ctx_same_pnl pf hi c rfl
    have hAdd : ((Leg.read s (legPtrAt p i)).rawBasis + rawAdd).toNat =
        (Leg.read s (legPtrAt p i)).rawBasis.toNat + rawAdd.toNat := MathAuto.toNat_add_eq (by assumption)
    refine ⟨?_, ?_, ?_, fun hEq => (hFlat hEq).elim, fun _ => ⟨by rw [hSide, c.rl], by rw [hEk, c.rl]⟩,
      ?_, fun j hj ne => (hOth j hj ne).trans (Ctx.other_leg pf hi hj ne.symm c)⟩
    · rw [eqP]
      simp only [portfolioEquityState, c.rh, pnlEq]
    · rw [eqL]
      simp only [legEquityState, c.rh, c.rl]
    · rw [hRaw, c.rl]
      exact hAdd
    · rw [hMkt, c.rm]
      exact MktTradeFieldsEq.refl _

theorem debitLegRaw_equity {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {rawSub curSlot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : debitLegRaw m p i rawSub curSlot s = .ok () t) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    legEquityState t p i = legEquityState s p i ∧
    (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis - rawSub ∧
    MktTradeFieldsEq (Market.read t m) (Market.read s m) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold debitLegRaw at h
  ctx_peel h
  split at h
  all_goals
    ctx_peel h
    obtain ⟨eqP, eqL, _, _, _, hRaw, _, hMkt, hOth⟩ :=
      syncLegMargins_equity pf hi (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
        grind only [→ storeU8_sp, → storeU64_sp, → subU64At_sp])) h
    have pnlEq := sumPosPnl_of_ctx_same_pnl pf hi c rfl
    refine ⟨?_, ?_, ?_, ?_, fun j hj ne => (hOth j hj ne).trans (Ctx.other_leg pf hi hj ne.symm c)⟩
    · rw [eqP]
      simp only [portfolioEquityState, c.rh, pnlEq]
    · rw [eqL]
      simp only [legEquityState, c.rh, c.rl]
    · rw [hRaw, c.rl]
    · rw [hMkt, c.rm]
      exact MktTradeFieldsEq.refl _

#print axioms syncLegMargins_equity
#print axioms freeLegIfEmpty_equity
#print axioms creditLegRaw_equity_and_fields
#print axioms debitLegRaw_equity
end Percolator.Verify.TypedOpenEquityKernels

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenEquityKernels."
