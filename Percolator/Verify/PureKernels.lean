/-
  Percolator.Verify.PureKernels
  Typed DSL Wave 3-Prep: Pure-Record Core DeFi Model & Conservation/Solvency Theorems.

  Standalone pure Lean 4 record model of Percolator Core's accounting & risk kernels
  (`Dex`, `Market`, `Portfolio`, `Leg`) with ZERO raw memory, pointer, or byte-array
  dependencies. Proves 5-bucket conservation, market P&L solvency, bounded insurance
  fronting, per-leg `lockedMm` firewall isolation, portfolio margin-total exactness,
  and pro-rata resolution solvency in pure `Nat`/`UInt64` math.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 custom `axiom`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings.
-/
import Percolator.Layout

namespace Percolator.Verify.PureKernels

open Percolator

/-! ===========================================================================
    SECTION 1: PURE CORE RECORDS (MATCHING `Percolator.Layout` FIELD-FOR-FIELD)
    =========================================================================== -/

/-- Pure accounting record for `Dex` (`DexOff`). -/
structure PureDex where
  version         : UInt8 := 2
  vaultBump       : UInt8 := 0
  decimals        : UInt8 := 6
  allowFreeze     : UInt8 := 0
  nextMarketId    : UInt64 := 0
  nextPortfolioId : UInt64 := 0
  vaultBalance    : UInt64 := 0
  totalCapital    : UInt64 := 0
  totalInsurance  : UInt64 := 0
  totalResidual   : UInt64 := 0
  totalRewards    : UInt64 := 0
  totalBuffer     : UInt64 := 0
  deriving Repr, DecidableEq

/-- Pure accounting & risk record for `Market` (`MktOff`). -/
structure PureMarket where
  status             : UInt8 := STATUS_ACTIVE
  maxFrontBps        : UInt16 := 0
  marketId           : UInt64 := 0
  markPrice          : UInt64 := 0
  lastOracleSlot     : UInt64 := 0
  windDownSlot       : UInt64 := 0
  exitWindow         : UInt64 := 0
  maxStaleness       : UInt64 := 0
  imBps              : UInt64 := 0
  mmBps              : UInt64 := 0
  liqFeeBps          : UInt64 := 0
  tradeFeeBps        : UInt64 := 0
  maxMoveBps         : UInt64 := 0
  maxOi              : UInt64 := 0
  realizedPool       : UInt64 := 0
  insurance          : UInt64 := 0
  totalPosPnl        : UInt64 := 0
  oiLong             : UInt64 := 0
  oiShort            : UInt64 := 0
  rawBasisLong       : UInt64 := 0
  rawBasisShort      : UInt64 := 0
  adlLong            : UInt64 := ADL_ONE
  adlShort           : UInt64 := ADL_ONE
  kLong              : UInt64 := K_ZERO
  kShort             : UInt64 := K_ZERO
  resolvedNum        : UInt64 := 0
  resolvedDen        : UInt64 := 0
  activeLegs         : UInt64 := 0
  minMm              : UInt64 := 1
  rewardAccrued      : UInt64 := 0
  fundingCfg         : UInt64 := 0
  premiumEwma        : UInt64 := PREM_ZERO
  insFronted         : UInt64 := 0
  buffer             : UInt64 := 0
  cumFronted         : UInt64 := 0
  cumRepaid          : UInt64 := 0
  cumBadDebtPaid     : UInt64 := 0
  hasInsAuth         : Bool := false
  hasRewardRecipient : Bool := false
  hasBufferAuth      : Bool := false
  deriving Repr, DecidableEq

/-- Pure header record for `Portfolio` (`PflOff`). -/
structure PurePflHdr where
  legCount      : UInt8 := 0
  portfolioId   : UInt64 := 0
  capital       : UInt64 := 0
  totalLockedMm : UInt64 := 0
  totalMm       : UInt64 := 0
  totalIm       : UInt64 := 0
  deriving Repr, DecidableEq

/-- Pure leg record for `Leg` (`LegOff`). -/
structure PureLeg where
  active          : UInt8 := 0
  side            : UInt8 := SIDE_FLAT
  bankruptMark    : UInt8 := 0
  postOracle      : UInt8 := 0
  marketId        : UInt64 := 0
  rawBasis        : UInt64 := 0
  entryK          : UInt64 := 0
  posPnl          : UInt64 := 0
  cachedMm        : UInt64 := 0
  cachedIm        : UInt64 := 0
  lastRefreshSlot : UInt64 := 0
  lockedMm        : UInt64 := 0
  deriving Repr, DecidableEq

/-- Pure 8-leg cross-margin portfolio record (`PurePflHdr` + `Fin 8 → PureLeg`). -/
structure PurePortfolio where
  hdr  : PurePflHdr
  legs : Fin 8 → PureLeg

/-! ===========================================================================
    SECTION 2: PURE ARITHMETIC HELPERS & `sum8` ALGEBRA
    =========================================================================== -/

def D_PNL : Nat := POS_SCALE.toNat * K_SCALE.toNat

@[inline] def checkedAdd64 (a b : UInt64) : Option UInt64 :=
  let sum := a + b; if sum >= a then some sum else none

@[inline] def checkedSub64 (a b : UInt64) : Option UInt64 :=
  if a >= b then some (a - b) else none

def mulDiv64 (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none
  else let q := (a.toNat * b.toNat) / denom.toNat
       if q < 2 ^ 64 then some (UInt64.ofNat q) else none

def mulDiv64Ceil (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none
  else if a == 0 || b == 0 then some 0
  else let q := (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat
       if q < 2 ^ 64 then some (UInt64.ofNat q) else none

def mulDiv64Sat (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none
  else some (UInt64.ofNat (min (2 ^ 64 - 1) ((a.toNat * b.toNat) / denom.toNat)))

def mulDiv64CeilSat (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none
  else if a == 0 || b == 0 then some 0
  else some (UInt64.ofNat (min (2 ^ 64 - 1) ((a.toNat * b.toNat + denom.toNat - 1) / denom.toNat)))

theorem checkedAdd64_some {a b r : UInt64} (h : checkedAdd64 a b = some r) :
    a.toNat + b.toNat < 2 ^ 64 ∧ r.toNat = a.toNat + b.toNat := by
  unfold checkedAdd64 at h; by_cases hge : a + b >= a
  · simp only [hge, ↓reduceIte, Option.some.injEq] at h; subst h
    have hle := UInt64.le_iff_toNat_le.mp hge; rw [UInt64.toNat_add] at hle ⊢
    by_cases hov : a.toNat + b.toNat < 2 ^ 64
    · exact ⟨hov, Nat.mod_eq_of_lt hov⟩
    · have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt; have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
      have h2 : 2 ^ 64 ≤ a.toNat + b.toNat := by omega
      have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
      omega
  · simp [hge] at h

theorem checkedAdd64_eq {a b r : UInt64} (h : checkedAdd64 a b = some r) : r = a + b := by
  unfold checkedAdd64 at h; by_cases hge : a + b >= a <;> simp_all

theorem checkedSub64_some {a b r : UInt64} (h : checkedSub64 a b = some r) :
    b.toNat ≤ a.toNat ∧ r.toNat + b.toNat = a.toNat := by
  unfold checkedSub64 at h; by_cases hge : a >= b
  · simp only [hge, ↓reduceIte, Option.some.injEq] at h; subst h
    have hle := UInt64.le_iff_toNat_le.mp hge; exact ⟨hle, by rw [UInt64.toNat_sub_of_le a b hle]; omega⟩
  · simp [hge] at h

theorem checkedSub64_eq {a b r : UInt64} (h : checkedSub64 a b = some r) : r = a - b := by
  unfold checkedSub64 at h; by_cases hge : a >= b <;> simp_all

theorem mulDiv64_some {a b d r : UInt64} (h : mulDiv64 a b d = some r) :
    0 < d.toNat ∧ r.toNat = (a.toNat * b.toNat) / d.toNat ∧ r.toNat * d.toNat ≤ a.toNat * b.toNat := by
  unfold mulDiv64 at h; by_cases hd : d == 0
  · simp [hd] at h
  · have hdPos : 0 < d.toNat :=
      Nat.pos_of_ne_zero (fun h0 => hd (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [show (0 : UInt64).toNat = 0 from rfl]; exact h0))))
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : (a.toNat * b.toNat) / d.toNat < 2 ^ 64
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
      have hNat : (UInt64.ofNat ((a.toNat * b.toNat) / d.toNat)).toNat =
          (a.toNat * b.toNat) / d.toNat := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
      exact ⟨hdPos, hNat, by rw [hNat]; exact Nat.div_mul_le_self _ _⟩
    · simp [hlt] at h

private theorem u64_lt_iff_nat {a b : UInt64} : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
private theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le a b h
private theorem u64_zero_toNat : (0 : UInt64).toNat = 0 := rfl

private theorem u64_add_wrapping_repay {f r c rep : UInt64} (h : f + r = c) : (f - rep) + (r + rep) = c := by
  apply UInt64.toBitVec_inj.mp; have hbv := congrArg UInt64.toBitVec h
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, ← hbv]
  rw [BitVec.add_comm r.toBitVec rep.toBitVec, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem u64_add_wrapping_front {f r c d : UInt64} (h : f + r = c) : (f + d) + r = c + d := by
  apply UInt64.toBitVec_inj.mp; have hbv := congrArg UInt64.toBitVec h
  simp only [UInt64.toBitVec_add, ← hbv]
  rw [BitVec.add_assoc, BitVec.add_comm d.toBitVec r.toBitVec, ← BitVec.add_assoc]

private theorem opt_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {r : β} :
    (x >>= f) = some r ↔ ∃ a, x = some a ∧ f a = some r := Option.bind_eq_some_iff

def sum8 (f : Fin 8 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

private theorem fin8_cases (k : Fin 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  rcases k with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem sum8_ge_elem (f : Fin 8 → Nat) (k : Fin 8) : f k ≤ sum8 f := by
  rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold sum8 <;> omega

theorem sum8_update (f : Fin 8 → Nat) (k : Fin 8) (v : Nat) :
    sum8 (fun i => if i == k then v else f i) + f k = sum8 f + v := by
  rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold sum8 <;> simp <;> omega

private theorem sum8_update_leg (legs : Fin 8 → PureLeg) (slotIdx : Fin 8) (newLeg : PureLeg)
    (proj : PureLeg → Nat) (tot : Nat)
    (hTot : tot + proj (legs slotIdx) = sum8 (fun i => proj (legs i)) + proj newLeg) :
    tot = sum8 (fun i => proj (if i == slotIdx then newLeg else legs i)) := by
  have hU := sum8_update (fun i => proj (legs i)) slotIdx (proj newLeg)
  have hEq : (fun i => proj (if i == slotIdx then newLeg else legs i)) =
      (fun i => if i == slotIdx then proj newLeg else proj (legs i)) := by
    funext i; by_cases hi : (i == slotIdx) = true <;> simp [hi]
  rw [hEq]; omega

/-! ===========================================================================
    SECTION 3: CANONICAL PURE INVARIANTS
    =========================================================================== -/

def PureDex.bucketConserved (d : PureDex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat

def PureMarket.pnlSolvent (m : PureMarket) (unrealNet : Int := 0) : Prop :=
  (m.realizedPool.toNat : Int) * D_PNL + unrealNet ≥
    ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL

theorem PureMarket.pnlSolvent_iff_settled {m : PureMarket} :
    m.pnlSolvent ↔ m.totalPosPnl.toNat + m.insFronted.toNat ≤ m.realizedPool.toNat := by
  unfold PureMarket.pnlSolvent D_PNL
  have hD : 0 < POS_SCALE.toNat * K_SCALE.toNat := by decide
  constructor
  · intro h
    have h1 : ((m.totalPosPnl.toNat + m.insFronted.toNat : Nat) : Int) *
        ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) ≤
        (m.realizedPool.toNat : Int) * ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) := by
      rw [Int.natCast_add]; omega
    exact Nat.le_of_mul_le_mul_right (by exact_mod_cast h1) hD
  · intro h
    have h1 : ((m.totalPosPnl.toNat + m.insFronted.toNat : Nat) : Int) *
        ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) ≤
        (m.realizedPool.toNat : Int) * ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) := by
      exact_mod_cast Nat.mul_le_mul_right _ h
    rw [Int.natCast_add] at h1; omega

theorem PureMarket.pnlSolvent_implies_le_realized_plus_fronted {m : PureMarket}
    (h : m.pnlSolvent) : m.totalPosPnl.toNat ≤ m.realizedPool.toNat + m.insFronted.toNat := by
  have := PureMarket.pnlSolvent_iff_settled.mp h; omega

def PureMarket.potMutex (m : PureMarket) : Prop := m.realizedPool = 0 ∨ m.insFronted = 0

def PureMarket.maxFrontValid (m : PureMarket) : Prop :=
  m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧ (m.maxFrontBps = 0 → m.insFronted = 0)

def PureMarket.frontCounterInv (m : PureMarket) : Prop :=
  (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) → m.insFronted + m.cumRepaid = m.cumFronted

def PureMarket.frontNavBounded (m : PureMarket) : Prop :=
  m.maxFrontBps.toNat = BPS_DEN.toNat ∨
  m.insFronted.toNat * BPS_DEN.toNat ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat

def PureMarket.resolvedFair (m : PureMarket) : Prop :=
  m.status = STATUS_RESOLVED →
  m.resolvedNum.toNat = min m.realizedPool.toNat m.totalPosPnl.toNat ∧ m.resolvedDen = m.totalPosPnl

def PureMarket.resolvedSolvent (m : PureMarket) : Prop :=
  m.status = STATUS_RESOLVED →
  m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧ m.totalPosPnl.toNat ≤ m.resolvedDen.toNat ∧
  m.totalPosPnl.toNat * m.resolvedNum.toNat ≤ m.realizedPool.toNat * m.resolvedDen.toNat

def PurePortfolio.mmTotalsExact (p : PurePortfolio) : Prop :=
  p.hdr.totalLockedMm.toNat = sum8 (fun i => (p.legs i).lockedMm.toNat) ∧
  p.hdr.totalMm.toNat       = sum8 (fun i => (p.legs i).cachedMm.toNat) ∧
  p.hdr.totalIm.toNat       = sum8 (fun i => (p.legs i).cachedIm.toNat)

def PurePortfolio.totalCap (p : PurePortfolio) : Nat := p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat

/-! ===========================================================================
    SECTION 4: PURE ACCOUNTING & RISK KERNELS (EXACT `Program.lean` MIRROR)
    =========================================================================== -/

def pureComputeMarginReq (effQty markPrice bps : UInt64) : Option UInt64 :=
  if effQty == 0 then some 0
  else do let notional ← mulDiv64Ceil effQty markPrice POS_SCALE; mulDiv64Ceil notional bps BPS_DEN

def pureComputeMarginWithFloor (effQty markPrice bps floor : UInt64) : Option UInt64 :=
  if effQty == 0 then some 0
  else do let r ← pureComputeMarginReq effQty markPrice bps; pure (if r < floor then floor else r)

def pureLegEffectiveQty (m : PureMarket) (leg : PureLeg) : Option UInt64 :=
  if leg.side == SIDE_FLAT || leg.rawBasis == 0 then some 0
  else mulDiv64 leg.rawBasis (if leg.side == SIDE_LONG then m.adlLong else m.adlShort) ADL_ONE

def rebalanceLockedMm (hdr : PurePflHdr) (oldLock newMm : UInt64) : Option (UInt64 × UInt64 × UInt64) :=
  if oldLock > newMm then do
    let rel := oldLock - newMm; let tl ← checkedSub64 hdr.totalLockedMm rel
    let cap ← checkedAdd64 hdr.capital rel; pure (cap, tl, newMm)
  else if newMm > oldLock then
    let topUp := if newMm - oldLock < hdr.capital then newMm - oldLock else hdr.capital
    if topUp > 0 then do
      let tl ← checkedAdd64 hdr.totalLockedMm topUp; pure (hdr.capital - topUp, tl, oldLock + topUp)
    else pure (hdr.capital, hdr.totalLockedMm, oldLock)
  else pure (hdr.capital, hdr.totalLockedMm, oldLock)

def pureSyncLegMargins (m : PureMarket) (p : PurePortfolio) (slotIdx : Fin 8) (curSlot : UInt64) :
    Option PurePortfolio := do
  let leg := p.legs slotIdx; let eff ← pureLegEffectiveQty m leg
  let newMm0 ← pureComputeMarginWithFloor eff m.markPrice m.mmBps m.minMm
  let newIm0 ← pureComputeMarginWithFloor eff m.markPrice m.imBps m.minMm
  let isAct := leg.side != SIDE_FLAT && leg.rawBasis > 0
  let newMm := if isAct && newMm0 < m.minMm then m.minMm else newMm0
  let newIm := if isAct && newIm0 < m.minMm then m.minMm else newIm0
  let baseMm := if p.hdr.totalMm >= leg.cachedMm then p.hdr.totalMm - leg.cachedMm else 0
  let baseIm := if p.hdr.totalIm >= leg.cachedIm then p.hdr.totalIm - leg.cachedIm else 0
  let newTotMm ← checkedAdd64 baseMm newMm; let newTotIm ← checkedAdd64 baseIm newIm
  let (newCap, newTotLock, newLock) ← rebalanceLockedMm p.hdr leg.lockedMm newMm
  let leg' : PureLeg := { leg with
    cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
    postOracle := if m.lastOracleSlot == curSlot then 1 else 0, lockedMm := newLock }
  let hdr' : PurePflHdr := { p.hdr with
    capital := newCap, totalLockedMm := newTotLock, totalMm := newTotMm, totalIm := newTotIm }
  pure { hdr := hdr', legs := fun i => if i == slotIdx then leg' else p.legs i }

def creditRepayFronted (d : PureDex) (m : PureMarket) (repay : UInt64) : Option (PureDex × PureMarket) :=
  if repay == 0 then pure (d, m) else do
    let f' ← checkedSub64 m.insFronted repay; let mi' ← checkedAdd64 m.insurance repay
    let di' ← checkedAdd64 d.totalInsurance repay
    pure ({ d with totalInsurance := di' },
          { m with insFronted := f', insurance := mi', cumRepaid := m.cumRepaid + repay })

def creditToRealized (d : PureDex) (m : PureMarket) (toR : UInt64) : Option (PureDex × PureMarket) :=
  if toR == 0 then pure (d, m) else do
    let mr' ← checkedAdd64 m.realizedPool toR; let dr' ← checkedAdd64 d.totalResidual toR
    pure ({ d with totalResidual := dr' }, { m with realizedPool := mr' })

def pureCreditMarketFromLoser (d : PureDex) (m : PureMarket) (capDeb : UInt64) : Option (PureDex × PureMarket) := do
  let repay := if capDeb < m.insFronted then capDeb else m.insFronted
  let (d1, m1) ← creditRepayFronted d m repay
  creditToRealized d1 m1 (capDeb - repay)

def debitRealizedForPnl (d : PureDex) (m : PureMarket) (fromR : UInt64) : Option (PureDex × PureMarket) :=
  if fromR == 0 then pure (d, m) else do
    let mr' ← checkedSub64 m.realizedPool fromR; let dr' ← checkedSub64 d.totalResidual fromR
    pure ({ d with totalResidual := dr' }, { m with realizedPool := mr' })

def frontInsForPnl (d : PureDex) (m : PureMarket) (fromIns : UInt64) : Option (PureDex × PureMarket) :=
  if fromIns == 0 then pure (d, m) else do
    let mi' ← checkedSub64 m.insurance fromIns; let di' ← checkedSub64 d.totalInsurance fromIns
    let mf' ← checkedAdd64 m.insFronted fromIns
    pure ({ d with totalInsurance := di' },
          { m with insurance := mi', insFronted := mf', cumFronted := m.cumFronted + fromIns })

def pureRealizeFrontedPnl (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (posPnl rPool totPnl availIns : UInt64) : Option (PureDex × PureMarket × PurePortfolio × UInt64) := do
  let totAvail ← checkedAdd64 rPool availIns
  if totAvail >= totPnl && posPnl <= totPnl then do
    let fromR := if posPnl < rPool then posPnl else rPool
    let (d1, m1) ← debitRealizedForPnl d m fromR
    let (d2, m2) ← frontInsForPnl d1 m1 (posPnl - fromR)
    let pc' ← checkedAdd64 p.hdr.capital posPnl; let dc' ← checkedAdd64 d2.totalCapital posPnl
    let mp' ← checkedSub64 m2.totalPosPnl posPnl
    pure ({ d2 with totalCapital := dc' }, { m2 with totalPosPnl := mp' },
          { p with hdr := { p.hdr with capital := pc' } }, 0)
  else pure (d, m, p, posPnl)

def calcCapIns (m : PureMarket) (nav : UInt64) : Option UInt64 :=
  if m.maxFrontBps.toUInt64 == BPS_DEN then pure nav else mulDiv64 nav m.maxFrontBps.toUInt64 BPS_DEN

def pureRealizeWinnerPnl (d : PureDex) (m : PureMarket) (p : PurePortfolio) (posPnl : UInt64) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64) :=
  if posPnl == 0 then pure (d, m, p, 0)
  else if m.status != STATUS_ACTIVE then pure (d, m, p, posPnl)
  else if m.realizedPool >= m.totalPosPnl && m.totalPosPnl > 0 then do
    let mr' ← checkedSub64 m.realizedPool posPnl; let dr' ← checkedSub64 d.totalResidual posPnl
    let pc' ← checkedAdd64 p.hdr.capital posPnl; let dc' ← checkedAdd64 d.totalCapital posPnl
    let mp' ← checkedSub64 m.totalPosPnl posPnl
    pure ({ d with totalResidual := dr', totalCapital := dc' },
          { m with realizedPool := mr', totalPosPnl := mp' },
          { p with hdr := { p.hdr with capital := pc' } }, 0)
  else if m.maxFrontBps > 0 && m.totalPosPnl > 0 then do
    let nav ← checkedAdd64 m.insurance m.insFronted
    let capIns ← calcCapIns m nav
    let availIns := if capIns > m.insFronted then
      (if capIns - m.insFronted < m.insurance then capIns - m.insFronted else m.insurance) else 0
    pureRealizeFrontedPnl d m p posPnl m.realizedPool m.totalPosPnl availIns
  else pure (d, m, p, posPnl)

def pureWriteOffShortfall (d : PureDex) (m : PureMarket) (sf : UInt64)
    (allowBankrupt : Bool := true) : Option (PureDex × PureMarket × UInt64) :=
  if sf == 0 then pure (d, m, 0)
  else if !allowBankrupt then none
  else
    let c := if sf < m.buffer then sf else m.buffer
    if c > 0 then do
      let mb' ← checkedSub64 m.buffer c; let db' ← checkedSub64 d.totalBuffer c
      let (d2, m2) ← pureCreditMarketFromLoser { d with totalBuffer := db' }
        { m with buffer := mb', cumBadDebtPaid := m.cumBadDebtPaid + c } c
      pure (d2, m2, sf)
    else pure (d, m, sf)

def burnPosPnl (m : PureMarket) (pnlBurned : UInt64) : Option PureMarket :=
  if pnlBurned == 0 then pure m else do let mp' ← checkedSub64 m.totalPosPnl pnlBurned; pure { m with totalPosPnl := mp' }

def debitLegLockedMm (p : PurePortfolio) (slotIdx : Fin 8) (lockDeb : UInt64) : Option PurePortfolio :=
  if lockDeb == 0 then pure p else do
    let tl' ← checkedSub64 p.hdr.totalLockedMm lockDeb
    let leg' := { p.legs slotIdx with lockedMm := (p.legs slotIdx).lockedMm - lockDeb }
    pure { hdr := { p.hdr with totalLockedMm := tl' }, legs := fun i => if i == slotIdx then leg' else p.legs i }

def debitCapCreditMarket (d : PureDex) (m : PureMarket) (capDeb : UInt64) : Option (PureDex × PureMarket) :=
  if capDeb == 0 then pure (d, m) else do
    let dc' ← checkedSub64 d.totalCapital capDeb; pureCreditMarketFromLoser { d with totalCapital := dc' } m capDeb

def pureSettleFirewallLoss (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (slotIdx : Fin 8) (posPnl loss : UInt64) (allowBankrupt : Bool) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64 × UInt64) := do
  let pnlBurned := if loss < posPnl then loss else posPnl
  let m1 ← burnPosPnl m pnlBurned
  let rem1 := loss - pnlBurned
  let freeDeb := if rem1 < p.hdr.capital then rem1 else p.hdr.capital
  let p1 := if freeDeb > 0 then { p with hdr := { p.hdr with capital := p.hdr.capital - freeDeb } } else p
  let rem2 := rem1 - freeDeb
  let lockDeb := if rem2 < (p1.legs slotIdx).lockedMm then rem2 else (p1.legs slotIdx).lockedMm
  let p2 ← debitLegLockedMm p1 slotIdx lockDeb
  let (d2, m2, sf) ← pureWriteOffShortfall d m1 (rem2 - lockDeb) allowBankrupt
  let (d3, m3) ← debitCapCreditMarket d2 m2 (freeDeb + lockDeb)
  pure (d3, m3, p2, posPnl - pnlBurned, sf)

def pureCreditSatGain (m : PureMarket) (posPnl rawGain : UInt64) : PureMarket × UInt64 :=
  let room := min (0xFFFFFFFFFFFFFFFF - posPnl) (0xFFFFFFFFFFFFFFFF - m.totalPosPnl)
  let gain := if rawGain < room then rawGain else room
  ({ m with totalPosPnl := m.totalPosPnl + gain }, posPnl + gain)

def pureSettleLegSide (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (slotIdx : Fin 8) (allowBankrupt : Bool) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64 × UInt64) :=
  let leg := p.legs slotIdx
  if leg.side == SIDE_FLAT || leg.rawBasis == 0 then pure (d, m, p, leg.posPnl, 0)
  else
    let kSide := if leg.side == SIDE_LONG then m.kLong else m.kShort
    let updK := fun (p0 : PurePortfolio) =>
      { p0 with legs := fun i => if i == slotIdx then { p0.legs slotIdx with entryK := kSide } else p0.legs i }
    if kSide > leg.entryK then do
      let rawGain ← mulDiv64Sat leg.rawBasis (kSide - leg.entryK) (POS_SCALE * K_SCALE)
      let (m1, pp1) := pureCreditSatGain m leg.posPnl rawGain; pure (d, m1, updK p, pp1, 0)
    else if leg.entryK > kSide then do
      let loss ← mulDiv64CeilSat leg.rawBasis (leg.entryK - kSide) (POS_SCALE * K_SCALE)
      let (d1, m1, p1, pp1, sf1) ← pureSettleFirewallLoss d m p slotIdx leg.posPnl loss allowBankrupt
      let m2 := if sf1 > 0 && m1.status == STATUS_ACTIVE && m1.buffer == 0
                then { m1 with status := STATUS_WINDDOWN } else m1
      pure (d1, m2, updK p1, pp1, sf1)
    else pure (d, m, updK p, leg.posPnl, 0)

def pureSettleAndRefreshLeg (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (slotIdx : Fin 8) (curSlot : UInt64) (allowBankrupt : Bool := true) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64) := do
  let (d1, m1, p1, pp1, sf1) ← pureSettleLegSide d m p slotIdx allowBankrupt
  let (d2, m2, p2, pp2) ← pureRealizeWinnerPnl d1 m1 p1 pp1
  let p3 := { p2 with legs := fun i => if i == slotIdx then { p2.legs slotIdx with posPnl := pp2 } else p2.legs i }
  let p4 ← pureSyncLegMargins m2 p3 slotIdx curSlot
  pure (d2, m2, p4, sf1)

def pureDepositCollateral (d : PureDex) (p : PurePortfolio) (amount : UInt64) : Option (PureDex × PurePortfolio) :=
  if amount == 0 then none else do
    let vb' ← checkedAdd64 d.vaultBalance amount; let dc' ← checkedAdd64 d.totalCapital amount
    let pc' ← checkedAdd64 p.hdr.capital amount
    pure ({ d with vaultBalance := vb', totalCapital := dc' }, { p with hdr := { p.hdr with capital := pc' } })

def pureWithdrawCollateral (d : PureDex) (p : PurePortfolio) (amount : UInt64) : Option (PureDex × PurePortfolio) :=
  if amount == 0 then none else do
    let remFree ← checkedSub64 p.hdr.capital amount; let totCap ← checkedAdd64 remFree p.hdr.totalLockedMm
    if totCap >= p.hdr.totalIm then do
      let dc' ← checkedSub64 d.totalCapital amount; let vb' ← checkedSub64 d.vaultBalance amount
      pure ({ d with totalCapital := dc', vaultBalance := vb' }, { p with hdr := { p.hdr with capital := remFree } })
    else none

def pureDepositInsurance (d : PureDex) (m : PureMarket) (amount : UInt64) : Option (PureDex × PureMarket) :=
  if (m.status != STATUS_ACTIVE && m.status != STATUS_WINDDOWN) || amount == 0 then none else do
    let mi' ← checkedAdd64 m.insurance amount; let di' ← checkedAdd64 d.totalInsurance amount
    let vb' ← checkedAdd64 d.vaultBalance amount
    pure ({ d with totalInsurance := di', vaultBalance := vb' }, { m with insurance := mi' })

def pureWithdrawInsurance (d : PureDex) (m : PureMarket) (amount : UInt64) : Option (PureDex × PureMarket) :=
  if !m.hasInsAuth || amount == 0 || amount > m.insurance then none else do
    let mi' ← checkedSub64 m.insurance amount; let di' ← checkedSub64 d.totalInsurance amount
    let vb' ← checkedSub64 d.vaultBalance amount
    pure ({ d with totalInsurance := di', vaultBalance := vb' }, { m with insurance := mi' })

def pureDepositBuffer (d : PureDex) (m : PureMarket) (amount : UInt64) : Option (PureDex × PureMarket) :=
  if (m.status != STATUS_ACTIVE && m.status != STATUS_WINDDOWN) || amount == 0 then none else do
    let mb' ← checkedAdd64 m.buffer amount; let db' ← checkedAdd64 d.totalBuffer amount
    let vb' ← checkedAdd64 d.vaultBalance amount
    pure ({ d with totalBuffer := db', vaultBalance := vb' }, { m with buffer := mb' })

def pureWithdrawBuffer (d : PureDex) (m : PureMarket) (amount : UInt64) : Option (PureDex × PureMarket) :=
  if !m.hasBufferAuth || amount == 0 || amount > m.buffer then none else do
    let mb' ← checkedSub64 m.buffer amount; let db' ← checkedSub64 d.totalBuffer amount
    let vb' ← checkedSub64 d.vaultBalance amount
    pure ({ d with totalBuffer := db', vaultBalance := vb' }, { m with buffer := mb' })

def pureClaimReward (d : PureDex) (m : PureMarket) (reqAmt : UInt64) : Option (PureDex × PureMarket) :=
  if !m.hasRewardRecipient then none else
    let claimAmt := if reqAmt == 0 then m.rewardAccrued else reqAmt
    if claimAmt == 0 || claimAmt > m.rewardAccrued then none else do
      let mf' ← checkedSub64 m.rewardAccrued claimAmt; let df' ← checkedSub64 d.totalRewards claimAmt
      let vb' ← checkedSub64 d.vaultBalance claimAmt
      pure ({ d with totalRewards := df', vaultBalance := vb' }, { m with rewardAccrued := mf' })

inductive VaultBucket | collateral | insurance | buffer | reward deriving Repr, DecidableEq

def pureVaultDeposit (b : VaultBucket) (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (amount : UInt64) : Option (PureDex × PureMarket × PurePortfolio) :=
  match b with
  | .collateral => (pureDepositCollateral d p amount).map fun (d', p') => (d', m, p')
  | .insurance  => (pureDepositInsurance d m amount).map fun (d', m') => (d', m', p)
  | .buffer     => (pureDepositBuffer d m amount).map fun (d', m') => (d', m', p)
  | .reward     => none

def pureVaultWithdraw (b : VaultBucket) (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (amount : UInt64) : Option (PureDex × PureMarket × PurePortfolio) :=
  match b with
  | .collateral => (pureWithdrawCollateral d p amount).map fun (d', p') => (d', m, p')
  | .insurance  => (pureWithdrawInsurance d m amount).map fun (d', m') => (d', m', p)
  | .buffer     => (pureWithdrawBuffer d m amount).map fun (d', m') => (d', m', p)
  | .reward     => (pureClaimReward d m amount).map fun (d', m') => (d', m', p)

def sweepDustPool (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if m.realizedPool == 0 then pure (d, m) else do
    let dust := m.realizedPool; let dr' ← checkedSub64 d.totalResidual dust
    if m.hasInsAuth || !m.hasRewardRecipient then do
      let mi' ← checkedAdd64 m.insurance dust; let di' ← checkedAdd64 d.totalInsurance dust
      pure ({ d with totalResidual := dr', totalInsurance := di' }, { m with realizedPool := 0, insurance := mi' })
    else do
      let mf' ← checkedAdd64 m.rewardAccrued dust; let df' ← checkedAdd64 d.totalRewards dust
      pure ({ d with totalResidual := dr', totalRewards := df' }, { m with realizedPool := 0, rewardAccrued := mf' })

def sweepOrphanIns (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if !m.hasInsAuth && m.hasRewardRecipient && m.insurance > 0 then do
    let di' ← checkedSub64 d.totalInsurance m.insurance
    let mf' ← checkedAdd64 m.rewardAccrued m.insurance; let df' ← checkedAdd64 d.totalRewards m.insurance
    pure ({ d with totalInsurance := di', totalRewards := df' }, { m with insurance := 0, rewardAccrued := mf' })
  else pure (d, m)

def sweepOrphanBuf (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if !m.hasBufferAuth && m.buffer > 0 then
    if m.hasRewardRecipient then do
      let db' ← checkedSub64 d.totalBuffer m.buffer
      let mf' ← checkedAdd64 m.rewardAccrued m.buffer; let df' ← checkedAdd64 d.totalRewards m.buffer
      pure ({ d with totalBuffer := db', totalRewards := df' }, { m with buffer := 0, rewardAccrued := mf' })
    else if m.hasInsAuth then do
      let db' ← checkedSub64 d.totalBuffer m.buffer
      let mi' ← checkedAdd64 m.insurance m.buffer; let di' ← checkedAdd64 d.totalInsurance m.buffer
      pure ({ d with totalBuffer := db', totalInsurance := di' }, { m with buffer := 0, insurance := mi' })
    else pure (d, m)
  else pure (d, m)

def pureSweepResolvedDust (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if m.totalPosPnl != 0 then pure (d, m) else do
    let (d1, m1) ← sweepDustPool d m
    if m1.status == STATUS_RESOLVED then do
      let (d2, m2) ← sweepOrphanIns d1 { m1 with insFronted := 0 }
      sweepOrphanBuf d2 m2
    else pure (d1, m1)

def pureResolveMarket (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if m.status != STATUS_WINDDOWN then none
  else if m.oiLong != 0 || m.oiShort != 0 || m.rawBasisLong != 0 ||
          m.rawBasisShort != 0 || m.activeLegs != 0 then none
  else pureSweepResolvedDust d { m with
    resolvedNum := if m.realizedPool < m.totalPosPnl then m.realizedPool else m.totalPosPnl,
    resolvedDen := m.totalPosPnl, status := STATUS_RESOLVED, insFronted := 0 }

def claimResolvedAmt (m : PureMarket) (posPnl : UInt64) : Option UInt64 :=
  if m.resolvedDen == 0 || posPnl == 0 then pure 0 else mulDiv64 posPnl m.resolvedNum m.resolvedDen

def claimResolvedPay (d : PureDex) (m : PureMarket) (p : PurePortfolio) (pay : UInt64) :
    Option (PureDex × PureMarket × PurePortfolio) :=
  if pay == 0 then pure (d, m, p) else do
    let mr' ← checkedSub64 m.realizedPool pay; let dr' ← checkedSub64 d.totalResidual pay
    let pc' ← checkedAdd64 p.hdr.capital pay; let dc' ← checkedAdd64 d.totalCapital pay
    pure ({ d with totalResidual := dr', totalCapital := dc' }, { m with realizedPool := mr' },
          { p with hdr := { p.hdr with capital := pc' } })

def pureClaimResolved (d : PureDex) (m : PureMarket) (p : PurePortfolio) (slotIdx : Fin 8) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64) :=
  if m.status != STATUS_RESOLVED then none
  else let leg := p.legs slotIdx
    if leg.active == 0 || leg.marketId != m.marketId || leg.side != SIDE_FLAT || leg.rawBasis != 0 then none
    else do
      let pay ← claimResolvedAmt m leg.posPnl
      let (d1, m1, p1) ← claimResolvedPay d m p pay
      let m2 ← burnPosPnl m1 leg.posPnl
      let leg1 : PureLeg := if leg.lockedMm == 0 then {} else { leg with posPnl := 0 }
      let p2 := { p1 with legs := fun i => if i == slotIdx then leg1 else p1.legs i }
      let (d3, m3) ← pureSweepResolvedDust d1 m2
      pure (d3, m3, p2, pay)

/-! ===========================================================================
    SECTION 5: MACHINE-CHECKED CONSERVATION, SOLVENCY & FIREWALL THEOREMS
    =========================================================================== -/

private theorem rebalanceLockedMm_spec {hdr : PurePflHdr} {oldLock newMm newCap newTotLock newLock : UInt64}
    (hOk : rebalanceLockedMm hdr oldLock newMm = some (newCap, newTotLock, newLock)) :
    newTotLock.toNat + oldLock.toNat = hdr.totalLockedMm.toNat + newLock.toNat ∧
    newCap.toNat + newTotLock.toNat = hdr.capital.toNat + hdr.totalLockedMm.toNat := by
  unfold rebalanceLockedMm at hOk; by_cases hGt : oldLock > newMm
  · simp only [hGt, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨tl, hSub, cap, hAdd, rfl, rfl, rfl⟩
    have hGtN := u64_lt_iff_nat.mp hGt
    have ⟨_, hSubN⟩ := checkedSub64_some hSub; have ⟨_, hAddN⟩ := checkedAdd64_some hAdd
    rw [u64_sub_toNat (Nat.le_of_lt hGtN)] at hSubN hAddN; omega
  · simp only [hGt, ↓reduceIte] at hOk; by_cases hLt : newMm > oldLock
    · simp only [hLt, ↓reduceIte] at hOk
      by_cases hTop : (if newMm - oldLock < hdr.capital then newMm - oldLock else hdr.capital) > 0
      · simp only [hTop, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨tl, hAdd, rfl, rfl, rfl⟩; have ⟨_, hAddN⟩ := checkedAdd64_some hAdd
        have hLtN := u64_lt_iff_nat.mp hLt
        have hCapLe : (if newMm - oldLock < hdr.capital then newMm - oldLock else hdr.capital).toNat ≤ hdr.capital.toNat := by
          by_cases h : newMm - oldLock < hdr.capital
          · simp [h, Nat.le_of_lt (u64_lt_iff_nat.mp h)]
          · simp [h]
        have hDiffLe : (if newMm - oldLock < hdr.capital then newMm - oldLock else hdr.capital).toNat ≤ newMm.toNat - oldLock.toNat := by
          rw [← u64_sub_toNat (Nat.le_of_lt hLtN)]
          by_cases h : newMm - oldLock < hdr.capital
          · simp [h]
          · simp [h]; exact Nat.le_of_not_lt (fun hc => h (u64_lt_iff_nat.mpr hc))
        have hNoOv : oldLock.toNat + (if newMm - oldLock < hdr.capital then newMm - oldLock else hdr.capital).toNat < 2 ^ 64 := by
          have : newMm.toNat < 2 ^ 64 := newMm.toBitVec.isLt; omega
        rw [u64_sub_toNat hCapLe, UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv]; omega
      · simp only [hTop, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨rfl, rfl, rfl⟩; omega
    · simp only [hLt, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl⟩; omega

theorem pureSyncLegMargins_preserves_mmTotalsExact
    {m : PureMarket} {p p' : PurePortfolio} {slotIdx : Fin 8} {curSlot : UInt64}
    (hExact : p.mmTotalsExact) (hOk : pureSyncLegMargins m p slotIdx curSlot = some p') : p'.mmTotalsExact := by
  unfold pureSyncLegMargins at hOk
  simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.exists] at hOk
  rcases hOk with ⟨eff, _, newMm0, _, newIm0, _, newTotMm, hMmAdd, newTotIm, hImAdd,
    newCap, newTotLock, newLock, hReb, rfl⟩
  have ⟨hLockEx, hMmEx, hImEx⟩ := hExact
  have ⟨_, hMmSum⟩ := checkedAdd64_some hMmAdd; have ⟨_, hImSum⟩ := checkedAdd64_some hImAdd
  have ⟨hRebLock, _⟩ := rebalanceLockedMm_spec hReb
  have hMmGe : (p.legs slotIdx).cachedMm.toNat ≤ p.hdr.totalMm.toNat := by
    rw [hMmEx]; exact sum8_ge_elem (fun i => (p.legs i).cachedMm.toNat) slotIdx
  have hImGe : (p.legs slotIdx).cachedIm.toNat ≤ p.hdr.totalIm.toNat := by
    rw [hImEx]; exact sum8_ge_elem (fun i => (p.legs i).cachedIm.toNat) slotIdx
  have hMmGeU : p.hdr.totalMm >= (p.legs slotIdx).cachedMm := UInt64.le_iff_toNat_le.mpr hMmGe
  have hImGeU : p.hdr.totalIm >= (p.legs slotIdx).cachedIm := UInt64.le_iff_toNat_le.mpr hImGe
  simp only [hMmGeU, hImGeU, ↓reduceIte] at hMmSum hImSum
  rw [u64_sub_toNat hMmGe, hMmEx] at hMmSum; rw [u64_sub_toNat hImGe, hImEx] at hImSum
  refine ⟨sum8_update_leg p.legs slotIdx _ (fun l => l.lockedMm.toNat) newTotLock.toNat (by dsimp only; omega),
          sum8_update_leg p.legs slotIdx _ (fun l => l.cachedMm.toNat) newTotMm.toNat (by dsimp only; omega),
          sum8_update_leg p.legs slotIdx _ (fun l => l.cachedIm.toNat) newTotIm.toNat (by dsimp only; omega)⟩

theorem pureSyncLegMargins_preserves_totalCap
    {m : PureMarket} {p p' : PurePortfolio} {slotIdx : Fin 8} {curSlot : UInt64}
    (hOk : pureSyncLegMargins m p slotIdx curSlot = some p') : p'.totalCap = p.totalCap := by
  unfold pureSyncLegMargins at hOk
  simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.exists] at hOk
  rcases hOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hReb, rfl⟩
  exact (rebalanceLockedMm_spec hReb).2

theorem pureSyncLegMargins_other_legs_lockedMm_unchanged
    {m : PureMarket} {p p' : PurePortfolio} {slotIdx j : Fin 8} {curSlot : UInt64}
    (hNe : j ≠ slotIdx) (hOk : pureSyncLegMargins m p slotIdx curSlot = some p') :
    (p'.legs j).lockedMm = (p.legs j).lockedMm := by
  unfold pureSyncLegMargins at hOk
  simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.exists] at hOk
  rcases hOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  simp [beq_false_of_ne hNe]

private theorem creditRepayFronted_spec {d d1 : PureDex} {m m1 : PureMarket} {repay : UInt64}
    (hOk : creditRepayFronted d m repay = some (d1, m1)) :
    d1.vaultBalance = d.vaultBalance ∧ d1.totalCapital = d.totalCapital ∧
    d1.totalResidual = d.totalResidual ∧ d1.totalRewards = d.totalRewards ∧ d1.totalBuffer = d.totalBuffer ∧
    d1.totalInsurance.toNat = d.totalInsurance.toNat + repay.toNat ∧
    m1.insurance.toNat = m.insurance.toNat + repay.toNat ∧
    m1.insFronted.toNat + repay.toNat = m.insFronted.toNat ∧
    m1.realizedPool = m.realizedPool ∧ m1.totalPosPnl = m.totalPosPnl ∧
    m1.maxFrontBps = m.maxFrontBps ∧ m1.status = m.status ∧ m1.buffer = m.buffer ∧
    (m.frontCounterInv → m1.frontCounterInv) := by
  unfold creditRepayFronted at hOk; by_cases h0 : repay == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; simp [beq_iff_eq.mp h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨f', hSub, mi', hMI, di', hDI, rfl, rfl⟩
    have ⟨_, hf⟩ := checkedSub64_some hSub; have ⟨_, hmi⟩ := checkedAdd64_some hMI
    have ⟨_, hdi⟩ := checkedAdd64_some hDI; have hfEq := checkedSub64_eq hSub
    refine ⟨rfl, rfl, rfl, rfl, rfl, hdi, hmi, hf, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro hFC hSt; dsimp only; rw [hfEq]; exact u64_add_wrapping_repay (hFC hSt)

private theorem creditToRealized_spec {d1 d' : PureDex} {m1 m' : PureMarket} {toR : UInt64}
    (hOk : creditToRealized d1 m1 toR = some (d', m')) :
    d'.vaultBalance = d1.vaultBalance ∧ d'.totalCapital = d1.totalCapital ∧
    d'.totalInsurance = d1.totalInsurance ∧ d'.totalRewards = d1.totalRewards ∧ d'.totalBuffer = d1.totalBuffer ∧
    d'.totalResidual.toNat = d1.totalResidual.toNat + toR.toNat ∧
    m'.realizedPool.toNat = m1.realizedPool.toNat + toR.toNat ∧
    m'.insurance = m1.insurance ∧ m'.insFronted = m1.insFronted ∧ m'.totalPosPnl = m1.totalPosPnl ∧
    m'.maxFrontBps = m1.maxFrontBps ∧ m'.status = m1.status ∧ m'.buffer = m1.buffer ∧
    m'.cumFronted = m1.cumFronted ∧ m'.cumRepaid = m1.cumRepaid := by
  unfold creditToRealized at hOk; by_cases h0 : toR == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; simp [beq_iff_eq.mp h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨mr', hMR, dr', hDR, rfl, rfl⟩
    have ⟨_, hmr⟩ := checkedAdd64_some hMR; have ⟨_, hdr⟩ := checkedAdd64_some hDR
    exact ⟨rfl, rfl, rfl, rfl, rfl, hdr, hmr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pureCreditMarketFromLoser_spec {d d' : PureDex} {m m' : PureMarket} {capDeb : UInt64}
    (hOk : pureCreditMarketFromLoser d m capDeb = some (d', m')) :
    let repay := min capDeb.toNat m.insFronted.toNat
    d'.vaultBalance = d.vaultBalance ∧ d'.totalCapital = d.totalCapital ∧
    d'.totalRewards = d.totalRewards ∧ d'.totalBuffer = d.totalBuffer ∧
    d'.totalInsurance.toNat = d.totalInsurance.toNat + repay ∧
    d'.totalResidual.toNat  = d.totalResidual.toNat + (capDeb.toNat - repay) ∧
    m'.insurance.toNat = m.insurance.toNat + repay ∧
    m'.insFronted.toNat = m.insFronted.toNat - repay ∧
    m'.realizedPool.toNat = m.realizedPool.toNat + (capDeb.toNat - repay) ∧
    m'.totalPosPnl = m.totalPosPnl ∧ m'.maxFrontBps = m.maxFrontBps ∧
    m'.status = m.status ∧ m'.buffer = m.buffer ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureCreditMarketFromLoser at hOk; simp only [opt_bind_eq_some, Prod.exists] at hOk
  rcases hOk with ⟨d1, m1, hS1, hS2⟩
  have hRep : (if capDeb < m.insFronted then capDeb else m.insFronted).toNat = min capDeb.toNat m.insFronted.toNat := by
    by_cases h : capDeb < m.insFronted
    · simp [h, Nat.min_eq_left (Nat.le_of_lt (u64_lt_iff_nat.mp h))]
    · have : ¬ capDeb.toNat < m.insFronted.toNat := fun hc => h (u64_lt_iff_nat.mpr hc); simp [h]; omega
  have hToR : (capDeb - if capDeb < m.insFronted then capDeb else m.insFronted).toNat =
      capDeb.toNat - min capDeb.toNat m.insFronted.toNat := by
    rw [u64_sub_toNat (by rw [hRep]; exact Nat.min_le_left _ _), hRep]
  have ⟨hVB, hDC, hDR, hDF, hDB, hDI, hMI, hMF, hMR, hMP, hMax, hSt, hBuf, hFC⟩ := creditRepayFronted_spec hS1
  have ⟨hVB2, hDC2, hDI2, hDF2, hDB2, hDR2, hMR2, hMI2, hMF2, hMP2, hMax2, hSt2, hBuf2, hCF2, hCR2⟩ := creditToRealized_spec hS2
  rw [hRep] at hDI hMI hMF; rw [hToR] at hDR2 hMR2
  refine ⟨hVB2.trans hVB, hDC2.trans hDC, hDF2.trans hDF, hDB2.trans hDB, by rw [hDI2, hDI],
    by rw [hDR2, hDR], by rw [hMI2, hMI], by rw [hMF2]; omega, by rw [hMR2, hMR],
    hMP2.trans hMP, hMax2.trans hMax, hSt2.trans hSt, hBuf2.trans hBuf, ?_, ?_, ?_⟩
  · intro hPM; by_cases hAll : capDeb.toNat ≤ m.insFronted.toNat
    · rcases hPM with hR0 | hF0
      · left; exact UInt64.toNat_inj.mp (by rw [hMR2, hMR, hR0, u64_zero_toNat, Nat.min_eq_left hAll]; omega)
      · right; apply UInt64.toNat_inj.mp; rw [hMF2, u64_zero_toNat]; rw [hF0, u64_zero_toNat] at hMF; omega
    · right; have hmin := Nat.min_eq_right (by omega : m.insFronted.toNat ≤ capDeb.toNat)
      apply UInt64.toNat_inj.mp; rw [hMF2, u64_zero_toNat]; rw [hmin] at hMF; omega
  · intro ⟨hBnd, h0⟩; refine ⟨by rw [hMax2, hMax]; exact hBnd, fun hZ => ?_⟩
    have hF0 := h0 (by rw [← hMax, ← hMax2, hZ])
    apply UInt64.toNat_inj.mp; rw [hMF2, u64_zero_toNat]; rw [hF0, u64_zero_toNat] at hMF; omega
  · intro hFC0 hSt'; have hFC1 := hFC hFC0 (by rw [← hSt2]; exact hSt')
    rw [hMF2, hCR2, hCF2]; exact hFC1

theorem pureCreditMarketFromLoser_preserves_pnlSolvent
    {d d' : PureDex} {m m' : PureMarket} {capDeb : UInt64} {unrealNet : Int}
    (hSolv : m.pnlSolvent unrealNet) (hOk : pureCreditMarketFromLoser d m capDeb = some (d', m')) :
    m'.pnlSolvent unrealNet := by
  have hSp := pureCreditMarketFromLoser_spec hOk
  rcases hSp with ⟨_, _, _, _, _, _, _, hMF, hMR, hMP, _⟩
  unfold PureMarket.pnlSolvent at hSolv ⊢; rw [hMP]
  have hD : (0 : Int) < D_PNL := by unfold D_PNL; decide
  have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (m'.insFronted.toNat : Int) ≤ m.insFronted.toNat) (Int.le_of_lt hD)
  have h2 := Int.mul_le_mul_of_nonneg_right (by omega : (m.realizedPool.toNat : Int) ≤ m'.realizedPool.toNat) (Int.le_of_lt hD)
  rw [Int.add_mul] at hSolv ⊢; omega

private theorem debitRealizedForPnl_spec {d d1 : PureDex} {m m1 : PureMarket} {fromR : UInt64}
    (hOk : debitRealizedForPnl d m fromR = some (d1, m1)) :
    d1.vaultBalance = d.vaultBalance ∧ d1.totalCapital = d.totalCapital ∧
    d1.totalInsurance = d.totalInsurance ∧ d1.totalRewards = d.totalRewards ∧ d1.totalBuffer = d.totalBuffer ∧
    d1.totalResidual.toNat + fromR.toNat = d.totalResidual.toNat ∧
    m1.realizedPool.toNat + fromR.toNat = m.realizedPool.toNat ∧
    m1.insurance = m.insurance ∧ m1.insFronted = m.insFronted ∧ m1.totalPosPnl = m.totalPosPnl ∧
    m1.maxFrontBps = m.maxFrontBps ∧ m1.status = m.status ∧ m1.cumFronted = m.cumFronted ∧ m1.cumRepaid = m.cumRepaid := by
  unfold debitRealizedForPnl at hOk; by_cases h0 : fromR == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; simp [beq_iff_eq.mp h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨mr', hMR, dr', hDR, rfl, rfl⟩
    have ⟨_, hmr⟩ := checkedSub64_some hMR; have ⟨_, hdr⟩ := checkedSub64_some hDR
    exact ⟨rfl, rfl, rfl, rfl, rfl, hdr, hmr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem frontInsForPnl_spec {d1 d2 : PureDex} {m1 m2 : PureMarket} {fromIns : UInt64}
    (hOk : frontInsForPnl d1 m1 fromIns = some (d2, m2)) :
    d2.vaultBalance = d1.vaultBalance ∧ d2.totalCapital = d1.totalCapital ∧
    d2.totalResidual = d1.totalResidual ∧ d2.totalRewards = d1.totalRewards ∧ d2.totalBuffer = d1.totalBuffer ∧
    d2.totalInsurance.toNat + fromIns.toNat = d1.totalInsurance.toNat ∧
    m2.insurance.toNat + fromIns.toNat = m1.insurance.toNat ∧
    m2.insFronted.toNat = m1.insFronted.toNat + fromIns.toNat ∧
    m2.realizedPool = m1.realizedPool ∧ m2.totalPosPnl = m1.totalPosPnl ∧
    m2.maxFrontBps = m1.maxFrontBps ∧ m2.status = m1.status ∧ (m1.frontCounterInv → m2.frontCounterInv) := by
  unfold frontInsForPnl at hOk; by_cases h0 : fromIns == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; simp [beq_iff_eq.mp h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨mi', hMI, di', hDI, mf', hMF, rfl, rfl⟩
    have ⟨_, hmi⟩ := checkedSub64_some hMI; have ⟨_, hdi⟩ := checkedSub64_some hDI
    have ⟨_, hmf⟩ := checkedAdd64_some hMF; have hfEq := checkedAdd64_eq hMF
    refine ⟨rfl, rfl, rfl, rfl, rfl, hdi, hmi, hmf, rfl, rfl, rfl, rfl, ?_⟩
    intro hFC hSt; dsimp only; rw [hfEq]; exact u64_add_wrapping_front (hFC hSt)

theorem pureRealizeFrontedPnl_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio}
    {posPnl rPool totPnl availIns ret : UInt64}
    (hOk : pureRealizeFrontedPnl d m p posPnl rPool totPnl availIns = some (d', m', p', ret)) :
    (ret = 0 ∨ ret = posPnl) ∧ (ret ≠ 0 → d' = d ∧ m' = m ∧ p' = p) ∧
    (d.bucketConserved → d'.bucketConserved) ∧ (p.mmTotalsExact → p'.mmTotalsExact) ∧
    m'.maxFrontBps = m.maxFrontBps ∧
    m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat ∧
    m.insFronted.toNat ≤ m'.insFronted.toNat ∧ m'.insFronted.toNat ≤ m.insFronted.toNat + availIns.toNat ∧
    m'.totalPosPnl.toNat + m'.insFronted.toNat + m.realizedPool.toNat =
      m.totalPosPnl.toNat + m.insFronted.toNat + m'.realizedPool.toNat ∧
    (rPool = m.realizedPool → m.potMutex → m'.potMutex) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureRealizeFrontedPnl at hOk; rcases opt_bind_eq_some.mp hOk with ⟨totAvail, hTA, hOk⟩
  have ⟨_, hTANat⟩ := checkedAdd64_some hTA
  by_cases hCond : (totAvail >= totPnl && posPnl <= totPnl) = true
  · simp only [hCond, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have hGeTot := UInt64.le_iff_toNat_le.mp hCond.1; have hLeTot := UInt64.le_iff_toNat_le.mp hCond.2
    rcases hOk with ⟨d1, m1, hS1, d2, m2, hS2, pc', _, dc', hDC, mp', hMP, rfl, rfl, rfl, rfl⟩
    have ⟨_, hdc⟩ := checkedAdd64_some hDC; have ⟨_, hmp⟩ := checkedSub64_some hMP
    have hFromR : (if posPnl < rPool then posPnl else rPool).toNat = min posPnl.toNat rPool.toNat := by
      by_cases h : posPnl < rPool
      · simp [h, Nat.min_eq_left (Nat.le_of_lt (u64_lt_iff_nat.mp h))]
      · have : ¬ posPnl.toNat < rPool.toNat := fun hc => h (u64_lt_iff_nat.mpr hc); simp [h]; omega
    have hFromIns : (posPnl - if posPnl < rPool then posPnl else rPool).toNat =
        posPnl.toNat - min posPnl.toNat rPool.toNat := by
      rw [u64_sub_toNat (by rw [hFromR]; exact Nat.min_le_left _ _), hFromR]
    have ⟨hVB1, hDC1, hDI1, hDF1, hDB1, hDR1, hMR1, hMI1, hMF1, hMP1, hMax1, hSt1, hCF1, hCR1⟩ := debitRealizedForPnl_spec hS1
    have ⟨hVB2, hDC2, hDR2, hDF2, hDB2, hDI2, hMI2, hMF2, hMR2, hMP2, hMax2, hSt2, hFC2⟩ := frontInsForPnl_spec hS2
    rw [hFromR] at hDR1 hMR1; rw [hFromIns] at hDI2 hMI2 hMF2
    have hMR2n : m2.realizedPool.toNat = m1.realizedPool.toNat := congrArg UInt64.toNat hMR2
    have hMP2n : m2.totalPosPnl.toNat = m1.totalPosPnl.toNat := congrArg UInt64.toNat hMP2
    have hMI1n : m1.insurance.toNat = m.insurance.toNat := congrArg UInt64.toNat hMI1
    have hMF1n : m1.insFronted.toNat = m.insFronted.toNat := congrArg UInt64.toNat hMF1
    have hMP1n : m1.totalPosPnl.toNat = m.totalPosPnl.toNat := congrArg UInt64.toNat hMP1
    have hDR2n : d2.totalResidual.toNat = d1.totalResidual.toNat := congrArg UInt64.toNat hDR2
    have hDI1n : d1.totalInsurance.toNat = d.totalInsurance.toNat := congrArg UInt64.toNat hDI1
    have hDC1n : d1.totalCapital.toNat = d.totalCapital.toNat := congrArg UInt64.toNat hDC1
    have hDC2n : d2.totalCapital.toNat = d1.totalCapital.toNat := congrArg UInt64.toNat hDC2
    have hVB1n : d1.vaultBalance.toNat = d.vaultBalance.toNat := congrArg UInt64.toNat hVB1
    have hVB2n : d2.vaultBalance.toNat = d1.vaultBalance.toNat := congrArg UInt64.toNat hVB2
    have hDF1n : d1.totalRewards.toNat = d.totalRewards.toNat := congrArg UInt64.toNat hDF1
    have hDF2n : d2.totalRewards.toNat = d1.totalRewards.toNat := congrArg UInt64.toNat hDF2
    have hDB1n : d1.totalBuffer.toNat = d.totalBuffer.toNat := congrArg UInt64.toNat hDB1
    have hDB2n : d2.totalBuffer.toNat = d1.totalBuffer.toNat := congrArg UInt64.toNat hDB2
    refine ⟨Or.inl rfl, fun h => absurd rfl h, ?_, id, by rw [hMax2, hMax1], by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · intro hCons; unfold PureDex.bucketConserved at hCons ⊢; dsimp only; omega
    · intro hrEq hPM; subst hrEq; by_cases hIns : posPnl.toNat ≤ m.realizedPool.toNat
      · rcases hPM with hR0 | hF0
        · left; apply UInt64.toNat_inj.mp; dsimp only; rw [hMR2, u64_zero_toNat]; rw [hR0, u64_zero_toNat] at hMR1; omega
        · right; apply UInt64.toNat_inj.mp; dsimp only; rw [hMF2, hMF1n, hF0, u64_zero_toNat]; omega
      · left; apply UInt64.toNat_inj.mp; dsimp only; rw [hMR2, u64_zero_toNat]; omega
    · intro hFC hSt; exact hFC2 (fun hS => by
        have h := hFC (by rw [← hSt1]; exact hS); rw [hMF1, hCR1, hCF1]; exact h) hSt
  · simp only [hCond, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Or.inr rfl, fun _ => ⟨rfl, rfl, rfl⟩, id, id, rfl, rfl, Nat.le_refl _, by omega, rfl, fun _ => id, id⟩

theorem pureRealizeFrontedPnl_preserves_pnlSolvent
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio}
    {posPnl rPool totPnl availIns ret : UInt64} {unrealNet : Int}
    (hSolv : m.pnlSolvent unrealNet)
    (hOk : pureRealizeFrontedPnl d m p posPnl rPool totPnl availIns = some (d', m', p', ret)) :
    m'.pnlSolvent unrealNet := by
  have ⟨_, _, _, _, _, _, _, _, hEq, _, _⟩ := pureRealizeFrontedPnl_spec hOk
  unfold PureMarket.pnlSolvent at hSolv ⊢
  have hInt : (m'.totalPosPnl.toNat : Int) + m'.insFronted.toNat - m'.realizedPool.toNat =
      (m.totalPosPnl.toNat : Int) + m.insFronted.toNat - m.realizedPool.toNat := by omega
  have hMul : ((m'.totalPosPnl.toNat : Int) + m'.insFronted.toNat) * D_PNL - (m'.realizedPool.toNat : Int) * D_PNL =
      ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL - (m.realizedPool.toNat : Int) * D_PNL := by
    rw [← Int.sub_mul, ← Int.sub_mul, hInt]
  omega

theorem pureRealizeWinnerPnl_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {posPnl ret : UInt64}
    (hOk : pureRealizeWinnerPnl d m p posPnl = some (d', m', p', ret)) :
    (ret = 0 ∨ ret = posPnl) ∧ (d.bucketConserved → d'.bucketConserved) ∧
    (m.pnlSolvent → m'.pnlSolvent) ∧ (p.mmTotalsExact → p'.mmTotalsExact) ∧
    m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧
    (m.frontCounterInv → m'.frontCounterInv) ∧ (m.frontNavBounded → m'.frontNavBounded) := by
  unfold pureRealizeWinnerPnl at hOk; by_cases h0 : posPnl == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨Or.inl rfl, id, id, id, rfl, id, id, id, id⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hOk; by_cases hSt : m.status != STATUS_ACTIVE
    · simp only [hSt, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨Or.inr rfl, id, id, id, rfl, id, id, id, id⟩
    · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hRich : (m.realizedPool >= m.totalPosPnl && m.totalPosPnl > 0) = true
      · simp only [hRich, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨mr', hMR, dr', hDR, pc', _, dc', hDC, mp', hMP, rfl, rfl, rfl, rfl⟩
        have ⟨_, hmr⟩ := checkedSub64_some hMR; have ⟨_, hdr⟩ := checkedSub64_some hDR
        have ⟨_, hdc⟩ := checkedAdd64_some hDC; have ⟨_, hmp⟩ := checkedSub64_some hMP
        refine ⟨Or.inl rfl, fun hC => by unfold PureDex.bucketConserved at hC ⊢; dsimp only; omega,
          fun hS => by rw [PureMarket.pnlSolvent_iff_settled] at hS ⊢; dsimp only; omega, id, rfl, ?_, id, id, id⟩
        intro hPM; rcases hPM with hR0 | hF0
        · left; apply UInt64.toNat_inj.mp; dsimp only; rw [u64_zero_toNat]; rw [hR0, u64_zero_toNat] at hmr; omega
        · right; exact hF0
      · simp only [hRich, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hFr : (m.maxFrontBps > 0 && m.totalPosPnl > 0) = true
        · simp only [hFr, ↓reduceIte] at hOk
          rcases opt_bind_eq_some.mp hOk with ⟨nav, hNav, hOk⟩
          rcases opt_bind_eq_some.mp hOk with ⟨capIns, hCap, hOk⟩
          have ⟨_, hNavNat⟩ := checkedAdd64_some hNav
          have hSolvPr : m.pnlSolvent → m'.pnlSolvent := fun h => pureRealizeFrontedPnl_preserves_pnlSolvent h hOk
          have ⟨hRet, _, hCons, hEx, hMaxEq, hNavEq, hFGe, hFLe, _, hPM, hFC⟩ := pureRealizeFrontedPnl_spec hOk
          refine ⟨hRet, hCons, hSolvPr, hEx, hNavEq, hPM rfl, ?_, hFC, ?_⟩
          · intro ⟨hBnd, _⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at hFr
            have hPosBps : m.maxFrontBps ≠ 0 := fun hz => by rw [hz] at hFr; exact absurd hFr.1 (by decide)
            exact ⟨by rw [hMaxEq]; exact hBnd, fun hz => absurd hz (by rw [hMaxEq]; exact hPosBps)⟩
          · intro hFB; by_cases hFull : m.maxFrontBps.toUInt64 == BPS_DEN
            · left; rw [hMaxEq]; exact congrArg UInt64.toNat (beq_iff_eq.mp hFull)
            · right; unfold calcCapIns at hCap; simp only [hFull, Bool.false_eq_true, ↓reduceIte] at hCap
              have ⟨_, _, hCapMul⟩ := mulDiv64_some hCap; rw [hMaxEq, hNavEq]
              by_cases hGt : capIns > m.insFronted
              · have hGtNat := u64_lt_iff_nat.mp hGt
                have hAvLe : (if capIns > m.insFronted then
                    if capIns - m.insFronted < m.insurance then capIns - m.insFronted else m.insurance
                    else 0).toNat ≤ capIns.toNat - m.insFronted.toNat := by
                  simp only [hGt, ↓reduceIte]; rw [← u64_sub_toNat (Nat.le_of_lt hGtNat)]
                  by_cases hc : capIns - m.insFronted < m.insurance
                  · simp [hc]
                  · simp [hc]; exact Nat.le_of_not_lt (fun h => hc (u64_lt_iff_nat.mpr h))
                calc m'.insFronted.toNat * BPS_DEN.toNat ≤ capIns.toNat * BPS_DEN.toNat := Nat.mul_le_mul_right _ (by omega)
                  _ ≤ nav.toNat * m.maxFrontBps.toUInt64.toNat := hCapMul
                  _ = (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat := by rw [hNavNat]; rfl
              · have hAv0 : (if capIns > m.insFronted then
                    if capIns - m.insFronted < m.insurance then capIns - m.insFronted else m.insurance else 0) = 0 := by simp [hGt]
                rw [hAv0, u64_zero_toNat] at hFLe
                have hFEq : m'.insFronted = m.insFronted := UInt64.toNat_inj.mp (by omega)
                rw [hFEq]; rcases hFB with hBps | hLeNav
                · have hEq : m.maxFrontBps.toUInt64 = BPS_DEN := UInt64.toNat_inj.mp hBps
                  exact absurd (beq_iff_eq.mpr hEq) hFull
                · exact hLeNav
        · simp only [hFr, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨Or.inr rfl, id, id, id, rfl, id, id, id, id⟩

theorem pureWriteOffShortfall_spec {d d' : PureDex} {m m' : PureMarket} {sf sfOut : UInt64} {allowBankrupt : Bool}
    (hOk : pureWriteOffShortfall d m sf allowBankrupt = some (d', m', sfOut)) :
    sfOut = sf ∧ (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureWriteOffShortfall at hOk; by_cases h0 : sf == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩; exact ⟨(beq_iff_eq.mp h0).symm, id, id, id, id, id⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hOk
    cases allowBankrupt
    · simp at hOk
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hC : (if sf < m.buffer then sf else m.buffer) > 0
      · simp only [hC, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq, Prod.exists] at hOk
        rcases hOk with ⟨mb', hMB, db', hDB, d2, m2, hCr, rfl, rfl, rfl⟩
        have ⟨_, hdb⟩ := checkedSub64_some hDB
        have hSp := pureCreditMarketFromLoser_spec hCr
        rcases hSp with ⟨hVB, hDC, hDF, hDB', hDI, hDR, _, _, _, _, _, _, _, hPM, hMax, hFC⟩
        have hRepLe : min (if sf < m.buffer then sf else m.buffer).toNat m.insFronted.toNat ≤
            (if sf < m.buffer then sf else m.buffer).toNat := Nat.min_le_left _ _
        refine ⟨rfl, fun hC => ?_,
          fun hS => pureCreditMarketFromLoser_preserves_pnlSolvent
            (m := { m with buffer := mb', cumBadDebtPaid := m.cumBadDebtPaid + (if sf < m.buffer then sf else m.buffer) }) hS hCr,
          hPM, hMax, hFC⟩
        unfold PureDex.bucketConserved at hC ⊢
        rw [hVB, hDC, hDF, hDB', hDI, hDR]; dsimp only at *; omega
      · simp only [hC, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, id, id, id, id, id⟩

private theorem debitLegLockedMm_spec {p p2 : PurePortfolio} {slotIdx : Fin 8} {lockDeb : UInt64}
    (hLe : lockDeb.toNat ≤ (p.legs slotIdx).lockedMm.toNat) (hOk : debitLegLockedMm p slotIdx lockDeb = some p2) :
    (p.mmTotalsExact → p2.mmTotalsExact) ∧
    (∀ j : Fin 8, j ≠ slotIdx → (p2.legs j).lockedMm = (p.legs j).lockedMm) ∧
    p2.hdr.capital = p.hdr.capital ∧ (p2.legs slotIdx).lockedMm = (p.legs slotIdx).lockedMm - lockDeb := by
  unfold debitLegLockedMm at hOk; by_cases h0 : lockDeb == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq] at hOk; subst hOk; simp [beq_iff_eq.mp h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq] at hOk
    rcases hOk with ⟨tl', hSubTL, rfl⟩; have ⟨_, hSubN⟩ := checkedSub64_some hSubTL
    refine ⟨fun ⟨hL, hM, hI⟩ => ⟨?_, ?_, ?_⟩, fun j hj => by simp [beq_false_of_ne hj], rfl, by simp⟩
    · exact sum8_update_leg p.legs slotIdx _ (fun l => l.lockedMm.toNat) tl'.toNat
        (by dsimp only; rw [u64_sub_toNat hLe]; omega)
    · exact sum8_update_leg p.legs slotIdx _ (fun l => l.cachedMm.toNat) p.hdr.totalMm.toNat
        (by dsimp only; omega)
    · exact sum8_update_leg p.legs slotIdx _ (fun l => l.cachedIm.toNat) p.hdr.totalIm.toNat
        (by dsimp only; omega)

private theorem debitCapCreditMarket_spec {d2 d3 : PureDex} {m2 m3 : PureMarket} {capDeb : UInt64}
    (hCr : debitCapCreditMarket d2 m2 capDeb = some (d3, m3)) :
    (d2.bucketConserved → d3.bucketConserved) ∧ (m2.pnlSolvent → m3.pnlSolvent) ∧
    (m2.potMutex → m3.potMutex) ∧ (m2.maxFrontValid → m3.maxFrontValid) ∧ (m2.frontCounterInv → m3.frontCounterInv) := by
  unfold debitCapCreditMarket at hCr; by_cases hcd : (capDeb == 0) = true
  · simp only [hcd, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hCr
    rcases hCr with ⟨rfl, rfl⟩; exact ⟨id, id, id, id, id⟩
  · simp only [hcd, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some] at hCr
    rcases hCr with ⟨dc', hSubDC, hCr'⟩
    have ⟨_, hdc⟩ := checkedSub64_some hSubDC; have hSp := pureCreditMarketFromLoser_spec hCr'
    rcases hSp with ⟨hVB, hDC, hDF, hDB, hDI, hDR, _, _, _, _, _, _, _, hPM, hMax, hFC⟩
    have hRepLe : min capDeb.toNat m2.insFronted.toNat ≤ capDeb.toNat := Nat.min_le_left _ _
    refine ⟨fun h => ?_, fun h => pureCreditMarketFromLoser_preserves_pnlSolvent h hCr', hPM, hMax, hFC⟩
    unfold PureDex.bucketConserved at h ⊢
    rw [hVB, hDC, hDF, hDB, hDI, hDR]; dsimp only at hdc ⊢; omega

theorem pureSettleFirewallLoss_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio}
    {slotIdx : Fin 8} {posPnl loss posPnl' sf : UInt64} {allowBankrupt : Bool}
    (hOk : pureSettleFirewallLoss d m p slotIdx posPnl loss allowBankrupt = some (d', m', p', posPnl', sf)) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (p.mmTotalsExact → p'.mmTotalsExact) ∧
    (∀ j : Fin 8, j ≠ slotIdx → (p'.legs j).lockedMm = (p.legs j).lockedMm) ∧
    (sf > 0 → p'.hdr.capital = 0 ∧ (p'.legs slotIdx).lockedMm = 0) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureSettleFirewallLoss at hOk
  simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Prod.exists] at hOk
  rcases hOk with ⟨m1, hM1, p2, hP2, d2, m2, sfOut, hWO, d3, m3, hCr, rfl, rfl, rfl, rfl, rfl⟩
  have hm1 : m1.realizedPool = m.realizedPool ∧ m1.insFronted = m.insFronted ∧
      m1.totalPosPnl.toNat ≤ m.totalPosPnl.toNat ∧ m1.maxFrontBps = m.maxFrontBps ∧
      m1.status = m.status ∧ m1.cumFronted = m.cumFronted ∧ m1.cumRepaid = m.cumRepaid := by
    unfold burnPosPnl at hM1; by_cases hb : (if loss < posPnl then loss else posPnl) == 0
    · simp only [hb, ↓reduceIte, Option.pure_def, Option.some.injEq] at hM1; subst hM1
      exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq] at hM1
      rcases hM1 with ⟨mp', hSub, rfl⟩; have ⟨_, hNat⟩ := checkedSub64_some hSub
      exact ⟨rfl, rfl, by dsimp only; omega, rfl, rfl, rfl, rfl⟩
  let pnlBurned := if loss < posPnl then loss else posPnl
  let rem1 := loss - pnlBurned
  let freeDeb := if rem1 < p.hdr.capital then rem1 else p.hdr.capital
  let p1 := if freeDeb > 0 then { p with hdr := { p.hdr with capital := p.hdr.capital - freeDeb } } else p
  let rem2 := rem1 - freeDeb
  let lockDeb := if rem2 < (p1.legs slotIdx).lockedMm then rem2 else (p1.legs slotIdx).lockedMm
  have hp1_mm : p.mmTotalsExact → p1.mmTotalsExact := fun hEx => by
    dsimp only [p1]; split <;> exact hEx
  have hp1_legs : p1.legs = p.legs := by by_cases hfd : freeDeb > 0 <;> simp [p1, hfd]
  have hp1_cap : p1.hdr.capital = p.hdr.capital - freeDeb := by
    dsimp only [p1]; split
    · rfl
    · have h0 : freeDeb = 0 := UInt64.toNat_inj.mp (by
        have : ¬ 0 < freeDeb.toNat := fun h => ‹¬ freeDeb > 0› (u64_lt_iff_nat.mpr h)
        rw [u64_zero_toNat]; omega)
      rw [h0, UInt64.sub_zero]
  have hLockLe : lockDeb.toNat ≤ (p1.legs slotIdx).lockedMm.toNat := by
    by_cases h : rem2 < (p1.legs slotIdx).lockedMm
    · simp [lockDeb, h, Nat.le_of_lt (u64_lt_iff_nat.mp h)]
    · simp [lockDeb, h]
  have ⟨hp2_mm, hp2_other, hp2_cap, hp2_lock⟩ := debitLegLockedMm_spec hLockLe hP2
  have ⟨hsf, hWOCons, hWOSolv, hWOPM, hWOMax, hWOFC⟩ := pureWriteOffShortfall_spec hWO; subst hsf
  have hSolvM1 : m.pnlSolvent → m1.pnlSolvent := fun h => by
    rw [PureMarket.pnlSolvent_iff_settled] at h ⊢; rw [hm1.1, hm1.2.1]; omega
  have h3 := debitCapCreditMarket_spec hCr
  refine ⟨fun h => h3.1 (hWOCons h), fun h => h3.2.1 (hWOSolv (hSolvM1 h)),
    fun h => hp2_mm (hp1_mm h), fun j hj => by rw [hp2_other j hj, hp1_legs], ?_,
    fun hPM => h3.2.2.1 (hWOPM (by unfold PureMarket.potMutex at hPM ⊢; rw [hm1.1, hm1.2.1]; exact hPM)),
    fun hMax => h3.2.2.2.1 (hWOMax (by unfold PureMarket.maxFrontValid at hMax ⊢; rw [hm1.2.2.2.1, hm1.2.1]; exact hMax)),
    fun hFC => h3.2.2.2.2 (hWOFC (fun hS => by
      have h := hFC (by rw [← hm1.2.2.2.2.1]; exact hS)
      rw [hm1.2.1, hm1.2.2.2.2.2.2, hm1.2.2.2.2.2.1]; exact h))⟩
  intro hSfPos; have hSfNat := u64_lt_iff_nat.mp hSfPos
  have hLockEq : lockDeb = (p1.legs slotIdx).lockedMm := by
    by_cases h : rem2 < (p1.legs slotIdx).lockedMm
    · exfalso
      have hL : lockDeb = rem2 := by simp [lockDeb, h]
      have hSub : (rem2 - lockDeb).toNat = 0 := by rw [hL, UInt64.sub_self]; rfl
      change 0 < (rem2 - lockDeb).toNat at hSfNat; rw [hSub] at hSfNat; exact Nat.not_lt_zero _ hSfNat
    · simp [lockDeb, h]
  have hFreeEq : freeDeb = p.hdr.capital := by
    by_cases h : rem1 < p.hdr.capital
    · exfalso
      have hF : freeDeb = rem1 := by simp [freeDeb, h]
      have hR0 : rem2 = 0 := UInt64.toNat_inj.mp (by rw [u64_zero_toNat]; change (rem1 - freeDeb).toNat = 0; rw [hF, UInt64.sub_self]; rfl)
      have hL0 : lockDeb = 0 := UInt64.toNat_inj.mp (by
        rw [u64_zero_toNat]; by_cases h2 : rem2 < (p1.legs slotIdx).lockedMm
        · have hL : lockDeb = rem2 := by simp [lockDeb, h2]
          rw [hL, hR0, u64_zero_toNat]
        · have : ¬ rem2.toNat < (p1.legs slotIdx).lockedMm.toNat := fun hc => h2 (u64_lt_iff_nat.mpr hc)
          rw [hR0, u64_zero_toNat] at this
          have hz : (p1.legs slotIdx).lockedMm = 0 := UInt64.toNat_inj.mp (by rw [u64_zero_toNat]; omega)
          have hL : lockDeb = (p1.legs slotIdx).lockedMm := by simp [lockDeb, h2]
          rw [hL, hz, u64_zero_toNat])
      have hSub0 : (rem2 - lockDeb).toNat = 0 := by rw [hR0, hL0, UInt64.sub_self]; rfl
      change 0 < (rem2 - lockDeb).toNat at hSfNat; rw [hSub0] at hSfNat; exact Nat.not_lt_zero _ hSfNat
    · simp [freeDeb, h]
  exact ⟨by rw [hp2_cap, hp1_cap, hFreeEq, UInt64.sub_self], by rw [hp2_lock, hLockEq, UInt64.sub_self]⟩

private theorem mmTotalsExact_upd_leg_same (p : PurePortfolio) (slotIdx : Fin 8) (newLeg : PureLeg)
    (hL : newLeg.lockedMm = (p.legs slotIdx).lockedMm) (hM : newLeg.cachedMm = (p.legs slotIdx).cachedMm)
    (hI : newLeg.cachedIm = (p.legs slotIdx).cachedIm) (hEx : p.mmTotalsExact) :
    ({ p with legs := fun i => if i == slotIdx then newLeg else p.legs i } : PurePortfolio).mmTotalsExact := by
  rcases hEx with ⟨h1, h2, h3⟩
  exact ⟨sum8_update_leg p.legs slotIdx _ (fun l => l.lockedMm.toNat) _ (by rw [hL, h1]),
         sum8_update_leg p.legs slotIdx _ (fun l => l.cachedMm.toNat) _ (by rw [hM, h2]),
         sum8_update_leg p.legs slotIdx _ (fun l => l.cachedIm.toNat) _ (by rw [hI, h3])⟩

private theorem pureRealizeWinnerPnl_legs_eq {d d' : PureDex} {m m' : PureMarket}
    {p p' : PurePortfolio} {posPnl ret : UInt64}
    (hOk : pureRealizeWinnerPnl d m p posPnl = some (d', m', p', ret)) : p'.legs = p.legs := by
  unfold pureRealizeWinnerPnl at hOk; by_cases h0 : posPnl == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨_, _, rfl, _⟩; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hOk; by_cases hSt : m.status != STATUS_ACTIVE
    · simp only [hSt, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨_, _, rfl, _⟩; rfl
    · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hRich : (m.realizedPool >= m.totalPosPnl && m.totalPosPnl > 0) = true
      · simp only [hRich, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩; rfl
      · simp only [hRich, Bool.false_eq_true, ↓reduceIte] at hOk; by_cases hFr : (m.maxFrontBps > 0 && m.totalPosPnl > 0) = true
        · simp only [hFr, ↓reduceIte, opt_bind_eq_some] at hOk; rcases hOk with ⟨_, _, _, _, hRF⟩
          unfold pureRealizeFrontedPnl at hRF; rcases opt_bind_eq_some.mp hRF with ⟨_, _, hRF⟩
          split at hRF
          · simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Prod.exists] at hRF
            rcases hRF with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp', _⟩; rw [← hp']
          · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hRF
            rcases hRF with ⟨_, _, rfl, _⟩; rfl
        · simp only [hFr, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨_, _, rfl, _⟩; rfl

private theorem pureSettleLegSide_spec
    {d d1 : PureDex} {m m1 : PureMarket} {p p1 : PurePortfolio}
    {slotIdx : Fin 8} {allowBankrupt : Bool} {pp1 sf1 : UInt64}
    (hS1 : pureSettleLegSide d m p slotIdx allowBankrupt = some (d1, m1, p1, pp1, sf1)) :
    (d.bucketConserved → d1.bucketConserved) ∧ (p.mmTotalsExact → p1.mmTotalsExact) ∧
    (∀ j : Fin 8, j ≠ slotIdx → (p1.legs j).lockedMm = (p.legs j).lockedMm) := by
  unfold pureSettleLegSide at hS1
  by_cases hFlat : ((p.legs slotIdx).side == SIDE_FLAT || (p.legs slotIdx).rawBasis == 0) = true
  · simp only [hFlat, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hS1
    rcases hS1 with ⟨rfl, rfl, rfl, _, _⟩; exact ⟨id, id, fun _ _ => rfl⟩
  · simp only [hFlat, Bool.false_eq_true, ↓reduceIte] at hS1
    by_cases hGain : (if (p.legs slotIdx).side == SIDE_LONG then m.kLong else m.kShort) > (p.legs slotIdx).entryK
    · simp only [hGain, ↓reduceIte] at hS1
      rcases opt_bind_eq_some.mp hS1 with ⟨_, _, hS1⟩
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hS1
      rcases hS1 with ⟨rfl, _, rfl, _, _⟩
      exact ⟨id, mmTotalsExact_upd_leg_same p slotIdx _ rfl rfl rfl,
             fun j hj => by simp only [beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte]⟩
    · simp only [hGain, ↓reduceIte] at hS1
      by_cases hLoss : (p.legs slotIdx).entryK > (if (p.legs slotIdx).side == SIDE_LONG then m.kLong else m.kShort)
      · simp only [hLoss, ↓reduceIte] at hS1
        rcases opt_bind_eq_some.mp hS1 with ⟨_, _, hS1⟩
        rcases opt_bind_eq_some.mp hS1 with ⟨⟨da, ma, pa, ppa, sfa⟩, hSFL, hS1⟩
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hS1
        rcases hS1 with ⟨rfl, _, rfl, _, _⟩
        have ⟨hC, _, hEx, hIso, _⟩ := pureSettleFirewallLoss_spec hSFL
        exact ⟨hC, fun h => mmTotalsExact_upd_leg_same pa slotIdx _ rfl rfl rfl (hEx h),
               fun j hj => by dsimp only; simp only [beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte]; exact hIso j hj⟩
      · simp only [hLoss, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hS1
        rcases hS1 with ⟨rfl, _, rfl, _, _⟩
        exact ⟨id, mmTotalsExact_upd_leg_same p slotIdx _ rfl rfl rfl,
               fun j hj => by simp only [beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte]⟩

theorem pureSettleAndRefreshLeg_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio}
    {slotIdx : Fin 8} {curSlot sf : UInt64} {allowBankrupt : Bool}
    (hOk : pureSettleAndRefreshLeg d m p slotIdx curSlot allowBankrupt = some (d', m', p', sf)) :
    (d.bucketConserved → d'.bucketConserved) ∧ (p.mmTotalsExact → p'.mmTotalsExact) ∧
    (∀ j : Fin 8, j ≠ slotIdx → (p'.legs j).lockedMm = (p.legs j).lockedMm) := by
  unfold pureSettleAndRefreshLeg at hOk
  rcases opt_bind_eq_some.mp hOk with ⟨⟨d1, m1, p1, pp1, sf1⟩, hS1, hOk⟩
  rcases opt_bind_eq_some.mp hOk with ⟨⟨d2, m2, p2, pp2⟩, hRW, hOk⟩
  rcases opt_bind_eq_some.mp hOk with ⟨p4, hSync, hOk⟩
  change some (d2, m2, p4, sf1) = some (d', m', p', sf) at hOk
  injection hOk with hOk
  have ⟨hd, hm, hp, hsf⟩ : d2 = d' ∧ m2 = m' ∧ p4 = p' ∧ sf1 = sf := by
    simpa [Prod.mk.injEq] using hOk
  subst hd hm hp hsf
  have hSide := pureSettleLegSide_spec hS1
  have ⟨_, hC2, _, hEx2, _⟩ := pureRealizeWinnerPnl_spec hRW
  have hIso2 := pureRealizeWinnerPnl_legs_eq hRW
  refine ⟨fun h => hC2 (hSide.1 h), fun h => pureSyncLegMargins_preserves_mmTotalsExact ?_ hSync, fun j hj => ?_⟩
  · exact mmTotalsExact_upd_leg_same p2 slotIdx { p2.legs slotIdx with posPnl := pp2 } rfl rfl rfl (hEx2 (hSide.2.1 h))
  · rw [pureSyncLegMargins_other_legs_lockedMm_unchanged hj hSync]
    dsimp only; simp only [beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte]
    rw [hIso2, hSide.2.2 j hj]

/-! #### 5.5 Vault Deposits & Withdrawals (`C + I + R + F + B = V`) -/

theorem pureDepositCollateral_conserves_buckets {d d' : PureDex} {p p' : PurePortfolio} {amount : UInt64}
    (hOk : pureDepositCollateral d p amount = some (d', p')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (p.mmTotalsExact → p'.mmTotalsExact) := by
  unfold pureDepositCollateral at hOk; by_cases h0 : amount == 0
  · simp [h0] at hOk
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨vb', hVB, dc', hDC, _, _, rfl, rfl⟩
    have ⟨_, hvb⟩ := checkedAdd64_some hVB; have ⟨_, hdc⟩ := checkedAdd64_some hDC
    exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, id⟩

theorem pureWithdrawCollateral_conserves_buckets {d d' : PureDex} {p p' : PurePortfolio} {amount : UInt64}
    (hOk : pureWithdrawCollateral d p amount = some (d', p')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (p.mmTotalsExact → p'.mmTotalsExact) := by
  unfold pureWithdrawCollateral at hOk; by_cases h0 : amount == 0
  · simp [h0] at hOk
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hOk
    rcases opt_bind_eq_some.mp hOk with ⟨remFree, _, hOk⟩
    rcases opt_bind_eq_some.mp hOk with ⟨totCap, _, hOk⟩
    by_cases him : totCap >= p.hdr.totalIm
    · simp only [him, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨dc', hDC, vb', hVB, rfl, rfl⟩
      have ⟨_, hdc⟩ := checkedSub64_some hDC; have ⟨_, hvb⟩ := checkedSub64_some hVB
      exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, id⟩
    · simp [him] at hOk

theorem pureDepositInsurance_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {amount : UInt64}
    (hOk : pureDepositInsurance d m amount = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureDepositInsurance at hOk; split at hOk
  · cases hOk
  · simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨_, _, di', hDI, vb', hVB, rfl, rfl⟩
    have ⟨_, hdi⟩ := checkedAdd64_some hDI; have ⟨_, hvb⟩ := checkedAdd64_some hVB
    exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, id, id, id, id⟩

theorem pureWithdrawInsurance_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {amount : UInt64}
    (hOk : pureWithdrawInsurance d m amount = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureWithdrawInsurance at hOk; split at hOk
  · cases hOk
  · simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨_, _, di', hDI, vb', hVB, rfl, rfl⟩
    have ⟨_, hdi⟩ := checkedSub64_some hDI; have ⟨_, hvb⟩ := checkedSub64_some hVB
    exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, id, id, id, id⟩

theorem pureDepositBuffer_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {amount : UInt64}
    (hOk : pureDepositBuffer d m amount = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureDepositBuffer at hOk; split at hOk
  · cases hOk
  · simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨_, _, db', hDB, vb', hVB, rfl, rfl⟩
    have ⟨_, hdb⟩ := checkedAdd64_some hDB; have ⟨_, hvb⟩ := checkedAdd64_some hVB
    exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, id, id, id, id⟩

theorem pureWithdrawBuffer_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {amount : UInt64}
    (hOk : pureWithdrawBuffer d m amount = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureWithdrawBuffer at hOk; split at hOk
  · cases hOk
  · simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨_, _, db', hDB, vb', hVB, rfl, rfl⟩
    have ⟨_, hdb⟩ := checkedSub64_some hDB; have ⟨_, hvb⟩ := checkedSub64_some hVB
    exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, id, id, id, id⟩

theorem pureClaimReward_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {reqAmt : UInt64}
    (hOk : pureClaimReward d m reqAmt = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureClaimReward at hOk; cases hRec : m.hasRewardRecipient
  · simp only [hRec, Bool.not_false, ↓reduceIte] at hOk; cases hOk
  · simp only [hRec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hC : ((if reqAmt == 0 then m.rewardAccrued else reqAmt) == 0 ||
        (if reqAmt == 0 then m.rewardAccrued else reqAmt) > m.rewardAccrued) = true
    · simp only [hC, ↓reduceIte] at hOk; cases hOk
    · simp only [hC, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨_, _, df', hDF, vb', hVB, rfl, rfl⟩
      have ⟨_, hdf⟩ := checkedSub64_some hDF; have ⟨_, hvb⟩ := checkedSub64_some hVB
      exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, id, id, id, id⟩

theorem pureVaultDeposit_conserves_buckets {b : VaultBucket} {d d' : PureDex} {m m' : PureMarket}
    {p p' : PurePortfolio} {amount : UInt64} (hOk : pureVaultDeposit b d m p amount = some (d', m', p')) :
    d.bucketConserved → d'.bucketConserved := by
  cases b <;> unfold pureVaultDeposit at hOk <;> simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hOk
  · rcases hOk with ⟨d1, p1, h, rfl, rfl, rfl⟩; exact (pureDepositCollateral_conserves_buckets h).1
  · rcases hOk with ⟨d1, m1, h, rfl, rfl, rfl⟩; exact (pureDepositInsurance_conserves_buckets h).1
  · rcases hOk with ⟨d1, m1, h, rfl, rfl, rfl⟩; exact (pureDepositBuffer_conserves_buckets h).1
  · cases hOk

theorem pureVaultWithdraw_conserves_buckets {b : VaultBucket} {d d' : PureDex} {m m' : PureMarket}
    {p p' : PurePortfolio} {amount : UInt64} (hOk : pureVaultWithdraw b d m p amount = some (d', m', p')) :
    d.bucketConserved → d'.bucketConserved := by
  cases b <;> unfold pureVaultWithdraw at hOk <;> simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hOk
  · rcases hOk with ⟨d1, p1, h, rfl, rfl, rfl⟩; exact (pureWithdrawCollateral_conserves_buckets h).1
  · rcases hOk with ⟨d1, m1, h, rfl, rfl, rfl⟩; exact (pureWithdrawInsurance_conserves_buckets h).1
  · rcases hOk with ⟨d1, m1, h, rfl, rfl, rfl⟩; exact (pureWithdrawBuffer_conserves_buckets h).1
  · rcases hOk with ⟨d1, m1, h, rfl, rfl, rfl⟩; exact (pureClaimReward_conserves_buckets h).1

/-! #### 5.6 `pureSweepResolvedDust`, `pureResolveMarket`, `pureClaimResolved` -/

private theorem sweepDustPool_spec {d d1 : PureDex} {m m1 : PureMarket}
    (hOk : sweepDustPool d m = some (d1, m1)) :
    (d.bucketConserved → d1.bucketConserved) ∧ m1.status = m.status ∧
    m1.totalPosPnl = m.totalPosPnl ∧ m1.resolvedNum = m.resolvedNum ∧
    m1.resolvedDen = m.resolvedDen ∧ m1.realizedPool = 0 := by
  unfold sweepDustPool at hOk; by_cases h0 : m.realizedPool == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; exact ⟨id, rfl, rfl, rfl, rfl, beq_iff_eq.mp h0⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hOk
    rcases opt_bind_eq_some.mp hOk with ⟨dr', hSubR, hOk⟩; have ⟨_, hdr⟩ := checkedSub64_some hSubR
    by_cases hAuth : (m.hasInsAuth || !m.hasRewardRecipient) = true
    · simp only [hAuth, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨_, _, di', hAddI, rfl, rfl⟩; have ⟨_, hdi⟩ := checkedAdd64_some hAddI
      exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hAuth, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨_, _, df', hAddF, rfl, rfl⟩; have ⟨_, hdf⟩ := checkedAdd64_some hAddF
      exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩

private theorem sweepOrphanIns_spec {d d1 : PureDex} {m m1 : PureMarket}
    (hOk : sweepOrphanIns d m = some (d1, m1)) :
    (d.bucketConserved → d1.bucketConserved) ∧ m1.status = m.status ∧
    m1.totalPosPnl = m.totalPosPnl ∧ m1.resolvedNum = m.resolvedNum ∧
    m1.resolvedDen = m.resolvedDen ∧ m1.realizedPool = m.realizedPool := by
  unfold sweepOrphanIns at hOk; by_cases hC : (!m.hasInsAuth && m.hasRewardRecipient && decide (m.insurance > 0)) = true
  · simp only [hC, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨di', hDI, _, _, df', hDF, rfl, rfl⟩
    have ⟨_, hdi⟩ := checkedSub64_some hDI; have ⟨_, hdf⟩ := checkedAdd64_some hDF
    exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; exact ⟨id, rfl, rfl, rfl, rfl, rfl⟩

private theorem sweepOrphanBuf_spec {d d1 : PureDex} {m m1 : PureMarket}
    (hOk : sweepOrphanBuf d m = some (d1, m1)) :
    (d.bucketConserved → d1.bucketConserved) ∧ m1.status = m.status ∧
    m1.totalPosPnl = m.totalPosPnl ∧ m1.resolvedNum = m.resolvedNum ∧
    m1.resolvedDen = m.resolvedDen ∧ m1.realizedPool = m.realizedPool := by
  unfold sweepOrphanBuf at hOk; by_cases hC : (!m.hasBufferAuth && decide (m.buffer > 0)) = true
  · simp only [hC, ↓reduceIte] at hOk; by_cases hR : m.hasRewardRecipient = true
    · simp only [hR, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨db', hDB, _, _, df', hDF, rfl, rfl⟩
      have ⟨_, hdb⟩ := checkedSub64_some hDB; have ⟨_, hdf⟩ := checkedAdd64_some hDF
      exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hOk; by_cases hI : m.hasInsAuth = true
      · simp only [hI, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨db', hDB, _, _, di', hDI, rfl, rfl⟩
        have ⟨_, hdb⟩ := checkedSub64_some hDB; have ⟨_, hdi⟩ := checkedAdd64_some hDI
        exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hI, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨rfl, rfl⟩; exact ⟨id, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; exact ⟨id, rfl, rfl, rfl, rfl, rfl⟩

theorem pureSweepResolvedDust_spec {d d' : PureDex} {m m' : PureMarket}
    (hOk : pureSweepResolvedDust d m = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ m'.status = m.status ∧
    m'.totalPosPnl = m.totalPosPnl ∧ m'.resolvedNum = m.resolvedNum ∧
    m'.resolvedDen = m.resolvedDen ∧ (m.totalPosPnl = 0 → m'.realizedPool = 0) ∧
    (m.totalPosPnl ≠ 0 → m'.realizedPool = m.realizedPool) := by
  unfold pureSweepResolvedDust at hOk; by_cases hP0 : m.totalPosPnl != 0
  · simp only [hP0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩; have hNe := bne_iff_ne.mp hP0
    exact ⟨id, rfl, rfl, rfl, rfl, fun hz => absurd hz hNe, fun _ => rfl⟩
  · simp only [hP0, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Prod.exists] at hOk
    have hPeq0 : m.totalPosPnl = 0 := Classical.not_not.mp (fun h => hP0 (bne_iff_ne.mpr h))
    rcases hOk with ⟨d1, m1, hS1, hS2⟩; have ⟨hC1, hSt1, hP1, hRN1, hRD1, hRP1⟩ := sweepDustPool_spec hS1
    by_cases hRes : m1.status == STATUS_RESOLVED
    · simp only [hRes, ↓reduceIte, opt_bind_eq_some, Prod.exists] at hS2; rcases hS2 with ⟨d2, m2, hI, hB⟩
      have ⟨hC2, hSt2, hP2, hRN2, hRD2, hRP2⟩ := sweepOrphanIns_spec hI
      have ⟨hC3, hSt3, hP3, hRN3, hRD3, hRP3⟩ := sweepOrphanBuf_spec hB
      exact ⟨fun h => hC3 (hC2 (hC1 h)), hSt3.trans (hSt2.trans hSt1), hP3.trans (hP2.trans hP1),
             hRN3.trans (hRN2.trans hRN1), hRD3.trans (hRD2.trans hRD1),
             fun _ => hRP3.trans (hRP2.trans hRP1), fun hne => absurd hPeq0 hne⟩
    · simp only [hRes, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hS2
      rcases hS2 with ⟨rfl, rfl⟩; exact ⟨hC1, hSt1, hP1, hRN1, hRD1, fun _ => hRP1, fun hne => absurd hPeq0 hne⟩

theorem pureResolveMarket_spec {d d' : PureDex} {m m' : PureMarket}
    (hOk : pureResolveMarket d m = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ m'.status = STATUS_RESOLVED ∧
    m'.resolvedFair ∧ m'.resolvedSolvent := by
  unfold pureResolveMarket at hOk; split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · have ⟨hCons, hSt, hP, hRN, hRD, hRP0, hRPne⟩ := pureSweepResolvedDust_spec hOk
      have hMin0 : (if m.realizedPool < (0 : UInt64) then m.realizedPool else 0) = 0 := by
        by_cases h : m.realizedPool < (0 : UInt64)
        · exfalso; have hlt := u64_lt_iff_nat.mp h; rw [u64_zero_toNat] at hlt; exact Nat.not_lt_zero _ hlt
        · simp [h]
      refine ⟨hCons, hSt, fun _ => ?_, fun _ => ?_⟩
      · rw [hRN, hRD, hP]; dsimp only; by_cases h0 : m.totalPosPnl = 0
        · rw [hRP0 h0, h0, hMin0]; simp
        · rw [hRPne h0]; refine ⟨?_, rfl⟩
          by_cases hlt : m.realizedPool < m.totalPosPnl
          · simp [hlt, Nat.min_eq_left (Nat.le_of_lt (u64_lt_iff_nat.mp hlt))]
          · have hge : m.totalPosPnl.toNat ≤ m.realizedPool.toNat := by
              have : ¬ m.realizedPool.toNat < m.totalPosPnl.toNat := fun h => hlt (u64_lt_iff_nat.mpr h); omega
            simp [hlt, Nat.min_eq_right hge]
      · rw [hRN, hRD, hP]; dsimp only; by_cases h0 : m.totalPosPnl = 0
        · rw [hRP0 h0, h0, hMin0]; simp
        · rw [hRPne h0]; by_cases hlt : m.realizedPool < m.totalPosPnl
          · simp only [hlt, ↓reduceIte]; have hltNat := u64_lt_iff_nat.mp hlt
            exact ⟨Nat.le_of_lt hltNat, Nat.le_refl _, Nat.le_of_eq (Nat.mul_comm _ _)⟩
          · have hge : m.totalPosPnl.toNat ≤ m.realizedPool.toNat := by
              have : ¬ m.realizedPool.toNat < m.totalPosPnl.toNat := fun h => hlt (u64_lt_iff_nat.mpr h); omega
            simp only [hlt, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.mul_le_mul_right _ hge⟩

theorem pureClaimResolved_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {slotIdx : Fin 8} {pay : UInt64}
    (hSolv : m.resolvedSolvent) (hOk : pureClaimResolved d m p slotIdx = some (d', m', p', pay)) :
    (d.bucketConserved → d'.bucketConserved) ∧ m'.resolvedSolvent ∧
    pay.toNat ≤ m.realizedPool.toNat ∧ m'.totalPosPnl.toNat ≤ m.totalPosPnl.toNat ∧
    ((p.legs slotIdx).posPnl > 0 → m'.totalPosPnl.toNat < m.totalPosPnl.toNat) ∧
    ((p.legs slotIdx).lockedMm = 0 → (p.legs slotIdx).cachedMm = 0 → (p.legs slotIdx).cachedIm = 0 →
      p.mmTotalsExact → p'.mmTotalsExact) := by
  unfold pureClaimResolved at hOk; by_cases hSt : m.status != STATUS_RESOLVED
  · simp [hSt] at hOk
  · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hOk
    have ⟨hNumLeDen, hTotLeDen, hProdSolv⟩ := hSolv (Classical.not_not.mp (fun h => hSt (bne_iff_ne.mpr h)))
    split at hOk
    · cases hOk
    · simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Prod.exists] at hOk
      rcases hOk with ⟨pay0, hPay, d1, m1, p1, hStep1, m2, hStep2, d3, m3, hSw, rfl, rfl, rfl, rfl⟩
      have hPaySpec : pay0.toNat * m.resolvedDen.toNat ≤ (p.legs slotIdx).posPnl.toNat * m.resolvedNum.toNat := by
        unfold claimResolvedAmt at hPay
        by_cases hz : (m.resolvedDen == 0 || (p.legs slotIdx).posPnl == 0) = true
        · simp only [hz, ↓reduceIte, Option.pure_def, Option.some.injEq] at hPay; subst hPay; simp
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hPay; exact (mulDiv64_some hPay).2.2
      have h1 : (d.bucketConserved → d1.bucketConserved) ∧ m1.realizedPool.toNat + pay0.toNat = m.realizedPool.toNat ∧
          m1.totalPosPnl = m.totalPosPnl ∧ m1.status = m.status ∧ m1.resolvedNum = m.resolvedNum ∧
          m1.resolvedDen = m.resolvedDen ∧ p1.hdr.totalLockedMm = p.hdr.totalLockedMm ∧
          p1.hdr.totalMm = p.hdr.totalMm ∧ p1.hdr.totalIm = p.hdr.totalIm ∧ p1.legs = p.legs := by
        unfold claimResolvedPay at hStep1; by_cases hp : pay0 == 0
        · simp only [hp, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hStep1
          rcases hStep1 with ⟨rfl, rfl, rfl⟩; simp [beq_iff_eq.mp hp]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def,
            Option.some.injEq, Prod.mk.injEq] at hStep1
          rcases hStep1 with ⟨mr', hMR, dr', hDR, pc', _, dc', hDC, rfl, rfl, rfl⟩
          have ⟨_, hmr⟩ := checkedSub64_some hMR; have ⟨_, hdr⟩ := checkedSub64_some hDR
          have ⟨_, hdc⟩ := checkedAdd64_some hDC
          exact ⟨fun h => by unfold PureDex.bucketConserved at h ⊢; dsimp only; omega,
                 hmr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases h1 with ⟨hC1, hMR1, hMP1, _, hRN1, hRD1, hTL1, hTM1, hTI1, hL1⟩
      have h2 : m2.realizedPool = m1.realizedPool ∧ m2.resolvedNum = m1.resolvedNum ∧
          m2.resolvedDen = m1.resolvedDen ∧ (p.legs slotIdx).posPnl.toNat ≤ m1.totalPosPnl.toNat ∧
          m2.totalPosPnl.toNat + (p.legs slotIdx).posPnl.toNat = m1.totalPosPnl.toNat := by
        unfold burnPosPnl at hStep2; by_cases hp : (p.legs slotIdx).posPnl == 0
        · simp only [hp, ↓reduceIte, Option.pure_def, Option.some.injEq] at hStep2; subst hStep2
          simp [beq_iff_eq.mp hp]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, opt_bind_eq_some, Option.pure_def, Option.some.injEq] at hStep2
          rcases hStep2 with ⟨mp', hMP, rfl⟩; have ⟨hLe, hNat⟩ := checkedSub64_some hMP
          exact ⟨rfl, rfl, rfl, hLe, hNat⟩
      rcases h2 with ⟨hMR2, hRN2, hRD2, hPosLeTot, hMP2⟩
      have hPayLePool : pay0.toNat ≤ m.realizedPool.toNat := by
        by_cases hz : m.resolvedDen.toNat = 0
        · unfold claimResolvedAmt at hPay
          have hDen0 : m.resolvedDen = 0 := UInt64.toNat_inj.mp (by rw [u64_zero_toNat]; exact hz)
          have hCond : (m.resolvedDen == 0 || (p.legs slotIdx).posPnl == 0) = true := by simp [hDen0]
          simp only [hCond, ↓reduceIte, Option.pure_def, Option.some.injEq] at hPay; subst hPay; exact Nat.zero_le _
        · have hDenPos := Nat.pos_of_ne_zero hz
          have hProd : pay0.toNat * m.resolvedDen.toNat ≤ m.realizedPool.toNat * m.resolvedDen.toNat :=
            calc pay0.toNat * m.resolvedDen.toNat
                ≤ (p.legs slotIdx).posPnl.toNat * m.resolvedNum.toNat := hPaySpec
              _ ≤ m.totalPosPnl.toNat * m.resolvedNum.toNat := Nat.mul_le_mul_right _ (by rw [← hMP1]; exact hPosLeTot)
              _ ≤ m.realizedPool.toNat * m.resolvedDen.toNat := hProdSolv
          exact Nat.le_of_mul_le_mul_right hProd hDenPos
      have ⟨hC3, _, hP3, hRN3, hRD3, _, hRPne⟩ := pureSweepResolvedDust_spec hSw
      rw [hMP1] at hMP2
      refine ⟨fun h => hC3 (hC1 h), fun _ => ?_, hPayLePool, by rw [hP3]; omega,
        fun hPos => by have := u64_lt_iff_nat.mp hPos; rw [hP3]; omega, ?_⟩
      · rw [hRN3, hRD3, hP3, hRN2, hRD2, hRN1, hRD1]; refine ⟨hNumLeDen, by omega, ?_⟩
        by_cases h0 : m2.totalPosPnl = 0
        · rw [h0, u64_zero_toNat]; simp
        · rw [hRPne h0, hMR2]
          have hProdNew : m2.totalPosPnl.toNat * m.resolvedNum.toNat +
              (p.legs slotIdx).posPnl.toNat * m.resolvedNum.toNat ≤
              m1.realizedPool.toNat * m.resolvedDen.toNat + pay0.toNat * m.resolvedDen.toNat := by
            rw [← Nat.add_mul, ← Nat.add_mul, hMP2, hMR1]; exact hProdSolv
          omega
      · intro hLock0 hMm0 hIm0 ⟨hL, hM, hI⟩
        refine ⟨sum8_update_leg p1.legs slotIdx _ (fun l => l.lockedMm.toNat) p1.hdr.totalLockedMm.toNat ?_,
                sum8_update_leg p1.legs slotIdx _ (fun l => l.cachedMm.toNat) p1.hdr.totalMm.toNat ?_,
                sum8_update_leg p1.legs slotIdx _ (fun l => l.cachedIm.toNat) p1.hdr.totalIm.toNat ?_⟩
        · rw [hTL1, hL, hL1]; simp [hLock0]
        · rw [hTM1, hM, hL1]; simp [hLock0, hMm0]
        · rw [hTI1, hI, hL1]; simp [hLock0, hIm0]

end Percolator.Verify.PureKernels
