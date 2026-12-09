/-
  Percolator.Verify.PureLiquidateAndWindDown — standalone, import-free pure-Lean model of the
  Liquidate / RefreshLeg / ClearDeadLeg / StartWindDown / ResolveMarket / ClaimResolved lifecycle
  (Program.lean `handleRefreshLeg`, `handleLiquidate`, `handleClearDeadLeg`, `handleStartWindDown`,
  `handleResolveMarket`, `handleClaimResolved`) with exact `Nat` arithmetic.

  Modelling scope (single-market / single-portfolio view of the shared accounts):
  * `C = dex.totalCapital`, `I = mkt.insurance`, `R = mkt.realizedPool`, `F = dex.totalRewards`,
    `B = mkt.buffer`, `V = dex.vault`.  `mkt.activeLegs` counts the open legs of the 8-leg portfolio.
  * Elided (they never touch the five buckets on the paths modelled): winner-gain credit /
    `realizeWinnerPnl` fronting, bilateral OI / ADL aggregate bookkeeping, SPL transfer CPIs,
    liquidator-portfolio IM check (mode 1 only records the taken-over raw basis), `sweepResolvedDust`.
  * `ClearDeadLeg` oi-zero gate for ACTIVE markets is abstracted by `bankruptMark`.
  Axioms: `[propext, Classical.choice, Quot.sound]` at most.
-/
namespace Percolator.Verify.PureLiquidateAndWindDown

def STATUS_ACTIVE : Nat := 0
def STATUS_WINDDOWN : Nat := 1
def STATUS_RESOLVED : Nat := 2
def POS_SCALE : Nat := 1000000
def ADL_ONE : Nat := 1000000000
def K_SCALE : Nat := 10000
def BPS_DEN : Nat := 10000

def mulDiv (a b d : Nat) : Nat := a * b / d
def mulDivCeil (a b d : Nat) : Nat := (a * b + (d - 1)) / d

/-! ### 8-leg sums -/
def sum8 (f : Fin 8 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
def upd {α : Type} (f : Fin 8 → α) (i : Fin 8) (v : α) : Fin 8 → α := fun j => if j = i then v else f j

theorem sum8_upd (g : Fin 8 → Nat) (i : Fin 8) (v : Nat) : sum8 (upd g i v) + g i = sum8 g + v := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;>
    first | omega | (simp (config := {decide := true}) [sum8, upd] <;> omega)

theorem le_sum8 (g : Fin 8 → Nat) (i : Fin 8) : g i ≤ sum8 g := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;>
    first | omega | (simp [sum8] <;> omega)

/-! ### Records -/
structure Leg where
  active : Bool
  flat : Bool
  isLong : Bool
  rawBasis : Nat
  entryK : Nat
  lastRefreshSlot : Nat
  bankruptMark : Bool
  lockedMm : Nat
  cachedMm : Nat
  cachedIm : Nat
  posPnl : Nat

def Leg.empty : Leg := ⟨false, true, true, 0, 0, 0, false, 0, 0, 0, 0⟩
def Leg.isOpen (l : Leg) : Bool := l.active && !l.flat && decide (0 < l.rawBasis)
def Leg.openInd (l : Leg) : Nat := if l.isOpen then 1 else 0

structure Pfl where
  capital : Nat
  legs : Fin 8 → Leg
  totalLockedMm : Nat
  totalMm : Nat
  totalIm : Nat

structure Mkt where
  status : Nat
  activeLegs : Nat
  kLong : Nat
  kShort : Nat
  markPrice : Nat
  adlLong : Nat
  adlShort : Nat
  mmBps : Nat
  imBps : Nat
  minMm : Nat
  liqFeeBps : Nat
  lastOracleSlot : Nat
  maxStaleness : Nat
  realizedPool : Nat
  insurance : Nat
  insFronted : Nat
  buffer : Nat
  totalPosPnl : Nat
  resolvedNum : Nat
  resolvedDen : Nat

structure Dex where
  vault : Nat
  totalCapital : Nat
  totalRewards : Nat

structure St where
  dex : Dex
  mkt : Mkt
  pfl : Pfl
  slot : Nat
  takeover : Nat

/-- `setLeg` rewrites leg `i`, adjusting the stored totals by exact deltas (`totalX - old + new`). -/
def setLeg (p : Pfl) (i : Fin 8) (l' : Leg) : Pfl :=
  { p with legs := upd p.legs i l'
           totalLockedMm := p.totalLockedMm - (p.legs i).lockedMm + l'.lockedMm
           totalMm := p.totalMm - (p.legs i).cachedMm + l'.cachedMm
           totalIm := p.totalIm - (p.legs i).cachedIm + l'.cachedIm }

def countOpen (p : Pfl) : Nat := sum8 (fun j => (p.legs j).openInd)

/-! ### Invariants -/
def bucketConserved (s : St) : Prop :=
  s.dex.totalCapital + s.mkt.insurance + s.mkt.realizedPool + s.dex.totalRewards + s.mkt.buffer = s.dex.vault
def mktPnlSolvent (s : St) : Prop :=
  s.mkt.totalPosPnl ≤ s.mkt.realizedPool + s.mkt.insFronted ∧ s.mkt.insFronted ≤ s.mkt.insurance
def pflMmExact (p : Pfl) : Prop :=
  p.totalLockedMm = sum8 (fun j => (p.legs j).lockedMm) ∧
  p.totalMm = sum8 (fun j => (p.legs j).cachedMm) ∧
  p.totalIm = sum8 (fun j => (p.legs j).cachedIm)
def capCovered (s : St) : Prop := s.pfl.capital + s.pfl.totalLockedMm ≤ s.dex.totalCapital
def Inv (s : St) : Prop := bucketConserved s ∧ capCovered s ∧ pflMmExact s.pfl
def activeLegsExact (s : St) : Prop := s.mkt.activeLegs = countOpen s.pfl
/-- A leg is clearable in one step once refreshed in the current slot (so the `sf > 0` freshness gate passes). -/
def clearableLeg (s : St) (j : Fin 8) : Prop := (s.pfl.legs j).lastRefreshSlot = s.slot
def windDownReadyInv (s : St) : Prop :=
  activeLegsExact s ∧ (s.mkt.status = STATUS_WINDDOWN → ∀ j, (s.pfl.legs j).isOpen = true → clearableLeg s j)
/-- Pro-rata claim solvency: `P⁺ · num ≤ R · den` once resolved. -/
def resolvedInv (s : St) : Prop :=
  s.mkt.status = STATUS_RESOLVED → s.mkt.totalPosPnl * s.mkt.resolvedNum ≤ s.mkt.realizedPool * s.mkt.resolvedDen

theorem sum8_upd_leg (legs : Fin 8 → Leg) (i : Fin 8) (l' : Leg) (g : Leg → Nat) :
    sum8 (fun j => g (upd legs i l' j)) + g (legs i) = sum8 (fun j => g (legs j)) + g l' := by
  have h : (fun j => g (upd legs i l' j)) = upd (fun j => g (legs j)) i (g l') := by
    funext j; simp only [upd]; split <;> rfl
  rw [h]; exact sum8_upd (fun j => g (legs j)) i (g l')

theorem setLeg_exact {p : Pfl} (h : pflMmExact p) (i : Fin 8) (l' : Leg) : pflMmExact (setLeg p i l') := by
  obtain ⟨h1, h2, h3⟩ := h
  have a1 := sum8_upd_leg p.legs i l' Leg.lockedMm
  have a2 := sum8_upd_leg p.legs i l' Leg.cachedMm
  have a3 := sum8_upd_leg p.legs i l' Leg.cachedIm
  have b1 := le_sum8 (fun j => (p.legs j).lockedMm) i
  have b2 := le_sum8 (fun j => (p.legs j).cachedMm) i
  have b3 := le_sum8 (fun j => (p.legs j).cachedIm) i
  refine ⟨?_, ?_, ?_⟩ <;> simp only [setLeg] <;> omega

theorem leg_lock_le {p : Pfl} (h : pflMmExact p) (i : Fin 8) : (p.legs i).lockedMm ≤ p.totalLockedMm := by
  rw [h.1]; exact le_sum8 (fun j => (p.legs j).lockedMm) i

theorem setLeg_count (p : Pfl) (i : Fin 8) (l' : Leg) :
    countOpen (setLeg p i l') + (p.legs i).openInd = countOpen p + l'.openInd :=
  sum8_upd_leg p.legs i l' Leg.openInd

theorem setLeg_other (p : Pfl) (i j : Fin 8) (l' : Leg) (h : j ≠ i) : (setLeg p i l').legs j = p.legs j := by
  simp [setLeg, upd, h]

theorem setLeg_self (p : Pfl) (i : Fin 8) (l' : Leg) : (setLeg p i l').legs i = l' := by
  simp [setLeg, upd]

/-! ### Exact arithmetic helpers (Program.lean `computeMarginWithFloor`, `settleAndRefreshLeg`, ...) -/
def sideK (m : Mkt) (l : Leg) : Nat := if l.isLong then m.kLong else m.kShort
def sideAdl (m : Mkt) (l : Leg) : Nat := if l.isLong then m.adlLong else m.adlShort
def legLoss (m : Mkt) (l : Leg) : Nat :=
  if sideK m l < l.entryK then mulDivCeil l.rawBasis (l.entryK - sideK m l) (POS_SCALE * K_SCALE) else 0
def curLoss (m : Mkt) (l : Leg) : Nat := if l.isOpen then legLoss m l else 0
def marginFloor (m : Mkt) (eff bps : Nat) : Nat :=
  if eff = 0 then 0 else
    let r := mulDivCeil (mulDivCeil eff m.markPrice POS_SCALE) bps BPS_DEN
    if r < m.minMm then m.minMm else r

/-- `creditMarketFromLoser`: repay `insFronted` senior to `insurance`, remainder to `realizedPool`. -/
def routeToMarket (m : Mkt) (c : Nat) : Mkt :=
  { m with insFronted := m.insFronted - min c m.insFronted
           insurance := m.insurance + min c m.insFronted
           realizedPool := m.realizedPool + (c - min c m.insFronted) }

/-- `syncLegMargins`: recompute cached MM/IM, stamp `lastRefreshSlot`, clear `bankruptMark`,
    rebalance the per-leg `lockedMm` against shared free `capital`. -/
def syncLeg (s : St) (i : Fin 8) : St :=
  let l := s.pfl.legs i
  let eff := mulDiv l.rawBasis (sideAdl s.mkt l) ADL_ONE
  let act := !l.flat && decide (0 < l.rawBasis)
  let mm0 := marginFloor s.mkt eff s.mkt.mmBps
  let im0 := marginFloor s.mkt eff s.mkt.imBps
  let newMm := if act && mm0 < s.mkt.minMm then s.mkt.minMm else mm0
  let newIm := if act && im0 < s.mkt.minMm then s.mkt.minMm else im0
  let cap := s.pfl.capital
  let lock' := if l.lockedMm > newMm then newMm else l.lockedMm + min (newMm - l.lockedMm) cap
  let cap' := if l.lockedMm > newMm then cap + (l.lockedMm - newMm) else cap - min (newMm - l.lockedMm) cap
  let l' := { l with cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := s.slot,
                     bankruptMark := false, lockedMm := lock' }
  { s with pfl := { setLeg s.pfl i l' with capital := cap' } }

/-- `freeLegIfEmpty`. -/
def freeIfEmpty (s : St) (i : Fin 8) : St :=
  let l := s.pfl.legs i
  if l.active = true ∧ l.flat = true ∧ l.rawBasis = 0 ∧ l.posPnl = 0 ∧ l.lockedMm = 0 then
    { s with pfl := setLeg s.pfl i Leg.empty } else s

/-- `debitLegRaw`. -/
def debitLeg (s : St) (i : Fin 8) (rawSub : Nat) : St :=
  let l := s.pfl.legs i
  let rRem := l.rawBasis - rawSub
  let s1 := { s with pfl := setLeg s.pfl i { l with rawBasis := rRem, flat := l.flat || decide (rRem = 0) }
                     mkt := { s.mkt with activeLegs := s.mkt.activeLegs - (if rRem = 0 then 1 else 0) } }
  syncLeg s1 i

/-- Post-waterfall state (before `syncLeg`) for burned pnl / free debit / lock debit / shortfall. -/
def settleApply (s : St) (i : Fin 8) (burned freeDeb lockDeb sf : Nat) : St :=
  let l := s.pfl.legs i
  let capDeb := freeDeb + lockDeb
  let c := min sf s.mkt.buffer
  let l1 := { l with posPnl := l.posPnl - burned, lockedMm := l.lockedMm - lockDeb,
                     entryK := if l.isOpen then sideK s.mkt l else l.entryK }
  let m1 := routeToMarket (routeToMarket
    { s.mkt with buffer := s.mkt.buffer - c, totalPosPnl := s.mkt.totalPosPnl - burned } c) capDeb
  { s with dex := { s.dex with totalCapital := s.dex.totalCapital - capDeb },
           mkt := { m1 with status := if 0 < sf ∧ m1.status = STATUS_ACTIVE ∧ m1.buffer = 0
                                      then STATUS_WINDDOWN else m1.status },
           pfl := { setLeg s.pfl i l1 with capital := s.pfl.capital - freeDeb } }

/-- `settleAndRefreshLeg` (loss waterfall: burn `posPnl` → free capital → this leg's `lockedMm` →
    buffer write-off via `creditMarketFromLoser`).  `allowBankrupt = false` aborts on any shortfall. -/
def settleLeg (s : St) (i : Fin 8) (allowBankrupt : Bool) : Option (St × Nat) :=
  let l := s.pfl.legs i
  let loss := curLoss s.mkt l
  let burned := min loss l.posPnl
  let rem1 := loss - burned
  let freeDeb := min rem1 s.pfl.capital
  let rem2 := rem1 - freeDeb
  let lockDeb := min rem2 l.lockedMm
  let sf := rem2 - lockDeb
  if 0 < sf ∧ allowBankrupt = false then none
  else some (syncLeg (settleApply s i burned freeDeb lockDeb sf) i, sf)

/-- Flat capped liquidation fee debit: free capital first, then this leg's `lockedMm`; leaves the vault. -/
def applyFee (s : St) (i : Fin 8) (fee : Nat) : St :=
  let l := s.pfl.legs i
  let feeFree := min fee s.pfl.capital
  { s with dex := { s.dex with vault := s.dex.vault - fee, totalCapital := s.dex.totalCapital - fee },
           pfl := { setLeg s.pfl i { l with lockedMm := l.lockedMm - (fee - feeFree) } with
                    capital := s.pfl.capital - feeFree } }

def allFresh (s : St) : Prop := ∀ j, (s.pfl.legs j).isOpen = true → (s.pfl.legs j).lastRefreshSlot = s.slot

instance (s : St) : Decidable (allFresh s) := by unfold allFresh; infer_instance

/-! ### Pure transitions -/

/-- Op 10 `RefreshLeg` (`optFlag = 2` stamps `bankruptMark`, `optFlag = 0` normal settle+sync). -/
def pureOp10RefreshLeg (s : St) (i : Fin 8) (optFlag : Nat) : Option St :=
  let l := s.pfl.legs i
  if (s.mkt.status = STATUS_ACTIVE ∨ s.mkt.status = STATUS_WINDDOWN) ∧ l.active = true then
    if optFlag = 2 then
      if l.isOpen = true ∧ sideK s.mkt l < l.entryK ∧
          l.posPnl + s.pfl.capital + l.lockedMm < legLoss s.mkt l then
        some { s with pfl := setLeg s.pfl i { l with bankruptMark := true, lastRefreshSlot := s.slot } }
      else none
    else if optFlag = 0 then
      match settleLeg s i false with
      | none => none
      | some (s1, _) => some (freeIfEmpty s1 i)
    else none
  else none

structure LiqResult where
  st : St
  liqFee : Nat
  maxFee : Nat
  freeCap : Nat
  legLock : Nat
  rawClose : Nat

/-- Bug 1C: bankrupt / zero-backed / full-request ⇒ close the whole leg. -/
def closeQty (sf freeCap legLock rawB reqQty : Nat) : Nat :=
  if 0 < sf ∨ (freeCap = 0 ∧ legLock = 0) ∨ reqQty = 0 ∨ rawB ≤ reqQty then rawB else reqQty
def capFee (maxFee availCap : Nat) : Nat := if maxFee < availCap then maxFee else availCap

/-- Fee debit, optional mode-1 takeover credit, victim-leg debit & free-if-empty. -/
def liqTail (s1 : St) (i : Fin 8) (mode fee rawClose : Nat) : St :=
  let s2 := applyFee s1 i fee
  let s3 := if mode = 1 then { s2 with takeover := s2.takeover + rawClose } else s2
  freeIfEmpty (debitLeg s3 i rawClose) i

/-- Op 12 `Liquidate` (`mode 0` full/partial + Pure ADL, `mode 1` liquidator takeover). -/
def pureOp12Liquidate (s : St) (i : Fin 8) (mode reqQty : Nat) : Option LiqResult :=
  if mode ≤ 1 ∧ s.mkt.status = STATUS_ACTIVE ∧ s.slot ≤ s.mkt.lastOracleSlot + s.mkt.maxStaleness ∧
      (s.pfl.legs i).isOpen = true then
    match settleLeg s i (decide (mode = 0)) with
    | none => none
    | some (s1, sf) =>
      let l1 := s1.pfl.legs i
      let freeCap := s1.pfl.capital
      let legLock := l1.lockedMm
      let availCap := freeCap + legLock
      let rawB := l1.rawBasis
      let rawClose := closeQty sf freeCap legLock rawB reqQty
      let remRaw := rawB - rawClose
      let closeEff := mulDiv rawClose (sideAdl s1.mkt l1) ADL_ONE
      let notional := mulDivCeil closeEff s1.mkt.markPrice POS_SCALE
      let maxFee := mulDiv notional s1.mkt.liqFeeBps BPS_DEN
      let liqFee := capFee maxFee availCap
      let remEff := mulDiv remRaw (sideAdl s1.mkt l1) ADL_ONE
      let remMm := marginFloor s1.mkt remEff s1.mkt.mmBps
      let postAvail := availCap - liqFee
      let postEq := postAvail + l1.posPnl
      if allFresh s1 ∧ (0 < sf ∨ availCap + l1.posPnl < l1.cachedMm) ∧ (mode = 1 ∨ 0 < sf) ∧
          (0 < remRaw → 0 < remEff ∧ 0 < postAvail ∧ remMm ≤ postEq ∧ s1.mkt.minMm ≤ remMm) then
        some ⟨liqTail s1 i mode liqFee rawClose, liqFee, maxFee, freeCap, legLock, rawClose⟩
      else none
  else none

def closeLeg (l : Leg) : Leg := { l with flat := true, rawBasis := 0 }

/-- Close the cleared leg (side := FLAT, rawBasis := 0), decrement `activeLegs`, resync & free. -/
def clearTail (s1 : St) (i : Fin 8) : St :=
  let l1 := s1.pfl.legs i
  let s2 := { s1 with pfl := setLeg s1.pfl i (closeLeg l1),
                      mkt := { s1.mkt with activeLegs := s1.mkt.activeLegs - 1 } }
  freeIfEmpty (syncLeg s2 i) i

/-- Op 13 `ClearDeadLeg` (WINDDOWN / RESOLVED, or ACTIVE with a probed-bankrupt leg). -/
def pureOp13ClearDeadLeg (s : St) (i : Fin 8) : Option St :=
  let l := s.pfl.legs i
  if (s.mkt.status = STATUS_WINDDOWN ∨ s.mkt.status = STATUS_RESOLVED ∨
        (s.mkt.status = STATUS_ACTIVE ∧ l.bankruptMark = true)) ∧ l.isOpen = true ∧ 0 < s.mkt.activeLegs then
    match settleLeg s i true with
    | none => none
    | some (s1, sf) =>
      if 0 < sf → allFresh s1 then
        some (clearTail s1 i)
      else none
  else none

/-- Op 14 `StartWindDown` (permissionless stale-oracle). -/
def pureOp14StartWindDown (s : St) : Option St :=
  let age := if s.mkt.lastOracleSlot ≤ s.slot then s.slot - s.mkt.lastOracleSlot else 0
  if s.mkt.status = STATUS_ACTIVE ∧ s.mkt.maxStaleness < age then
    some { s with mkt := { s.mkt with status := STATUS_WINDDOWN } }
  else none

/-- Op 16 `ResolveMarket`. -/
def pureOp16ResolveMarket (s : St) : Option St :=
  if s.mkt.status = STATUS_WINDDOWN ∧ s.mkt.activeLegs = 0 then
    some { s with mkt := { s.mkt with resolvedNum := min s.mkt.realizedPool s.mkt.totalPosPnl,
                                      resolvedDen := s.mkt.totalPosPnl, status := STATUS_RESOLVED,
                                      insFronted := 0 } }
  else none

/-- Pro-rata payout `posPnl * resolvedNum / resolvedDen`. -/
def claimPay (s : St) (i : Fin 8) : Nat :=
  let l := s.pfl.legs i
  if s.mkt.resolvedDen = 0 ∨ l.posPnl = 0 then 0 else l.posPnl * s.mkt.resolvedNum / s.mkt.resolvedDen

/-- Claim bookkeeping: `R -= pay`, `C += pay`, `capital += pay`, `P⁺ -= posPnl`, `posPnl := 0`. -/
def claimApply (s : St) (i : Fin 8) (pay : Nat) : St :=
  let l := s.pfl.legs i
  { s with dex := { s.dex with totalCapital := s.dex.totalCapital + pay },
           mkt := { s.mkt with realizedPool := s.mkt.realizedPool - pay,
                               totalPosPnl := s.mkt.totalPosPnl - l.posPnl },
           pfl := { setLeg s.pfl i { l with posPnl := 0 } with capital := s.pfl.capital + pay } }

/-- Op 17 `ClaimResolved`. -/
def pureOp17ClaimResolved (s : St) (i : Fin 8) : Option St :=
  let l := s.pfl.legs i
  if s.mkt.status = STATUS_RESOLVED ∧ l.active = true ∧ l.flat = true ∧ l.rawBasis = 0 ∧
      l.posPnl ≤ s.mkt.totalPosPnl then
    some (freeIfEmpty (claimApply s i (claimPay s i)) i)
  else none

/-- Op 0 `InitDex` (empty vault). -/
def pureOp0InitDex : Dex := ⟨0, 0, 0⟩

/-- Op 2 `CreateMarket` on a fresh dex: empty ACTIVE market, empty portfolio. -/
def pureOp2CreateMarket (d : Dex) (slot lastOracle maxStale minMm : Nat) : St :=
  { dex := d, slot := slot, takeover := 0
    pfl := ⟨0, fun _ => Leg.empty, 0, 0, 0⟩
    mkt := ⟨STATUS_ACTIVE, 0, 0, 0, 0, ADL_ONE, ADL_ONE, 0, 0, minMm, 0, lastOracle, maxStale, 0, 0, 0, 0, 0, 0, 0⟩ }

/-! ### Component lemmas -/
theorem routeToMarket_sum (m : Mkt) (c : Nat) :
    (routeToMarket m c).insurance + (routeToMarket m c).realizedPool = m.insurance + m.realizedPool + c := by
  simp only [routeToMarket]; omega

theorem syncLeg_other (s : St) (i j : Fin 8) (h : j ≠ i) : (syncLeg s i).pfl.legs j = s.pfl.legs j := by
  simp [syncLeg, setLeg, upd, h]

theorem syncLeg_inv {s : St} (h : Inv s) (i : Fin 8) : Inv (syncLeg s i) := by
  obtain ⟨hb, hc, he⟩ := h
  have hle := leg_lock_le he i
  refine ⟨hb, ?_, setLeg_exact he i _⟩
  simp only [capCovered, syncLeg, setLeg] at hc ⊢
  split <;> split <;> omega

theorem freeIfEmpty_inv {s : St} (h : Inv s) (i : Fin 8) : Inv (freeIfEmpty s i) := by
  by_cases hc : (s.pfl.legs i).active = true ∧ (s.pfl.legs i).flat = true ∧ (s.pfl.legs i).rawBasis = 0 ∧
      (s.pfl.legs i).posPnl = 0 ∧ (s.pfl.legs i).lockedMm = 0
  · obtain ⟨hb, hcc, he⟩ := h
    have : freeIfEmpty s i = { s with pfl := setLeg s.pfl i Leg.empty } := by simp [freeIfEmpty, hc]
    rw [this]
    refine ⟨hb, ?_, setLeg_exact he i _⟩
    simp only [capCovered, setLeg, Leg.empty] at hcc ⊢
    omega
  · simp [freeIfEmpty, hc]; exact h

theorem debitLeg_inv {s : St} (h : Inv s) (i : Fin 8) (r : Nat) : Inv (debitLeg s i r) := by
  unfold debitLeg
  apply syncLeg_inv
  obtain ⟨hb, hc, he⟩ := h
  have hle := leg_lock_le he i
  refine ⟨hb, ?_, setLeg_exact he i _⟩
  simp only [capCovered, setLeg] at hc ⊢
  omega

theorem applyFee_inv {s : St} (h : Inv s) (i : Fin 8) (fee : Nat)
    (hfee : fee ≤ s.pfl.capital + (s.pfl.legs i).lockedMm) : Inv (applyFee s i fee) := by
  obtain ⟨hb, hc, he⟩ := h
  have hle := leg_lock_le he i
  refine ⟨?_, ?_, setLeg_exact he i _⟩
  · simp only [bucketConserved, capCovered, applyFee] at hb hc ⊢; omega
  · simp only [capCovered, applyFee, setLeg] at hc ⊢; omega

theorem settleApply_inv {s : St} (h : Inv s) (i : Fin 8) (burned freeDeb lockDeb sf : Nat)
    (h1 : freeDeb ≤ s.pfl.capital) (h2 : lockDeb ≤ (s.pfl.legs i).lockedMm) :
    Inv (settleApply s i burned freeDeb lockDeb sf) := by
  obtain ⟨hb, hc, he⟩ := h
  have hle := leg_lock_le he i
  refine ⟨?_, ?_, setLeg_exact he i _⟩
  · simp only [bucketConserved, capCovered, settleApply, routeToMarket] at hb hc ⊢; omega
  · simp only [capCovered, settleApply, setLeg] at hc ⊢; omega

theorem settleLeg_inv {s s1 : St} {sf : Nat} {b : Bool} (h : Inv s) (i : Fin 8)
    (hs : settleLeg s i b = some (s1, sf)) : Inv s1 := by
  unfold settleLeg at hs
  dsimp only at hs
  split at hs
  · exact absurd hs (by simp)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact syncLeg_inv (settleApply_inv h i _ _ _ _ (by omega) (by omega)) i

/-! ### Frame lemmas -/
theorem countOpen_capital (p : Pfl) (c : Nat) : countOpen { p with capital := c } = countOpen p := rfl

theorem setLeg_count' (p : Pfl) (i : Fin 8) (l' : Leg) (h : l'.openInd = (p.legs i).openInd) :
    countOpen (setLeg p i l') = countOpen p := by
  have := setLeg_count p i l'; omega

theorem syncLeg_slot (s : St) (i : Fin 8) : (syncLeg s i).slot = s.slot := rfl
theorem syncLeg_mkt (s : St) (i : Fin 8) : (syncLeg s i).mkt = s.mkt := rfl
theorem syncLeg_dex (s : St) (i : Fin 8) : (syncLeg s i).dex = s.dex := rfl
theorem syncLeg_fresh (s : St) (i : Fin 8) : ((syncLeg s i).pfl.legs i).lastRefreshSlot = s.slot := by
  simp [syncLeg, setLeg, upd]
theorem syncLeg_isOpen (s : St) (i : Fin 8) : ((syncLeg s i).pfl.legs i).isOpen = (s.pfl.legs i).isOpen := by
  simp [syncLeg, setLeg, upd, Leg.isOpen]
theorem syncLeg_count (s : St) (i : Fin 8) : countOpen (syncLeg s i).pfl = countOpen s.pfl := by
  unfold syncLeg; dsimp only; rw [countOpen_capital]
  apply setLeg_count'; simp [Leg.openInd, Leg.isOpen]

theorem freeIfEmpty_other (s : St) (i j : Fin 8) (h : j ≠ i) :
    (freeIfEmpty s i).pfl.legs j = s.pfl.legs j := by
  unfold freeIfEmpty; dsimp only; split
  · simp [setLeg, upd, h]
  · rfl
theorem freeIfEmpty_self (s : St) (i : Fin 8) :
    (freeIfEmpty s i).pfl.legs i = s.pfl.legs i ∨ (freeIfEmpty s i).pfl.legs i = Leg.empty := by
  unfold freeIfEmpty; dsimp only; split
  · right; simp [setLeg, upd]
  · left; rfl
theorem freeIfEmpty_mkt (s : St) (i : Fin 8) : (freeIfEmpty s i).mkt = s.mkt := by
  unfold freeIfEmpty; dsimp only; split <;> rfl
theorem freeIfEmpty_slot (s : St) (i : Fin 8) : (freeIfEmpty s i).slot = s.slot := by
  unfold freeIfEmpty; dsimp only; split <;> rfl
theorem freeIfEmpty_dex (s : St) (i : Fin 8) : (freeIfEmpty s i).dex = s.dex := by
  unfold freeIfEmpty; dsimp only; split <;> rfl
theorem freeIfEmpty_count (s : St) (i : Fin 8) (h : (s.pfl.legs i).isOpen = false) :
    countOpen (freeIfEmpty s i).pfl = countOpen s.pfl := by
  unfold freeIfEmpty; dsimp only; split
  · apply setLeg_count'
    have e : Leg.empty.isOpen = false := by simp [Leg.isOpen, Leg.empty]
    simp [Leg.openInd, h, e]
  · rfl

theorem settleApply_other (s : St) (i j : Fin 8) (a b c d : Nat) (h : j ≠ i) :
    (settleApply s i a b c d).pfl.legs j = s.pfl.legs j := by
  simp [settleApply, setLeg, upd, h]
theorem settleApply_slot (s : St) (i : Fin 8) (a b c d : Nat) : (settleApply s i a b c d).slot = s.slot := rfl
theorem settleApply_activeLegs (s : St) (i : Fin 8) (a b c d : Nat) :
    (settleApply s i a b c d).mkt.activeLegs = s.mkt.activeLegs := by
  simp [settleApply, routeToMarket]
theorem settleApply_isOpen (s : St) (i : Fin 8) (a b c d : Nat) :
    ((settleApply s i a b c d).pfl.legs i).isOpen = (s.pfl.legs i).isOpen := by
  simp [settleApply, setLeg, upd, Leg.isOpen]
theorem settleApply_count (s : St) (i : Fin 8) (a b c d : Nat) :
    countOpen (settleApply s i a b c d).pfl = countOpen s.pfl := by
  unfold settleApply; dsimp only; rw [countOpen_capital]
  apply setLeg_count'; simp [Leg.openInd, Leg.isOpen]
theorem settleApply_winddown (s : St) (i : Fin 8) (a b c d : Nat) (h : s.mkt.status = STATUS_WINDDOWN) :
    (settleApply s i a b c d).mkt.status = STATUS_WINDDOWN := by
  simp [settleApply, routeToMarket, h, STATUS_WINDDOWN, STATUS_ACTIVE]

theorem settleLeg_form {s s1 : St} {sf : Nat} {b : Bool} (hs : settleLeg s i b = some (s1, sf)) :
    ∃ x y z w, s1 = syncLeg (settleApply s i x y z w) i := by
  unfold settleLeg at hs; dsimp only at hs
  split at hs
  · exact absurd hs (by simp)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    exact ⟨_, _, _, _, hs.1.symm⟩

theorem settleLeg_total {s : St} (i : Fin 8) : ∃ r, settleLeg s i true = some r := by
  unfold settleLeg; dsimp only; split
  · rename_i h; exact absurd h.2 (by simp)
  · exact ⟨_, rfl⟩

/-! ### Solvency strengthening: `P⁺ + insFronted ≤ R` is inductive and implies `mktPnlSolvent`. -/
def mktPnlBacked (s : St) : Prop :=
  s.mkt.totalPosPnl + s.mkt.insFronted ≤ s.mkt.realizedPool ∧ s.mkt.insFronted ≤ s.mkt.insurance

theorem mktPnlBacked_solvent {s : St} (h : mktPnlBacked s) : mktPnlSolvent s := by
  unfold mktPnlBacked at h; unfold mktPnlSolvent; omega

theorem settleApply_backed {s : St} (h : mktPnlBacked s) (i : Fin 8) (a b c d : Nat) :
    mktPnlBacked (settleApply s i a b c d) := by
  simp only [mktPnlBacked, settleApply, routeToMarket] at h ⊢; omega

theorem applyFee_mkt (s : St) (i : Fin 8) (f : Nat) : (applyFee s i f).mkt = s.mkt := rfl
theorem applyFee_slot (s : St) (i : Fin 8) (f : Nat) : (applyFee s i f).slot = s.slot := rfl
theorem applyFee_other (s : St) (i j : Fin 8) (f : Nat) (h : j ≠ i) :
    (applyFee s i f).pfl.legs j = s.pfl.legs j := by simp [applyFee, setLeg, upd, h]

theorem liqTail_inv {s1 : St} (h : Inv s1) (i : Fin 8) (mode fee rc : Nat)
    (hfee : fee ≤ s1.pfl.capital + (s1.pfl.legs i).lockedMm) : Inv (liqTail s1 i mode fee rc) := by
  unfold liqTail; dsimp only
  have h2 := applyFee_inv h i fee hfee
  have h3 : Inv (if mode = 1 then { applyFee s1 i fee with takeover := (applyFee s1 i fee).takeover + rc }
                  else applyFee s1 i fee) := by split <;> exact h2
  exact freeIfEmpty_inv (debitLeg_inv h3 i rc) i

theorem liqTail_backed {s1 : St} (h : mktPnlBacked s1) (i : Fin 8) (mode fee rc : Nat) :
    mktPnlBacked (liqTail s1 i mode fee rc) := by
  unfold liqTail; dsimp only
  have e := freeIfEmpty_mkt (debitLeg (if mode = 1 then { applyFee s1 i fee with takeover := (applyFee s1 i fee).takeover + rc }
                  else applyFee s1 i fee) i rc) i
  unfold mktPnlBacked at h ⊢
  rw [e]
  split <;> simp [debitLeg, syncLeg, applyFee] <;> omega

theorem liqTail_other (s1 : St) (i j : Fin 8) (mode fee rc : Nat) (h : j ≠ i) :
    (liqTail s1 i mode fee rc).pfl.legs j = s1.pfl.legs j := by
  unfold liqTail; dsimp only
  rw [freeIfEmpty_other _ _ _ h]; unfold debitLeg; rw [syncLeg_other _ _ _ h]
  split <;> simp [setLeg, upd, h, applyFee]

theorem liqTail_slot (s1 : St) (i : Fin 8) (mode fee rc : Nat) : (liqTail s1 i mode fee rc).slot = s1.slot := by
  unfold liqTail; dsimp only; rw [freeIfEmpty_slot]; unfold debitLeg; rw [syncLeg_slot]; split <;> rfl

theorem liqTail_fresh {s1 : St} (h : allFresh s1) (i : Fin 8) (mode fee rc : Nat) :
    allFresh (liqTail s1 i mode fee rc) := by
  intro j hj
  rw [liqTail_slot]
  by_cases hji : j = i
  · subst hji
    have key : ∀ e : Leg, (liqTail s1 j mode fee rc).pfl.legs j = e → e.isOpen = true →
        e = (debitLeg (if mode = 1 then { applyFee s1 j fee with takeover := (applyFee s1 j fee).takeover + rc }
                  else applyFee s1 j fee) j rc).pfl.legs j := by
      intro e he hopen
      unfold liqTail at he; dsimp only at he
      rcases freeIfEmpty_self (debitLeg (if mode = 1 then { applyFee s1 j fee with takeover := (applyFee s1 j fee).takeover + rc }
                  else applyFee s1 j fee) j rc) j with e2 | e2
      · rw [e2] at he; exact he.symm
      · rw [e2] at he; subst he; simp [Leg.isOpen, Leg.empty] at hopen
    have k2 := key _ rfl hj
    rw [k2]
    unfold debitLeg
    rw [syncLeg_fresh]; split <;> rfl
  · rw [liqTail_other _ _ _ _ _ _ hji] at hj ⊢
    exact h j hj

/-! ### Liquidate structure -/
theorem liq_struct {s : St} {i : Fin 8} {mode q : Nat} {r : LiqResult}
    (h : pureOp12Liquidate s i mode q = some r) :
    ∃ s1 sf, settleLeg s i (decide (mode = 0)) = some (s1, sf) ∧ allFresh s1 ∧
      r.st = liqTail s1 i mode r.liqFee r.rawClose ∧
      r.freeCap = s1.pfl.capital ∧ r.legLock = (s1.pfl.legs i).lockedMm ∧
      r.maxFee = mulDiv (mulDivCeil (mulDiv r.rawClose (sideAdl s1.mkt (s1.pfl.legs i)) ADL_ONE)
                  s1.mkt.markPrice POS_SCALE) s1.mkt.liqFeeBps BPS_DEN ∧
      r.liqFee = capFee r.maxFee (r.freeCap + r.legLock) ∧
      (s.pfl.legs i).isOpen = true := by
  unfold pureOp12Liquidate at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i s1 sf hs
      dsimp only at h
      split at h
      · rename_i hc2
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨s1, sf, hs, hc2.1, rfl, rfl, rfl, rfl, rfl, hc.2.2.2⟩
      · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem capFee_eq_min (a b : Nat) : capFee a b = min a b := by
  unfold capFee; split <;> omega

theorem settleLeg_other {s s1 : St} {sf : Nat} {b : Bool} {i j : Fin 8} (h : settleLeg s i b = some (s1, sf))
    (hj : j ≠ i) : s1.pfl.legs j = s.pfl.legs j := by
  obtain ⟨x, y, z, w, rfl⟩ := settleLeg_form h
  rw [syncLeg_other _ _ _ hj, settleApply_other _ _ _ _ _ _ _ hj]

theorem settleLeg_slot {s s1 : St} {sf : Nat} {b : Bool} {i : Fin 8} (h : settleLeg s i b = some (s1, sf)) :
    s1.slot = s.slot := by
  obtain ⟨x, y, z, w, rfl⟩ := settleLeg_form h; rfl

theorem settleLeg_vault {s s1 : St} {sf : Nat} {b : Bool} {i : Fin 8} (h : settleLeg s i b = some (s1, sf)) :
    s1.dex.vault = s.dex.vault := by
  obtain ⟨x, y, z, w, rfl⟩ := settleLeg_form h; rfl

theorem settleLeg_backed {s s1 : St} {sf : Nat} {b : Bool} {i : Fin 8} (hb : mktPnlBacked s)
    (h : settleLeg s i b = some (s1, sf)) : mktPnlBacked s1 := by
  obtain ⟨x, y, z, w, rfl⟩ := settleLeg_form h
  exact settleApply_backed hb i x y z w

/-- Anti-selective liquidation: every open sibling leg of the victim was refreshed in `curSlot`, and
    every open leg of the post-state is fresh at the (unchanged) slot. -/
theorem pureOp12Liquidate_anti_selective_all_active_legs_fresh {s : St} {i : Fin 8} {mode q : Nat}
    {r : LiqResult} (h : pureOp12Liquidate s i mode q = some r) :
    (∀ j, j ≠ i → (s.pfl.legs j).isOpen = true → (s.pfl.legs j).lastRefreshSlot = s.slot) ∧
    (∀ j, (r.st.pfl.legs j).isOpen = true → (r.st.pfl.legs j).lastRefreshSlot = s.slot) := by
  obtain ⟨s1, sf, hs, hf, hst, -⟩ := liq_struct h
  have hsl := settleLeg_slot hs
  refine ⟨fun j hj hopen => ?_, fun j hj => ?_⟩
  · have := hf j (by rw [settleLeg_other hs hj]; exact hopen)
    rwa [settleLeg_other hs hj, hsl] at this
  · have := liqTail_fresh hf i mode r.liqFee r.rawClose j (by rw [← hst]; exact hj)
    have e : (liqTail s1 i mode r.liqFee r.rawClose).slot = s.slot := by rw [liqTail_slot, hsl]
    rw [e] at this
    rw [hst]; exact this

theorem liqTail_vault (s1 : St) (i : Fin 8) (mode fee rc : Nat) :
    (liqTail s1 i mode fee rc).dex.vault = s1.dex.vault - fee := by
  unfold liqTail; dsimp only
  rw [freeIfEmpty_dex]; unfold debitLeg; rw [syncLeg_dex]; split <;> simp [applyFee]

/-- Exact liquidation fee `min maxFee (freeCap + legLock)`, and the vault pays exactly that fee. -/
theorem pureOp12Liquidate_fee_exact {s : St} {i : Fin 8} {mode q : Nat} {r : LiqResult}
    (hI : Inv s) (h : pureOp12Liquidate s i mode q = some r) :
    r.liqFee = min r.maxFee (r.freeCap + r.legLock) ∧
    r.liqFee ≤ r.freeCap + r.legLock ∧
    r.st.dex.vault + r.liqFee = s.dex.vault := by
  obtain ⟨s1, sf, hs, hf, hst, hfc, hll, hmf, hlf, -⟩ := liq_struct h
  have hI1 := settleLeg_inv hI i hs
  have hv := settleLeg_vault hs
  have hmin : r.liqFee = min r.maxFee (r.freeCap + r.legLock) := by rw [hlf, capFee_eq_min]
  have hle : r.liqFee ≤ r.freeCap + r.legLock := by omega
  refine ⟨hmin, hle, ?_⟩
  rw [hst, liqTail_vault]
  obtain ⟨hb, hc, he⟩ := hI1
  have hll' := leg_lock_le he i
  unfold bucketConserved at hb; unfold capCovered at hc
  rw [hfc, hll] at hle
  omega

/-- Liquidation preserves `C + I + R + F + B = V`, `mktPnlSolvent` (from the fronted-aware backing
    invariant `P⁺ + insFronted ≤ R`, which is itself preserved), cap-coverage and exact MM/IM sums. -/
theorem pureOp12Liquidate_preserves_bucketConserved_and_mktPnlSolvent {s : St} {i : Fin 8} {mode q : Nat}
    {r : LiqResult} (hI : Inv s) (hB : mktPnlBacked s) (h : pureOp12Liquidate s i mode q = some r) :
    bucketConserved r.st ∧ mktPnlSolvent r.st ∧ mktPnlBacked r.st ∧ capCovered r.st ∧ pflMmExact r.st.pfl := by
  obtain ⟨s1, sf, hs, hf, hst, hfc, hll, hmf, hlf, -⟩ := liq_struct h
  have hI1 := settleLeg_inv hI i hs
  have hle : r.liqFee ≤ s1.pfl.capital + (s1.pfl.legs i).lockedMm := by
    rw [hlf, capFee_eq_min, hfc, hll]; omega
  have hT := liqTail_inv hI1 i mode r.liqFee r.rawClose hle
  have hBk := liqTail_backed (settleLeg_backed hB hs) i mode r.liqFee r.rawClose
  rw [← hst] at hT hBk
  exact ⟨hT.1, mktPnlBacked_solvent hBk, hBk, hT.2.1, hT.2.2⟩

/-! ### ClearDeadLeg -/
theorem clear_struct {s s' : St} {i : Fin 8} (h : pureOp13ClearDeadLeg s i = some s') :
    ∃ s1 sf, settleLeg s i true = some (s1, sf) ∧ (0 < sf → allFresh s1) ∧ s' = clearTail s1 i ∧
      (s.pfl.legs i).isOpen = true ∧ 0 < s.mkt.activeLegs := by
  unfold pureOp13ClearDeadLeg at h
  dsimp only at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i s1 sf hs
      split at h
      · rename_i hf
        simp only [Option.some.injEq] at h
        exact ⟨s1, sf, hs, hf, h.symm, hc.2.1, hc.2.2⟩
      · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem clearTail_activeLegs (s1 : St) (i : Fin 8) :
    (clearTail s1 i).mkt.activeLegs = s1.mkt.activeLegs - 1 := by
  unfold clearTail; dsimp only; rw [freeIfEmpty_mkt]; rfl

theorem clearTail_status (s1 : St) (i : Fin 8) : (clearTail s1 i).mkt.status = s1.mkt.status := by
  unfold clearTail; dsimp only; rw [freeIfEmpty_mkt]; rfl

theorem clearTail_slot (s1 : St) (i : Fin 8) : (clearTail s1 i).slot = s1.slot := by
  unfold clearTail; dsimp only; rw [freeIfEmpty_slot]; rfl

theorem clearTail_inv {s1 : St} (h : Inv s1) (i : Fin 8) : Inv (clearTail s1 i) := by
  unfold clearTail; dsimp only
  apply freeIfEmpty_inv; apply syncLeg_inv
  obtain ⟨hb, hc, he⟩ := h
  have hle := leg_lock_le he i
  refine ⟨hb, ?_, setLeg_exact he i _⟩
  simp only [capCovered, setLeg, closeLeg] at hc ⊢
  omega

theorem clearTail_other (s1 : St) (i j : Fin 8) (h : j ≠ i) :
    (clearTail s1 i).pfl.legs j = s1.pfl.legs j := by
  unfold clearTail; dsimp only
  rw [freeIfEmpty_other _ _ _ h, syncLeg_other _ _ _ h]
  simp [setLeg, upd, h]

theorem freeIfEmpty_notOpen (s : St) (i : Fin 8) (h : (s.pfl.legs i).isOpen = false) :
    ((freeIfEmpty s i).pfl.legs i).isOpen = false := by
  rcases freeIfEmpty_self s i with e | e
  · rw [e]; exact h
  · rw [e]; simp [Leg.isOpen, Leg.empty]

theorem closeLeg_notOpen (l : Leg) : (closeLeg l).isOpen = false := by simp [closeLeg, Leg.isOpen]

theorem clearTail_not_open (s1 : St) (i : Fin 8) : ((clearTail s1 i).pfl.legs i).isOpen = false := by
  unfold clearTail; dsimp only
  apply freeIfEmpty_notOpen
  rw [syncLeg_isOpen]; simp [setLeg, upd, closeLeg_notOpen]

theorem clearTail_count (s1 : St) (i : Fin 8) (hop : (s1.pfl.legs i).isOpen = true) :
    countOpen (clearTail s1 i).pfl + 1 = countOpen s1.pfl := by
  unfold clearTail; dsimp only
  rw [freeIfEmpty_count _ _ (by rw [syncLeg_isOpen]; simp [setLeg, upd, closeLeg_notOpen]), syncLeg_count]
  have := setLeg_count s1.pfl i (closeLeg (s1.pfl.legs i))
  have h0 : (closeLeg (s1.pfl.legs i)).openInd = 0 := by simp [Leg.openInd, closeLeg_notOpen]
  have h1 : (s1.pfl.legs i).openInd = 1 := by simp [Leg.openInd, hop]
  show countOpen (setLeg s1.pfl i _) + 1 = _
  omega

theorem pureOp13ClearDeadLeg_strictly_decreases_activeLegs {s s' : St} {i : Fin 8}
    (h : pureOp13ClearDeadLeg s i = some s') :
    s'.mkt.activeLegs < s.mkt.activeLegs ∧ s'.mkt.activeLegs + 1 = s.mkt.activeLegs := by
  obtain ⟨s1, sf, hs, -, rfl, -, hpos⟩ := clear_struct h
  obtain ⟨x, y, z, w, rfl⟩ := settleLeg_form hs
  rw [clearTail_activeLegs]
  have := settleApply_activeLegs s i x y z w
  simp only [syncLeg_mkt] at *
  omega

/-! ### Resolve / Claim -/
theorem pureOp16ResolveMarket_inv {s s' : St} (hI : Inv s) (h : pureOp16ResolveMarket s = some s') :
    Inv s' ∧ s'.mkt.status = STATUS_RESOLVED ∧ resolvedInv s' := by
  unfold pureOp16ResolveMarket at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    refine ⟨hI, rfl, fun _ => ?_⟩
    show s.mkt.totalPosPnl * min s.mkt.realizedPool s.mkt.totalPosPnl ≤ s.mkt.realizedPool * s.mkt.totalPosPnl
    rw [Nat.mul_comm s.mkt.realizedPool]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  · exact absurd h (by simp)

theorem claimPay_le_realized {s : St} (i : Fin 8) (hr : s.mkt.status = STATUS_RESOLVED) (hinv : resolvedInv s)
    (hp : (s.pfl.legs i).posPnl ≤ s.mkt.totalPosPnl) : claimPay s i ≤ s.mkt.realizedPool := by
  have hi := hinv hr
  unfold claimPay; dsimp only
  split
  · omega
  · rename_i hne
    have hd : 0 < s.mkt.resolvedDen := by omega
    have h1 : (s.pfl.legs i).posPnl * s.mkt.resolvedNum / s.mkt.resolvedDen * s.mkt.resolvedDen
        ≤ (s.pfl.legs i).posPnl * s.mkt.resolvedNum := Nat.div_mul_le_self _ _
    have h2 : (s.pfl.legs i).posPnl * s.mkt.resolvedNum ≤ s.mkt.totalPosPnl * s.mkt.resolvedNum :=
      Nat.mul_le_mul_right _ hp
    exact Nat.le_of_mul_le_mul_right (by omega) hd

/-- Claim: pro-rata payout keeps `C + I + R + F + B = V`, pays at most `realizedPool`,
    and preserves `P⁺ · num ≤ R · den`. -/
theorem pureOp17ClaimResolved_solvent_and_conserved {s s' : St} {i : Fin 8} (hI : Inv s) (hinv : resolvedInv s)
    (h : pureOp17ClaimResolved s i = some s') :
    claimPay s i ≤ s.mkt.realizedPool ∧ s'.mkt.realizedPool + claimPay s i = s.mkt.realizedPool ∧
    bucketConserved s' ∧ capCovered s' ∧ pflMmExact s'.pfl ∧ resolvedInv s' := by
  unfold pureOp17ClaimResolved at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    have hpay := claimPay_le_realized i hc.1 hinv hc.2.2.2.2
    obtain ⟨hb, hcc, he⟩ := hI
    have hle := leg_lock_le he i
    have hm : s.mkt.status = STATUS_RESOLVED := hc.1
    have hi := hinv hm
    obtain ⟨pay, hpay_def⟩ : ∃ pay, pay = claimPay s i := ⟨_, rfl⟩
    rw [← hpay_def] at hpay ⊢
    have hmul : pay * s.mkt.resolvedDen ≤ (s.pfl.legs i).posPnl * s.mkt.resolvedNum := by
      rw [hpay_def]; unfold claimPay; dsimp only; split
      · simp
      · exact Nat.div_mul_le_self _ _
    have hI' : Inv (claimApply s i pay) := by
      refine ⟨?_, ?_, setLeg_exact he i _⟩
      · simp only [bucketConserved, claimApply] at hb ⊢; omega
      · simp only [capCovered, claimApply, setLeg] at hcc ⊢; omega
    have hres : resolvedInv (claimApply s i pay) := by
      intro _
      simp only [claimApply]
      rw [Nat.sub_mul, Nat.sub_mul]
      have h2 : (s.pfl.legs i).posPnl * s.mkt.resolvedNum ≤ s.mkt.totalPosPnl * s.mkt.resolvedNum :=
        Nat.mul_le_mul_right _ hc.2.2.2.2
      omega
    have hF := freeIfEmpty_inv hI' i
    refine ⟨hpay, ?_, hF.1, hF.2.1, hF.2.2, ?_⟩
    · rw [freeIfEmpty_mkt]; simp only [claimApply]; omega
    · intro hs2
      rw [freeIfEmpty_mkt] at hs2 ⊢
      exact hres hs2
  · exact absurd h (by simp)

/-! ### RefreshLeg bankrupt stamping -/
theorem pureOp10RefreshLeg_bankrupt_stamp {s s' : St} {i : Fin 8} (hI : Inv s)
    (h : pureOp10RefreshLeg s i 2 = some s') :
    (s'.pfl.legs i).bankruptMark = true ∧ (s'.pfl.legs i).lastRefreshSlot = s.slot ∧ Inv s' ∧
    s'.pfl.capital = s.pfl.capital ∧ s'.mkt = s.mkt ∧ s'.dex = s.dex := by
  unfold pureOp10RefreshLeg at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hc
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hb, hcc, he⟩ := hI
        have hle := leg_lock_le he i
        refine ⟨by simp [setLeg, upd], by simp [setLeg, upd], ⟨hb, ?_, setLeg_exact he i _⟩, rfl, rfl, rfl⟩
        simp only [capCovered, setLeg] at hcc ⊢; omega
      · exact absurd h (by simp)
    · rename_i hne; exact absurd rfl hne
  · exact absurd h (by simp)

/-! ### Wind-down drain: finite-step termination to RESOLVED -/
def firstOpen (p : Pfl) : Option (Fin 8) :=
  if (p.legs 0).isOpen then some 0 else if (p.legs 1).isOpen then some 1 else
  if (p.legs 2).isOpen then some 2 else if (p.legs 3).isOpen then some 3 else
  if (p.legs 4).isOpen then some 4 else if (p.legs 5).isOpen then some 5 else
  if (p.legs 6).isOpen then some 6 else if (p.legs 7).isOpen then some 7 else none

theorem firstOpen_some {p : Pfl} {i : Fin 8} (h : firstOpen p = some i) : (p.legs i).isOpen = true := by
  unfold firstOpen at h
  repeat' split at h
  all_goals first | (simp only [Option.some.injEq] at h; subst h; assumption) | (cases h)

theorem firstOpen_none {p : Pfl} (h : firstOpen p = none) : countOpen p = 0 := by
  unfold firstOpen at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i a0 a1 a2 a3 a4 a5 a6 a7
  simp [countOpen, sum8, Leg.openInd, a0, a1, a2, a3, a4, a5, a6, a7]

theorem countOpen_pos {p : Pfl} {n : Nat} (h : countOpen p = n + 1) : ∃ i, firstOpen p = some i := by
  cases hf : firstOpen p with
  | some i => exact ⟨i, rfl⟩
  | none => have := firstOpen_none hf; omega

/-- One drain step: clear the first open leg, or resolve once none remain. -/
def drainStep (s : St) : Option St :=
  match firstOpen s.pfl with
  | some i => pureOp13ClearDeadLeg s i
  | none => pureOp16ResolveMarket s

def drainN : Nat → St → Option St
  | 0, s => some s
  | k + 1, s => (drainStep s).bind (drainN k)

theorem clear_step {s : St} {i : Fin 8} (hI : Inv s) (hW : windDownReadyInv s)
    (hst : s.mkt.status = STATUS_WINDDOWN) (hop : (s.pfl.legs i).isOpen = true) :
    ∃ s', pureOp13ClearDeadLeg s i = some s' ∧ Inv s' ∧ windDownReadyInv s' ∧
      s'.mkt.status = STATUS_WINDDOWN ∧ s'.mkt.activeLegs + 1 = s.mkt.activeLegs := by
  have hcount : 0 < s.mkt.activeLegs := by
    have := le_sum8 (fun j => (s.pfl.legs j).openInd) i
    have h1 : (s.pfl.legs i).openInd = 1 := by simp [Leg.openInd, hop]
    have h2 := hW.1
    unfold activeLegsExact countOpen at h2
    simp only [h1] at this
    omega
  obtain ⟨⟨s1, sf⟩, hs⟩ := settleLeg_total (s := s) i
  obtain ⟨x, y, z, w, hform⟩ := settleLeg_form hs
  have hsl := settleLeg_slot hs
  have hfresh : allFresh s1 := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hform, syncLeg_fresh]; rfl
    · rw [settleLeg_other hs hji] at hj ⊢
      rw [hsl]; exact hW.2 hst j hj
  have hI1 := settleLeg_inv hI i hs
  have hcl : pureOp13ClearDeadLeg s i = some (clearTail s1 i) := by
    unfold pureOp13ClearDeadLeg
    dsimp only
    have hg : (s.mkt.status = STATUS_WINDDOWN ∨ s.mkt.status = STATUS_RESOLVED ∨
        (s.mkt.status = STATUS_ACTIVE ∧ (s.pfl.legs i).bankruptMark = true)) ∧ (s.pfl.legs i).isOpen = true ∧
        0 < s.mkt.activeLegs := ⟨Or.inl hst, hop, hcount⟩
    have hg2 : 0 < sf → allFresh s1 := fun _ => hfresh
    simp [hg, hs]
    exact hg2
  have hact : s1.mkt.activeLegs = s.mkt.activeLegs := by
    rw [hform]; exact settleApply_activeLegs s i x y z w
  have hcnt1 : countOpen s1.pfl = countOpen s.pfl := by
    rw [hform, syncLeg_count]; exact settleApply_count s i x y z w
  have hopen1 : (s1.pfl.legs i).isOpen = true := by
    rw [hform, syncLeg_isOpen, settleApply_isOpen]; exact hop
  have hst1 : s1.mkt.status = STATUS_WINDDOWN := by
    rw [hform]; exact settleApply_winddown s i x y z w hst
  have hct := clearTail_count s1 i hopen1
  have hex := hW.1
  unfold activeLegsExact at hex
  refine ⟨_, hcl, clearTail_inv hI1 i, ⟨?_, fun _ j hj => ?_⟩, by rw [clearTail_status]; exact hst1, ?_⟩
  · unfold activeLegsExact; rw [clearTail_activeLegs]; omega
  · unfold clearableLeg
    have hji : j ≠ i := fun e => by subst e; rw [clearTail_not_open] at hj; exact absurd hj (by simp)
    rw [clearTail_other _ _ _ hji] at hj ⊢
    rw [clearTail_slot, hsl]
    rw [settleLeg_other hs hji] at hj ⊢
    exact hW.2 hst j hj
  · rw [clearTail_activeLegs]; omega

theorem pureWindDown_terminates_to_resolved :
    ∀ (n : Nat) (s : St), Inv s → windDownReadyInv s → s.mkt.status = STATUS_WINDDOWN →
      s.mkt.activeLegs = n →
      ∃ s', drainN (n + 1) s = some s' ∧ s'.mkt.status = STATUS_RESOLVED ∧ Inv s' ∧ resolvedInv s' := by
  intro n
  induction n with
  | zero =>
    intro s hI hW hst hn
    have hc0 : countOpen s.pfl = 0 := by have := hW.1; unfold activeLegsExact at this; omega
    have hf : firstOpen s.pfl = none := by
      cases hf : firstOpen s.pfl with
      | none => rfl
      | some i =>
        have := firstOpen_some hf
        have := le_sum8 (fun j => (s.pfl.legs j).openInd) i
        have h1 : (s.pfl.legs i).openInd = 1 := by simp [Leg.openInd, firstOpen_some hf]
        unfold countOpen at hc0; simp only [h1] at this; omega
    have hr : pureOp16ResolveMarket s =
        some { s with mkt := { s.mkt with resolvedNum := min s.mkt.realizedPool s.mkt.totalPosPnl,
                                          resolvedDen := s.mkt.totalPosPnl, status := STATUS_RESOLVED,
                                          insFronted := 0 } } := by
      have hg : s.mkt.status = STATUS_WINDDOWN ∧ s.mkt.activeLegs = 0 := ⟨hst, hn⟩
      simp [pureOp16ResolveMarket, hg]
    obtain ⟨h1, h2, h3⟩ := pureOp16ResolveMarket_inv hI hr
    refine ⟨_, ?_, h2, h1, h3⟩
    simp only [drainN, drainStep, hf, hr, Option.bind]
  | succ n ih =>
    intro s hI hW hst hn
    have hc : countOpen s.pfl = n + 1 := by have := hW.1; unfold activeLegsExact at this; omega
    obtain ⟨i, hi⟩ := countOpen_pos hc
    obtain ⟨s1, hcl, hI1, hW1, hst1, hact⟩ := clear_step hI hW hst (firstOpen_some hi)
    obtain ⟨s', hd, hr⟩ := ih s1 hI1 hW1 hst1 (by omega)
    refine ⟨s', ?_, hr⟩
    simp only [drainN, drainStep, hi, hcl, Option.bind]
    exact hd

/-! ### Genesis reachability: Op 0 → Op 2 → Op 14 -/
theorem genesis_inv (slot lastOracle maxStale minMm : Nat) :
    Inv (pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bucketConserved, pureOp2CreateMarket, pureOp0InitDex]
  · simp [capCovered, pureOp2CreateMarket, pureOp0InitDex]
  · simp [pflMmExact, pureOp2CreateMarket, sum8, Leg.empty]

theorem pureGenesis_reaches_windDownReady (slot lastOracle maxStale minMm : Nat)
    (hstale : lastOracle ≤ slot ∧ maxStale < slot - lastOracle) :
    ∃ s, pureOp14StartWindDown (pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm) = some s ∧
      s.mkt.status = STATUS_WINDDOWN ∧ Inv s ∧ windDownReadyInv s ∧ s.mkt.activeLegs = 0 ∧
      ∃ r, drainN 1 s = some r ∧ r.mkt.status = STATUS_RESOLVED ∧ Inv r ∧ resolvedInv r := by
  have hs : pureOp14StartWindDown (pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm) =
      some { pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm with
             mkt := { (pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm).mkt with
                      status := STATUS_WINDDOWN } } := by
    simp [pureOp14StartWindDown, pureOp2CreateMarket, hstale.1, hstale.2, STATUS_ACTIVE]
  have hI : Inv { pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm with
             mkt := { (pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm).mkt with
                      status := STATUS_WINDDOWN } } := genesis_inv slot lastOracle maxStale minMm
  have hW : windDownReadyInv { pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm with
             mkt := { (pureOp2CreateMarket pureOp0InitDex slot lastOracle maxStale minMm).mkt with
                      status := STATUS_WINDDOWN } } := by
    refine ⟨?_, fun _ j hj => ?_⟩
    · simp [activeLegsExact, countOpen, sum8, pureOp2CreateMarket, Leg.openInd, Leg.isOpen, Leg.empty]
    · simp [pureOp2CreateMarket, Leg.isOpen, Leg.empty] at hj
  obtain ⟨r, hr, h1, h2, h3⟩ := pureWindDown_terminates_to_resolved 0 _ hI hW rfl rfl
  exact ⟨_, hs, rfl, hI, hW, rfl, r, hr, h1, h2, h3⟩
