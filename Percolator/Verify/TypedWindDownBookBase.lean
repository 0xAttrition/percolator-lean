import Percolator.Verify.TypedWindDownReachableAux

/-! Open-leg book definitions, accounting sums, and pure waterfall bounds (Issue #135 Part 3). -/

namespace Percolator.Verify.TypedWindDownBookBase

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux

/-- One open leg in an arbitrary wind-down market book, tagged with its static drain class. -/
inductive OpenEntry where
  | deadPostAdl (j : Jb)
  | notLosing (j : Jb)
  | solventLoss (j : Jb)
  | bankrupt (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)

def OpenEntry.j : OpenEntry → Jb
  | .deadPostAdl j => j
  | .notLosing j => j
  | .solventLoss j => j
  | .bankrupt j _ _ _ => j

def OpenEntry.toStep : OpenEntry → FullDrainStep
  | .deadPostAdl j => .deadPostAdl j
  | .notLosing j => .notLosing j
  | .solventLoss j => .solventLoss j
  | .bankrupt j bs sols tr => .bankrupt j bs sols tr

def OpenEntry.auxKeys : OpenEntry → List Pubkey
  | .bankrupt _ bs sols _ => bs.map Pb.mkt ++ sols.map RefreshSol.mkt
  | _ => []

def StepStatic (A B : Market) : Prop :=
  B.marketId = A.marketId ∧ B.kLong = A.kLong ∧ B.kShort = A.kShort ∧ B.markPrice = A.markPrice ∧
  B.minMm = A.minMm ∧ B.mmBps = A.mmBps ∧ B.imBps = A.imBps ∧ B.status = A.status ∧
  B.dex = A.dex ∧ B.insuranceAuth = A.insuranceAuth ∧ B.bufferAuth = A.bufferAuth

theorem StepStatic.trans {A B C : Market} (h1 : StepStatic A B) (h2 : StepStatic B C) : StepStatic A C :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2⟩

def ZeroOiPres (A B : Market) : Prop :=
  (A.oiLong = 0 → B.oiLong = 0) ∧ (A.oiShort = 0 → B.oiShort = 0)

theorem ZeroOiPres.trans {A B C : Market} (h1 : ZeroOiPres A B) (h2 : ZeroOiPres B C) : ZeroOiPres A C :=
  ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩

def OpenEntry.inflowCap (M : Market) : OpenEntry → Nat
  | .deadPostAdl _ => 0
  | .notLosing _ => 0
  | .solventLoss j => (capDebOf j.leg M j.hdr).toNat
  | .bankrupt j _ sols _ =>
      let H1 := foldSolH j.acct j.hdr sols
      (shortfallOf j.leg M H1).toNat + (H1.capital + j.leg.lockedMm).toNat

def sumLong (es : List OpenEntry) : Nat :=
  (es.map fun e => if e.j.leg.side = SIDE_LONG then e.j.leg.rawBasis.toNat else 0).sum
def sumShort (es : List OpenEntry) : Nat :=
  (es.map fun e => if e.j.leg.side = SIDE_LONG then 0 else e.j.leg.rawBasis.toNat).sum
def sumPosPnl (es : List OpenEntry) : Nat := (es.map fun e => e.j.leg.posPnl.toNat).sum
def sumInflow (M : Market) (es : List OpenEntry) : Nat := (es.map (OpenEntry.inflowCap M)).sum

structure BookHeadroom (D : Dex) (M : Market) (es : List OpenEntry) : Prop where
  ins : M.insurance.toNat + sumInflow M es < 2 ^ 64
  tins : D.totalInsurance.toNat + sumInflow M es < 2 ^ 64
  pool : M.realizedPool.toNat + sumInflow M es < 2 ^ 64
  res : D.totalResidual.toNat + sumInflow M es < 2 ^ 64

theorem inflowCap_congr {A B : Market} (h : StepStatic A B) (e : OpenEntry) : e.inflowCap B = e.inflowCap A := by
  cases e with
  | deadPostAdl _ | notLosing _ => rfl
  | solventLoss j =>
    unfold OpenEntry.inflowCap capDebOf lossOf TypedGeneralLiveness.kSideOf
    rw [h.2.1, h.2.2.1]
  | bankrupt j bs sols tr =>
    unfold OpenEntry.inflowCap shortfallOf lossOf TypedGeneralLiveness.kSideOf
    rw [h.2.1, h.2.2.1]

theorem sumInflow_congr {A B : Market} (h : StepStatic A B) (es : List OpenEntry) : sumInflow B es = sumInflow A es :=
  congrArg List.sum (List.map_congr_left fun e _ => inflowCap_congr h e)

private theorem satAddGain_le_add (g p t : UInt64) :
    t.toNat ≤ (t + Percolator.Core.Kernels.satAddGain g p t).toNat := by
  unfold Percolator.Core.Kernels.satAddGain
  dsimp only
  have hlt := t.toNat_lt
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hrt : (0xFFFFFFFFFFFFFFFF - t).toNat = 2 ^ 64 - 1 - t.toNat := by
    rw [u64_sub_toNat (by omega), hmax]
  let room := if 0xFFFFFFFFFFFFFFFF - p < 0xFFFFFFFFFFFFFFFF - t
    then 0xFFFFFFFFFFFFFFFF - p else 0xFFFFFFFFFFFFFFFF - t
  have hroomLe : room.toNat ≤ (0xFFFFFFFFFFFFFFFF - t).toNat := by
    dsimp only [room]
    by_cases h : 0xFFFFFFFFFFFFFFFF - p < 0xFFFFFFFFFFFFFFFF - t
    · simp only [h, ↓reduceIte]
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [h, ↓reduceIte]
      exact Nat.le_refl _
  have hgainLe : (if g < room then g else room).toNat ≤ (0xFFFFFFFFFFFFFFFF - t).toNat := by
    by_cases h : g < room
    · simp only [h, ↓reduceIte]
      exact Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)) hroomLe
    · simp only [h, ↓reduceIte]
      exact hroomLe
  change t.toNat ≤ (t + if g < room then g else room).toNat
  rw [u64_add_toNat (by omega)]
  omega

theorem totPnl_le_add_winGain (L : Leg) (M : Market) :
    M.totalPosPnl.toNat ≤ (M.totalPosPnl + winGain L M).toNat := by
  unfold winGain
  by_cases hc : TypedGeneralLiveness.kSideOf L M > L.entryK
  · simp only [hc, ↓reduceIte]
    exact satAddGain_le_add (winRawGain L M) L.posPnl M.totalPosPnl
  · simp only [hc, ↓reduceIte, UInt64.add_zero]
    exact Nat.le_refl _

theorem minU_le_left_nat (a b : UInt64) : (minU a b).toNat ≤ a.toNat := by
  unfold minU
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_lt fun h => ‹¬ a < b› (UInt64.lt_iff_toNat_lt.mpr h)

theorem minU_le_right_nat' (a b : UInt64) : (minU a b).toNat ≤ b.toNat := by
  unfold minU
  split
  · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
  · exact Nat.le_refl _

private theorem creditedM_bounds (M : Market) (amt : UInt64)
    (hi : M.insurance.toNat + amt.toNat < 2 ^ 64) (hp : M.realizedPool.toNat + amt.toNat < 2 ^ 64) :
    (creditedM M amt).insurance.toNat ≤ M.insurance.toNat + amt.toNat ∧
    (creditedM M amt).realizedPool.toNat ≤ M.realizedPool.toNat + amt.toNat ∧
    (creditedM M amt).totalPosPnl = M.totalPosPnl := by
  unfold creditedM
  have hr := minU_le_left_nat amt M.insFronted
  have htr := u64_sub_toNat hr
  refine ⟨?_, ?_, rfl⟩
  · rw [u64_add_toNat (by omega)]
    omega
  · rw [u64_add_toNat (by omega), htr]
    omega

private theorem creditedD_bounds (D : Dex) (M : Market) (amt : UInt64)
    (hi : D.totalInsurance.toNat + amt.toNat < 2 ^ 64) (hr : D.totalResidual.toNat + amt.toNat < 2 ^ 64) :
    (creditedD D M amt).totalInsurance.toNat ≤ D.totalInsurance.toNat + amt.toNat ∧
    (creditedD D M amt).totalResidual.toNat ≤ D.totalResidual.toNat + amt.toNat := by
  unfold creditedD
  have hrep := minU_le_left_nat amt M.insFronted
  have htr := u64_sub_toNat hrep
  refine ⟨?_, ?_⟩
  · rw [u64_add_toNat (by omega)]
    omega
  · rw [u64_add_toNat (by omega), htr]
    omega

theorem waterfall_bounds (D : Dex) (M : Market) (pb buf deb : UInt64)
    (hpb : pb.toNat ≤ M.totalPosPnl.toNat)
    (hi : M.insurance.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hti : D.totalInsurance.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hp : M.realizedPool.toNat + buf.toNat + deb.toNat < 2 ^ 64)
    (hr : D.totalResidual.toNat + buf.toNat + deb.toNat < 2 ^ 64) :
    (waterfallM M pb buf deb).insurance.toNat ≤ M.insurance.toNat + buf.toNat + deb.toNat ∧
    (waterfallD D M pb buf deb).totalInsurance.toNat ≤ D.totalInsurance.toNat + buf.toNat + deb.toNat ∧
    (waterfallM M pb buf deb).realizedPool.toNat ≤ M.realizedPool.toNat + buf.toNat + deb.toNat ∧
    (waterfallD D M pb buf deb).totalResidual.toNat ≤ D.totalResidual.toNat + buf.toNat + deb.toNat ∧
    (waterfallM M pb buf deb).totalPosPnl.toNat = M.totalPosPnl.toNat - pb.toNat := by
  let M1 : Market := { M with
    totalPosPnl := M.totalPosPnl - pb
    buffer := M.buffer - buf
    cumBadDebtPaid := M.cumBadDebtPaid + buf }
  let D1 : Dex := { D with
    totalBuffer := D.totalBuffer - buf
    totalCapital := D.totalCapital - deb }
  have hM1 : M1.insurance = M.insurance ∧ M1.realizedPool = M.realizedPool ∧
      M1.totalPosPnl = M.totalPosPnl - pb := ⟨rfl, rfl, rfl⟩
  have hD1 : D1.totalInsurance = D.totalInsurance ∧ D1.totalResidual = D.totalResidual := ⟨rfl, rfl⟩
  have m1 := creditedM_bounds M1 buf
    (by
      rw [hM1.1]
      omega)
    (by
      rw [hM1.2.1]
      omega)
  have m2 := creditedM_bounds (creditedM M1 buf) deb
    (by
      rw [hM1.1] at m1
      omega)
    (by
      rw [hM1.2.1] at m1
      omega)
  have d1 := creditedD_bounds D1 M1 buf
    (by
      rw [hD1.1]
      omega)
    (by
      rw [hD1.2]
      omega)
  have d2 := creditedD_bounds (creditedD D1 M1 buf) (creditedM M1 buf) deb
    (by
      rw [hD1.1] at d1
      omega)
    (by
      rw [hD1.2] at d1
      omega)
  change (creditedM (creditedM M1 buf) deb).insurance.toNat ≤ _ ∧
    (creditedD (creditedD D1 M1 buf) (creditedM M1 buf) deb).totalInsurance.toNat ≤ _ ∧
    (creditedM (creditedM M1 buf) deb).realizedPool.toNat ≤ _ ∧
    (creditedD (creditedD D1 M1 buf) (creditedM M1 buf) deb).totalResidual.toNat ≤ _ ∧
    (creditedM (creditedM M1 buf) deb).totalPosPnl.toNat = _
  rw [hM1.1, hM1.2.1] at m1
  rw [hD1.1, hD1.2] at d1
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [m2.2.2, m1.2.2, hM1.2.2]
  exact u64_sub_toNat hpb

theorem closeWdM_static_zero (M : Market) (side : UInt8) (raw : UInt64) :
    StepStatic M (closeWdM M side raw) ∧ ZeroOiPres M (closeWdM M side raw) ∧
    (closeWdM M side raw).insurance = M.insurance ∧ (closeWdM M side raw).realizedPool = M.realizedPool ∧
    (closeWdM M side raw).totalPosPnl = M.totalPosPnl := by
  unfold StepStatic ZeroOiPres closeWdM
  by_cases hs : side = SIDE_LONG
  · simp only [hs, ↓reduceIte]
    exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      ⟨fun h => by simp [h, wdOiRed], id⟩, trivial, trivial, trivial⟩
  · simp only [hs, ↓reduceIte]
    exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      ⟨id, fun h => by simp [h, wdOiRed]⟩, trivial, trivial, trivial⟩

theorem waterfallM_static_zero (M : Market) (pb buf deb : UInt64) :
    StepStatic M (waterfallM M pb buf deb) ∧ ZeroOiPres M (waterfallM M pb buf deb) ∧
    (waterfallM M pb buf deb).rawBasisLong = M.rawBasisLong ∧
    (waterfallM M pb buf deb).rawBasisShort = M.rawBasisShort ∧
    (waterfallM M pb buf deb).activeLegs = M.activeLegs := by
  obtain ⟨_, hst, hmid, hdex, hmp, _, himb, hmmb, hmin, hol, hos, hrl, hrs, hkl, hks, hal, hia, hba⟩ :=
    waterfallM_unchanged_fields M pb buf deb
  exact ⟨⟨hmid, hkl, hks, hmp, hmin, hmmb, himb, hst, hdex, hia, hba⟩,
    ⟨fun h => hol.trans h, fun h => hos.trans h⟩, hrl, hrs, hal⟩

theorem closeWdM_raw (M : Market) (L : Leg)
    (hr : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    (closeWdM M L.side L.rawBasis).rawBasisLong.toNat =
      M.rawBasisLong.toNat - (if L.side = SIDE_LONG then L.rawBasis.toNat else 0) ∧
    (closeWdM M L.side L.rawBasis).rawBasisShort.toNat =
      M.rawBasisShort.toNat - (if L.side = SIDE_LONG then 0 else L.rawBasis.toNat) := by
  unfold closeWdM
  by_cases hs : L.side = SIDE_LONG
  · simp only [hs, ↓reduceIte, Nat.sub_zero] at hr ⊢
    exact ⟨u64_sub_toNat hr, trivial⟩
  · simp only [hs, ↓reduceIte, Nat.sub_zero] at hr ⊢
    exact ⟨trivial, u64_sub_toNat hr⟩

theorem exactTx_op17_frame {E : Pr} {dk mk pk : Pubkey} {ix : ByteArray} {c c₁ : AccountDb}
    (tx : ExactTx E (op17Metas dk mk pk) ix c c₁) :
    c₁.slot = c.slot ∧ ∀ k, k ≠ dk → k ≠ mk → k ≠ pk → c₁.accts k = c.accts k := by
  obtain ⟨t, _, _, rfl⟩ := tx
  refine ⟨rfl, fun k h1 h2 h3 => commitTx_not_writable_eq _ _ _ _ ?_⟩
  simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
    beq_false_of_ne (Ne.symm h3)]

/-- Exact step effects needed to inductively advance `ReachableWindDownBook` across `e :: es`. -/
structure StepEffects (dk mk : Pubkey) (c c₂ : AccountDb) (d m d₂ m₂ : ChainAcct) (e : OpenEntry) : Prop where
  static : StepStatic (mktOf m) (mktOf m₂)
  zeroOi : ZeroOiPres (mktOf m) (mktOf m₂)
  rawL : (mktOf m₂).rawBasisLong.toNat =
    (mktOf m).rawBasisLong.toNat - (if e.j.leg.side = SIDE_LONG then e.j.leg.rawBasis.toNat else 0)
  rawS : (mktOf m₂).rawBasisShort.toNat =
    (mktOf m).rawBasisShort.toNat - (if e.j.leg.side = SIDE_LONG then 0 else e.j.leg.rawBasis.toNat)
  legs : (mktOf m₂).activeLegs.toNat = (mktOf m).activeLegs.toNat - 1
  ins : (mktOf m₂).insurance.toNat ≤ (mktOf m).insurance.toNat + e.inflowCap (mktOf m)
  tins : (dexOf d₂).totalInsurance.toNat ≤ (dexOf d).totalInsurance.toNat + e.inflowCap (mktOf m)
  pool : (mktOf m₂).realizedPool.toNat ≤ (mktOf m).realizedPool.toNat + e.inflowCap (mktOf m)
  res : (dexOf d₂).totalResidual.toNat ≤ (dexOf d).totalResidual.toNat + e.inflowCap (mktOf m)
  pnlLo : (mktOf m).totalPosPnl.toNat - e.j.leg.posPnl.toNat ≤ (mktOf m₂).totalPosPnl.toNat
  slotEq : c₂.slot = c.slot
  frame : ∀ k, k ≠ dk → k ≠ mk → k ≠ e.j.key → k ∉ e.auxKeys → c₂.accts k = c.accts k

#print axioms waterfall_bounds
#print axioms exactTx_op17_frame

end Percolator.Verify.TypedWindDownBookBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownBookBase."
