/-
  Percolator.Verify.ProofC_WindDownLiveness — Proof C: Whole-Trace Wind-Down Side-Sum Invariant
  & Joined Bounded-Steps Termination (`LeanSVM.Verify.ChainLegSum` + `liveness_bounded_steps`)

  Closes `/tmp/perc.md` §3 Proof C (lines 32, 48, 60, 104):
    1. Named chain-level side-sum & active-leg count invariant (`ChainMktSideRawSumInv`) over
       `LeanSVM.Verify.ChainLegSum.{sumChainLegs, countChainLegs}` on a finite `Nodup` cover `pflKeys`.
    2. Automatic discharge of ALL `Liveness.change1_winddown_step_progress` preconditions:
       - `sideRawSumInv_implies_leg_rawB_le_rSide` (discharges `rawB ≤ rSide` via `sumChainLegs_mem_le`),
       - `sideRawSumInv_activeLegs_pos_exists_open_leg` (`countChainLegs_pos_exists`),
       - `sideRawSumInv_activeLegs_zero_implies_all_zero` (all 5 `Op 16` zero guards),
       - `sideRawSumInv_last_leg_zeroes_side` (`windDown_zeroes_on_last_leg`),
       - `sideRawSumInv_established_at_createMarket` & `sideRawSumInv_add_fresh_portfolio`,
       - `sideRawSumInv_preserved_by_clearDeadLeg` (actual compiled `Program.dispatch` `Op 13`
         permissionless `executeChainTxn` step preserving `ChainMktSideRawSumInv` & `activeLegs' = activeLegs - 1`).
    3. Joined whole-trace wind-down progress & bounded termination via `LeanSVM.Verify.liveness_bounded_steps`:
       - `proofC_winddown_joined_progress_and_termination` (`Op 13` × `≤ activeLegs₀` + `Op 16 ResolveMarket`,
         followed by constructive `Op 17 ClaimResolved` pro-rata payout via `Liveness.op17_claimResolved_succeeds`),
       - `mainnet_proofC_winddown_joined_progress_and_termination` (Mainnet + W4 frozen `ProgramLoaderLinkedTrace`).

  Strictly pure Lean 4 Core (`[propext, Classical.choice, Quot.sound]`):
  0 `sorry`, 0 `axiom`, 0 warnings (`-DwarningAsError=true`), 0 heartbeat bumps.
-/
import LeanSVM.Verify.ChainLegSum
import LeanSVM.Verify.ProgramTrace
import Percolator.Verify.Spec
import Percolator.Verify.MainnetFacts
import Percolator.Verify.KernelSpecs
import Percolator.Verify.Liveness

namespace Percolator.Verify.ProofC_WindDownLiveness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.MainnetFacts

/-- Definitionally identical (`rfl`) to `Promises.percOp23Guard`, `PercolatorAgaveStep/Trace`, & `PercolatorLoaderLinkedStep/Trace`. -/
abbrev windDownOp23Guard (ix : ByteArray) : Prop := 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher
abbrev WindDownAgaveStep (df : DeploymentFacts) {vb : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb) (aS aP : Pubkey → Prop) :=
  ProgramAgaveStep df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) aS aP windDownOp23Guard
abbrev WindDownAgaveTrace (df : DeploymentFacts) {vb : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb) (aS aP : Pubkey → Prop) :=
  ProgramAgaveTrace df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) aS aP windDownOp23Guard
abbrev WindDownLoaderLinkedStep (df : DeploymentFacts) {vb : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb)
    (pd : Pubkey) (ex : ByteArray → Ptr → SolanaM Unit) (aS aP : Pubkey → Prop) :=
  ProgramLoaderLinkedStep df.percProgId pd ex tcb.isOffCurve (fun k => k = df.vaultPdaKey) aS aP windDownOp23Guard
abbrev WindDownLoaderLinkedTrace (df : DeploymentFacts) {vb : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb)
    (pd : Pubkey) (ex : ByteArray → Ptr → SolanaM Unit) (aS aP : Pubkey → Prop) :=
  ProgramLoaderLinkedTrace df.percProgId pd ex tcb.isOffCurve (fun k => k = df.vaultPdaKey) aS aP windDownOp23Guard

/-! ### Section 1: Named Chain-Level Side-Sum & Active-Leg Count Invariant -/

def isLiveDexPflBool (df : DeploymentFacts) (a : ChainAcct) : Bool :=
  a.owner == df.percProgId && a.data.size == PflOff.size.toNat && acctMagic a == MAGIC_PORTFOLIO && acctPflDex a == df.dexKey

theorem isLiveDexPflBool_eq_true_iff {df : DeploymentFacts} {a : ChainAcct} :
    isLiveDexPflBool df a = true ↔ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey := by
  unfold isLiveDexPflBool isLivePflAcct; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Raw basis of `pKey`'s active leg at `slotIdx` in market `mktKey` on `side`, or `0`. -/
def legSideRawBasis (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) (side : UInt8) (pKey : Pubkey) (slotIdx : Nat) : Nat :=
  match c.accts pKey with
  | none => 0
  | some p => if isLiveDexPflBool df p && acctLegActive p slotIdx != 0 && acctLegMarket p slotIdx == mktKey && acctLegSide p slotIdx == side
              then (acctLegRawBasis p slotIdx).toNat else 0

/-- `true` iff `pKey` is a live `df` portfolio with an active non-flat (`side ∈ {1, 2}`, `rawBasis > 0`) leg at `slotIdx` for `mktKey`. -/
def legOpenBool (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) (pKey : Pubkey) (slotIdx : Nat) : Bool :=
  match c.accts pKey with
  | none => false
  | some p => isLiveDexPflBool df p && acctLegActive p slotIdx != 0 && acctLegMarket p slotIdx == mktKey &&
              (acctLegSide p slotIdx == SIDE_LONG || acctLegSide p slotIdx == SIDE_SHORT) && decide (0 < (acctLegRawBasis p slotIdx).toNat)

theorem legOpenBool_eq_true_iff {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {slotIdx : Nat} :
    legOpenBool df c mktKey pKey slotIdx = true ↔
      ∃ p, c.accts pKey = some p ∧ isLivePflAcct df.percProgId p ∧ acctPflDex p = df.dexKey ∧
        acctLegActive p slotIdx ≠ 0 ∧ acctLegMarket p slotIdx = mktKey ∧
        (acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p slotIdx).toNat := by
  unfold legOpenBool; cases c.accts pKey with
  | none => simp
  | some p => simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, isLiveDexPflBool_eq_true_iff, Option.some.injEq, exists_eq_left', and_assoc]

theorem legSideRawBasis_of_live {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {p : ChainAcct} {side : UInt8} {slotIdx : Nat}
    (hGet : c.accts pKey = some p) (hLive : isLivePflAcct df.percProgId p) (hDex : acctPflDex p = df.dexKey)
    (hAct : acctLegActive p slotIdx ≠ 0) (hMkt : acctLegMarket p slotIdx = mktKey) (hSide : acctLegSide p slotIdx = side) :
    legSideRawBasis df c mktKey side pKey slotIdx = (acctLegRawBasis p slotIdx).toNat := by
  unfold legSideRawBasis; simp [hGet, isLiveDexPflBool_eq_true_iff.mpr ⟨hLive, hDex⟩, hAct, hMkt, hSide]

theorem legSideRawBasis_zero_of_open_false {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {side : UInt8} {slotIdx : Nat}
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT) (hF : legOpenBool df c mktKey pKey slotIdx = false) :
    legSideRawBasis df c mktKey side pKey slotIdx = 0 := by
  unfold legSideRawBasis; cases hGet : c.accts pKey with
  | none => rfl
  | some p =>
    by_cases hC : (isLiveDexPflBool df p && acctLegActive p slotIdx != 0 && acctLegMarket p slotIdx == mktKey && acctLegSide p slotIdx == side) = true
    · simp only [hC, ↓reduceIte]; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hC; obtain ⟨⟨⟨hL, hA⟩, hM⟩, hS⟩ := hC
      have hNp : ¬ (0 < (acctLegRawBasis p slotIdx).toNat) := fun hP => by
        rw [legOpenBool_eq_true_iff.mpr ⟨p, hGet, (isLiveDexPflBool_eq_true_iff.mp hL).1, (isLiveDexPflBool_eq_true_iff.mp hL).2, hA, hM, hS ▸ hSide, hP⟩] at hF; cases hF
      omega
    · simp [hC]

theorem leg_closed_zeroes_sum_and_open {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {p : ChainAcct} {slotIdx : Nat}
    (hGet : c.accts pKey = some p) (hCl : acctLegActive p slotIdx = 0 ∨ (acctLegSide p slotIdx = SIDE_FLAT ∧ acctLegRawBasis p slotIdx = 0)) :
    legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx = 0 ∧ legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx = 0 ∧ legOpenBool df c mktKey pKey slotIdx = false := by
  unfold legSideRawBasis legOpenBool; rw [hGet]; rcases hCl with h0 | ⟨hF, _⟩
  · simp [h0]
  · simp [hF, show (SIDE_FLAT == SIDE_LONG) = false from rfl, show (SIDE_FLAT == SIDE_SHORT) = false from rfl]

/-- **Named Chain-Level Side-Sum & Active-Leg Count Invariant (`ChainMktSideRawSumInv`)** (`/tmp/perc.md:104`). -/
def ChainMktSideRawSumInv (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) (pflKeys : List Pubkey) : Prop :=
  pflKeys.Nodup ∧
  (∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys) ∧
  ∃ m, c.accts mktKey = some m ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = df.dexKey ∧
    (acctMktRawBasisLong m).toNat = sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys ∧
    (acctMktRawBasisShort m).toNat = sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys ∧
    (acctMktActiveLegs m).toNat = countChainLegs (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys ∧
    (acctMktOiLong m).toNat ≤ (acctMktRawBasisLong m).toNat ∧ (acctMktOiShort m).toNat ≤ (acctMktRawBasisShort m).toNat

/-! ### Section 2: Automatic Discharge of `rawB ≤ rSide`, Open-Leg Witness, Last-Leg Zeroing & Genesis -/

/-- **Automatic `rawB ≤ rSide` Discharge (`/tmp/perc.md:104`)** via `sumChainLegs_mem_le`. -/
theorem sideRawSumInv_implies_leg_rawB_le_rSide {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {pflKeys : List Pubkey}
    {m p : ChainAcct} {slotIdx : Nat} (hInv : ChainMktSideRawSumInv df c mktKey pflKeys)
    (hMkt : c.accts mktKey = some m) (hPfl : c.accts pKey = some p) (hLiveP : isLivePflAcct df.percProgId p)
    (hDexP : acctPflDex p = df.dexKey) (hSlot : slotIdx < MAX_LEGS.toNat) (hAct : acctLegActive p slotIdx ≠ 0)
    (hLegMkt : acctLegMarket p slotIdx = mktKey) (hSide : acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) :
    (acctLegRawBasis p slotIdx).toNat ≤ (if acctLegSide p slotIdx == SIDE_LONG then acctMktRawBasisLong m else acctMktRawBasisShort m).toNat := by
  obtain ⟨_, hCover, m', hM', _, _, hSumL, hSumS, _, _, _⟩ := hInv; rw [hMkt] at hM'; cases hM'
  have hMem := hCover pKey p hPfl hLiveP hDexP
  rcases hSide with hL | hS
  · simp only [hL, beq_self_eq_true, ↓reduceIte]; rw [hSumL, ← legSideRawBasis_of_live hPfl hLiveP hDexP hAct hLegMkt hL]; exact sumChainLegs_mem_le _ MAX_LEGS.toNat pflKeys hMem hSlot
  · simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hSumS, ← legSideRawBasis_of_live hPfl hLiveP hDexP hAct hLegMkt hS]; exact sumChainLegs_mem_le _ MAX_LEGS.toNat pflKeys hMem hSlot

/-- Whenever `acctMktActiveLegs m > 0`, `ChainMktSideRawSumInv` yields a concrete open leg `(pKey, slotIdx)` with `rawB ≤ rSide`. -/
theorem sideRawSumInv_activeLegs_pos_exists_open_leg {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {m : ChainAcct}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys) (hMkt : c.accts mktKey = some m) (hPos : 0 < (acctMktActiveLegs m).toNat) :
    ∃ pKey ∈ pflKeys, ∃ p, c.accts pKey = some p ∧ isLivePflAcct df.percProgId p ∧ acctPflDex p = df.dexKey ∧
      ∃ slotIdx, slotIdx < MAX_LEGS.toNat ∧ acctLegActive p slotIdx ≠ 0 ∧ acctLegMarket p slotIdx = mktKey ∧
        (acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p slotIdx).toNat ∧
        (acctLegRawBasis p slotIdx).toNat ≤ (if acctLegSide p slotIdx == SIDE_LONG then acctMktRawBasisLong m else acctMktRawBasisShort m).toNat := by
  have hInvAll := hInv; obtain ⟨_, _, m', hM', _, _, _, _, hCnt, _, _⟩ := hInv; rw [hMkt] at hM'; cases hM'; rw [hCnt] at hPos
  obtain ⟨pKey, hMem, slotIdx, hSlot, hOpen⟩ := countChainLegs_pos_exists _ MAX_LEGS.toNat pflKeys hPos
  obtain ⟨p, hPfl, hLiveP, hDexP, hAct, hLegMkt, hSide, hRawPos⟩ := legOpenBool_eq_true_iff.mp hOpen
  exact ⟨pKey, hMem, p, hPfl, hLiveP, hDexP, slotIdx, hSlot, hAct, hLegMkt, hSide, hRawPos,
    sideRawSumInv_implies_leg_rawB_le_rSide hInvAll hMkt hPfl hLiveP hDexP hSlot hAct hLegMkt hSide⟩

/-- When `activeLegs = 0`, `ChainMktSideRawSumInv` automatically forces ALL FIVE `Op 16` zero preconditions. -/
theorem sideRawSumInv_activeLegs_zero_implies_all_zero {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {m : ChainAcct}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys) (hMkt : c.accts mktKey = some m) (hZero : (acctMktActiveLegs m).toNat = 0) :
    acctMktActiveLegs m = 0 ∧ acctMktRawBasisLong m = 0 ∧ acctMktRawBasisShort m = 0 ∧ acctMktOiLong m = 0 ∧ acctMktOiShort m = 0 := by
  obtain ⟨_, _, m', hM', _, _, hSumL, hSumS, hCnt, hOiL, hOiS⟩ := hInv; rw [hMkt] at hM'; cases hM'
  have hAllF := (countChainLegs_eq_zero_iff _ MAX_LEGS.toNat pflKeys).mp (by omega : countChainLegs (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys = 0)
  have hRL0 : (acctMktRawBasisLong m).toNat = 0 := by rw [hSumL]; exact (sumChainLegs_eq_zero_iff _ _ _).mpr fun k hk i hi => legSideRawBasis_zero_of_open_false (Or.inl rfl) (hAllF k hk i hi)
  have hRS0 : (acctMktRawBasisShort m).toNat = 0 := by rw [hSumS]; exact (sumChainLegs_eq_zero_iff _ _ _).mpr fun k hk i hi => legSideRawBasis_zero_of_open_false (Or.inr rfl) (hAllF k hk i hi)
  have h0N : (0 : UInt64).toNat = 0 := rfl
  exact ⟨UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega)⟩

/-- When `activeLegs = 1` (final open leg), `rawB = rSide`, so `windDown_zeroes_on_last_leg` zeroes `oiSide'` & `rawSide'`. -/
theorem sideRawSumInv_last_leg_zeroes_side {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {pflKeys : List Pubkey}
    {m p : ChainAcct} {slotIdx : Nat} (hInv : ChainMktSideRawSumInv df c mktKey pflKeys)
    (hMkt : c.accts mktKey = some m) (hAct1 : (acctMktActiveLegs m).toNat = 1) (hPfl : c.accts pKey = some p)
    (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey) (hSlot : slotIdx < MAX_LEGS.toNat)
    (hAct : acctLegActive p slotIdx ≠ 0) (hLegMkt : acctLegMarket p slotIdx = mktKey)
    (hSide : acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) (hRawPos : 0 < (acctLegRawBasis p slotIdx).toNat) :
    let isL := acctLegSide p slotIdx == SIDE_LONG; let rawB := (acctLegRawBasis p slotIdx).toNat
    let rSide := (if isL then acctMktRawBasisLong m else acctMktRawBasisShort m).toNat
    let oiSide := (if isL then acctMktOiLong m else acctMktOiShort m).toNat
    rawB = rSide ∧ 0 < rSide ∧ windDownOi oiSide rawB rSide = 0 ∧ windDownRaw rawB rSide = 0 := by
  intro isL rawB rSide oiSide
  obtain ⟨hNd, hCover, m', hM', _, _, hSumL, hSumS, hCnt, hOiL, hOiS⟩ := hInv; rw [hMkt] at hM'; cases hM'
  have hMem := hCover pKey p hPfl hLiveP hDexP
  have hClr := countChainLegs_clear_one_nodup (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot
    (legOpenBool_eq_true_iff.mpr ⟨p, hPfl, hLiveP, hDexP, hAct, hLegMkt, hSide, hRawPos⟩)
  have hOtherF : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, (k ≠ pKey ∨ i ≠ slotIdx) → legOpenBool df c mktKey k i = false := by
    have h0 := (countChainLegs_eq_zero_iff (fun k i => if k = pKey ∧ i = slotIdx then false else legOpenBool df c mktKey k i) MAX_LEGS.toNat pflKeys).mp (by omega)
    intro k hk i hi hNe; have hki : ¬ (k = pKey ∧ i = slotIdx) := fun ⟨a, b⟩ => hNe.elim (· a) (· b); simpa [hki] using h0 k hk i hi
  have hEq : rawB = rSide ∧ oiSide ≤ rSide := by
    rcases hSide with hL | hS
    · have hSng := sumChainLegs_eq_single_when_count_one (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot
        (fun k hk i hi hNe => legSideRawBasis_zero_of_open_false (Or.inl rfl) (hOtherF k hk i hi hNe))
      dsimp only [rawB, rSide, oiSide, isL]; simp only [hL, beq_self_eq_true, ↓reduceIte]
      exact ⟨by rw [hSumL, hSng, legSideRawBasis_of_live hPfl hLiveP hDexP hAct hLegMkt hL], hOiL⟩
    · have hSng := sumChainLegs_eq_single_when_count_one (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot
        (fun k hk i hi hNe => legSideRawBasis_zero_of_open_false (Or.inr rfl) (hOtherF k hk i hi hNe))
      dsimp only [rawB, rSide, oiSide, isL]; simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [hSumS, hSng, legSideRawBasis_of_live hPfl hLiveP hDexP hAct hLegMkt hS], hOiS⟩
  exact ⟨hEq.1, by omega, windDown_zeroes_on_last_leg oiSide rawB rSide hEq.2 hEq.1 (by omega)⟩

/-- A freshly created market (`rawBasisLong = rawBasisShort = oiLong = oiShort = activeLegs = 0`) establishes `ChainMktSideRawSumInv`. -/
theorem sideRawSumInv_established_at_createMarket {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {m : ChainAcct}
    (hNd : pflKeys.Nodup) (hCover : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMkt : c.accts mktKey = some m) (hLiveM : isLiveMktAcct df.percProgId m) (hDexM : acctMktDex m = df.dexKey)
    (hRL0 : acctMktRawBasisLong m = 0) (hRS0 : acctMktRawBasisShort m = 0) (hOiL0 : acctMktOiLong m = 0) (hOiS0 : acctMktOiShort m = 0)
    (hAct0 : acctMktActiveLegs m = 0)
    (hNoLegs : ∀ pKey ∈ pflKeys, ∀ p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → ∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarket p i ≠ mktKey) :
    ChainMktSideRawSumInv df c mktKey pflKeys := by
  have hOpenF : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, legOpenBool df c mktKey k i = false := fun k hk i hi => by
    cases h : legOpenBool df c mktKey k i with
    | false => rfl
    | true => obtain ⟨p, hP, hLP, hDP, hAct, hLM, _, _⟩ := legOpenBool_eq_true_iff.mp h; exact absurd hLM (hNoLegs k hk p hP hLP hDP i hi hAct)
  refine ⟨hNd, hCover, m, hMkt, hLiveM, hDexM,
    by rw [hRL0]; exact ((sumChainLegs_eq_zero_iff _ _ _).mpr fun k hk i hi => legSideRawBasis_zero_of_open_false (Or.inl rfl) (hOpenF k hk i hi)).symm,
    by rw [hRS0]; exact ((sumChainLegs_eq_zero_iff _ _ _).mpr fun k hk i hi => legSideRawBasis_zero_of_open_false (Or.inr rfl) (hOpenF k hk i hi)).symm,
    by rw [hAct0]; exact ((countChainLegs_eq_zero_iff _ _ _).mpr hOpenF).symm, by rw [hOiL0, hRL0]; exact Nat.le_refl _, by rw [hOiS0, hRS0]; exact Nat.le_refl _⟩

theorem sideRawSumInv_add_fresh_portfolio {df : DeploymentFacts} {c : Chain} {mktKey pNew : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys) (hNotMem : pNew ∉ pflKeys)
    (hEmpty : ∀ i < MAX_LEGS.toNat, legOpenBool df c mktKey pNew i = false) :
    ChainMktSideRawSumInv df c mktKey (pNew :: pflKeys) := by
  obtain ⟨hNd, hCover, m, hM, hLM, hDM, hSL, hSS, hCnt, hOiL, hOiS⟩ := hInv
  exact ⟨List.nodup_cons.mpr ⟨hNotMem, hNd⟩, fun k p hk hL hD => List.mem_cons_of_mem pNew (hCover k p hk hL hD), m, hM, hLM, hDM,
    by rw [hSL, sumChainLegs_add_fresh_key _ _ _ pNew (fun i hi => legSideRawBasis_zero_of_open_false (Or.inl rfl) (hEmpty i hi))],
    by rw [hSS, sumChainLegs_add_fresh_key _ _ _ pNew (fun i hi => legSideRawBasis_zero_of_open_false (Or.inr rfl) (hEmpty i hi))],
    by rw [hCnt, countChainLegs_add_fresh_key _ _ _ pNew hEmpty], hOiL, hOiS⟩

/-! ### Section 3: Permissionless Compiled `Op 13` Chain Step & Preservation of `ChainMktSideRawSumInv` -/

def clearDeadLegMetas (dexKey mktKey pKey : Pubkey) : List TxAccMeta := [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pKey, true⟩]
def clearDeadLegIx : ByteArray := ByteArray.mk #[IxOp.clearDeadLeg]
def resolveMarketMetas (dexKey mktKey : Pubkey) : List TxAccMeta := [⟨dexKey, true⟩, ⟨mktKey, true⟩]
def resolveMarketIx : ByteArray := ByteArray.mk #[IxOp.resolveMarket]

/-- Concrete permissionless compiled `Op 13 ClearDeadLeg` chain step (`signers = []`). -/
def WindDownClearStep (df : DeploymentFacts) (mktKey : Pubkey) (c c' : Chain) : Prop :=
  ∃ pKey sPost,
    let metas := clearDeadLegMetas df.dexKey mktKey pKey
    AgaveTxBounds c metas [] clearDeadLegIx ∧
    Program.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadLegIx df.percProgId) = .ok () sPost ∧
    c' = executeChainTxn c df.percProgId Program.dispatch metas [] clearDeadLegIx

theorem windDownClearStep_to_agaveStep {df : DeploymentFacts} {vb : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb} {aS aP : Pubkey → Prop} {mktKey : Pubkey} {c c' : Chain}
    (hStep : WindDownClearStep df mktKey c c') : WindDownAgaveStep df tcb aS aP c c' [] := by
  obtain ⟨pKey, _, hB, _, hEq⟩ := hStep; rw [hEq, ← executeChainTxnWithCpi_default]
  exact ProgramAgaveStep.targetTx c (clearDeadLegMetas df.dexKey mktKey pKey) [] clearDeadLegIx hB (fun _ h => by cases h)

/-- Per-leg wind-down readiness (NO `rawB ≤ rSide` hypothesis — derived from `ChainMktSideRawSumInv`!). -/
def ChainLegWindDownReady (d m p : ChainAcct) (slotIdx : Nat) : Prop :=
  let rawB := acctLegRawBasis p slotIdx; let markP := acctMktMarkPrice m; let mmBps := acctMktMmBps m; let imBps := acctMktImBps m; let minMm := acctMktMinMm m
  let baseMm := if acctPflTotalMm p ≥ acctLegCachedMm p slotIdx then (acctPflTotalMm p - acctLegCachedMm p slotIdx).toNat else 0
  let baseIm := if acctPflTotalIm p ≥ acctLegCachedIm p slotIdx then (acctPflTotalIm p - acctLegCachedIm p slotIdx).toNat else 0
  acctLegMarketId p slotIdx = acctMktMarketId m ∧ (∀ j < slotIdx, acctLegActive p j = 0 ∨ acctLegMarketId p j ≠ acctMktMarketId m) ∧
  acctLegEntryK p slotIdx = (if acctLegSide p slotIdx == SIDE_LONG then acctMktKLong m else acctMktKShort m) ∧
  (acctLegPosPnl p slotIdx).toNat ≤ (acctMktTotalPosPnl m).toNat ∧
  (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat + (acctLegPosPnl p slotIdx).toNat < 2 ^ 64 ∧
  (acctDexTotalCapital d).toNat + (acctLegPosPnl p slotIdx).toNat < 2 ^ 64 ∧
  (acctLegLockedMm p slotIdx).toNat ≤ (acctPflTotalLockedMm p).toNat ∧
  (rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 ∧
  (((rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  (((rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  baseMm + specMarginUpper rawB markP mmBps minMm < 2 ^ 64 ∧ baseIm + specMarginUpper rawB markP imBps minMm < 2 ^ 64

/-- Self-inductive wind-down invariant joining `ChainMktSideRawSumInv` with post-exit-window `STATUS_WINDDOWN`. -/
def WindDownReadyInv (df : DeploymentFacts) (mktKey : Pubkey) (pflKeys : List Pubkey) (c : Chain) : Prop :=
  ChainDataBounded c ∧ ChainMktSideRawSumInv df c mktKey pflKeys ∧
  ∃ d m, c.accts df.dexKey = some d ∧ isLiveDexAcct df.percProgId d ∧ c.accts mktKey = some m ∧
    acctMktStatus m = STATUS_WINDDOWN ∧ (acctMktWindDownSlot m).toNat + (acctMktExitWindow m).toNat < 2 ^ 64 ∧
    c.slot ≥ acctMktWindDownSlot m + acctMktExitWindow m ∧ (acctMktAdlLong m).toNat ≤ ADL_ONE.toNat ∧
    (acctMktAdlShort m).toNat ≤ ADL_ONE.toNat ∧ (acctMktRealizedPool m).toNat ≤ (acctDexTotalResidual d).toNat ∧
    (∀ pKey p slotIdx, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      slotIdx < MAX_LEGS.toNat → legOpenBool df c mktKey pKey slotIdx = true →
      ChainLegWindDownReady d m p slotIdx ∧ ∀ j < MAX_LEGS.toNat, j ≠ slotIdx → legOpenBool df c mktKey pKey j = false)

def ResolveMarketBucketBounds (d m : ChainAcct) : Prop :=
  (acctMktRealizedPool m).toNat ≤ (acctDexTotalResidual d).toNat ∧ (acctMktInsurance m).toNat ≤ (acctDexTotalInsurance d).toNat ∧
  (acctMktBuffer m).toNat ≤ (acctDexTotalBuffer d).toNat ∧
  (acctMktInsurance m).toNat + (acctMktRealizedPool m).toNat + (acctMktBuffer m).toNat < 2 ^ 64 ∧
  (acctDexTotalInsurance d).toNat + (acctMktRealizedPool m).toNat + (acctMktBuffer m).toNat < 2 ^ 64 ∧
  (acctMktRewardAccrued m).toNat + (acctMktRealizedPool m).toNat + (acctMktInsurance m).toNat + (acctMktBuffer m).toNat < 2 ^ 64 ∧
  (acctDexTotalRewards d).toNat + (acctMktRealizedPool m).toNat + (acctMktInsurance m).toNat + (acctMktBuffer m).toNat < 2 ^ 64

private def ClearMktW (mData : Ptr) (x : UInt64) : Prop := inSpan (mData + 208) 48 x ∨ inSpan (mData + 288) 8 x
private def ClearPflW (fData slotIdx : Ptr) (x : UInt64) : Prop :=
  inSpan (fData + 4) 1 x ∨ inSpan (fData + 16) 8 x ∨ inSpan (fData + 88) 24 x ∨ inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x

private theorem clearMktW_sub {mData x : Ptr} (hm : MktPtrValid mData) (h : ClearMktW mData x) : inSpan mData MktOff.size x := by
  rcases h with h | h; exact hm.inSpan_sub (by decide) h; exact hm.inSpan_sub (by decide) h

private theorem clearPflW_sub {fData slotIdx x : Ptr} (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8) (h : ClearPflW fData slotIdx x) : inSpan fData PflOff.size x := by
  rcases h with h | h | h | h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hSlot h)

private theorem syncOrFree_sub_clearPflW {fData slotIdx x : Ptr} (hf : PflPtrValid fData) :
    (SyncLegFootprint fData slotIdx x → ClearPflW fData slotIdx x) ∧ (FreeLegFootprint fData slotIdx x → ClearPflW fData slotIdx x) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSub : ∀ o : UInt64, 88 ≤ o.toNat → o.toNat + 8 ≤ 112 → inSpan (fData + o) 8 x → inSpan (fData + 88) 24 x := fun o h1 h2 hx => by
    unfold inSpan at hx ⊢; rw [u64_add_toNat_noWrap (by have := hf.2; change fData.toNat + 976 < _ at this; omega)] at hx
    rw [u64_add_toNat_noWrap (by have := hf.2; change fData.toNat + 976 < _ at this; omega)]; exact ⟨by omega, by omega⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl (hSub PflOff.capital (by decide) (by decide) h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (hSub PflOff.totalMm (by decide) (by decide) h)))
    · exact Or.inr (Or.inr (Or.inl (hSub PflOff.totalIm (by decide) (by decide) h)))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))

private theorem findLegLoop_eq_of_first (fData mid slotIdx : UInt64) (s : SvmState) (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hFirst : ∀ j : Nat, j < slotIdx.toNat →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 ∨
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ mid) :
    Program.findLegLoop fData mid 0 s = .ok slotIdx s := by
  suffices ∀ n (i : UInt64), i.toNat ≤ slotIdx.toNat → slotIdx.toNat - i.toNat = n →
      Program.findLegLoop fData mid i s = .ok slotIdx s from this slotIdx.toNat 0 (Nat.zero_le _) (Nat.sub_zero _)
  intro n; induction n with
  | zero =>
    intro i hle h0; have hi : i = slotIdx := UInt64.toNat_inj.mp (by omega); subst hi
    unfold Program.findLegLoop
    have hGe : ¬ (i ≥ MAX_LEGS) := fun h => by have := UInt64.le_iff_toNat_le.mp h; change 8 ≤ i.toNat at this; omega
    simp only [hGe, ↓reduceDIte]; rw [do_bind_ok_iff]; refine ⟨_, _, (loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
    have hNe : (s.readU8 (Program.legPtrAt fData i + LegOff.active) != 0) = true := bne_iff_ne.mpr hAct
    simp only [hNe, ↓reduceIte]; rw [do_bind_ok_iff]; refine ⟨_, _, (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
    have hEq : (s.readU64 (Program.legPtrAt fData i + LegOff.marketId) == mid) = true := beq_iff_eq.mpr hMid
    simp only [hEq, ↓reduceIte]; rfl
  | succ k ih =>
    intro i hle hk; unfold Program.findLegLoop
    have hGe : ¬ (i ≥ MAX_LEGS) := fun h => by have := UInt64.le_iff_toNat_le.mp h; change 8 ≤ i.toNat at this; omega
    have hI1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by change i.toNat + 1 < _; omega)
    simp only [hGe, ↓reduceDIte]; rw [do_bind_ok_iff]; refine ⟨_, _, (loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
    rcases hFirst i.toNat (by omega) with h0 | hne
    · rw [UInt64.ofNat_toNat] at h0; simp only [h0, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) (by omega) (by omega)
    · by_cases ha : s.readU8 (Program.legPtrAt fData i + LegOff.active) = 0
      · simp only [ha, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) (by omega) (by omega)
      · have hNe : (s.readU8 (Program.legPtrAt fData i + LegOff.active) != 0) = true := bne_iff_ne.mpr ha
        simp only [hNe, ↓reduceIte]; rw [do_bind_ok_iff]; refine ⟨_, _, (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
        rw [UInt64.ofNat_toNat] at hne; have hF : (s.readU64 (Program.legPtrAt fData i + LegOff.marketId) == mid) = false := beq_false_of_ne hne
        simp only [hF, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) (by omega) (by omega)

/-- Tight memory frame, leg-closure, & `adl ≤ ADL_ONE` preservation for compiled `handleClearDeadLeg` in `STATUS_WINDDOWN` (built directly on `KernelSpecs`). -/
private theorem handleClearDeadLeg_winddown_frame {input : Ptr} {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {progId slotIdx : UInt64} {s sPost : SvmState}
    (hParse : Input.parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s)
    (hm : MktPtrValid (AccountView.dataPtr mkt)) (hf : PflPtrValid (AccountView.dataPtr pfl))
    (hDisjMF : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hSp : StackRoom s 144) (hWD : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hSlot : slotIdx.toNat < 8) (hAct : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.marketId) = s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirst : ∀ j < slotIdx.toNat, s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.active) = 0 ∨
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.marketId) ≠ s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hEntryK : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.entryK) =
      s.readU64 (AccountView.dataPtr mkt + if s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hHasRaw : 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
    (hAdlL : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlS : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hCall : Program.handleClearDeadLeg input s = .ok () sPost) :
    let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl; let lp := Program.legPtrAt fData slotIdx
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sPost.mem x = s.mem x) ∧
    (sPost.readU8 (lp + LegOff.active) = 0 ∨ (sPost.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ sPost.readU64 (lp + LegOff.rawBasis) = 0)) ∧
    (sPost.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧ (sPost.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
  intro mData fData lp; have hLpV := legPtrAt_spanValid hf hSlot
  have hMSz : MktOff.size.toNat = 464 := rfl
  have hm1 : STACK_MEM_HI.toNat ≤ mData.toNat := hm.1
  have hm1' : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat := hm.1
  have hm2 : mData.toNat + 464 < 2 ^ 64 := hm.2
  have h1U : (1 : UInt64).toNat = 1 := rfl; have h8U : (8 : UInt64).toNat = 8 := rfl
  unfold Program.handleClearDeadLeg at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨_, _, _, _, _⟩, _, hP, hCall⟩; rw [hParse] at hP; cases hP
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  have hCall := (bind_require_ok (bind_loadU8_ok hCall)).2
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨curSlot, sClk, hClk, hCall⟩
  obtain ⟨_, hClkAcc, hClkSt⟩ := getClockSlot_step curSlot s sClk (hSp.mono (by omega)) hClk
  have hClkHi : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sClk.mem x = s.mem x := fun x hx => hClkAcc x (by omega)
  have hClkM64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sClk.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 ho (hClkAcc.to_memStackOr (R := fun _ => False)) (fun _ _ h => h)
  have hClkL64 : ∀ j < 8, ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → sClk.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + o) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun j hj o ho =>
    (legPtrAt_spanValid hf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj)).memEqOutside_readU64 ho (hClkAcc.to_memStackOr (R := fun _ => False)) (fun _ _ h => h)
  have hClkL8 : ∀ j < 8, ∀ o : UInt64, o.toNat < PflOff.legStride.toNat → sClk.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + o) = s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun j hj o ho =>
    (legPtrAt_spanValid hf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj)).memEqOutside_readU8 ho (hClkAcc.to_memStackOr (R := fun _ => False)) id
  simp only [hWD, beq_self_eq_true, ↓reduceIte] at hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) (bind_loadU64_ok (bind_loadU64_ok hCall)) with ⟨_, _, hCall⟩
  have hCall := bind_loadU64_ok (bind_require_ok hCall).2
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨sl, sF, hF, hCall⟩
  have hFindClk : Program.findLegLoop fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotIdx sClk :=
    findLegLoop_eq_of_first fData (sClk.readU64 (mData + MktOff.marketId)) slotIdx sClk hSlot
      (by rw [← UInt64.ofNat_toNat (x := slotIdx), hClkL8 slotIdx.toNat hSlot LegOff.active (by decide), UInt64.ofNat_toNat]; exact hAct)
      (by rw [← UInt64.ofNat_toNat (x := slotIdx), hClkL64 slotIdx.toNat hSlot LegOff.marketId (by decide), UInt64.ofNat_toNat, hClkM64 MktOff.marketId (by decide)]; exact hMid)
      (fun j hj => by rw [hClkL8 j (by omega) LegOff.active (by decide), hClkL64 j (by omega) LegOff.marketId (by decide), hClkM64 MktOff.marketId (by decide)]; exact hFirst j hj)
  rw [hFindClk] at hF; cases hF
  have hCall := (bind_require_ok hCall).2
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_require_ok (bind_loadU64_ok (bind_loadU8_ok hCall)) with ⟨hOpenB, hCall⟩
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, sSet, hSet, hCall⟩
  -- `settleAndRefreshLeg` in wind-down with `entryK = kSide` and `hasOpenRaw = true`: writes ONLY inside `MemStackOr (ClearPflW fData slotIdx)`!
  have hSetF : memEqOutside sSet.mem sClk.mem (MemStackOr (ClearPflW fData slotIdx)) ∧ StackStep sClk sSet 40 := by
    unfold Program.settleAndRefreshLeg at hSet
    have hSet := bind_loadU8_ok hSet; have hSet := bind_loadU64_ok hSet; have hSet := bind_loadU64_ok hSet
    have hKeq : sClk.readU64 (lp + LegOff.entryK) = sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
      have hS8 : sClk.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) := by simpa [UInt64.ofNat_toNat] using hClkL8 slotIdx.toNat hSlot LegOff.side (by decide)
      have hE64 : sClk.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := by simpa [UInt64.ofNat_toNat] using hClkL64 slotIdx.toNat hSlot LegOff.entryK (by decide)
      rw [hE64, hS8, hEntryK]; split <;> rw [hClkM64 _ (by decide)]
    change (sClk.readU8 (Program.legPtrAt pfl.dataPtr slotIdx + LegOff.side) != SIDE_FLAT && decide (sClk.readU64 (Program.legPtrAt pfl.dataPtr slotIdx + LegOff.rawBasis) > 0)) = true at hOpenB
    simp only [hOpenB, ↓reduceIte] at hSet
    have hSet := bind_loadU64_ok hSet; have hSet := bind_loadU64_ok hSet
    have hIrref : ∀ a : UInt64, ¬ (a > a) := fun a h => Nat.lt_irrefl a.toNat (UInt64.lt_iff_toNat_lt.mp h)
    have hKeq' : sClk.readU64 (Program.legPtrAt pfl.dataPtr slotIdx + LegOff.entryK) = sClk.readU64 (mkt.dataPtr + if sClk.readU8 (Program.legPtrAt pfl.dataPtr slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := hKeq
    rw [hKeq'] at hSet; simp only [hIrref, ↓reduceIte] at hSet
    rw [bind_ok_iff] at hSet; rcases hSet with ⟨_, st1, hEK, hTail⟩; rw [storeU64_ok_iff] at hEK
    have hM1 : memEqOutside st1.mem sClk.mem (ClearPflW fData slotIdx) := fun x hx => by
      rw [hEK]; exact mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun hi => hx (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hi)))))
    have hSp1 : st1.stackSp = sClk.stackSp := by rw [hEK]; rfl
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp, sR, hR, hTail⟩
    have hSt1M : ∀ x, inSpan (AccountView.dataPtr mkt) MktOff.size x → st1.mem x = s.mem x := fun x hx =>
      (hM1 x (fun hp => not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hf hSlot hp) hx)).trans (hClkHi x (by have := hx.1; omega))
    have hREq : sR = st1 := by
      unfold Program.realizeWinnerPnl at hR; split at hR; · exact ((pure_ok_iff ..).mp hR).2
      have hR := bind_loadU64_ok hR; have hR := bind_loadU64_ok hR; have hR := bind_loadU8_ok hR
      have hStWD : st1.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN := (hSt1M _ (hm.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)).trans hWD
      simp only [hStWD, show (STATUS_WINDDOWN != STATUS_ACTIVE) = true from rfl, Bool.true_or, ↓reduceIte] at hR
      have hR := bind_loadU64_ok hR; have hR := bind_loadU64_ok hR
      have hRL : st1.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) := readU64_eq_of_memEqRange (hm.off_noWrap (by decide) (by decide)).2.1 fun x hx => hSt1M x (hm.inSpan_sub (by decide) hx)
      have hRS : st1.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) := readU64_eq_of_memEqRange (hm.off_noWrap (by decide) (by decide)).2.1 fun x hx => hSt1M x (hm.inSpan_sub (by decide) hx)
      have hHasB : (decide (st1.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) > 0) || decide (st1.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) > 0)) = true := by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, gt_iff_lt, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, hRL, hRS]; exact hHasRaw
      simp only [hHasB, ↓reduceIte] at hR; exact ((pure_ok_iff ..).mp hR).2
    subst sR
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sPp, hPp, hTail⟩; rw [storeU64_ok_iff] at hPp; subst sPp
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sSy, hSy, hRet⟩; rw [pure_ok_iff] at hRet; cases hRet.2
    have hR0 : StackRoom sClk 40 := (hClkSt.room_after hSp).mono (by omega)
    obtain ⟨hSyM, hSySt, _⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot _ sSet hf hSlot ⟨by change _ ≤ st1.stackSp.toNat; rw [hSp1]; exact hR0.1, by change st1.stackSp.toNat ≤ _; rw [hSp1]; exact hR0.2⟩ hSy
    refine ⟨fun x hx => ?_, ⟨by change _ ≤ sSet.stackSp.toNat; rw [← hSp1]; exact hSySt.1, by change sSet.stackSp.toNat ≤ _; rw [← hSp1]; exact hSySt.2⟩⟩
    rw [hSyM x (fun h => hx (h.elim Or.inl (fun h2 => Or.inr ((syncOrFree_sub_clearPflW hf).1 h2)))),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (fun hi => hx (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hi)))))),
        hM1 x (fun h => hx (Or.inr h))]
  -- `closeSingleLegSide`: writes ONLY inside `MemStackOr (ClearMktW mData)`, stack cost ≤ 16, & keeps both `adl ≤ ADL_ONE`!
  have hClose : ∀ oiO rO aO : UInt64, (208 ≤ oiO.toNat ∧ oiO.toNat + 8 ≤ 256) → (208 ≤ rO.toNat ∧ rO.toNat + 8 ≤ 256) → (208 ≤ aO.toNat ∧ aO.toNat + 8 ≤ 256) →
      ∀ {rawB : UInt64} {st st'}, StackRoom st 16 → Program.closeSingleLegSide mData oiO rO aO rawB true st = .ok () st' →
      memEqOutside st'.mem st.mem (MemStackOr (ClearMktW mData)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 256 → (o.toNat + 8 ≤ oiO.toNat ∨ oiO.toNat + 8 ≤ o.toNat) → (o.toNat + 8 ≤ rO.toNat ∨ rO.toNat + 8 ≤ o.toNat) → (o.toNat + 8 ≤ aO.toNat ∨ aO.toNat + 8 ≤ o.toNat) → st'.readU64 (mData + o) = st.readU64 (mData + o)) ∧
      (st'.readU64 (mData + aO)).toNat ≤ ADL_ONE.toNat ∧ StackStep st st' 16 := by
    intro oiO rO aO hO1 hO2 hO3 rawB st st' hSpC h; unfold Program.closeSingleLegSide at h
    have h := bind_loadU64_ok (bind_loadU64_ok h); simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_pureM_ok (PureM.checkedSub64 _ _ _) h with ⟨r', _, h⟩
    have hRest : ∀ (oiRed : UInt64) (s1 : SvmState), AccMemUnchanged st s1 → StackStep st s1 8 →
        (do let oi' ← checkedSub64 (st.readU64 (mData + oiO)) oiRed
            storeU64 mData oiO oi'; storeU64 mData rO r'
            storeU64 mData aO (← Program.deriveAdlU64 oi' r')) s1 = .ok () st' →
        memEqOutside st'.mem st.mem (MemStackOr (ClearMktW mData)) ∧
        (∀ o : UInt64, o.toNat + 8 ≤ 256 → (o.toNat + 8 ≤ oiO.toNat ∨ oiO.toNat + 8 ≤ o.toNat) → (o.toNat + 8 ≤ rO.toNat ∨ rO.toNat + 8 ≤ o.toNat) → (o.toNat + 8 ≤ aO.toNat ∨ aO.toNat + 8 ≤ o.toNat) → st'.readU64 (mData + o) = st.readU64 (mData + o)) ∧
        (st'.readU64 (mData + aO)).toNat ≤ ADL_ONE.toNat ∧ StackStep st st' 16 := fun oiRed s1 hA1 hSt1 hTail => by
      rcases bind_pureM_ok (PureM.checkedSub64 _ _ _) hTail with ⟨oi', _, hTail⟩
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, h2, hTail⟩; rw [storeU64_ok_iff] at h2; subst s2
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, h3, hTail⟩; rw [storeU64_ok_iff] at h3; subst s3
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨adl', s4, hAd, h4⟩; rw [storeU64_ok_iff] at h4; subst st'
      obtain ⟨hAEq, hAdAcc, hAdSt⟩ := deriveAdlU64_spec oi' r' adl' ((s1.writeU64 (mData + oiO) oi').writeU64 (mData + rO) r') s4 ⟨(hSt1.room_after hSpC).1, (hSt1.room_after hSpC).2⟩ hAd
      have hInM : ∀ o : UInt64, (208 ≤ o.toNat ∧ o.toNat + 8 ≤ 256) → ∀ x, inSpan (mData + o) 8 x → ClearMktW mData x := fun o ho x hx =>
        Or.inl (by unfold inSpan at hx ⊢; have h208 : (208 : UInt64).toNat = 208 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
                   rw [u64_add_toNat_noWrap (by omega)] at hx
                   rw [u64_add_toNat_noWrap (by omega)]; exact ⟨by omega, by omega⟩)
      refine ⟨fun x hx => by
          rw [mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (fun hi => hx (Or.inr (hInM aO hO3 x hi))),
              hAdAcc x (fun hlt => hx (Or.inl hlt)),
              mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (fun hi => hx (Or.inr (hInM rO hO2 x hi))),
              mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (fun hi => hx (Or.inr (hInM oiO hO1 x hi))),
              hA1 x (fun hlt => hx (Or.inl hlt))],
        fun o ho h1 h2 h3 => readU64_eq_of_memEqRange (hm.off_noWrap (by omega) (by decide)).2.1 fun x hx => by
          have hlt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have := (hm.inSpan_sub (by omega) hx).1; omega
          have hD : ∀ {a b : UInt64}, a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat → ({ off := a, size := 8 } : FieldSpan).disjoint { off := b, size := 8 } = true := fun h => by
            unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h
          rw [mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (spanValid_field_disj hm (by omega) (by omega) (hD h3) hx),
              hAdAcc x hlt,
              mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (spanValid_field_disj hm (by omega) (by omega) (hD h2) hx),
              mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by omega) (by decide)).2.1 (spanValid_field_disj hm (by omega) (by omega) (hD h1) hx), hA1 x hlt],
        by rw [SvmState.readU64_writeU64_same, hAEq]; exact deriveAdlNat_le_adlOne _ _, hSt1.trans ⟨hAdSt.1, hAdSt.2⟩⟩
    split at h
    · rw [bind_ok_iff] at h; rcases h with ⟨oiRed, s1, hRed, hTail⟩; rcases (pure_ok_iff ..).mp hRed with ⟨_, hEq1⟩; subst s1
      exact hRest oiRed st (AccMemUnchanged.refl _) (StackStep.refl st 8) hTail
    · split at h
      · rw [bind_ok_iff] at h; rcases h with ⟨oiRed, s1, hRed, hTail⟩; rcases (pure_ok_iff ..).mp hRed with ⟨_, hEq1⟩; subst s1
        exact hRest oiRed st (AccMemUnchanged.refl _) (StackStep.refl st 8) hTail
      · rw [bind_ok_iff] at h; rcases h with ⟨oiRed, s1, hRed, hTail⟩
        have ⟨_, _, hsp, hm'⟩ := Math.mulDiv64_ok_spec rawB _ _ oiRed st s1 (by have := hSpC.1; omega) hRed
        exact hRest oiRed s1 (fun x hx => hm' x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpC.2; omega)))) (StackStep.of_mulDiv (hSpC.mono (by omega)) hsp) hTail
  have hSetM64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sSet.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    (hm.memEqOutside_readU64 ho hSetF.1 (fun _ hi hp => not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hf hSlot hp) (hm.inSpan_sub ho hi))).trans (hClkM64 o ho)
  have hSpSet : StackRoom sSet 64 := (hClkSt.trans hSetF.2).room_after hSp
  have hAfterBranch : ∀ (sBr : SvmState),
      memEqOutside sBr.mem sSet.mem (MemStackOr (ClearMktW mData)) →
      (sBr.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat →
      (sBr.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat →
      StackStep sSet sBr 16 →
      (do storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0
          Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fData slotIdx curSlot
          Program.freeLegIfEmpty fData slotIdx) sBr = .ok () sPost →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sPost.mem x = s.mem x) ∧
      (sPost.readU8 (lp + LegOff.active) = 0 ∨ (sPost.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ sPost.readU64 (lp + LegOff.rawBasis) = 0)) ∧
      (sPost.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
      (sPost.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := fun sBr hBrM hBrAL hBrAS hBrSt hTail => by
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sT1, hT1, hTail⟩; rw [storeU8_ok_iff] at hT1; subst sT1
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sT2, hT2, hTail⟩; rw [storeU64_ok_iff] at hT2; subst sT2
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sT3, hT3, hTail⟩
    obtain ⟨hSubM, hSubSp, _⟩ := subU64At_step hm (by decide) hT3
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sSy2, hSy2, hFr⟩
    have hSpT3 : StackRoom sT3 40 := by have hR : StackRoom sBr 40 := (hBrSt.room_after hSpSet).mono (by omega); exact ⟨by rw [hSubSp]; exact hR.1, by rw [hSubSp]; exact hR.2⟩
    obtain ⟨hSy2M, _, _⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot sT3 sSy2 hf hSlot hSpT3 hSy2
    have hSy2Id := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot sT3 sSy2 hf hSlot hSpT3 hSy2
    obtain ⟨hFrM, _⟩ := kernel_freeLegIfEmpty_spec fData slotIdx sSy2 sPost hf hSlot hFr
    have hFrSt := kernel_freeLegIfEmpty_state fData slotIdx sSy2 sPost hf hSlot hFr
    have hNWraw := (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
    have hPostOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sPost.mem x = s.mem x := fun x hx hnm hnp => by
      rw [hFrM x (fun h => hnp ((syncOrFree_sub_clearPflW hf).2 h)),
          hSy2M x (fun h => h.elim (fun hlt => by omega) (fun h2 => hnp ((syncOrFree_sub_clearPflW hf).1 h2))),
          hSubM x (fun hi => hnm (Or.inr hi)),
          mem_writeU64_outside_span _ _ x _ hNWraw (fun hi => hnp (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hi))))),
          mem_writeU8_ne _ _ x _ (fun e => hnp (Or.inr (Or.inr (Or.inr (by subst e; exact hLpV.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩))))),
          hBrM x (fun h => h.elim (fun hlt => by omega) hnm),
          hSetF.1 x (fun h => h.elim (fun hlt => by omega) hnp), hClkHi x hx]
    have hPostAdl : ∀ o : UInt64, (o = MktOff.adlLong ∨ o = MktOff.adlShort) → sPost.readU64 (mData + o) = sBr.readU64 (mData + o) := fun o ho => by
      have hof : o.toNat + 8 ≤ 256 := by rcases ho with rfl | rfl <;> decide
      refine readU64_eq_of_memEqRange (hm.off_noWrap (by omega) (by decide)).2.1 fun x hx => ?_
      have hInM := hm.inSpan_sub (by omega) hx; have hNotP : ¬ ClearPflW fData slotIdx x := fun hp => not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hf hSlot hp) hInM
      rw [hFrM x (fun h => hNotP ((syncOrFree_sub_clearPflW hf).2 h)),
          hSy2M x (fun h => h.elim (fun hlt => by have := hInM.1; omega) (fun h2 => hNotP ((syncOrFree_sub_clearPflW hf).1 h2))),
          hSubM x (spanValid_field_disj hm (by omega) (by decide) (by rcases ho with rfl | rfl <;> decide) hx),
          mem_writeU64_outside_span _ _ x _ hNWraw (fun hi => hNotP (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hi))))),
          mem_writeU8_ne _ _ x _ (fun e => hNotP (Or.inr (Or.inr (Or.inr (by subst e; exact hLpV.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)))))]
    refine ⟨hPostOut, ?_, by rw [hPostAdl MktOff.adlLong (Or.inl rfl)]; exact hBrAL, by rw [hPostAdl MktOff.adlShort (Or.inr rfl)]; exact hBrAS⟩
    rcases hFrSt with rfl | ⟨_, _, hA0⟩
    · refine Or.inr ⟨hSy2Id.2.1.trans ?_, hSy2Id.2.2.2.1.trans ?_⟩
      · unfold SvmState.readU8
        rw [hSubM _ (fun hi => not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hSlot (hLpV.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩))) (hm.inSpan_sub (by decide) hi)),
            mem_writeU64_outside_span _ _ _ _ hNWraw (spanValid_field_disj hLpV (w1 := 1) (by decide) (by decide) (by decide) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩), mem_writeU8_same]
      · rw [readU64_eq_of_memEqRange hNWraw fun x hx => hSubM x (fun hi => not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hSlot (hLpV.inSpan_sub (by decide) hx))) (hm.inSpan_sub (by decide) hi)), SvmState.readU64_writeU64_same]
    · exact Or.inl hA0
  split at hCall
  · rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, sBr, hBr, hTail⟩
    obtain ⟨hM, hOth, hAL, hSt⟩ := hClose MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong (by decide) (by decide) (by decide) (hSpSet.mono (by omega)) hBr
    exact hAfterBranch sBr hM hAL (by rw [hOth MktOff.adlShort (by decide) (by decide) (by decide) (by decide), hSetM64 MktOff.adlShort (by decide)]; exact hAdlS) hSt hTail
  · rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, sBr, hBr, hTail⟩
    obtain ⟨hM, hOth, hAS, hSt⟩ := hClose MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort (by decide) (by decide) (by decide) (hSpSet.mono (by omega)) hBr
    exact hAfterBranch sBr hM (by rw [hOth MktOff.adlLong (by decide) (by decide) (by decide) (by decide), hSetM64 MktOff.adlLong (by decide)]; exact hAdlL) hAS hSt hTail

private theorem parseStrict_of_valid {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) :
    (∀ hL : 2 ≤ specs.length, (∀ j (hj : j < 2), (specs[j]'(by omega)).isDup = false) →
      Input.parseStrict2 input dupErr s = .ok (accPtr input specs 0, accPtr input specs 1, { ptr := afterAccsPtr input specs + 8, len := ixLen }, afterAccsPtr input specs + 8 + ixLen) s) ∧
    (∀ hL : 3 ≤ specs.length, (∀ j (hj : j < 3), (specs[j]'(by omega)).isDup = false) →
      Input.parseStrict3 input dupErr s = .ok (accPtr input specs 0, accPtr input specs 1, accPtr input specs 2, { ptr := afterAccsPtr input specs + 8, len := ixLen }, afterAccsPtr input specs + 8 + ixLen) s) := by
  have hND : ∀ {n} (hn : n ≤ specs.length), (∀ j (hj : j < n), (specs[j]'(by omega)).isDup = false) → ∀ j (hj : j < n), s.mem (accPtr input specs j) = ABI.nonDupMarker := fun {n} hn hF j hj => by
    have hS := hv.slotsValid j (by omega); unfold ValidAccSlot at hS; simp only [hF j hj, Bool.false_eq_true, ↓reduceIte] at hS; exact hS.1
  exact ⟨fun hL hF => by unfold Input.parseStrict2; exact (do_bind_ok_iff ..).mpr ⟨_, _, hv.parse2_valid hL, (do_bind_ok_iff ..).mpr ⟨_, _, (AccountView.requireNonDup_ok_iff ..).mpr ⟨hND hL hF 0 (by decide), rfl⟩, (do_bind_ok_iff ..).mpr ⟨_, _, (AccountView.requireNonDup_ok_iff ..).mpr ⟨hND hL hF 1 (by decide), rfl⟩, rfl⟩⟩⟩,
         fun hL hF => by unfold Input.parseStrict3; exact (do_bind_ok_iff ..).mpr ⟨_, _, hv.parse3_valid hL, (do_bind_ok_iff ..).mpr ⟨_, _, (AccountView.requireNonDup_ok_iff ..).mpr ⟨hND hL hF 0 (by decide), rfl⟩, (do_bind_ok_iff ..).mpr ⟨_, _, (AccountView.requireNonDup_ok_iff ..).mpr ⟨hND hL hF 1 (by decide), rfl⟩, (do_bind_ok_iff ..).mpr ⟨_, _, (AccountView.requireNonDup_ok_iff ..).mpr ⟨hND hL hF 2 (by decide), rfl⟩, rfl⟩⟩⟩⟩⟩

private theorem txSlot_disj_data {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} (pid : Pubkey)
    (hB : AgaveTxBounds c metas [] ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hND : ∀ k (hk : k < metas.length), ((txAccSpecs c metas [])[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {li lj : UInt64} (hli : li.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) (hlj : lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas []) i)) li
                  (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas []) j)) lj := by
  have hd := serializeTx_nonDup_disj_slots c metas [] ix pid hB hi hj hne (hND i hi) (hND j hj)
  have h1 := (serializeTx_slot_info c metas [] ix pid hB hi (hND i hi)).2.1
  have h2 := (serializeTx_slot_info c metas [] ix pid hB hj (hND j hj)).2.1
  have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas []) i) (by omega)
  have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas []) j) (by omega)
  unfold spansDisjoint; rcases hd with h | h; exact Or.inl (by omega); exact Or.inr (by omega)

/-- Sub-lemma executing permissionless `Op 13 ClearDeadLeg` at the `Chain` level and extracting post-state account fields. -/
private theorem clearDeadLeg_chain_exec {df : DeploymentFacts} {mktKey pKey : Pubkey} {c : Chain} {d m p : ChainAcct} {slotIdx : Nat}
    (hDataB : ChainDataBounded c) (hD : c.accts df.dexKey = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hM : c.accts mktKey = some m) (hLiveM : isLiveMktAcct df.percProgId m) (hDexM : acctMktDex m = df.dexKey)
    (hP : c.accts pKey = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey)
    (hWD : acctMktStatus m = STATUS_WINDDOWN) (hUnlOv : (acctMktWindDownSlot m).toNat + (acctMktExitWindow m).toNat < 2 ^ 64)
    (hUnlGe : c.slot ≥ acctMktWindDownSlot m + acctMktExitWindow m)
    (hAdlL : (acctMktAdlLong m).toNat ≤ ADL_ONE.toNat) (hAdlS : (acctMktAdlShort m).toNat ≤ ADL_ONE.toNat)
    (hResGe : (acctMktRealizedPool m).toNat ≤ (acctDexTotalResidual d).toNat)
    (hSlot : slotIdx < MAX_LEGS.toNat) (hAct : acctLegActive p slotIdx ≠ 0) (hLegMkt : acctLegMarket p slotIdx = mktKey)
    (hSide : acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) (hRawPos : 0 < (acctLegRawBasis p slotIdx).toNat)
    (hActGe1 : 1 ≤ (acctMktActiveLegs m).toNat)
    (hRawLeSide : (acctLegRawBasis p slotIdx).toNat ≤ (if acctLegSide p slotIdx == SIDE_LONG then acctMktRawBasisLong m else acctMktRawBasisShort m).toNat)
    (hOiL : (acctMktOiLong m).toNat ≤ (acctMktRawBasisLong m).toNat) (hOiS : (acctMktOiShort m).toNat ≤ (acctMktRawBasisShort m).toNat)
    (hLegRdy : ChainLegWindDownReady d m p slotIdx) :
    let metas := clearDeadLegMetas df.dexKey mktKey pKey
    let c' := executeChainTxn c df.percProgId Program.dispatch metas [] clearDeadLegIx
    WindDownClearStep df mktKey c c' ∧ c'.slot = c.slot ∧ c'.accts df.dexKey = some d ∧
    (∀ k, k ≠ df.dexKey → k ≠ mktKey → k ≠ pKey → c'.accts k = c.accts k) ∧
    ∃ m' p', c'.accts mktKey = some m' ∧ c'.accts pKey = some p' ∧
      isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧ acctMktStatus m' = STATUS_WINDDOWN ∧
      isLivePflAcct df.percProgId p' ∧ acctPflDex p' = df.dexKey ∧ otherLegsBytesEq p p' slotIdx ∧
      (acctLegActive p' slotIdx = 0 ∨ (acctLegSide p' slotIdx = SIDE_FLAT ∧ acctLegRawBasis p' slotIdx = 0)) ∧
      (acctMktActiveLegs m').toNat = (acctMktActiveLegs m).toNat - 1 ∧
      (acctMktRawBasisLong m').toNat = (acctMktRawBasisLong m).toNat - legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx ∧
      (acctMktRawBasisShort m').toNat = (acctMktRawBasisShort m).toNat - legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx ∧
      (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧ (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
      (acctMktAdlLong m').toNat ≤ ADL_ONE.toNat ∧ (acctMktAdlShort m').toNat ≤ ADL_ONE.toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 208 ∨ (256 ≤ o.toNat ∧ o.toNat + 8 ≤ 288) ∨ 296 ≤ o.toNat) →
        byteArrayReadU64 m'.data o.toNat = byteArrayReadU64 m.data o.toNat) := by
  intro metas c'
  have hDMNe : df.dexKey ≠ mktKey := fun h => by subst h; rw [hD] at hM; cases hM; exact isLiveDexAcct_not_mkt hLiveD hLiveM
  have hDPNe : df.dexKey ≠ pKey := fun h => by subst h; rw [hD] at hP; cases hP; exact isLiveDexAcct_not_pfl hLiveD hLiveP
  have hMPNe : mktKey ≠ pKey := fun h => by subst h; rw [hM] at hP; cases hP; exact isLiveMktAcct_not_pfl hLiveM hLiveP
  have hB : AgaveTxBounds c metas [] clearDeadLegIx := agaveTxBounds_of_chainDataBounded c metas [] clearDeadLegIx hDataB (by show 3 ≤ MAX_TX_ACCOUNTS; decide) (by decide)
  let sPre := serializeTx c metas [] clearDeadLegIx df.percProgId; let specs := txAccSpecs c metas []
  have hv := serializeTx_valid_input_of_bounds c metas [] clearDeadLegIx df.percProgId hB
  have hAllND : ∀ j (hj : j < metas.length), (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := txAccSpecs_all_nonDup_of_nodup c metas [] (by simp [metas, clearDeadLegMetas, hDMNe, hDPNe, hMPNe])
  let pDex := accPtr ACC_MEM_LO specs 0; let pMkt := accPtr ACC_MEM_LO specs 1; let pPfl := accPtr ACC_MEM_LO specs 2
  let ixPtr := afterAccsPtr ACC_MEM_LO specs + 8; let pidPtr := ixPtr + UInt64.ofNat clearDeadLegIx.size
  have hOrD : c.acctOrEmpty df.dexKey = d := by unfold Chain.acctOrEmpty; rw [hD]
  have hOrM : c.acctOrEmpty mktKey = m := by unfold Chain.acctOrEmpty; rw [hM]
  have hOrP : c.acctOrEmpty pKey = p := by unfold Chain.acctOrEmpty; rw [hP]
  have hLt0 : 0 < metas.length := by show 0 < 3; omega
  have hLt1 : 1 < metas.length := by show 1 < 3; omega
  have hLt2 : 2 < metas.length := by show 2 < 3; omega
  have hI0 := serializeTx_slot_info c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0)
  have hI1 := serializeTx_slot_info c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1)
  have hI2 := serializeTx_slot_info c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2)
  change ACC_MEM_LO.toNat ≤ pDex.toNat ∧ pDex.toNat + 88 + (c.acctOrEmpty df.dexKey).data.size + _ < _ ∧ _ at hI0
  change ACC_MEM_LO.toNat ≤ pMkt.toNat ∧ pMkt.toNat + 88 + (c.acctOrEmpty mktKey).data.size + _ < _ ∧ _ at hI1
  change ACC_MEM_LO.toNat ≤ pPfl.toNat ∧ pPfl.toNat + 88 + (c.acctOrEmpty pKey).data.size + _ < _ ∧ _ at hI2
  rw [hOrD, hLiveD.2.1] at hI0; rw [hOrM, hLiveM.2.1] at hI1; rw [hOrP, hLiveP.2.1] at hI2
  have hSepSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSzD : DexOff.size.toNat = 136 := rfl; have hSzM : MktOff.size.toNat = 464 := rfl; have hSzP : PflOff.size.toNat = 976 := rfl
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl; have hMaxL : MAX_LEGS.toNat = 8 := rfl
  have hDDataN : (AccountView.dataPtr pDex).toNat = pDex.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hMDataN : (AccountView.dataPtr pMkt).toNat = pMkt.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hFDataN : (AccountView.dataPtr pPfl).toNat = pPfl.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hmV : MktPtrValid (AccountView.dataPtr pMkt) := ⟨by omega, by omega⟩
  have hfV : PflPtrValid (AccountView.dataPtr pPfl) := ⟨by omega, by omega⟩
  have hDisjDM := txSlot_disj_data df.percProgId hB hLt0 hLt1 (by decide) hAllND (li := DexOff.size) (lj := MktOff.size) (by change _ ≤ (c.acctOrEmpty df.dexKey).data.size; rw [hOrD, hLiveD.2.1]; decide) (by change _ ≤ (c.acctOrEmpty mktKey).data.size; rw [hOrM, hLiveM.2.1]; decide)
  have hDisjDF := txSlot_disj_data df.percProgId hB hLt0 hLt2 (by decide) hAllND (li := DexOff.size) (lj := PflOff.size) (by change _ ≤ (c.acctOrEmpty df.dexKey).data.size; rw [hOrD, hLiveD.2.1]; decide) (by change _ ≤ (c.acctOrEmpty pKey).data.size; rw [hOrP, hLiveP.2.1]; decide)
  have hDisjMF := txSlot_disj_data df.percProgId hB hLt1 hLt2 (by decide) hAllND (li := MktOff.size) (lj := PflOff.size) (by change _ ≤ (c.acctOrEmpty mktKey).data.size; rw [hOrM, hLiveM.2.1]; decide) (by change _ ≤ (c.acctOrEmpty pKey).data.size; rw [hOrP, hLiveP.2.1]; decide)
  change spansDisjoint (AccountView.dataPtr pDex) DexOff.size (AccountView.dataPtr pMkt) MktOff.size at hDisjDM
  change spansDisjoint (AccountView.dataPtr pDex) DexOff.size (AccountView.dataPtr pPfl) PflOff.size at hDisjDF
  change spansDisjoint (AccountView.dataPtr pMkt) MktOff.size (AccountView.dataPtr pPfl) PflOff.size at hDisjMF
  have hPid := serializeTx_progId_eq c metas [] clearDeadLegIx df.percProgId hB
  let sIdxU : UInt64 := UInt64.ofNat slotIdx
  have hsIdxN : sIdxU.toNat = slotIdx := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLegOff : ∀ j < 8, ∀ o : UInt64, o.toNat < 104 → Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j) + o = AccountView.dataPtr pPfl + UInt64.ofNat (legOffNat j + o.toNat) := fun j hj o ho => by
    apply UInt64.toNat_inj.mp
    have hLpE : (Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j)).toNat = (AccountView.dataPtr pPfl).toNat + 144 + j * 104 := by
      unfold Program.legPtrAt
      have hm1 : (UInt64.ofNat j * PflOff.legStride).toNat = j * 104 := by rw [UInt64.toNat_mul, UInt64.toNat_ofNat', hStrP, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega), u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
    rw [u64_add_toNat_noWrap (by omega), hLpE, u64_add_ofNat_toNat_noWrap (by unfold legOffNat; rw [hHdrP, hStrP]; omega)]; unfold legOffNat; rw [hHdrP, hStrP]; omega
  have hRdD64 := fun o ho => serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0) hD o (by rw [hLiveD.2.1]; exact ho)
  have hRdM64 := fun o ho => serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM o (by rw [hLiveM.2.1]; exact ho)
  have hRdM8 := fun o ho => serializeTx_slot_readU8_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM o (by rw [hLiveM.2.1]; exact ho)
  have hRdP64 := fun o ho => serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP o (by rw [hLiveP.2.1]; exact ho)
  have hRdL8 : ∀ j < 8, ∀ o : UInt64, o.toNat < 104 → sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j) + o) = byteArrayRead p.data (legOffNat j + o.toNat) := fun j hj o ho => by
    have hFit : legOffNat j + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [hLegOff j hj o ho]; have h := serializeTx_slot_readU8_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP (UInt64.ofNat (legOffNat j + o.toNat)) (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega); rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  have hRdL64 : ∀ j < 8, ∀ o : UInt64, o.toNat + 8 ≤ 104 → sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) (UInt64.ofNat j) + o) = byteArrayReadU64 p.data (legOffNat j + o.toNat) := fun j hj o ho => by
    have hFit : legOffNat j + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [hLegOff j hj o (by omega)]; have h := serializeTx_slot_readU64_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP (UInt64.ofNat (legOffNat j + o.toNat)) (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega); rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  have hRdLPk : readPubkey sPre (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.market) = acctLegMarket p slotIdx := by
    have hMO : LegOff.market.toNat = 16 := rfl; have hFit : legOffNat slotIdx + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [hLegOff slotIdx hSlot LegOff.market (by decide)]; have h := serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP (UInt64.ofNat (legOffNat slotIdx + LegOff.market.toNat)) (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega); rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  have hParse3 := (parseStrict_of_valid hv (dupErr := PErr.aliasedAccounts)).2 (by rw [txAccSpecs_length]; show 3 ≤ 3; omega) (fun j hj => hAllND j (by show j < 3; omega))
  have hIx0 : sPre.readU8 ixPtr = IxOp.clearDeadLeg := by have h := serializeTx_ix_readU8 c metas [] clearDeadLegIx df.percProgId hB 0 (by decide); rwa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
  have hSidePre : sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) = acctLegSide p slotIdx := hRdL8 slotIdx hSlot LegOff.side (by decide)
  have hRawPre : sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis) = acctLegRawBasis p slotIdx := hRdL64 slotIdx hSlot LegOff.rawBasis (by decide)
  have hSyncPre : LegSyncBounds (AccountView.dataPtr pMkt) (AccountView.dataPtr pPfl) sIdxU (sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis)) sPre := by
    unfold LegSyncBounds; dsimp only; rw [hRawPre, hRdM64 MktOff.markPrice (by decide), hRdM64 MktOff.mmBps (by decide), hRdM64 MktOff.imBps (by decide), hRdM64 MktOff.minMm (by decide), hRdP64 PflOff.totalMm (by decide), hRdP64 PflOff.totalIm (by decide), hRdP64 PflOff.totalLockedMm (by decide), hRdP64 PflOff.capital (by decide), hRdL64 slotIdx hSlot LegOff.cachedMm (by decide), hRdL64 slotIdx hSlot LegOff.cachedIm (by decide), hRdL64 slotIdx hSlot LegOff.lockedMm (by decide)]
    exact ⟨hLegRdy.2.2.2.2.2.2.2.1, hLegRdy.2.2.2.2.2.2.2.2.1, hLegRdy.2.2.2.2.2.2.2.2.2.1, hLegRdy.2.2.2.2.2.2.2.2.2.2.1, hLegRdy.2.2.2.2.2.2.2.2.2.2.2, hLegRdy.2.2.2.2.2.2.1, by have hC := hLegRdy.2.2.2.2.1; unfold acctPflCapital acctPflTotalLockedMm acctLegPosPnl at hC; omega⟩
  have hEntryKPre : sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.entryK) =
      sPre.readU64 (AccountView.dataPtr pMkt + if sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
    rw [hRdL64 slotIdx hSlot LegOff.entryK (by decide), hSidePre]; rcases hSide with hL | hS
    · simp only [hL, beq_self_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.kLong (by decide)]; have hE := hLegRdy.2.2.1; simp only [hL, beq_self_eq_true, ↓reduceIte] at hE; exact hE
    · simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.kShort (by decide)]; have hE := hLegRdy.2.2.1; simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hE; exact hE
  have hRawLePre : (sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis)).toNat ≤
      (sPre.readU64 (AccountView.dataPtr pMkt + if sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat := by
    rw [hSidePre, hRawPre]; rcases hSide with hL | hS
    · simp only [hL, beq_self_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.rawBasisLong (by decide)]; have hR := hRawLeSide; simp only [hL, beq_self_eq_true, ↓reduceIte] at hR; exact hR
    · simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.rawBasisShort (by decide)]; have hR := hRawLeSide; simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hR; exact hR
  obtain ⟨sPost, hHandleOk, hDispFn, hActEq, _, _, hRSub, _, _, hOiLe, _, hOtherOi, hOtherR⟩ :=
    op13_clearDeadLeg_winddown_succeeds (input := ACC_MEM_LO) (s := sPre) (dex := pDex) (mkt := pMkt) (pfl := pPfl)
      (ix := { ptr := ixPtr, len := UInt64.ofNat clearDeadLegIx.size }) (progId := pidPtr) (slotIdx := sIdxU)
      hParse3 (by change 144 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hDisjDM hDisjDF hDisjMF
      ((serializeTx_slot_accIsWritable c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0)).mpr (metaIsWritable_of_getElem metas hLt0 rfl))
      ((serializeTx_slot_accIsWritable c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1)).mpr (metaIsWritable_of_getElem metas hLt1 rfl))
      ((serializeTx_slot_accIsWritable c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2)).mpr (metaIsWritable_of_getElem metas hLt2 rfl))
      (by rw [hPid, serializeTx_slot_accOwner c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0)]; change (c.acctOrEmpty df.dexKey).owner = _; rw [hOrD]; exact hLiveD.1)
      (by rw [serializeTx_slot_accDataLen c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0)]; change UInt64.ofNat (c.acctOrEmpty df.dexKey).data.size = _; rw [hOrD, hLiveD.2.1]; rfl)
      ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0) hD 0 (by rw [hLiveD.2.1]; decide)).trans hLiveD.2.2)
      (by rw [hPid, serializeTx_slot_accOwner c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1)]; change (c.acctOrEmpty mktKey).owner = _; rw [hOrM]; exact hLiveM.1)
      (by rw [serializeTx_slot_accDataLen c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1)]; change UInt64.ofNat (c.acctOrEmpty mktKey).data.size = _; rw [hOrM, hLiveM.2.1]; rfl)
      ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM 0 (by rw [hLiveM.2.1]; decide)).trans hLiveM.2.2)
      (by rw [hPid, serializeTx_slot_accOwner c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2)]; change (c.acctOrEmpty pKey).owner = _; rw [hOrP]; exact hLiveP.1)
      (by rw [serializeTx_slot_accDataLen c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2)]; change UInt64.ofNat (c.acctOrEmpty pKey).data.size = _; rw [hOrP, hLiveP.2.1]; rfl)
      ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP 0 (by rw [hLiveP.2.1]; decide)).trans hLiveP.2.2)
      (by rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0), serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM MktOff.dex (by rw [hLiveM.2.1]; decide)]; exact hDexM.symm)
      (by rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0), serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP PflOff.dex (by rw [hLiveP.2.1]; decide)]; exact hDexP.symm)
      ((hRdM8 MktOff.status (by decide)).trans hWD) (by rw [hRdM64 MktOff.windDownSlot (by decide), hRdM64 MktOff.exitWindow (by decide)]; exact hUnlOv)
      (by rw [hRdM64 MktOff.windDownSlot (by decide), hRdM64 MktOff.exitWindow (by decide)]; exact hUnlGe) (by rw [hsIdxN]; exact hSlot) (by rw [hRdL8 slotIdx hSlot LegOff.active (by decide)]; exact hAct)
      (by rw [hRdL64 slotIdx hSlot LegOff.marketId (by decide), hRdM64 MktOff.marketId (by decide)]; exact hLegRdy.1)
      (fun j hj => by rw [hsIdxN] at hj; rw [hRdL8 j (by omega) LegOff.active (by decide), hRdL64 j (by omega) LegOff.marketId (by decide), hRdM64 MktOff.marketId (by decide)]; exact hLegRdy.2.1 j hj)
      ⟨by unfold AccountView.keyPtr; have h8 : ABI.accKeyOffset.toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega, by unfold AccountView.keyPtr; have h8 : ABI.accKeyOffset.toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega⟩
      (by rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1), hRdLPk]; exact hLegMkt.symm)
      (by rw [hSidePre]; rcases hSide with h | h <;> (rw [h]; decide)) (by rw [hRawPre]; exact hRawPos) hEntryKPre
      (by rw [hRdM64 MktOff.adlLong (by decide)]; exact hAdlL) (by rw [hRdM64 MktOff.adlShort (by decide)]; exact hAdlS) (by rw [hRdM64 MktOff.activeLegs (by decide)]; exact hActGe1)
      (by rw [hRdL64 slotIdx hSlot LegOff.posPnl (by decide), hRdM64 MktOff.totalPosPnl (by decide)]; exact hLegRdy.2.2.2.1)
      (by rw [hRdM64 MktOff.realizedPool (by decide), hRdD64 DexOff.totalResidual (by decide)]; exact hResGe)
      (by rw [hRdP64 PflOff.capital (by decide), hRdP64 PflOff.totalLockedMm (by decide), hRdL64 slotIdx hSlot LegOff.posPnl (by decide)]; exact hLegRdy.2.2.2.2.1)
      (by rw [hRdD64 DexOff.totalCapital (by decide), hRdL64 slotIdx hSlot LegOff.posPnl (by decide)]; exact hLegRdy.2.2.2.2.2.1)
      (by rw [hRdL64 slotIdx hSlot LegOff.lockedMm (by decide), hRdP64 PflOff.totalLockedMm (by decide)]; exact hLegRdy.2.2.2.2.2.2.1) hSyncPre hRawLePre
      (by dsimp only; rw [hSidePre]; rcases hSide with hL | hS
          · simp only [hL, beq_self_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.oiLong (by decide), hRdM64 MktOff.rawBasisLong (by decide)]; exact hOiL
          · simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.oiShort (by decide), hRdM64 MktOff.rawBasisShort (by decide)]; exact hOiS)
  have hDispOk := hDispFn _ _ hv.parseIxOnly_valid (by change UInt64.ofNat clearDeadLegIx.size ≥ 1; decide) hIx0
  have hC'Eq : c' = commitTx c metas [] sPost := executeChainTxn_of_ok c df.percProgId Program.dispatch metas [] clearDeadLegIx hDispOk
  obtain ⟨hPostOut, hLegClosedS, hPostAdlL, hPostAdlS⟩ := handleClearDeadLeg_winddown_frame hParse3 hmV hfV hDisjMF
    ⟨by change 144 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩ ((hRdM8 MktOff.status (by decide)).trans hWD) (by rw [hsIdxN]; exact hSlot)
    (by rw [hRdL8 slotIdx hSlot LegOff.active (by decide)]; exact hAct) (by rw [hRdL64 slotIdx hSlot LegOff.marketId (by decide), hRdM64 MktOff.marketId (by decide)]; exact hLegRdy.1)
    (fun j hj => by rw [hsIdxN] at hj; rw [hRdL8 j (by omega) LegOff.active (by decide), hRdL64 j (by omega) LegOff.marketId (by decide), hRdM64 MktOff.marketId (by decide)]; exact hLegRdy.2.1 j hj)
    hEntryKPre (by rw [hRdM64 MktOff.rawBasisLong (by decide), hRdM64 MktOff.rawBasisShort (by decide)]; rcases hSide with hL | hS
                   · left; have hR := hRawLeSide; simp only [hL, beq_self_eq_true, ↓reduceIte] at hR; exact Nat.lt_of_lt_of_le hRawPos hR
                   · right; have hR := hRawLeSide; simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hR; exact Nat.lt_of_lt_of_le hRawPos hR)
    (by rw [hRdM64 MktOff.adlLong (by decide)]; exact hAdlL) (by rw [hRdM64 MktOff.adlShort (by decide)]; exact hAdlS) hHandleOk
  change ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearMktW (AccountView.dataPtr pMkt) x → ¬ ClearPflW (AccountView.dataPtr pPfl) sIdxU x → sPost.mem x = sPre.mem x at hPostOut
  have hNotWrite : ∀ {j : Nat} (hj : j < metas.length) {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun {j} hj {x} hx => by
    have hD1 := inSlotOwnerDataLen_disj_data_span c metas [] clearDeadLegIx hB hLt1 hj (hAllND 1 hLt1) (hAllND j hj) 0 MktOff.size (by change _ ≤ (c.acctOrEmpty mktKey).data.size; rw [hOrM, hLiveM.2.1]; decide) hx
    have hD2 := inSlotOwnerDataLen_disj_data_span c metas [] clearDeadLegIx hB hLt2 hj (hAllND 2 hLt2) (hAllND j hj) 0 PflOff.size (by change _ ≤ (c.acctOrEmpty pKey).data.size; rw [hOrP, hLiveP.2.1]; decide) hx
    have hInfoJ := serializeTx_slot_info c metas [] clearDeadLegIx df.percProgId hB hj (hAllND j hj)
    have hIJ1 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := hInfoJ.1
    have hIJ2 : (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with h | h
      · have h1 := h.1; rw [u64_add_toNat_noWrap (by omega)] at h1; omega
      · have h1 := h.1; rw [u64_add_toNat_noWrap (by omega)] at h1; omega
    exact hPostOut x (by omega) (fun hm => hD1 (by rw [u64_add_0]; exact clearMktW_sub hmV hm)) (fun hp => hD2 (by rw [u64_add_0]; exact clearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp))
  have hDexUnch : c'.accts df.dexKey = some d := by
    rw [hC'Eq]
    refine commitTx_acct_unchanged_of_mem_agree c metas [] clearDeadLegIx df.percProgId sPost df.dexKey d hB hD fun j hj hKey _ x hx => ?_
    have hj0 : j = 0 := by
      have hj3 : j < 3 := hj
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rfl
      · exfalso; exact hDMNe (by change mktKey = df.dexKey at hKey; exact hKey.symm)
      · exfalso; exact hDPNe (by change pKey = df.dexKey at hKey; exact hKey.symm)
    subst hj0
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hNW40 : (pDex + 40).toNat = pDex.toNat + 40 := u64_add_toNat_noWrap (by omega)
    have hx1 : pDex.toNat + 40 ≤ x.toNat := by have := hx.1; rw [hNW40] at this; exact this
    have hx2 : x.toNat < pDex.toNat + 88 + 136 := by have := hx.2; rw [hNW40, hLiveD.2.1] at this; omega
    refine hPostOut x (by omega) (fun hm => ?_) (fun hp => ?_)
    · have hd := serializeTx_nonDup_disj_slots c metas [] clearDeadLegIx df.percProgId hB hLt0 hLt1 (by decide) (hAllND 0 hLt0) (hAllND 1 hLt1)
      change pDex.toNat + 88 + (c.acctOrEmpty df.dexKey).data.size + _ ≤ pMkt.toNat ∨ pMkt.toNat + 88 + (c.acctOrEmpty mktKey).data.size + _ ≤ pDex.toNat at hd
      rw [hOrD, hLiveD.2.1, hOrM, hLiveM.2.1] at hd; have := (clearMktW_sub hmV hm).1; have := (clearMktW_sub hmV hm).2; rcases hd with h | h <;> omega
    · have hd := serializeTx_nonDup_disj_slots c metas [] clearDeadLegIx df.percProgId hB hLt0 hLt2 (by decide) (hAllND 0 hLt0) (hAllND 2 hLt2)
      change pDex.toNat + 88 + (c.acctOrEmpty df.dexKey).data.size + _ ≤ pPfl.toNat ∨ pPfl.toNat + 88 + (c.acctOrEmpty pKey).data.size + _ ≤ pDex.toNat at hd
      rw [hOrD, hLiveD.2.1, hOrP, hLiveP.2.1] at hd; have := (clearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp).1; have := (clearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp).2; rcases hd with h | h <;> omega
  obtain ⟨m', hM', hMOwn', hMSz', _, hMByte', _, hMU32', hMU64', hMPk'⟩ := commitTx_writable_slot_read c metas [] clearDeadLegIx df.percProgId sPost mktKey m hB hM 1 hLt1 rfl (hAllND 1 hLt1) (metaIsWritable_of_getElem metas hLt1 rfl) (fun x hx => hNotWrite hLt1 (Or.inl hx)) (fun x hx => hNotWrite hLt1 (Or.inr hx))
  obtain ⟨p', hP', hPOwn', hPSz', _, hPByte', _, hPU32', hPU64', hPPk'⟩ := commitTx_writable_slot_read c metas [] clearDeadLegIx df.percProgId sPost pKey p hB hP 2 hLt2 rfl (hAllND 2 hLt2) (metaIsWritable_of_getElem metas hLt2 rfl) (fun x hx => hNotWrite hLt2 (Or.inl hx)) (fun x hx => hNotWrite hLt2 (Or.inr hx))
  rw [← hC'Eq] at hM' hP'
  have hMKeep : ∀ off len : Nat, off + len ≤ 464 → (off + len ≤ 208 ∨ (256 ≤ off ∧ off + len ≤ 288) ∨ 296 ≤ off) →
      ∀ x, inSpan (AccountView.dataPtr pMkt + UInt64.ofNat off) (UInt64.ofNat len) x → sPost.mem x = sPre.mem x := fun off len hfit hsep x hx => by
    have h208 : (208 : UInt64).toNat = 208 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl; have h288 : (288 : UInt64).toNat = 288 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 := hx.1; have h2 := hx.2; rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1 h2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2
    exact hPostOut x (by omega)
      (fun hm => by rcases hm with h | h
                    · have a := h.1; have b := h.2; rw [u64_add_toNat_noWrap (by omega)] at a b; rcases hsep with _ | ⟨_, _⟩ | _ <;> omega
                    · have a := h.1; have b := h.2; rw [u64_add_toNat_noWrap (by omega)] at a b; rcases hsep with _ | ⟨_, _⟩ | _ <;> omega)
      (fun hp => not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp) ⟨by omega, by omega⟩)
  have hPKeep : ∀ off len : Nat, off + len ≤ 976 → (off + len ≤ 4 ∨ (24 ≤ off ∧ off + len ≤ 56) ∨ (144 ≤ off ∧ (off + len ≤ legOffNat slotIdx ∨ legOffNat slotIdx + 104 ≤ off))) →
      ∀ x, inSpan (AccountView.dataPtr pPfl + UInt64.ofNat off) (UInt64.ofNat len) x → sPost.mem x = sPre.mem x := fun off len hfit hsep x hx => by
    have h4 : (4 : UInt64).toNat = 4 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
    have h1a := hx.1; have h2a := hx.2; rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1a h2a; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2a
    have hLpN : (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU).toNat = (AccountView.dataPtr pPfl).toNat + 144 + slotIdx * 104 := by
      unfold Program.legPtrAt; have hm1 : (sIdxU * PflOff.legStride).toNat = slotIdx * 104 := by rw [UInt64.toNat_mul, hsIdxN, hStrP, Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega), u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
    exact hPostOut x (by omega) (fun hm => not_inSpan_of_spansDisjoint hDisjMF ⟨by omega, by omega⟩ (clearMktW_sub hmV hm))
      (fun hp => by rcases hp with h | h | h | h
                    · have a := h.1; have b := h.2; rw [u64_add_toNat_noWrap (by omega)] at a b; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    · have a := h.1; have b := h.2; rw [u64_add_toNat_noWrap (by omega)] at a b; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    · have a := h.1; have b := h.2; rw [u64_add_toNat_noWrap (by omega)] at a b; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    · have a := h.1; have b := h.2; unfold legOffNat at hsep; rw [hHdrP, hStrP] at hsep; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega)
  have hM'Side : (acctMktRawBasisLong m').toNat = (acctMktRawBasisLong m).toNat - legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx ∧
      (acctMktRawBasisShort m').toNat = (acctMktRawBasisShort m).toNat - legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx ∧
      (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧ (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat := by
    have hRL' : acctMktRawBasisLong m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.rawBasisLong) := by unfold acctMktRawBasisLong; rw [hMU64' MktOff.rawBasisLong.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
    have hRS' : acctMktRawBasisShort m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.rawBasisShort) := by unfold acctMktRawBasisShort; rw [hMU64' MktOff.rawBasisShort.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
    have hOiL' : acctMktOiLong m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.oiLong) := by unfold acctMktOiLong; rw [hMU64' MktOff.oiLong.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
    have hOiS' : acctMktOiShort m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.oiShort) := by unfold acctMktOiShort; rw [hMU64' MktOff.oiShort.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
    rcases hSide with hL | hS
    · have hSL : (sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG) = true := by rw [hSidePre, hL]; rfl
      simp only [hSL, ↓reduceIte] at hRSub hOiLe hOtherOi hOtherR
      have hVS : legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx = 0 := by unfold legSideRawBasis; rw [hP]; simp [hL, show (SIDE_LONG == SIDE_SHORT) = false from rfl]
      exact ⟨by rw [hRL', hRSub, hRawPre, hRdM64 MktOff.rawBasisLong (by decide), legSideRawBasis_of_live hP hLiveP hDexP hAct hLegMkt hL]; rfl,
             by rw [hRS', hOtherR, hRdM64 MktOff.rawBasisShort (by decide), hVS, Nat.sub_zero]; rfl,
             by rw [hOiL', hRL']; exact hOiLe,
             by rw [hOiS', hRS', hOtherOi, hOtherR, hRdM64 MktOff.oiShort (by decide), hRdM64 MktOff.rawBasisShort (by decide)]; exact hOiS⟩
    · have hSF : (sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG) = false := by rw [hSidePre, hS]; rfl
      simp only [hSF, Bool.false_eq_true, ↓reduceIte] at hRSub hOiLe hOtherOi hOtherR
      have hVL : legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx = 0 := by unfold legSideRawBasis; rw [hP]; simp [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]
      exact ⟨by rw [hRL', hOtherR, hRdM64 MktOff.rawBasisLong (by decide), hVL, Nat.sub_zero]; rfl,
             by rw [hRS', hRSub, hRawPre, hRdM64 MktOff.rawBasisShort (by decide), legSideRawBasis_of_live hP hLiveP hDexP hAct hLegMkt hS]; rfl,
             by rw [hOiL', hRL', hOtherOi, hOtherR, hRdM64 MktOff.oiLong (by decide), hRdM64 MktOff.rawBasisLong (by decide)]; exact hOiL,
             by rw [hOiS', hRS']; exact hOiLe⟩
  refine ⟨⟨pKey, sPost, hB, hDispOk, rfl⟩, by rw [hC'Eq]; rfl, hDexUnch,
    fun k h1 h2 h3 => by rw [hC'Eq]; exact commitTx_not_writable_eq c metas [] sPost (by simp [metas, clearDeadLegMetas, metaIsWritable, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm, beq_false_of_ne h3.symm]),
    m', p', hM', hP',
    ⟨hMOwn'.trans hLiveM.1, hMSz'.trans hLiveM.2.1, by unfold acctMagic; rw [hMU32' 0 (by rw [hLiveM.2.1]; decide)]; exact (readU32_eq_of_memEqRange (by rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]; omega) fun x hx => hMKeep 0 4 (by decide) (by decide) x hx).trans ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM 0 (by rw [hLiveM.2.1]; decide)).trans hLiveM.2.2)⟩,
    by unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; have h16 : MktOff.dex.toNat = 16 := rfl; exact (readPubkey_eq_of_memEqRange (by change (AccountView.dataPtr pMkt + MktOff.dex).toNat + 32 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hMKeep MktOff.dex.toNat 32 (by decide) (by decide) x (by rw [UInt64.ofNat_toNat]; exact hx)).trans ((serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM MktOff.dex (by rw [hLiveM.2.1]; decide)).trans hDexM),
    by unfold acctMktStatus; rw [hMByte' MktOff.status.toNat (by rw [hLiveM.2.1]; decide)]; have : MktOff.status.toNat = 4 := rfl; exact (hMKeep MktOff.status.toNat 1 (by decide) (by decide) _ ⟨Nat.le_refl _, by rw [UInt64.ofNat_toNat, u64_add_toNat_noWrap (by omega)]; change _ < _ + 1; omega⟩).trans (by rw [UInt64.ofNat_toNat]; exact (hRdM8 MktOff.status (by decide)).trans hWD),
    ⟨hPOwn'.trans hLiveP.1, hPSz'.trans hLiveP.2.1, by unfold acctMagic; rw [hPU32' 0 (by rw [hLiveP.2.1]; decide)]; exact (readU32_eq_of_memEqRange (by rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]; omega) fun x hx => hPKeep 0 4 (by decide) (Or.inl (by decide)) x hx).trans ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP 0 (by rw [hLiveP.2.1]; decide)).trans hLiveP.2.2)⟩,
    by unfold acctPflDex; rw [hPPk' PflOff.dex.toNat (by rw [hLiveP.2.1]; decide), UInt64.ofNat_toNat]; have h24 : PflOff.dex.toNat = 24 := rfl; exact (readPubkey_eq_of_memEqRange (by change (AccountView.dataPtr pPfl + PflOff.dex).toNat + 32 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hPKeep PflOff.dex.toNat 32 (by decide) (Or.inr (Or.inl (by decide))) x (by rw [UInt64.ofNat_toNat]; exact hx)).trans ((serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP PflOff.dex (by rw [hLiveP.2.1]; decide)).trans hDexP),
    fun j hj hne b hb => by have hFit : legOffNat j + b < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
                            have hPreB := serializeTx_slot_readU8 c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) (legOffNat j + b) (by change _ < (c.acctOrEmpty pKey).data.size; rw [hOrP, hLiveP.2.1]; exact hFit)
                            change sPre.mem (AccountView.dataPtr pPfl + UInt64.ofNat (legOffNat j + b)) = byteArrayRead (c.acctOrEmpty pKey).data _ at hPreB; rw [hOrP] at hPreB
                            rw [hPByte' (legOffNat j + b) (by rw [hLiveP.2.1]; exact hFit), hPKeep (legOffNat j + b) 1 (by omega) (Or.inr (Or.inr ⟨by unfold legOffNat; rw [hHdrP, hStrP]; omega, by unfold legOffNat; rw [hHdrP, hStrP]; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt; exact Or.inl (by omega); exact Or.inr (by omega)⟩)) _ ⟨Nat.le_refl _, by rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)]; omega⟩, hPreB],
    by have hA : acctLegActive p' slotIdx = sPost.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.active) := by unfold acctLegActive; rw [hPByte' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 0 < _; omega), ← hLegOff slotIdx hSlot LegOff.active (by decide)]; rfl
       have hS : acctLegSide p' slotIdx = sPost.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) := by unfold acctLegSide; rw [hPByte' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 1 < _; omega), ← hLegOff slotIdx hSlot LegOff.side (by decide)]; rfl
       have hR : acctLegRawBasis p' slotIdx = sPost.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis) := by unfold acctLegRawBasis; rw [hPU64' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), ← hLegOff slotIdx hSlot LegOff.rawBasis (by decide)]
       rcases hLegClosedS with h0 | ⟨hF, hR0⟩; exact Or.inl (hA.trans h0); exact Or.inr ⟨hS.trans hF, hR.trans hR0⟩,
    by unfold acctMktActiveLegs; rw [hMU64' MktOff.activeLegs.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat, hActEq, hRdM64 MktOff.activeLegs (by decide)],
    hM'Side.1, hM'Side.2.1, hM'Side.2.2.1, hM'Side.2.2.2,
    by unfold acctMktAdlLong; rw [hMU64' MktOff.adlLong.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; exact hPostAdlL,
    by unfold acctMktAdlShort; rw [hMU64' MktOff.adlShort.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; exact hPostAdlS,
    fun o ho hsep => by rw [hMU64' o.toNat (by rw [hLiveM.2.1]; exact ho), UInt64.ofNat_toNat]; exact (readU64_eq_of_memEqRange (by change (AccountView.dataPtr pMkt + o).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hMKeep o.toNat 8 ho hsep x (by rw [UInt64.ofNat_toNat]; exact hx)).trans (hRdM64 o ho)⟩

/-- **Change 1 Single-Leg Wind-Down Preservation (`sideRawSumInv_preserved_by_clearDeadLeg`)**:
    Discharges `rawB ≤ rSide` AUTOMATICALLY from `ChainMktSideRawSumInv`, executes permissionless
    compiled `Program.dispatch` `Op 13 ClearDeadLeg`, **PRESERVES `ChainMktSideRawSumInv`** &
    `WindDownReadyInv`, and strictly decrements `activeLegs' = activeLegs - 1 < activeLegs`! -/
theorem sideRawSumInv_preserved_by_clearDeadLeg
    {df : DeploymentFacts} {mktKey pKey : Pubkey} {pflKeys : List Pubkey} {c : Chain} {slotIdx : Nat}
    (hInv : WindDownReadyInv df mktKey pflKeys c) (hSlot : slotIdx < MAX_LEGS.toNat)
    (hOpen : legOpenBool df c mktKey pKey slotIdx = true) :
    let metas := clearDeadLegMetas df.dexKey mktKey pKey
    let c' := executeChainTxn c df.percProgId Program.dispatch metas [] clearDeadLegIx
    WindDownClearStep df mktKey c c' ∧ WindDownReadyInv df mktKey pflKeys c' ∧ ChainMktSideRawSumInv df c' mktKey pflKeys ∧
    (chainMktActiveLegs c' mktKey).toNat = (chainMktActiveLegs c mktKey).toNat - 1 ∧
    (chainMktActiveLegs c' mktKey).toNat < (chainMktActiveLegs c mktKey).toNat ∧
    c'.accts df.dexKey = c.accts df.dexKey ∧ (∀ k, k ≠ df.dexKey → k ≠ mktKey → k ≠ pKey → c'.accts k = c.accts k) ∧
    (∀ d m, c.accts df.dexKey = some d → c.accts mktKey = some m → ResolveMarketBucketBounds d m →
      ∃ m', c'.accts mktKey = some m' ∧ ResolveMarketBucketBounds d m' ∧ acctMktRealizedPool m' = acctMktRealizedPool m ∧ acctMktTotalPosPnl m' = acctMktTotalPosPnl m) := by
  intro metas c'
  obtain ⟨hDataB, hSideInv, d, m, hD, hLiveD, hM, hWD, hUnlOv, hUnlGe, hAdlL, hAdlS, hResGe, hAllLegs⟩ := hInv
  obtain ⟨hNd, hCover, m0, hM0, hLiveM, hDexM, hSumL, hSumS, hCnt, hOiL, hOiS⟩ := hSideInv; rw [hM] at hM0; cases hM0
  obtain ⟨p, hP, hLiveP, hDexP, hAct, hLegMkt, hSide, hRawPos⟩ := legOpenBool_eq_true_iff.mp hOpen
  have hMem := hCover pKey p hP hLiveP hDexP; have ⟨hLegRdy, hUniqP⟩ := hAllLegs pKey p slotIdx hP hLiveP hDexP hSlot hOpen
  have hRawLeSide := sideRawSumInv_implies_leg_rawB_le_rSide ⟨hNd, hCover, m, hM, hLiveM, hDexM, hSumL, hSumS, hCnt, hOiL, hOiS⟩ hM hP hLiveP hDexP hSlot hAct hLegMkt hSide
  have hActGe1 : 1 ≤ (acctMktActiveLegs m).toNat := by have := countChainLegs_clear_one_nodup (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot hOpen; omega
  obtain ⟨hStep, hSlotEq, hDexUnch, hUnt, m', p', hM', hP', hLiveM', hDexM', hWD', hLiveP', hDexP', hOtherLegsP', hSlotClosedP',
          hM'Act, hM'RL, hM'RS, hM'OiL, hM'OiS, hPostAdlL, hPostAdlS, hMU64Keep⟩ :=
    clearDeadLeg_chain_exec hDataB hD hLiveD hM hLiveM hDexM hP hLiveP hDexP hWD hUnlOv hUnlGe hAdlL hAdlS hResGe hSlot hAct hLegMkt hSide hRawPos hActGe1 hRawLeSide hOiL hOiS hLegRdy
  have hLegEqOther : ∀ k, ∀ i < MAX_LEGS.toNat, ¬ (k = pKey ∧ i = slotIdx) →
      (∀ sd, legSideRawBasis df c' mktKey sd k i = legSideRawBasis df c mktKey sd k i) ∧ legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i := fun k i hi hne => by
    by_cases hk : k = pKey
    · subst hk; have hF := legBytesEq_preserves_fields (hOtherLegsP' i hi (fun h => hne ⟨rfl, h⟩))
      have hB1 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP', hDexP'⟩; have hB0 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP, hDexP⟩
      exact ⟨fun sd => by unfold legSideRawBasis; rw [hP', hP]; dsimp only; rw [hB1, hB0, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1],
             by unfold legOpenBool; rw [hP', hP]; dsimp only; rw [hB1, hB0, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1]⟩
    · by_cases hd : k = df.dexKey
      · subst hd; have hB : isLiveDexPflBool df d = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD (isLiveDexPflBool_eq_true_iff.mp h).1
        exact ⟨fun sd => by unfold legSideRawBasis; rw [hDexUnch, hD], by unfold legOpenBool; rw [hDexUnch, hD]⟩
      · by_cases hm : k = mktKey
        · subst hm; have hB1 : isLiveDexPflBool df m' = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLiveM' (isLiveDexPflBool_eq_true_iff.mp h).1
          have hB0 : isLiveDexPflBool df m = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLiveM (isLiveDexPflBool_eq_true_iff.mp h).1
          exact ⟨fun sd => by unfold legSideRawBasis; rw [hM', hM]; simp [hB1, hB0], by unfold legOpenBool; rw [hM', hM]; simp [hB1, hB0]⟩
        · have hEq := hUnt k hd hm hk; exact ⟨fun sd => by unfold legSideRawBasis; rw [hEq], by unfold legOpenBool; rw [hEq]⟩
  have hCl := leg_closed_zeroes_sum_and_open (df := df) (mktKey := mktKey) hP' hSlotClosedP'
  have hSideInv' : ChainMktSideRawSumInv df c' mktKey pflKeys := by
    have hCover' : ∀ k a, c'.accts k = some a → isLivePflAcct df.percProgId a → acctPflDex a = df.dexKey → k ∈ pflKeys := fun k a hk hL hDk => by
      by_cases h1 : k = df.dexKey; · subst h1; rw [hDexUnch] at hk; cases hk; exact absurd hL (isLiveDexAcct_not_pfl hLiveD)
      by_cases h2 : k = mktKey; · subst h2; rw [hM'] at hk; cases hk; exact absurd hL (isLiveMktAcct_not_pfl hLiveM')
      by_cases h3 : k = pKey; · subst h3; exact hMem
      rw [hUnt k h1 h2 h3] at hk; exact hCover k a hk hL hDk
    have hSL' := (sumChainLegs_congr (legSideRawBasis df c' mktKey SIDE_LONG) (fun k i => if k = pKey ∧ i = slotIdx then 0 else legSideRawBasis df c mktKey SIDE_LONG k i) MAX_LEGS.toNat pflKeys
      fun k _ i hi => by by_cases hki : k = pKey ∧ i = slotIdx
                         · rcases hki with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hCl.1
                         · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).1 SIDE_LONG).trans (sumChainLegs_zero_one_nodup _ MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot)
    have hSS' := (sumChainLegs_congr (legSideRawBasis df c' mktKey SIDE_SHORT) (fun k i => if k = pKey ∧ i = slotIdx then 0 else legSideRawBasis df c mktKey SIDE_SHORT k i) MAX_LEGS.toNat pflKeys
      fun k _ i hi => by by_cases hki : k = pKey ∧ i = slotIdx
                         · rcases hki with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hCl.2.1
                         · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).1 SIDE_SHORT).trans (sumChainLegs_zero_one_nodup _ MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot)
    have hCnt' : countChainLegs (legOpenBool df c' mktKey) MAX_LEGS.toNat pflKeys + 1 = countChainLegs (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys := by
      rw [countChainLegs_congr (legOpenBool df c' mktKey) (fun k i => if k = pKey ∧ i = slotIdx then false else legOpenBool df c mktKey k i) MAX_LEGS.toNat pflKeys
        fun k _ i hi => by by_cases hki : k = pKey ∧ i = slotIdx
                           · rcases hki with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hCl.2.2
                           · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).2]
      exact countChainLegs_clear_one_nodup _ MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot hOpen
    exact ⟨hNd, hCover', m', hM', hLiveM', hDexM', by rw [hM'RL, hSumL, hSL'], by rw [hM'RS, hSumS, hSS'], by omega, hM'OiL, hM'OiS⟩
  have hWDInv' : WindDownReadyInv df mktKey pflKeys c' := by
    refine ⟨fun k a hk => by by_cases h1 : k = df.dexKey; subst h1; rw [hDexUnch] at hk; cases hk; exact hDataB _ d hD; by_cases h2 : k = mktKey; subst h2; rw [hM'] at hk; cases hk; rw [hLiveM'.2.1, ← hLiveM.2.1]; exact hDataB _ m hM; by_cases h3 : k = pKey; subst h3; rw [hP'] at hk; cases hk; rw [hLiveP'.2.1, ← hLiveP.2.1]; exact hDataB _ p hP; rw [hUnt k h1 h2 h3] at hk; exact hDataB k a hk,
      hSideInv', d, m', hDexUnch, hLiveD, hM', hWD',
      by unfold acctMktWindDownSlot acctMktExitWindow; rw [hMU64Keep MktOff.windDownSlot (by decide) (by decide), hMU64Keep MktOff.exitWindow (by decide) (by decide)]; exact hUnlOv,
      by rw [hSlotEq]; unfold acctMktWindDownSlot acctMktExitWindow; rw [hMU64Keep MktOff.windDownSlot (by decide) (by decide), hMU64Keep MktOff.exitWindow (by decide) (by decide)]; exact hUnlGe,
      hPostAdlL, hPostAdlS, by unfold acctMktRealizedPool; rw [hMU64Keep MktOff.realizedPool (by decide) (by decide)]; exact hResGe, fun qKey q sQ hQ hLQ hDQ hsQ hOpenQ => ?_⟩
    have hQNeD : qKey ≠ df.dexKey := fun h => by subst h; rw [hDexUnch] at hQ; cases hQ; exact isLiveDexAcct_not_pfl hLiveD hLQ
    have hQNeM : qKey ≠ mktKey := fun h => by subst h; rw [hM'] at hQ; cases hQ; exact isLiveMktAcct_not_pfl hLiveM' hLQ
    have hQNeP : qKey ≠ pKey := fun h => by subst h; by_cases hsEq : sQ = slotIdx; subst hsEq; rw [hCl.2.2] at hOpenQ; cases hOpenQ; rw [(hLegEqOther qKey sQ hsQ (fun ⟨_, b⟩ => hsEq b)).2, hUniqP sQ hsQ hsEq] at hOpenQ; cases hOpenQ
    have hQc : c.accts qKey = some q := (hUnt qKey hQNeD hQNeM hQNeP).symm.trans hQ
    have ⟨hRdyQ, hUniqQ⟩ := hAllLegs qKey q sQ hQc hLQ hDQ hsQ (by rwa [(hLegEqOther qKey sQ hsQ (fun ⟨a, _⟩ => hQNeP a)).2] at hOpenQ)
    refine ⟨?_, fun j hj hne => by rw [(hLegEqOther qKey j hj (fun ⟨a, _⟩ => hQNeP a)).2]; exact hUniqQ j hj hne⟩
    unfold ChainLegWindDownReady acctMktMarketId acctMktKLong acctMktKShort acctMktTotalPosPnl acctMktMarkPrice acctMktMmBps acctMktImBps acctMktMinMm at hRdyQ ⊢
    rw [hMU64Keep MktOff.marketId (by decide) (by decide), hMU64Keep MktOff.kLong (by decide) (by decide), hMU64Keep MktOff.kShort (by decide) (by decide), hMU64Keep MktOff.totalPosPnl (by decide) (by decide), hMU64Keep MktOff.markPrice (by decide) (by decide), hMU64Keep MktOff.mmBps (by decide) (by decide), hMU64Keep MktOff.imBps (by decide) (by decide), hMU64Keep MktOff.minMm (by decide) (by decide)]; exact hRdyQ
  have hCM : (chainMktActiveLegs c mktKey).toNat = (acctMktActiveLegs m).toNat := by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hM]
  have hChainAct : (chainMktActiveLegs c' mktKey).toNat = (chainMktActiveLegs c mktKey).toNat - 1 := by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hM', hM]; exact hM'Act
  refine ⟨hStep, hWDInv', hSideInv', hChainAct, by omega,
    by rw [hDexUnch, hD], hUnt, fun d0 m0 hD0 hM0 hBkt => ?_⟩
  rw [hD] at hD0; cases hD0; rw [hM] at hM0; cases hM0
  refine ⟨m', hM', ?_, hMU64Keep MktOff.realizedPool (by decide) (by decide), hMU64Keep MktOff.totalPosPnl (by decide) (by decide)⟩
  unfold ResolveMarketBucketBounds acctMktRealizedPool acctMktInsurance acctMktBuffer acctMktRewardAccrued at hBkt ⊢
  rw [hMU64Keep MktOff.realizedPool (by decide) (by decide), hMU64Keep MktOff.insurance (by decide) (by decide), hMU64Keep MktOff.buffer (by decide) (by decide), hMU64Keep MktOff.rewardAccrued (by decide) (by decide)]; exact hBkt

/-! ### Section 4: `Op 16 ResolveMarket`, Joined Whole-Trace Termination (`liveness_bounded_steps`), & Mainnet W4 -/

/-- Permissionless `Op 16 ResolveMarket` chain-step liveness once `activeLegs = 0` under `ChainMktSideRawSumInv`. -/
theorem proofC_winddown_op16_resolve_chain_step {df : DeploymentFacts} {vb : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb} {aS aP : Pubkey → Prop}
    {mktKey : Pubkey} {pflKeys : List Pubkey} {cN : Chain} {dN mN : ChainAcct}
    (hInv : WindDownReadyInv df mktKey pflKeys cN) (hAct0 : (chainMktActiveLegs cN mktKey).toNat = 0)
    (hD : cN.accts df.dexKey = some dN) (hM : cN.accts mktKey = some mN) (hBkt : ResolveMarketBucketBounds dN mN) :
    let metas := resolveMarketMetas df.dexKey mktKey
    let cRes := executeChainTxn cN df.percProgId Program.dispatch metas [] resolveMarketIx
    AgaveTxBounds cN metas [] resolveMarketIx ∧
    (∃ sRes, Program.dispatch ACC_MEM_LO (serializeTx cN metas [] resolveMarketIx df.percProgId) = .ok () sRes) ∧
    WindDownAgaveStep df tcb aS aP cN cRes [] ∧ chainMktStatus cRes mktKey = STATUS_RESOLVED ∧
    chainMktResolvedNum cRes mktKey = (if acctMktRealizedPool mN < acctMktTotalPosPnl mN then acctMktRealizedPool mN else acctMktTotalPosPnl mN) ∧
    chainMktResolvedDen cRes mktKey = acctMktTotalPosPnl mN ∧ (∀ k, k ≠ df.dexKey → k ≠ mktKey → cRes.accts k = cN.accts k) := by
  intro metas cRes
  obtain ⟨hDataB, hSideInv, d0, m0, hD0, hLiveD, hM0, hWD, _, _, _, _, _, _⟩ := hInv; rw [hD] at hD0; cases hD0; rw [hM] at hM0; cases hM0
  have hLiveM : isLiveMktAcct df.percProgId mN ∧ acctMktDex mN = df.dexKey := by obtain ⟨_, _, m1, hM1, hLM, hDM, _⟩ := hSideInv; rw [hM] at hM1; cases hM1; exact ⟨hLM, hDM⟩
  obtain ⟨hZAct, hZRL, hZRS, hZOiL, hZOiS⟩ := sideRawSumInv_activeLegs_zero_implies_all_zero hSideInv hM (by unfold chainMktActiveLegs Chain.acctOrEmpty at hAct0; rw [hM] at hAct0; exact hAct0)
  have hDMNe : df.dexKey ≠ mktKey := fun h => by subst h; rw [hD] at hM; cases hM; exact isLiveDexAcct_not_mkt hLiveD hLiveM.1
  have hB : AgaveTxBounds cN metas [] resolveMarketIx := agaveTxBounds_of_chainDataBounded cN metas [] resolveMarketIx hDataB (by show 2 ≤ MAX_TX_ACCOUNTS; decide) (by decide)
  let sPre := serializeTx cN metas [] resolveMarketIx df.percProgId; let specs := txAccSpecs cN metas []
  have hv := serializeTx_valid_input_of_bounds cN metas [] resolveMarketIx df.percProgId hB
  have hAllND : ∀ j (hj : j < metas.length), (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := txAccSpecs_all_nonDup_of_nodup cN metas [] (by simp [metas, resolveMarketMetas, hDMNe])
  let pDex := accPtr ACC_MEM_LO specs 0; let pMkt := accPtr ACC_MEM_LO specs 1
  let ixPtr := afterAccsPtr ACC_MEM_LO specs + 8; let pidPtr := ixPtr + UInt64.ofNat resolveMarketIx.size
  have hOrD : cN.acctOrEmpty df.dexKey = dN := by unfold Chain.acctOrEmpty; rw [hD]
  have hOrM : cN.acctOrEmpty mktKey = mN := by unfold Chain.acctOrEmpty; rw [hM]
  have hLt0 : 0 < metas.length := by show 0 < 2; omega
  have hLt1 : 1 < metas.length := by show 1 < 2; omega
  have hI0 := serializeTx_slot_info cN metas [] resolveMarketIx df.percProgId hB hLt0 (hAllND 0 hLt0)
  have hI1 := serializeTx_slot_info cN metas [] resolveMarketIx df.percProgId hB hLt1 (hAllND 1 hLt1)
  change ACC_MEM_LO.toNat ≤ pDex.toNat ∧ pDex.toNat + 88 + (cN.acctOrEmpty df.dexKey).data.size + _ < _ ∧ _ at hI0
  change ACC_MEM_LO.toNat ≤ pMkt.toNat ∧ pMkt.toNat + 88 + (cN.acctOrEmpty mktKey).data.size + _ < _ ∧ _ at hI1
  rw [hOrD, hLiveD.2.1] at hI0; rw [hOrM, hLiveM.1.2.1] at hI1
  have hSepSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSzD : DexOff.size.toNat = 136 := rfl; have hSzM : MktOff.size.toNat = 464 := rfl
  have hDDataN : (AccountView.dataPtr pDex).toNat = pDex.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hMDataN : (AccountView.dataPtr pMkt).toNat = pMkt.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hdV : DexPtrValid (AccountView.dataPtr pDex) := ⟨by omega, by omega⟩
  have hmV : MktPtrValid (AccountView.dataPtr pMkt) := ⟨by omega, by omega⟩
  have hDisjDM := txSlot_disj_data df.percProgId hB hLt0 hLt1 (by decide) hAllND (li := DexOff.size) (lj := MktOff.size) (by change _ ≤ (cN.acctOrEmpty df.dexKey).data.size; rw [hOrD, hLiveD.2.1]; decide) (by change _ ≤ (cN.acctOrEmpty mktKey).data.size; rw [hOrM, hLiveM.1.2.1]; decide)
  have hRdD64 := fun o ho => serializeTx_slot_readU64_at cN metas [] resolveMarketIx df.percProgId hB hLt0 (hAllND 0 hLt0) hD o (by rw [hLiveD.2.1]; exact ho)
  have hRdM64 := fun o ho => serializeTx_slot_readU64_at cN metas [] resolveMarketIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM o (by rw [hLiveM.1.2.1]; exact ho)
  have hParse2 := (parseStrict_of_valid hv (dupErr := PErr.aliasedAccounts)).1 (by rw [txAccSpecs_length]; show 2 ≤ 2; omega) (fun j hj => hAllND j (by show j < 2; omega))
  have hPid := serializeTx_progId_eq cN metas [] resolveMarketIx df.percProgId hB
  obtain ⟨sRes, hResOk, hStRes, hRNRes, hRDRes⟩ := op16_resolveMarket_succeeds (input := ACC_MEM_LO) (s := sPre) (dex := pDex) (mkt := pMkt)
    (ix := { ptr := ixPtr, len := UInt64.ofNat resolveMarketIx.size }) (progId := pidPtr) hParse2
    ((serializeTx_slot_accIsWritable cN metas [] resolveMarketIx df.percProgId hB hLt0 (hAllND 0 hLt0)).mpr (metaIsWritable_of_getElem metas hLt0 rfl))
    ((serializeTx_slot_accIsWritable cN metas [] resolveMarketIx df.percProgId hB hLt1 (hAllND 1 hLt1)).mpr (metaIsWritable_of_getElem metas hLt1 rfl))
    (by rw [hPid, serializeTx_slot_accOwner cN metas [] resolveMarketIx df.percProgId hB hLt0 (hAllND 0 hLt0)]; change (cN.acctOrEmpty df.dexKey).owner = _; rw [hOrD]; exact hLiveD.1)
    (by rw [serializeTx_slot_accDataLen cN metas [] resolveMarketIx df.percProgId hB hLt0 (hAllND 0 hLt0)]; change UInt64.ofNat (cN.acctOrEmpty df.dexKey).data.size = _; rw [hOrD, hLiveD.2.1]; rfl)
    ((serializeTx_slot_readU32_at cN metas [] resolveMarketIx df.percProgId hB hLt0 (hAllND 0 hLt0) hD 0 (by rw [hLiveD.2.1]; decide)).trans hLiveD.2.2)
    (by rw [hPid, serializeTx_slot_accOwner cN metas [] resolveMarketIx df.percProgId hB hLt1 (hAllND 1 hLt1)]; change (cN.acctOrEmpty mktKey).owner = _; rw [hOrM]; exact hLiveM.1.1)
    (by rw [serializeTx_slot_accDataLen cN metas [] resolveMarketIx df.percProgId hB hLt1 (hAllND 1 hLt1)]; change UInt64.ofNat (cN.acctOrEmpty mktKey).data.size = _; rw [hOrM, hLiveM.1.2.1]; rfl)
    ((serializeTx_slot_readU32_at cN metas [] resolveMarketIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM 0 (by rw [hLiveM.1.2.1]; decide)).trans hLiveM.1.2.2)
    (by rw [serializeTx_slot_accKey cN metas [] resolveMarketIx df.percProgId hB hLt0 (hAllND 0 hLt0), serializeTx_slot_readPubkey_at cN metas [] resolveMarketIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM MktOff.dex (by rw [hLiveM.1.2.1]; decide)]; exact hLiveM.2.symm)
    ((serializeTx_slot_readU8_at cN metas [] resolveMarketIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM MktOff.status (by rw [hLiveM.1.2.1]; decide)).trans hWD)
    ((hRdM64 MktOff.oiLong (by decide)).trans hZOiL) ((hRdM64 MktOff.oiShort (by decide)).trans hZOiS)
    ((hRdM64 MktOff.rawBasisLong (by decide)).trans hZRL) ((hRdM64 MktOff.rawBasisShort (by decide)).trans hZRS)
    ((hRdM64 MktOff.activeLegs (by decide)).trans hZAct) (by omega) (by omega) hDisjDM
    (by rw [hRdM64 MktOff.realizedPool (by decide), hRdD64 DexOff.totalResidual (by decide)]; exact hBkt.1)
    (by rw [hRdM64 MktOff.insurance (by decide), hRdD64 DexOff.totalInsurance (by decide)]; exact hBkt.2.1)
    (by rw [hRdM64 MktOff.buffer (by decide), hRdD64 DexOff.totalBuffer (by decide)]; exact hBkt.2.2.1)
    (by rw [hRdM64 MktOff.insurance (by decide), hRdM64 MktOff.realizedPool (by decide), hRdM64 MktOff.buffer (by decide)]; exact hBkt.2.2.2.1)
    (by rw [hRdD64 DexOff.totalInsurance (by decide), hRdM64 MktOff.realizedPool (by decide), hRdM64 MktOff.buffer (by decide)]; exact hBkt.2.2.2.2.1)
    (by rw [hRdM64 MktOff.rewardAccrued (by decide), hRdM64 MktOff.realizedPool (by decide), hRdM64 MktOff.insurance (by decide), hRdM64 MktOff.buffer (by decide)]; exact hBkt.2.2.2.2.2.1)
    (by rw [hRdD64 DexOff.totalRewards (by decide), hRdM64 MktOff.realizedPool (by decide), hRdM64 MktOff.insurance (by decide), hRdM64 MktOff.buffer (by decide)]; exact hBkt.2.2.2.2.2.2)
  have hDispOk : Program.dispatch ACC_MEM_LO sPre = .ok () sRes := by
    have hIx0 : sPre.readU8 ixPtr = IxOp.resolveMarket := by have h := serializeTx_ix_readU8 cN metas [] resolveMarketIx df.percProgId hB 0 (by decide); rwa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
    unfold Program.dispatch; refine (do_bind_ok_iff ..).mpr ⟨_, _, hv.parseIxOnly_valid, (do_require_bind_ok ..).mpr ⟨by change decide (UInt64.ofNat resolveMarketIx.size ≥ 1) = true; decide, (do_bind_ok_iff ..).mpr ⟨_, _, (loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩⟩⟩
    dsimp only; rw [u64_add_0, hIx0]; exact hResOk
  have hCResEq : cRes = commitTx cN metas [] sRes := executeChainTxn_of_ok cN df.percProgId Program.dispatch metas [] resolveMarketIx hDispOk
  have hResOut : ∀ x, ¬ inSpan (AccountView.dataPtr pDex) DexOff.size x → ¬ inSpan (AccountView.dataPtr pMkt) MktOff.size x → sRes.mem x = sPre.mem x := by
    have hR := hResOk; unfold Program.handleResolveMarket at hR
    rw [bind_ok_iff] at hR; rcases hR with ⟨⟨_, _, _, _⟩, _, hP0, hR⟩; rw [hParse2] at hP0; cases hP0
    rcases bind_pureM_ok (pureM_prog_requireWritable _) hR with ⟨_, _, hR⟩
    rcases bind_pureM_ok (pureM_prog_requireWritable _) hR with ⟨_, _, hR⟩
    rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR with ⟨_, _, hR⟩
    rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR with ⟨_, _, hR⟩
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR with ⟨_, _, hR⟩
    have hR := (bind_require_ok (bind_loadU8_ok hR)).2
    have hR := bind_loadU64_ok hR; have hR := bind_loadU64_ok hR; have hR := bind_loadU64_ok hR
    have hR := bind_loadU64_ok hR; have hR := bind_loadU64_ok hR
    have hR := (bind_require_ok hR).2; have hR := bind_loadU64_ok hR; have hR := bind_loadU64_ok hR
    rw [bind_ok_iff] at hR; rcases hR with ⟨_, s1, h1, hR⟩; rw [storeU64_ok_iff] at h1; subst s1
    rw [bind_ok_iff] at hR; rcases hR with ⟨_, s2, h2, hR⟩; rw [storeU64_ok_iff] at h2; subst s2
    rw [bind_ok_iff] at hR; rcases hR with ⟨_, s3, h3, hR⟩; rw [storeU8_ok_iff] at h3; subst s3
    rw [bind_ok_iff] at hR; rcases hR with ⟨_, sSw, hSw, hLog⟩
    have hLog := bind_loadU64_ok hLog
    have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ sSw sRes hLog
    have hSwM := (kernel_sweepResolvedDust_spec _ _ _ sSw hdV hmV hDisjDM hSw).1
    intro x hnd hnm
    have hNoSw : ¬ SweepDustFootprint (AccountView.dataPtr pDex) (AccountView.dataPtr pMkt) x := by
      rintro (h | h | h | h | h | h | h | h | h)
      · exact hnm (hmV.inSpan_sub (by decide) h)
      · exact hnd (hdV.inSpan_sub (by decide) h)
      · exact hnd (hdV.inSpan_sub (by decide) h)
      · exact hnd (hdV.inSpan_sub (by decide) h)
      · exact hnd (hdV.inSpan_sub (by decide) h)
      · exact hnm (hmV.inSpan_sub (by decide) h)
      · exact hnm (hmV.inSpan_sub (by decide) h)
      · exact hnm (hmV.inSpan_sub (by decide) h)
      · exact hnm (hmV.inSpan_sub (by decide) h)
    rw [hLogMem, hSwM x hNoSw,
        mem_writeU8_ne _ _ x _ (fun e => hnm (by subst e; exact hmV.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)),
        mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (by decide) (by decide)).2.1 (fun hi => hnm (hmV.inSpan_sub (by decide) hi)),
        mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (by decide) (by decide)).2.1 (fun hi => hnm (hmV.inSpan_sub (by decide) hi))]
  have hMetaEq1 : ∀ x, inSlotOwnerDataLen pMkt x → sRes.mem x = sPre.mem x := fun x hx =>
    hResOut x (by simpa [u64_add_0] using inSlotOwnerDataLen_disj_data_span cN metas [] resolveMarketIx hB hLt0 hLt1 (hAllND 0 hLt0) (hAllND 1 hLt1) 0 DexOff.size (by change _ ≤ (cN.acctOrEmpty df.dexKey).data.size; rw [hOrD, hLiveD.2.1]; decide) hx)
      (by simpa [u64_add_0] using inSlotOwnerDataLen_disj_data_span cN metas [] resolveMarketIx hB hLt1 hLt1 (hAllND 1 hLt1) (hAllND 1 hLt1) 0 MktOff.size (by change _ ≤ (cN.acctOrEmpty mktKey).data.size; rw [hOrM, hLiveM.1.2.1]; decide) hx)
  obtain ⟨mRes, hMRes, _, _, _, hMByteR, _, _, hMU64R, _⟩ := commitTx_writable_slot_read cN metas [] resolveMarketIx df.percProgId sRes mktKey mN hB hM 1 hLt1 rfl (hAllND 1 hLt1) (metaIsWritable_of_getElem metas hLt1 rfl) (fun x hx => hMetaEq1 x (Or.inl hx)) (fun x hx => hMetaEq1 x (Or.inr hx))
  rw [← hCResEq] at hMRes
  refine ⟨hB, ⟨sRes, hDispOk⟩, by rw [show cRes = executeChainTxnWithCpi cN df.percProgId Program.dispatch metas [] resolveMarketIx defaultCpiHandler by rw [executeChainTxnWithCpi_default]]; exact ProgramAgaveStep.targetTx cN metas [] resolveMarketIx hB (fun _ h => by cases h),
    by unfold chainMktStatus acctMktStatus Chain.acctOrEmpty; rw [hMRes, hMByteR MktOff.status.toNat (by rw [hLiveM.1.2.1]; decide), UInt64.ofNat_toNat]; exact hStRes,
    by unfold chainMktResolvedNum acctMktResolvedNum Chain.acctOrEmpty; rw [hMRes, hMU64R MktOff.resolvedNum.toNat (by rw [hLiveM.1.2.1]; decide), UInt64.ofNat_toNat, hRNRes, hRdM64 MktOff.realizedPool (by decide), hRdM64 MktOff.totalPosPnl (by decide)]; rfl,
    by unfold chainMktResolvedDen acctMktResolvedDen Chain.acctOrEmpty; rw [hMRes, hMU64R MktOff.resolvedDen.toNat (by rw [hLiveM.1.2.1]; decide), UInt64.ofNat_toNat, hRDRes, hRdM64 MktOff.totalPosPnl (by decide)]; rfl,
    fun k h1 h2 => by rw [hCResEq]; exact commitTx_not_writable_eq cN metas [] sRes (by simp [metas, resolveMarketMetas, metaIsWritable, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm])⟩

/-- **HEADLINE PROOF C (`proofC_winddown_joined_progress_and_termination`)**:
    Closes `/tmp/perc.md:104`: joins `ChainMktSideRawSumInv` (automatic `rawB ≤ rSide`), compiled
    permissionless `Op 13 ClearDeadLeg`, `LeanSVM.Verify.liveness_bounded_steps`, and permissionless
    `Op 16 ResolveMarket` (followed by constructive `Op 17 ClaimResolved` pro-rata payout via `Liveness.op17_claimResolved_succeeds`). -/
theorem proofC_winddown_joined_progress_and_termination {df : DeploymentFacts} {vb : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb} {aS aP : Pubkey → Prop}
    {mktKey : Pubkey} {pflKeys : List Pubkey} {c0 : Chain} {d0 m0 : ChainAcct}
    (hInv0 : WindDownReadyInv df mktKey pflKeys c0) (hD0 : c0.accts df.dexKey = some d0) (hM0 : c0.accts mktKey = some m0) (hBkt0 : ResolveMarketBucketBounds d0 m0) :
    ∃ cN cRes,
      ReachWithin (WindDownClearStep df mktKey) (chainMktActiveLegs c0 mktKey).toNat c0 cN ∧
      WindDownAgaveTrace df tcb aS aP c0 cN ∧ WindDownAgaveTrace df tcb aS aP c0 cRes ∧
      ChainMktSideRawSumInv df cN mktKey pflKeys ∧
      chainMktActiveLegs cN mktKey = 0 ∧ chainMktRawBasisLong cN mktKey = 0 ∧
      chainMktRawBasisShort cN mktKey = 0 ∧ chainMktOiLong cN mktKey = 0 ∧ chainMktOiShort cN mktKey = 0 ∧
      cRes = executeChainTxn cN df.percProgId Program.dispatch (resolveMarketMetas df.dexKey mktKey) [] resolveMarketIx ∧
      chainMktStatus cRes mktKey = STATUS_RESOLVED ∧
      chainMktResolvedNum cRes mktKey = (if acctMktRealizedPool m0 < acctMktTotalPosPnl m0 then acctMktRealizedPool m0 else acctMktTotalPosPnl m0) ∧
      chainMktResolvedDen cRes mktKey = acctMktTotalPosPnl m0 := by
  let Inv : Chain → Prop := fun c => WindDownReadyInv df mktKey pflKeys c ∧ c.accts df.dexKey = some d0 ∧
    ∃ m, c.accts mktKey = some m ∧ ResolveMarketBucketBounds d0 m ∧ acctMktRealizedPool m = acctMktRealizedPool m0 ∧ acctMktTotalPosPnl m = acctMktTotalPosPnl m0
  have hProg : ∀ c, Inv c → ¬ ((chainMktActiveLegs c mktKey).toNat = 0) →
      ∃ c', WindDownClearStep df mktKey c c' ∧ Inv c' ∧ (chainMktActiveLegs c' mktKey).toNat < (chainMktActiveLegs c mktKey).toNat := by
    intro c ⟨hW, hDc, m, hMc, hBkt, hRP, hTP⟩ hNz
    obtain ⟨pKey, _, p, hP, hLP, hDP, slotIdx, hSlot, hAct, hLM, hSide, hRawPos, _⟩ :=
      sideRawSumInv_activeLegs_pos_exists_open_leg hW.2.1 hMc (by unfold chainMktActiveLegs Chain.acctOrEmpty at hNz; rw [hMc] at hNz; exact Nat.pos_of_ne_zero hNz)
    obtain ⟨hStep, hW', _, _, hLt, hDEq, _, hBktPres⟩ := sideRawSumInv_preserved_by_clearDeadLeg hW hSlot (legOpenBool_eq_true_iff.mpr ⟨p, hP, hLP, hDP, hAct, hLM, hSide, hRawPos⟩)
    obtain ⟨m', hM', hBkt', hRP', hTP'⟩ := hBktPres d0 m hDc hMc hBkt
    exact ⟨_, hStep, ⟨hW', hDEq.trans hDc, m', hM', hBkt', hRP'.trans hRP, hTP'.trans hTP⟩, hLt⟩
  obtain ⟨cN, hReach, ⟨hWN, hDN, mN, hMN, hBktN, hRPN, hTPN⟩, hAct0⟩ :=
    liveness_bounded_steps (WindDownClearStep df mktKey) Inv (fun c => (chainMktActiveLegs c mktKey).toNat = 0) (fun c => (chainMktActiveLegs c mktKey).toNat) hProg c0 ⟨hInv0, hD0, m0, hM0, hBkt0, rfl, rfl⟩
  have hAll0 := sideRawSumInv_activeLegs_zero_implies_all_zero hWN.2.1 hMN (by unfold chainMktActiveLegs Chain.acctOrEmpty at hAct0; rw [hMN] at hAct0; exact hAct0)
  obtain ⟨_, _, hResStep, hStRes, hRNRes, hRDRes, _⟩ := proofC_winddown_op16_resolve_chain_step (tcb := tcb) (aS := aS) (aP := aP) hWN hAct0 hDN hMN hBktN
  have hToAg : ∀ {k a b}, ReachWithin (WindDownClearStep df mktKey) k a b → WindDownAgaveTrace df tcb aS aP a b := fun hR => by
    induction hR with
    | refl c _ => exact ProgramAgaveTrace.refl c
    | step hs _ ih => exact ProgramAgaveTrace.trans (ProgramAgaveTrace.single (windDownClearStep_to_agaveStep hs)) ih
  have hTrN := hToAg hReach
  exact ⟨cN, _, hReach, hTrN, ProgramAgaveTrace.trans hTrN (ProgramAgaveTrace.single hResStep), hWN.2.1,
    by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hMN]; exact hAll0.1, by unfold chainMktRawBasisLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.1,
    by unfold chainMktRawBasisShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.1, by unfold chainMktOiLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.1,
    by unfold chainMktOiShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.2, rfl, hStRes, by rw [hRNRes, hRPN, hTPN], by rw [hRDRes, hTPN]⟩

/-- **Mainnet + W4 Frozen `LoaderLinkedTrace` Corollary (`mainnet_proofC_winddown_joined_progress_and_termination`)**. -/
theorem mainnet_proofC_winddown_joined_progress_and_termination
    (hUnique : PdaTargetSeedUnique MAINNET_VAULT_PDA (pda3SeedsBytes TAG_DEX_VAULT MAINNET_DEX MAINNET_VAULT_BUMP) (pubkeyToBytes MAINNET_PERCOLATOR_PROG))
    {pdPerc pdOrac pdAmm pdRew : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit} {elfBytes : ByteArray}
    {allowedSigners : Pubkey → Prop} {mktKey : Pubkey} {pflKeys : List Pubkey} {c0 : Chain} {aPd0 d0 m0 : ChainAcct}
    (hPd0 : c0.accts pdPerc = some aPd0) (hAllFrozen : mainnetAllProgramsFrozen c0 pdPerc pdOrac pdAmm pdRew)
    (hHolds0 : programDataHoldsElf elfBytes aPd0) (hExactSize : aPd0.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size)
    (hExecElf : execOfBytes elfBytes = Program.dispatch)
    (hInv0 : WindDownReadyInv mainnetDeploymentFacts mktKey pflKeys c0)
    (hD0 : c0.accts MAINNET_DEX = some d0) (hM0 : c0.accts mktKey = some m0) (hBkt0 : ResolveMarketBucketBounds d0 m0) :
    ∃ cN cRes,
      ReachWithin (WindDownClearStep mainnetDeploymentFacts mktKey) (chainMktActiveLegs c0 mktKey).toNat c0 cN ∧
      WindDownLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c0 cN ∧
      WindDownLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c0 cRes ∧
      (∃ aPdN, cRes.accts pdPerc = some aPdN ∧ aPdN.isFrozenProgramData ∧ programDataHoldsElf elfBytes aPdN ∧ liveElfBytes cRes pdPerc = elfBytes) ∧
      ChainMktSideRawSumInv mainnetDeploymentFacts cN mktKey pflKeys ∧
      chainMktActiveLegs cN mktKey = 0 ∧ chainMktRawBasisLong cN mktKey = 0 ∧
      chainMktRawBasisShort cN mktKey = 0 ∧ chainMktOiLong cN mktKey = 0 ∧ chainMktOiShort cN mktKey = 0 ∧
      chainMktStatus cRes mktKey = STATUS_RESOLVED ∧
      chainMktResolvedNum cRes mktKey = (if acctMktRealizedPool m0 < acctMktTotalPosPnl m0 then acctMktRealizedPool m0 else acctMktTotalPosPnl m0) ∧
      chainMktResolvedDen cRes mktKey = acctMktTotalPosPnl m0 := by
  have hFrz0 : aPd0.isFrozenProgramData := by rcases hAllFrozen.1 with ⟨aF, hF, hFr⟩; rw [hPd0] at hF; cases hF; exact hFr
  have hPdOwnNe : BPF_UPGRADEABLE_LOADER_ID ≠ MAINNET_PERCOLATOR_PROG := by decide
  have hPdLive : ∀ c, c.accts pdPerc = some aPd0 → liveElfBytes c pdPerc = elfBytes := fun c hc => liveElfBytes_eq_of_programDataHoldsElf hc hHolds0 hExactSize
  let Inv : Chain → Prop := fun c => WindDownReadyInv mainnetDeploymentFacts mktKey pflKeys c ∧ c.accts MAINNET_DEX = some d0 ∧ c.accts pdPerc = some aPd0 ∧
    ∃ m, c.accts mktKey = some m ∧ ResolveMarketBucketBounds d0 m ∧ acctMktRealizedPool m = acctMktRealizedPool m0 ∧ acctMktTotalPosPnl m = acctMktTotalPosPnl m0
  let StepL : Chain → Chain → Prop := fun c c' => WindDownClearStep mainnetDeploymentFacts mktKey c c' ∧
    WindDownLoaderLinkedStep mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c c'
  have hProg : ∀ c, Inv c → ¬ ((chainMktActiveLegs c mktKey).toNat = 0) → ∃ c', StepL c c' ∧ Inv c' ∧ (chainMktActiveLegs c' mktKey).toNat < (chainMktActiveLegs c mktKey).toNat := by
    intro c ⟨hW, hDc, hPdc, m, hMc, hBkt, hRP, hTP⟩ hNz
    obtain ⟨pKey, _, p, hP, hLP, hDP, slotIdx, hSlot, hAct, hLM, hSide, hRawPos, _⟩ :=
      sideRawSumInv_activeLegs_pos_exists_open_leg hW.2.1 hMc (by unfold chainMktActiveLegs Chain.acctOrEmpty at hNz; rw [hMc] at hNz; exact Nat.pos_of_ne_zero hNz)
    obtain ⟨hStep, hW', _, _, hLt, hDEq, hUnt, hBktPres⟩ := sideRawSumInv_preserved_by_clearDeadLeg hW hSlot (legOpenBool_eq_true_iff.mpr ⟨p, hP, hLP, hDP, hAct, hLM, hSide, hRawPos⟩)
    obtain ⟨m', hM', hBkt', hRP', hTP'⟩ := hBktPres d0 m hDc hMc hBkt
    obtain ⟨d1, _, hD1, hLD, _⟩ := hW.2.2; change c.accts MAINNET_DEX = some d1 at hD1; rw [hDc] at hD1; cases hD1
    obtain ⟨_, _, m1, hM1, hLM1, _⟩ := hW.2.1; rw [hMc] at hM1; cases hM1
    have hPdNeD : pdPerc ≠ MAINNET_DEX := fun h => by subst h; rw [hDc] at hPdc; cases hPdc; exact hPdOwnNe (hFrz0.1.1.symm.trans hLD.1)
    have hPdNeM : pdPerc ≠ mktKey := fun h => by subst h; rw [hMc] at hPdc; cases hPdc; exact hPdOwnNe (hFrz0.1.1.symm.trans hLM1.1)
    have hPdNeP : pdPerc ≠ pKey := fun h => by subst h; rw [hP] at hPdc; cases hPdc; exact hPdOwnNe (hFrz0.1.1.symm.trans hLP.1)
    have hLStep : WindDownLoaderLinkedStep mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c
        (executeChainTxn c MAINNET_PERCOLATOR_PROG Program.dispatch (clearDeadLegMetas MAINNET_DEX mktKey pKey) [] clearDeadLegIx) := by
      have hEq := ProgramLoaderLinkedStep.targetTx (progId := MAINNET_PERCOLATOR_PROG) (progDataKey := pdPerc) (execOfBytes := execOfBytes)
        (isOffCurve := (mainnetPercolatorTCB hUnique).isOffCurve) (isProgPda := fun k => k = MAINNET_VAULT_PDA) (allowedSigners := allowedSigners)
        (allowedInboundPdas := mainnetAllowedInboundPdas) (matcherIxGuard := windDownOp23Guard) c (clearDeadLegMetas MAINNET_DEX mktKey pKey) [] clearDeadLegIx
        (agaveTxBounds_of_chainDataBounded c _ [] clearDeadLegIx hW.1 (by show 3 ≤ MAX_TX_ACCOUNTS; decide) (by decide)) (fun _ h => by cases h)
        (by simp [clearDeadLegMetas, metaIsWritable, beq_false_of_ne hPdNeD.symm, beq_false_of_ne hPdNeM.symm, beq_false_of_ne hPdNeP.symm])
      rwa [hPdLive c hPdc, hExecElf, executeChainTxnWithCpi_default] at hEq
    exact ⟨_, ⟨hStep, hLStep⟩, ⟨hW', hDEq.trans hDc, (hUnt pdPerc hPdNeD hPdNeM hPdNeP).trans hPdc, m', hM', hBkt', hRP'.trans hRP, hTP'.trans hTP⟩, hLt⟩
  obtain ⟨cN, hReachBoth, ⟨hWN, hDN, hPdN, mN, hMN, hBktN, hRPN, hTPN⟩, hAct0⟩ :=
    liveness_bounded_steps StepL Inv (fun c => (chainMktActiveLegs c mktKey).toNat = 0) (fun c => (chainMktActiveLegs c mktKey).toNat) hProg c0 ⟨hInv0, hD0, hPd0, m0, hM0, hBkt0, rfl, rfl⟩
  have hLTrans : ∀ {a b d}, WindDownLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas a b →
      WindDownLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas b d →
      WindDownLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas a d := fun h1 h2 => by
    induction h2 with | refl => exact h1 | step _ hs ih => exact ProgramLoaderLinkedTrace.step ih hs
  have hSplit : ∀ {k a b}, ReachWithin StepL k a b → ReachWithin (WindDownClearStep mainnetDeploymentFacts mktKey) k a b ∧
      WindDownLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas a b := by
    intro k a b hR; induction hR with
    | refl x m => exact ⟨ReachWithin.refl x m, ProgramLoaderLinkedTrace.refl x⟩
    | step hs _ ih => exact ⟨ReachWithin.step hs.1 ih.1, hLTrans (ProgramLoaderLinkedTrace.step (ProgramLoaderLinkedTrace.refl _) hs.2) ih.2⟩
  obtain ⟨hReach, hLTrN⟩ := hSplit hReachBoth
  have hAll0 := sideRawSumInv_activeLegs_zero_implies_all_zero hWN.2.1 hMN (by unfold chainMktActiveLegs Chain.acctOrEmpty at hAct0; rw [hMN] at hAct0; exact hAct0)
  obtain ⟨hBRes, _, _, hStRes, hRNRes, hRDRes, hResUnt⟩ := proofC_winddown_op16_resolve_chain_step (tcb := mainnetPercolatorTCB hUnique) (aS := allowedSigners) (aP := mainnetAllowedInboundPdas) hWN hAct0 hDN hMN hBktN
  obtain ⟨d1, _, hD1N, hLDN, _⟩ := hWN.2.2; change cN.accts MAINNET_DEX = some d1 at hD1N; rw [hDN] at hD1N; cases hD1N
  obtain ⟨_, _, m1, hM1, hLMN, _⟩ := hWN.2.1; rw [hMN] at hM1; cases hM1
  have hPdNeD : pdPerc ≠ MAINNET_DEX := fun h => by subst h; rw [hDN] at hPdN; cases hPdN; exact hPdOwnNe (hFrz0.1.1.symm.trans hLDN.1)
  have hPdNeM : pdPerc ≠ mktKey := fun h => by subst h; rw [hMN] at hPdN; cases hPdN; exact hPdOwnNe (hFrz0.1.1.symm.trans hLMN.1)
  let cRes := executeChainTxn cN mainnetDeploymentFacts.percProgId Program.dispatch (resolveMarketMetas mainnetDeploymentFacts.dexKey mktKey) [] resolveMarketIx
  have hLResStep : WindDownLoaderLinkedStep mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas cN cRes := by
    have hEq := ProgramLoaderLinkedStep.targetTx (progId := MAINNET_PERCOLATOR_PROG) (progDataKey := pdPerc) (execOfBytes := execOfBytes)
      (isOffCurve := (mainnetPercolatorTCB hUnique).isOffCurve) (isProgPda := fun k => k = MAINNET_VAULT_PDA) (allowedSigners := allowedSigners)
      (allowedInboundPdas := mainnetAllowedInboundPdas) (matcherIxGuard := windDownOp23Guard) cN (resolveMarketMetas MAINNET_DEX mktKey) [] resolveMarketIx hBRes (fun _ h => by cases h)
      (by simp [resolveMarketMetas, metaIsWritable, beq_false_of_ne hPdNeD.symm, beq_false_of_ne hPdNeM.symm])
    rwa [hPdLive cN hPdN, hExecElf, executeChainTxnWithCpi_default] at hEq
  have hPdRes : cRes.accts pdPerc = some aPd0 := (hResUnt pdPerc hPdNeD hPdNeM).trans hPdN
  exact ⟨cN, cRes, hReach, hLTrN, ProgramLoaderLinkedTrace.step hLTrN hLResStep, ⟨aPd0, hPdRes, hFrz0, hHolds0, hPdLive cRes hPdRes⟩, hWN.2.1,
    by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hMN]; exact hAll0.1, by unfold chainMktRawBasisLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.1,
    by unfold chainMktRawBasisShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.1, by unfold chainMktOiLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.1,
    by unfold chainMktOiShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.2, hStRes, by dsimp only [cRes]; rw [hRNRes, hRPN, hTPN], by dsimp only [cRes]; rw [hRDRes, hTPN]⟩

end Percolator.Verify.ProofC_WindDownLiveness
