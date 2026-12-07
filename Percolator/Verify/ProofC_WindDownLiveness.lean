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

/-- Per-market leg coherence: every active leg on `mktKey` is either flat with `rawBasis = 0`
    or on `SIDE_LONG`/`SIDE_SHORT` with `0 < rawBasis`. True at genesis and preserved by all ops. -/
def ChainMktLegCoherent (df : DeploymentFacts) (c : Chain) (mktKey : Pubkey) : Prop :=
  ∀ pKey p slotIdx, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
    slotIdx < MAX_LEGS.toNat → acctLegActive p slotIdx ≠ 0 → acctLegMarket p slotIdx = mktKey →
    ((acctLegSide p slotIdx = SIDE_FLAT ∧ acctLegRawBasis p slotIdx = 0) ∨
     ((acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p slotIdx).toNat))

/-- Unclaimed positive PnL on `pKey`'s active leg at `slotIdx` for `mktKey`, or `0`. -/
def legMktPosPnl (df : DeploymentFacts) (c : Chain) (mktKey pKey : Pubkey) (slotIdx : Nat) : Nat :=
  match c.accts pKey with
  | none => 0
  | some p => if isLiveDexPflBool df p && acctLegActive p slotIdx != 0 && acctLegMarket p slotIdx == mktKey
              then (acctLegPosPnl p slotIdx).toNat else 0

/-- Total capital (`freeCapital + totalLockedMm`) of live `df` portfolio `pKey`, or `0`. -/
def pflTotalCapNat (df : DeploymentFacts) (c : Chain) (pKey : Pubkey) : Nat :=
  match c.accts pKey with
  | none => 0
  | some p => if isLiveDexPflBool df p then (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat else 0

theorem coherent_established_at_createMarket {df : DeploymentFacts} {c : Chain} {mktKey : Pubkey}
    (hNoLegs : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarket p i ≠ mktKey) :
    ChainMktLegCoherent df c mktKey := fun pKey p i hP hLP hDP hi hAct hLM =>
  absurd hLM (hNoLegs pKey p hP hLP hDP i hi hAct)

theorem legMktPosPnl_of_live {df : DeploymentFacts} {c : Chain} {mktKey pKey : Pubkey} {p : ChainAcct} {slotIdx : Nat}
    (hGet : c.accts pKey = some p) (hLive : isLivePflAcct df.percProgId p) (hDex : acctPflDex p = df.dexKey)
    (hAct : acctLegActive p slotIdx ≠ 0) (hMkt : acctLegMarket p slotIdx = mktKey) :
    legMktPosPnl df c mktKey pKey slotIdx = (acctLegPosPnl p slotIdx).toNat := by
  unfold legMktPosPnl; simp [hGet, isLiveDexPflBool_eq_true_iff.mpr ⟨hLive, hDex⟩, hAct, hMkt]

theorem pflTotalCapNat_of_live {df : DeploymentFacts} {c : Chain} {pKey : Pubkey} {p : ChainAcct}
    (hGet : c.accts pKey = some p) (hLive : isLivePflAcct df.percProgId p) (hDex : acctPflDex p = df.dexKey) :
    pflTotalCapNat df c pKey = (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat := by
  unfold pflTotalCapNat; simp [hGet, isLiveDexPflBool_eq_true_iff.mpr ⟨hLive, hDex⟩]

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

/-- Per-leg wind-down readiness (NO `rawB ≤ rSide` and NO `entryK = kSide` hypotheses —
    handles already-settled, unsettled winning, AND unsettled losing/bankrupt legs!). -/
def ChainLegWindDownReady (m p : ChainAcct) (slotIdx : Nat) : Prop :=
  let rawB := acctLegRawBasis p slotIdx; let markP := acctMktMarkPrice m; let mmBps := acctMktMmBps m; let imBps := acctMktImBps m; let minMm := acctMktMinMm m
  let baseMm := if acctPflTotalMm p ≥ acctLegCachedMm p slotIdx then (acctPflTotalMm p - acctLegCachedMm p slotIdx).toNat else 0
  let baseIm := if acctPflTotalIm p ≥ acctLegCachedIm p slotIdx then (acctPflTotalIm p - acctLegCachedIm p slotIdx).toNat else 0
  acctLegMarketId p slotIdx = acctMktMarketId m ∧ (∀ j < slotIdx, acctLegActive p j = 0 ∨ acctLegMarketId p j ≠ acctMktMarketId m) ∧
  (acctLegLockedMm p slotIdx).toNat ≤ (acctPflTotalLockedMm p).toNat ∧
  (rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 ∧
  (((rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  (((rawB.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  baseMm + specMarginUpper rawB markP mmBps minMm < 2 ^ 64 ∧ baseIm + specMarginUpper rawB markP imBps minMm < 2 ^ 64

/-- Self-inductive wind-down invariant joining `ChainMktSideRawSumInv` + `ChainMktLegCoherent`
    with `STATUS_WINDDOWN` (NO `exitWindow` and NO `entryK = kSide` preconditions!). -/
def WindDownReadyInv (df : DeploymentFacts) (mktKey : Pubkey) (pflKeys : List Pubkey) (c : Chain) : Prop :=
  ChainDataBounded c ∧ ChainMktSideRawSumInv df c mktKey pflKeys ∧ ChainMktLegCoherent df c mktKey ∧
  ∃ d m, c.accts df.dexKey = some d ∧ isLiveDexAcct df.percProgId d ∧ c.accts mktKey = some m ∧
    acctMktStatus m = STATUS_WINDDOWN ∧
    (acctMktAdlLong m).toNat ≤ ADL_ONE.toNat ∧ (acctMktAdlShort m).toNat ≤ ADL_ONE.toNat ∧
    (acctDexTotalCapital d).toNat + (acctDexTotalInsurance d).toNat + (acctDexTotalResidual d).toNat +
      (acctDexTotalRewards d).toNat + (acctDexTotalBuffer d).toNat < 2 ^ 64 ∧
    (acctMktRealizedPool m).toNat ≤ (acctDexTotalResidual d).toNat ∧
    (acctMktInsurance m).toNat ≤ (acctDexTotalInsurance d).toNat ∧
    (acctMktBuffer m).toNat ≤ (acctDexTotalBuffer d).toNat ∧
    (acctMktRewardAccrued m).toNat ≤ (acctDexTotalRewards d).toNat ∧
    sumChainLegs (legMktPosPnl df c mktKey) MAX_LEGS.toNat pflKeys ≤ (acctMktTotalPosPnl m).toNat ∧
    sumListMap (pflTotalCapNat df c) pflKeys ≤ (acctDexTotalCapital d).toNat ∧
    (∀ pKey p slotIdx, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      slotIdx < MAX_LEGS.toNat → legOpenBool df c mktKey pKey slotIdx = true →
      ChainLegWindDownReady m p slotIdx ∧ ∀ j < MAX_LEGS.toNat, j ≠ slotIdx → legOpenBool df c mktKey pKey j = false)

def ResolveMarketBucketBounds (d m : ChainAcct) : Prop :=
  (acctMktRealizedPool m).toNat ≤ (acctDexTotalResidual d).toNat ∧ (acctMktInsurance m).toNat ≤ (acctDexTotalInsurance d).toNat ∧
  (acctMktBuffer m).toNat ≤ (acctDexTotalBuffer d).toNat ∧
  (acctMktInsurance m).toNat + (acctMktRealizedPool m).toNat + (acctMktBuffer m).toNat < 2 ^ 64 ∧
  (acctDexTotalInsurance d).toNat + (acctMktRealizedPool m).toNat + (acctMktBuffer m).toNat < 2 ^ 64 ∧
  (acctMktRewardAccrued m).toNat + (acctMktRealizedPool m).toNat + (acctMktInsurance m).toNat + (acctMktBuffer m).toNat < 2 ^ 64 ∧
  (acctDexTotalRewards d).toNat + (acctMktRealizedPool m).toNat + (acctMktInsurance m).toNat + (acctMktBuffer m).toNat < 2 ^ 64

theorem windDownReadyInv_implies_resolveMarketBucketBounds
    {df : DeploymentFacts} {mktKey : Pubkey} {pflKeys : List Pubkey} {c : Chain} {d m : ChainAcct}
    (hInv : WindDownReadyInv df mktKey pflKeys c)
    (hD : c.accts df.dexKey = some d) (hM : c.accts mktKey = some m) :
    ResolveMarketBucketBounds d m := by
  obtain ⟨_, _, _, d', m', hD', _, hM', _, _, _, hV, hR, hI, hB, hF, _⟩ := hInv
  rw [hD] at hD'; cases hD'; rw [hM] at hM'; cases hM'
  exact ⟨hR, hI, hB, by omega, by omega, by omega, by omega⟩

private def ClearDexW (dData : Ptr) (x : UInt64) : Prop := inSpan (dData + 96) 40 x
private def ClearMktW (mData : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + 176) 24 x ∨ inSpan (mData + 208) 48 x ∨ inSpan (mData + 288) 8 x ∨
  inSpan (mData + 360) 8 x ∨ inSpan (mData + 400) 8 x ∨ inSpan (mData + 440) 24 x
private def ClearPflW (fData slotIdx : Ptr) (x : UInt64) : Prop :=
  inSpan (fData + 16) 8 x ∨ inSpan (fData + 88) 24 x ∨ inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x

private theorem clearDexW_sub {dData x : Ptr} (hd : DexPtrValid dData) (h : ClearDexW dData x) : inSpan dData DexOff.size x :=
  hd.inSpan_sub (by decide) h

private theorem clearMktW_sub {mData x : Ptr} (hm : MktPtrValid mData) (h : ClearMktW mData x) : inSpan mData MktOff.size x := by
  rcases h with h | h | h | h | h | h
  · exact hm.inSpan_sub (by decide) h
  · exact hm.inSpan_sub (by decide) h
  · exact hm.inSpan_sub (by decide) h
  · exact hm.inSpan_sub (by decide) h
  · exact hm.inSpan_sub (by decide) h
  · exact hm.inSpan_sub (by decide) h

private theorem clearPflW_sub {fData slotIdx x : Ptr} (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8) (h : ClearPflW fData slotIdx x) : inSpan fData PflOff.size x := by
  rcases h with h | h | h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hSlot h)

private theorem syncOrFree_sub_clearPflW {fData slotIdx x : Ptr} (hf : PflPtrValid fData) :
    (SyncLegFootprint fData slotIdx x → ClearPflW fData slotIdx x) ∧ (FreeLegFootprint fData slotIdx x → ClearPflW fData slotIdx x) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSub : ∀ o : UInt64, 88 ≤ o.toNat → o.toNat + 8 ≤ 112 → inSpan (fData + o) 8 x → inSpan (fData + 88) 24 x := fun o h1 h2 hx => by
    unfold inSpan at hx ⊢; rw [u64_add_toNat_noWrap (by have := hf.2; change fData.toNat + 976 < _ at this; omega)] at hx
    rw [u64_add_toNat_noWrap (by have := hf.2; change fData.toNat + 976 < _ at this; omega)]; exact ⟨by omega, by omega⟩
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr h)⟩
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl (hSub PflOff.capital (by decide) (by decide) h))
  · exact Or.inl h
  · exact Or.inr (Or.inl (hSub PflOff.totalMm (by decide) (by decide) h))
  · exact Or.inr (Or.inl (hSub PflOff.totalIm (by decide) (by decide) h))
  · exact Or.inr (Or.inr h)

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

private theorem step_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s s1 s' : SvmState}
    (hm : m s = .ok a s1) (hf : f a s1 = .ok b s') : (m >>= f) s = .ok b s' :=
  (do_bind_ok_iff ..).mpr ⟨a, s1, hm, hf⟩

private theorem step_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU8 (p + o)) s = .ok b s') : (loadU8 p o >>= f) s = .ok b s' :=
  step_ok ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

private theorem step_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' :=
  step_ok ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

private theorem step_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hc : c = true) (hf : f () s = .ok b s') : (SolanaM.require c e >>= f) s = .ok b s' :=
  (do_require_bind_ok ..).mpr ⟨hc, hf⟩

private theorem step_st8 {β : Type} {p o : UInt64} {v : UInt8} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU8 (p + o) v) = .ok b s') : (storeU8 p o v >>= f) s = .ok b s' :=
  step_ok ((storeU8_ok_iff ..).mpr rfl) hf

private theorem step_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' :=
  step_ok ((storeU64_ok_iff ..).mpr rfl) hf

private theorem step_ite_unit {β : Type} {c : Prop} [Decidable c]
    {a : SolanaM Unit} {next : SolanaM β} {s s1 s2 : SvmState} {b : β}
    (ha : (if c then a else pure ()) s = .ok () s1) (hk : next s1 = .ok b s2) :
    (if c then (a >>= fun _ => next) else next) s = .ok b s2 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at ha ⊢; exact step_ok ha hk
  · simp only [hc, ↓reduceIte, pure_ok_iff] at ha ⊢; rcases ha with ⟨_, rfl⟩; exact hk

private theorem readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (heq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s1.mem x = s2.mem x)
    (hlo : lo.toNat ≤ p.toNat) (hnw : p.toNat + 8 ≤ 2 ^ 64) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hnw (fun x hx => heq x (Nat.le_trans hlo hx.1))

private theorem program_getClockSlot_succeeds_c (s : SvmState)
    (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ s', Program.getClockSlot s = .ok s.slot s' ∧
      s'.stackSp = s.stackSp - 40 ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have hNe0 : s.stackSp - 40 ≠ 0 := fun hz => by have := congrArg UInt64.toNat hz; change (s.stackSp - 40).toNat = 0 at this; omega
  obtain ⟨s', hLean, hSp', _⟩ := getClockSlot_succeeds s (by omega) hNe0
  have hProg := (prog_getClockSlot_ok_iff_leanSVM s.slot s s').mpr hLean
  have hOut := (do_getSlot_ok (by omega) hSpHi hLean).2.2.2.1
  exact ⟨s', hProg, hSp', fun x hx => hOut x (by omega)⟩

private theorem legPtrAt_u64_eq_c (fData slotIdx : UInt64)
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlot : slotIdx.toNat < 8) :
    (Program.legPtrAt fData slotIdx).toNat = fData.toNat + 144 + slotIdx.toNat * 104 := by
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz : PflOff.size.toNat = 976 := rfl
  unfold Program.legPtrAt
  have hm : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, hStr, Nat.mod_eq_of_lt (by omega)]
  have ha1 : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := u64_add_toNat_noWrap (by omega)
  rw [u64_add_toNat_noWrap (by rw [ha1, hm]; omega), ha1, hm]

private theorem readU64_writeU64_outside_c (st : SvmState) (b1 o1 v b2 o2 : UInt64)
    (h1 : b1.toNat + o1.toNat + 8 ≤ 2 ^ 64) (h2 : b2.toNat + o2.toNat + 8 ≤ 2 ^ 64)
    (hsep : b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat + 8 ≤ b1.toNat + o1.toNat) :
    (st.writeU64 (b1 + o1) v).readU64 (b2 + o2) = st.readU64 (b2 + o2) := by
  have hn1 := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega)
  have hn2 := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact readU64_eq_of_memEqRange (by omega) fun x hx =>
    mem_writeU64_outside_span st _ x v (by omega) fun hin => by
      have hx1 : b2.toNat + o2.toNat ≤ x.toNat := by rw [← hn2]; exact hx.1
      have hx2 : x.toNat < b2.toNat + o2.toNat + 8 := by rw [← hn2]; exact hx.2
      have hi1 : b1.toNat + o1.toNat ≤ x.toNat := by rw [← hn1]; exact hin.1
      have hi2 : x.toNat < b1.toNat + o1.toNat + 8 := by rw [← hn1, ← h8]; exact hin.2
      rcases hsep with h | h <;> omega

private theorem readU8_writeU64_outside_c (st : SvmState) (b1 o1 v b2 o2 : UInt64)
    (h1 : b1.toNat + o1.toNat + 8 ≤ 2 ^ 64) (h2 : b2.toNat + o2.toNat < 2 ^ 64)
    (hsep : b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat < b1.toNat + o1.toNat) :
    (st.writeU64 (b1 + o1) v).readU8 (b2 + o2) = st.readU8 (b2 + o2) := by
  have hn1 := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega)
  have hn2 := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact mem_writeU64_outside_span st _ _ v (by omega) fun hin => by
    have hi1 : b1.toNat + o1.toNat ≤ b2.toNat + o2.toNat := by rw [← hn1, ← hn2]; exact hin.1
    have hi2 : b2.toNat + o2.toNat < b1.toNat + o1.toNat + 8 := by rw [← hn1, ← hn2, ← h8]; exact hin.2
    rcases hsep with h | h <;> omega

private theorem readU64_writeU8_outside_c (st : SvmState) (b1 o1 : UInt64) (v : UInt8) (b2 o2 : UInt64)
    (h1 : b1.toNat + o1.toNat < 2 ^ 64) (h2 : b2.toNat + o2.toNat + 8 ≤ 2 ^ 64)
    (hsep : b1.toNat + o1.toNat < b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat + 8 ≤ b1.toNat + o1.toNat) :
    (st.writeU8 (b1 + o1) v).readU64 (b2 + o2) = st.readU64 (b2 + o2) := by
  have hn1 := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega)
  have hn2 := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
  exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU8_ne st _ x v fun heq => by
    have hxn := congrArg UInt64.toNat heq
    have hx1 : b2.toNat + o2.toNat ≤ b1.toNat + o1.toNat := by rw [← hn2, ← hn1, ← hxn]; exact hx.1
    have hx2 : b1.toNat + o1.toNat < b2.toNat + o2.toNat + 8 := by rw [← hn2, ← hn1, ← hxn]; exact hx.2
    rcases hsep with h | h <;> omega

private theorem readU8_writeU8_outside_c (st : SvmState) (b1 o1 : UInt64) (v : UInt8) (b2 o2 : UInt64)
    (h1 : b1.toNat + o1.toNat < 2 ^ 64) (h2 : b2.toNat + o2.toNat < 2 ^ 64)
    (hne : b1.toNat + o1.toNat ≠ b2.toNat + o2.toNat) :
    (st.writeU8 (b1 + o1) v).readU8 (b2 + o2) = st.readU8 (b2 + o2) := by
  have hn1 := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega)
  have hn2 := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
  exact mem_writeU8_ne st _ _ v fun heq => hne (by have := congrArg UInt64.toNat heq; omega)

theorem inSpan_add_bounds {b o w x : UInt64} (hnw : b.toNat + o.toNat + w.toNat ≤ 2 ^ 64)
    (h : inSpan (b + o) w x) : b.toNat + o.toNat ≤ x.toNat ∧ x.toNat < b.toNat + o.toNat + w.toNat := by
  by_cases hw : w.toNat = 0
  · exfalso; have := h.1; have := h.2; rw [hw] at *; omega
  · have hn := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    exact ⟨by rw [← hn]; exact h.1, by rw [← hn]; exact h.2⟩

private theorem mulDiv64Sat_succeeds (a b denom : UInt64) (s : SvmState)
    (hDen : 0 < denom.toNat) (hSp : StackRoom s 8) :
    ∃ r s', Program.mulDiv64Sat a b denom s = .ok r s' ∧
      AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.mulDiv64Sat
  by_cases hHi : Program.mulHi64 a b ≥ denom
  · simp only [hHi, ↓reduceIte]
    exact ⟨0xFFFFFFFFFFFFFFFF, s, rfl, AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · simp only [hHi, ↓reduceIte]
    have hHiLt : (a.toNat * b.toNat) / 2 ^ 64 < denom.toNat := by
      rw [← mulHi64_toNat]
      exact Nat.lt_of_not_le (fun h => hHi (UInt64.le_iff_toNat_le.mpr h))
    have hMulLt : a.toNat * b.toNat < denom.toNat * 2 ^ 64 := by
      have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
      have := Nat.mod_lt (a.toNat * b.toNat) (by decide : 0 < 2 ^ 64)
      omega
    have hNoOv : MathSpecs.floorMulDiv a.toNat b.toNat denom.toNat < 2 ^ 64 := by
      rw [MathSpecs.floorMulDiv_eq_mulDivNat]; unfold mulDivNat
      exact Nat.div_lt_of_lt_mul hMulLt
    have hdNe : denom ≠ 0 := fun h => by subst h; cases hDen
    obtain ⟨q, s', hOk, _, _, hStep, hFrame, _⟩ := MathSpecs.mulDiv64_succeeds_full a b denom s hdNe hNoOv hSp
    exact ⟨q, s', hOk, fun x hx => hFrame x (by omega), hStep⟩

private theorem mulDiv64CeilSat_succeeds (a b denom : UInt64) (s : SvmState)
    (hDen : 0 < denom.toNat) (hSp : StackRoom s 8) :
    ∃ r s', Program.mulDiv64CeilSat a b denom s = .ok r s' ∧
      AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.mulDiv64CeilSat
  by_cases hHi : Program.mulHi64 a b ≥ denom
  · simp only [hHi, ↓reduceIte]
    exact ⟨0xFFFFFFFFFFFFFFFF, s, rfl, AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · simp only [hHi, ↓reduceIte]
    have hHiLt : (a.toNat * b.toNat) / 2 ^ 64 < denom.toNat := by
      rw [← mulHi64_toNat]
      exact Nat.lt_of_not_le (fun h => hHi (UInt64.le_iff_toNat_le.mpr h))
    have hMulLt : a.toNat * b.toNat < denom.toNat * 2 ^ 64 := by
      have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
      have := Nat.mod_lt (a.toNat * b.toNat) (by decide : 0 < 2 ^ 64)
      omega
    have hNoOv : MathSpecs.floorMulDiv a.toNat b.toNat denom.toNat < 2 ^ 64 := by
      rw [MathSpecs.floorMulDiv_eq_mulDivNat]; unfold mulDivNat
      exact Nat.div_lt_of_lt_mul hMulLt
    have hdNe : denom ≠ 0 := fun h => by subst h; cases hDen
    obtain ⟨q, s', hOk, _, _, hStep, hFrame, _⟩ := MathSpecs.mulDiv64_succeeds_full a b denom s hdNe hNoOv hSp
    by_cases hMax : q == 0xFFFFFFFFFFFFFFFF
    · exact ⟨0xFFFFFFFFFFFFFFFF, s', step_ok hOk (by simp only [hMax, ↓reduceIte]; rfl), fun x hx => hFrame x (by omega), hStep⟩
    · have hMaxF : (q == 0xFFFFFFFFFFFFFFFF) = false := Bool.eq_false_iff.mpr hMax
      by_cases hLo : (a ||| b) ≤ 0xFFFFFFFF
      · by_cases hMod : (a * b) % denom == 0
        · exact ⟨q, s', step_ok hOk (by simp only [hMaxF, Bool.false_eq_true, ↓reduceIte, hLo, hMod]; rfl), fun x hx => hFrame x (by omega), hStep⟩
        · exact ⟨q + 1, s', step_ok hOk (by simp only [hMaxF, Bool.false_eq_true, ↓reduceIte, hLo, hMod]; rfl), fun x hx => hFrame x (by omega), hStep⟩
      · by_cases hEq : q * denom == a * b
        · exact ⟨q, s', step_ok hOk (by simp only [hMaxF, Bool.false_eq_true, ↓reduceIte, hLo, hEq]; rfl), fun x hx => hFrame x (by omega), hStep⟩
        · exact ⟨q + 1, s', step_ok hOk (by simp only [hMaxF, Bool.false_eq_true, ↓reduceIte, hLo, hEq]; rfl), fun x hx => hFrame x (by omega), hStep⟩

private theorem ite_unit_bind_ok {α} (b : Prop) [Decidable b] (f : SolanaM Unit) (k : Unit → SolanaM α)
    {s s1 s2 : SvmState} {r : α} (h1 : (if b then f else pure ()) s = .ok () s1) (h2 : k () s1 = .ok r s2) :
    (if b then f >>= k else k ()) s = .ok r s2 := by
  by_cases hb : b <;> simp only [hb, ↓reduceIte] at h1 ⊢
  · rw [bind_ok_iff]; exact ⟨(), s1, h1, h2⟩
  · rw [pure_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩; exact h2

private theorem creditMarketFromLoser_succeeds {dData mData capDeb : UInt64} {s : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hIOv : (s.readU64 (dData + DexOff.totalInsurance)).toNat + capDeb.toNat < 2 ^ 64)
    (hROv : (s.readU64 (dData + DexOff.totalResidual)).toNat + capDeb.toNat < 2 ^ 64) :
    ∃ s', Program.creditMarketFromLoser dData mData capDeb s = .ok () s' := by
  let fronted := s.readU64 (mData + MktOff.insFronted)
  let repay := if capDeb < fronted then capDeb else fronted
  have hRepLeF : repay.toNat ≤ fronted.toNat := by
    dsimp only [repay]; split
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
    · exact Nat.le_refl _
  have hRepLeC : repay.toNat ≤ capDeb.toNat := by
    dsimp only [repay]; split
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt (fun h => ‹¬ capDeb < fronted› (UInt64.lt_iff_toNat_lt.mpr h))
  let toR := capDeb - repay
  have hToRN : toR.toNat = capDeb.toNat - repay.toNat := u64_sub_toNat_noWrap hRepLeC
  have hDSz : DexOff.size.toNat = 136 := rfl; have hMSz : MktOff.size.toNat = 464 := rfl
  have cIF : MktOff.insFronted.toNat = 360 := rfl; have cMI : MktOff.insurance.toNat = 184 := rfl
  have cDI : DexOff.totalInsurance.toNat = 104 := rfl; have cCR : MktOff.cumRepaid.toNat = 448 := rfl
  have cMR : MktOff.realizedPool.toNat = 176 := rfl; have cDR : DexOff.totalResidual.toNat = 112 := rfl
  have hdN := hd.2; have hmN := hm.2
  have hDMNat : mData.toNat + 464 ≤ dData.toNat ∨ dData.toNat + 136 ≤ mData.toNat := by
    rcases hDM with h | h; exact Or.inr (by rw [← hDSz]; exact h); exact Or.inl (by rw [← hMSz]; exact h)
  have hStepRep : ∃ s1, (if repay > 0 then do
      Program.subU64At mData MktOff.insFronted repay
      Program.addU64At mData MktOff.insurance repay
      Program.addU64At dData DexOff.totalInsurance repay
      storeU64 mData MktOff.cumRepaid ((← loadU64 mData MktOff.cumRepaid) + repay)
      else pure ()) s = .ok () s1 ∧
      s1.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) ∧
      s1.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) := by
    by_cases hPos : repay > 0
    · simp only [hPos, ↓reduceIte]
      let u1 := s.writeU64 (mData + MktOff.insFronted) (fronted - repay)
      let u2 := u1.writeU64 (mData + MktOff.insurance) (u1.readU64 (mData + MktOff.insurance) + repay)
      let u3 := u2.writeU64 (dData + DexOff.totalInsurance) (u2.readU64 (dData + DexOff.totalInsurance) + repay)
      let u4 := u3.writeU64 (mData + MktOff.cumRepaid) (u3.readU64 (mData + MktOff.cumRepaid) + repay)
      have hu1MI : u1.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
        readU64_writeU64_outside_c s mData MktOff.insFronted _ mData MktOff.insurance (by omega) (by omega) (by omega)
      have hu2DI : u2.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
        (readU64_writeU64_outside_c u1 mData MktOff.insurance _ dData DexOff.totalInsurance (by omega) (by omega) (by rcases hDMNat with hd1 | hd1 <;> omega)).trans
        (readU64_writeU64_outside_c s mData MktOff.insFronted _ dData DexOff.totalInsurance (by omega) (by omega) (by rcases hDMNat with hd1 | hd1 <;> omega))
      have hKeepMR : u4.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) :=
        (readU64_writeU64_outside_c u3 mData MktOff.cumRepaid _ mData MktOff.realizedPool (by omega) (by omega) (by omega)).trans
        ((readU64_writeU64_outside_c u2 dData DexOff.totalInsurance _ mData MktOff.realizedPool (by omega) (by omega) (by rcases hDMNat with hd1 | hd1 <;> omega)).trans
        ((readU64_writeU64_outside_c u1 mData MktOff.insurance _ mData MktOff.realizedPool (by omega) (by omega) (by omega)).trans
        (readU64_writeU64_outside_c s mData MktOff.insFronted _ mData MktOff.realizedPool (by omega) (by omega) (by omega))))
      have hKeepDR : u4.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
        (readU64_writeU64_outside_c u3 mData MktOff.cumRepaid _ dData DexOff.totalResidual (by omega) (by omega) (by rcases hDMNat with hd1 | hd1 <;> omega)).trans
        ((readU64_writeU64_outside_c u2 dData DexOff.totalInsurance _ dData DexOff.totalResidual (by omega) (by omega) (by omega)).trans
        ((readU64_writeU64_outside_c u1 mData MktOff.insurance _ dData DexOff.totalResidual (by omega) (by omega) (by rcases hDMNat with hd1 | hd1 <;> omega)).trans
        (readU64_writeU64_outside_c s mData MktOff.insFronted _ dData DexOff.totalResidual (by omega) (by omega) (by rcases hDMNat with hd1 | hd1 <;> omega))))
      refine ⟨u4, ?_, hKeepMR, hKeepDR⟩
      exact step_ok ((prog_subU64At_ok_iff ..).mpr ⟨hRepLeF, rfl⟩)
        (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu1MI]; omega, rfl⟩)
        (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu2DI]; omega, rfl⟩)
        (step_ld64 (storeU64_ok_iff .. |>.mpr rfl))))
    · exact ⟨s, by simp only [hPos, ↓reduceIte]; rfl, rfl, rfl⟩
  obtain ⟨s1, hOk1, hMR1, hDR1⟩ := hStepRep
  have hStepToR : ∃ s', (if toR > 0 then do
      Program.addU64At mData MktOff.realizedPool toR
      Program.addU64At dData DexOff.totalResidual toR
      else pure ()) s1 = .ok () s' := by
    by_cases hPos : toR > 0
    · simp only [hPos, ↓reduceIte]
      let v1 := s1.writeU64 (mData + MktOff.realizedPool) (s1.readU64 (mData + MktOff.realizedPool) + toR)
      let v2 := v1.writeU64 (dData + DexOff.totalResidual) (v1.readU64 (dData + DexOff.totalResidual) + toR)
      have hv1DR : v1.readU64 (dData + DexOff.totalResidual) = s1.readU64 (dData + DexOff.totalResidual) :=
        readU64_writeU64_outside_c s1 mData MktOff.realizedPool _ dData DexOff.totalResidual (by omega) (by omega) (by rcases hDMNat with hd1 | hd1 <;> omega)
      refine ⟨v2, step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hMR1]; omega, rfl⟩)
        ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hv1DR, hDR1]; omega, rfl⟩)⟩
    · exact ⟨s1, by simp only [hPos, ↓reduceIte]; rfl⟩
  obtain ⟨s', hOk2⟩ := hStepToR
  refine ⟨s', ?_⟩
  unfold Program.creditMarketFromLoser
  refine step_ld64 ?_
  dsimp only [fronted, repay, toR] at hOk1 hOk2 ⊢
  by_cases hPos : (if capDeb < s.readU64 (mData + MktOff.insFronted) then capDeb else s.readU64 (mData + MktOff.insFronted)) > 0
  · simp only [hPos, ↓reduceIte] at hOk1 ⊢
    rcases (bind_ok_iff ..).mp hOk1 with ⟨_, a1, ha1, hOk1⟩
    rcases (bind_ok_iff ..).mp hOk1 with ⟨_, a2, ha2, hOk1⟩
    rcases (bind_ok_iff ..).mp hOk1 with ⟨_, a3, ha3, hOk1⟩
    exact step_ok ha1 (step_ok ha2 (step_ok ha3 (step_ld64 (step_ok hOk1 hOk2))))
  · simp only [hPos, ↓reduceIte, pure_ok_iff] at hOk1
    rcases hOk1 with ⟨_, hs1⟩; subst s1
    simp only [hPos, ↓reduceIte]
    exact hOk2

private theorem writeOffShortfall_succeeds {dData mData sf : UInt64} {s : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hBGe : (s.readU64 (mData + MktOff.buffer)).toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64) :
    ∃ s', Program.writeOffShortfall dData mData sf true s = .ok sf s' := by
  unfold Program.writeOffShortfall
  by_cases h0 : sf == 0
  · have hsf0 : sf = 0 := beq_iff_eq.mp h0
    exact ⟨s, by simp only [hsf0]; rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    let buf := s.readU64 (mData + MktOff.buffer)
    let c := if sf < buf then sf else buf
    have hcLeBuf : c.toNat ≤ buf.toNat := by dsimp only [c]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
    have hcLeDB : c.toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat := Nat.le_trans hcLeBuf hBGe
    have hStepC : ∃ s', (if c > 0 then do
        Program.subU64At mData MktOff.buffer c
        Program.subU64At dData DexOff.totalBuffer c
        storeU64 mData MktOff.cumBadDebtPaid ((← loadU64 mData MktOff.cumBadDebtPaid) + c)
        Program.creditMarketFromLoser dData mData c
        else pure ()) s = .ok () s' := by
      by_cases hcPos : c > 0
      · simp only [hcPos, ↓reduceIte]
        have hDSz : DexOff.size.toNat = 136 := rfl; have hMSz : MktOff.size.toNat = 464 := rfl
        have hdN := hd.2; have hmN := hm.2
        have hDMNat : mData.toNat + 464 ≤ dData.toNat ∨ dData.toNat + 136 ≤ mData.toNat := by
          rcases hDM with h | h; exact Or.inr (by rw [← hDSz]; exact h); exact Or.inl (by rw [← hMSz]; exact h)
        have cMB : MktOff.buffer.toNat = 400 := rfl; have cDB : DexOff.totalBuffer.toNat = 128 := rfl
        have cCB : MktOff.cumBadDebtPaid.toNat = 456 := rfl
        have cMI : MktOff.insurance.toNat = 184 := rfl; have cMR : MktOff.realizedPool.toNat = 176 := rfl
        have cDI : DexOff.totalInsurance.toNat = 104 := rfl; have cDR : DexOff.totalResidual.toNat = 112 := rfl
        let u1 := s.writeU64 (mData + MktOff.buffer) (buf - c)
        let u2 := u1.writeU64 (dData + DexOff.totalBuffer) (u1.readU64 (dData + DexOff.totalBuffer) - c)
        let u3 := u2.writeU64 (mData + MktOff.cumBadDebtPaid) (u2.readU64 (mData + MktOff.cumBadDebtPaid) + c)
        have hu1DB : u1.readU64 (dData + DexOff.totalBuffer) = s.readU64 (dData + DexOff.totalBuffer) :=
          readU64_writeU64_outside_c s mData MktOff.buffer _ dData DexOff.totalBuffer (by omega) (by omega) (by rcases hDMNat with h | h <;> omega)
        have hKeep3M : ∀ o : UInt64, o.toNat + 8 ≤ 400 → u3.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
          (readU64_writeU64_outside_c u2 mData MktOff.cumBadDebtPaid _ mData o (by omega) (by omega) (by omega)).trans
          ((readU64_writeU64_outside_c u1 dData DexOff.totalBuffer _ mData o (by omega) (by omega) (by rcases hDMNat with h | h <;> omega)).trans
          (readU64_writeU64_outside_c s mData MktOff.buffer _ mData o (by omega) (by omega) (by omega)))
        have hKeep3D : ∀ o : UInt64, o.toNat + 8 ≤ 128 → u3.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho =>
          (readU64_writeU64_outside_c u2 mData MktOff.cumBadDebtPaid _ dData o (by omega) (by omega) (by rcases hDMNat with h | h <;> omega)).trans
          ((readU64_writeU64_outside_c u1 dData DexOff.totalBuffer _ dData o (by omega) (by omega) (by omega)).trans
          (readU64_writeU64_outside_c s mData MktOff.buffer _ dData o (by omega) (by omega) (by rcases hDMNat with h | h <;> omega)))
        obtain ⟨s', hCr⟩ := creditMarketFromLoser_succeeds hd hm hDM (s := u3) (capDeb := c)
          (by rw [hKeep3M MktOff.insurance (by decide), hKeep3D DexOff.totalInsurance (by decide)]; exact hIGe)
          (by rw [hKeep3M MktOff.realizedPool (by decide), hKeep3D DexOff.totalResidual (by decide)]; exact hRGe)
          (by rw [hKeep3D DexOff.totalInsurance (by decide)]; omega)
          (by rw [hKeep3D DexOff.totalResidual (by decide)]; omega)
        refine ⟨s', step_ok ((prog_subU64At_ok_iff ..).mpr ⟨hcLeBuf, rfl⟩)
          (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hu1DB]; exact hcLeDB, rfl⟩)
          (step_ld64 (step_st64 hCr)))⟩
      · exact ⟨s, by simp only [hcPos, ↓reduceIte]; rfl⟩
    obtain ⟨s', hStep⟩ := hStepC
    refine ⟨s', ?_⟩
    refine step_ld64 ?_
    dsimp only [c, buf] at hStep ⊢
    by_cases hPos : (if sf < s.readU64 (mData + MktOff.buffer) then sf else s.readU64 (mData + MktOff.buffer)) > 0
    · simp only [hPos, ↓reduceIte] at hStep ⊢
      rcases (bind_ok_iff ..).mp hStep with ⟨_, a1, ha1, hStep⟩
      rcases (bind_ok_iff ..).mp hStep with ⟨_, a2, ha2, hStep⟩
      rcases (bind_ok_iff ..).mp hStep with ⟨_, a3, ha3, hStep⟩
      rcases (bind_ok_iff ..).mp hStep with ⟨_, a4, ha4, hStep⟩
      exact step_ok ha1 (step_ok ha2 (step_ok ha3 (step_ok ha4 (step_ok hStep rfl))))
    · simp only [hPos, ↓reduceIte, pure_ok_iff] at hStep
      rcases hStep with ⟨_, rfl⟩
      simp only [hPos, ↓reduceIte]
      exact rfl

private theorem settleFirewallLoss_winddown_succeeds {dData mData fData slotIdx posPnl loss : UInt64} {s : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hPnlLe : posPnl.toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hLkLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLeD : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat)
    (hBGe : (s.readU64 (mData + MktOff.buffer)).toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64) :
    let lp := Program.legPtrAt fData slotIdx
    ∃ posPnl' sf s', Program.settleFirewallLoss dData mData fData lp posPnl loss true s = .ok (posPnl', sf) s' ∧
      memEqOutside s'.mem s.mem (SettleFirewallFootprint dData mData fData lp true) ∧
      s'.stackSp = s.stackSp ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat +
        (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
        (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (s'.readU64 (mData + MktOff.buffer)).toNat ≤ (s'.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl'.toNat ∧
      ((s.readU64 (dData + DexOff.totalCapital)).toNat - (s'.readU64 (dData + DexOff.totalCapital)).toNat =
        ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  intro lp
  have hLpV := legPtrAt_spanValid hf hIdx
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
  have hdN := hd.2; have hmN := hm.2; have hfN := hf.2; have hLp2 := hLpV.2
  have hDSz : DexOff.size.toNat = 136 := rfl; have hMSz : MktOff.size.toNat = 464 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have hDMNat : mData.toNat + 464 ≤ dData.toNat ∨ dData.toNat + 136 ≤ mData.toNat := by rcases hDM with h | h; exact Or.inr (by rw [← hDSz]; exact h); exact Or.inl (by rw [← hMSz]; exact h)
  have hDFNat : fData.toNat + 976 ≤ dData.toNat ∨ dData.toNat + 136 ≤ fData.toNat := by rcases hDF with h | h; exact Or.inr (by rw [← hDSz]; exact h); exact Or.inl (by rw [← hFSz]; exact h)
  have hMFNat : fData.toNat + 976 ≤ mData.toNat ∨ mData.toNat + 464 ≤ fData.toNat := by rcases hMF with h | h; exact Or.inr (by rw [← hMSz]; exact h); exact Or.inl (by rw [← hFSz]; exact h)
  let pnlBurned := if loss < posPnl then loss else posPnl
  let posPnl1 := posPnl - pnlBurned
  have hBurnLe : pnlBurned.toNat ≤ posPnl.toNat := by dsimp only [pnlBurned]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  have cPC : PflOff.capital.toNat = 88 := rfl; have cTL : PflOff.totalLockedMm.toNat = 16 := rfl
  have cLL : LegOff.lockedMm.toNat = 96 := rfl; have cMB : MktOff.buffer.toNat = 400 := rfl
  have cDB : DexOff.totalBuffer.toNat = 128 := rfl; have cDC : DexOff.totalCapital.toNat = 96 := rfl
  have cDI : DexOff.totalInsurance.toNat = 104 := rfl; have cDR : DexOff.totalResidual.toNat = 112 := rfl
  have cDW : DexOff.totalRewards.toNat = 120 := rfl; have cMI : MktOff.insurance.toNat = 184 := rfl
  have cMR : MktOff.realizedPool.toNat = 176 := rfl; have cTP : MktOff.totalPosPnl.toNat = 192 := rfl
  -- Step 1: burn pnlBurned from MktOff.totalPosPnl
  have hS1 : ∃ s1, (if pnlBurned > 0 then Program.subU64At mData MktOff.totalPosPnl pnlBurned else pure ()) s = .ok () s1 ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 976 → s1.readU64 (fData + o) = s.readU64 (fData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 104 → s1.readU64 (lp + o) = s.readU64 (lp + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → s1.readU64 (dData + o) = s.readU64 (dData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 192 ∨ 200 ≤ o.toNat) → s1.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + pnlBurned.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
    by_cases hPos : pnlBurned > 0
    · simp only [hPos, ↓reduceIte]
      let u1 := s.writeU64 (mData + MktOff.totalPosPnl) (s.readU64 (mData + MktOff.totalPosPnl) - pnlBurned)
      refine ⟨u1, (prog_subU64At_ok_iff ..).mpr ⟨by omega, rfl⟩,
        fun o ho => readU64_writeU64_outside_c s mData MktOff.totalPosPnl _ fData o (by omega) (by omega) (by rcases hMFNat with h | h <;> omega),
        fun o ho => readU64_writeU64_outside_c s mData MktOff.totalPosPnl _ lp o (by omega) (by omega) (by rcases hMFNat with h | h <;> omega),
        fun o ho => readU64_writeU64_outside_c s mData MktOff.totalPosPnl _ dData o (by omega) (by omega) (by rcases hDMNat with h | h <;> omega),
        fun o ho hsep => readU64_writeU64_outside_c s mData MktOff.totalPosPnl _ mData o (by omega) (by omega) (by rcases hsep with h | h <;> omega),
        by dsimp only [u1]; rw [SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap (by omega)]; omega⟩
    · have hB0 : pnlBurned.toNat = 0 := Nat.eq_zero_of_not_pos fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      exact ⟨s, by simp only [hPos, ↓reduceIte]; rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, by omega⟩
  obtain ⟨s1, hOk1, hS1F, hS1Lp, hS1D, hS1M, hS1TP⟩ := hS1
  let freeCap := s1.readU64 (fData + PflOff.capital)
  have hFreeCapEq : freeCap = s.readU64 (fData + PflOff.capital) := hS1F PflOff.capital (by decide)
  let rem1 := loss - pnlBurned
  let freeDeb := if rem1 < freeCap then rem1 else freeCap
  have hFreeDebLe : freeDeb.toNat ≤ freeCap.toNat := by dsimp only [freeDeb]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  -- Step 2: debit freeDeb from PflOff.capital
  let s2 := if freeDeb > 0 then s1.writeU64 (fData + PflOff.capital) (freeCap - freeDeb) else s1
  have hOk2 : (if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb) else pure ()) s1 = .ok () s2 := by
    by_cases hPos : freeDeb > 0
    · simp only [hPos, ↓reduceIte, s2]; exact (storeU64_ok_iff ..).mpr rfl
    · simp only [hPos, ↓reduceIte, s2]; rfl
  have hS2M : ∀ o : UInt64, o.toNat + 8 ≤ 464 → s2.readU64 (mData + o) = s1.readU64 (mData + o) := fun o ho => by
    by_cases hPos : freeDeb > 0
    · simp only [hPos, ↓reduceIte, s2]; exact readU64_writeU64_outside_c s1 fData PflOff.capital _ mData o (by omega) (by omega) (by rcases hMFNat with h | h <;> omega)
    · simp only [hPos, ↓reduceIte, s2]
  have hS2D : ∀ o : UInt64, o.toNat + 8 ≤ 136 → s2.readU64 (dData + o) = s1.readU64 (dData + o) := fun o ho => by
    by_cases hPos : freeDeb > 0
    · simp only [hPos, ↓reduceIte, s2]; exact readU64_writeU64_outside_c s1 fData PflOff.capital _ dData o (by omega) (by omega) (by rcases hDFNat with h | h <;> omega)
    · simp only [hPos, ↓reduceIte, s2]
  have hS2Lp : ∀ o : UInt64, o.toNat + 8 ≤ 104 → s2.readU64 (lp + o) = s1.readU64 (lp + o) := fun o ho => by
    by_cases hPos : freeDeb > 0
    · simp only [hPos, ↓reduceIte, s2]; exact readU64_writeU64_outside_c s1 fData PflOff.capital _ lp o (by omega) (by omega) (by omega)
    · simp only [hPos, ↓reduceIte, s2]
  have hS2TL : s2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
    have h21 : s2.readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) := by
      by_cases hPos : freeDeb > 0
      · simp only [hPos, ↓reduceIte, s2]; exact readU64_writeU64_outside_c s1 fData PflOff.capital _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)
      · simp only [hPos, ↓reduceIte, s2]
    exact h21.trans (hS1F PflOff.totalLockedMm (by decide))
  -- Step 3: debit lockDeb from lp.lockedMm and fData.totalLockedMm
  let rem2 := rem1 - freeDeb
  let legLock := s2.readU64 (lp + LegOff.lockedMm)
  have hLegLockEq : legLock = s.readU64 (lp + LegOff.lockedMm) :=
    (hS2Lp LegOff.lockedMm (by decide)).trans (hS1Lp LegOff.lockedMm (by decide))
  let lockDeb := if rem2 < legLock then rem2 else legLock
  have hLockDebLe : lockDeb.toNat ≤ legLock.toNat := by dsimp only [lockDeb]; split; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›); exact Nat.le_refl _
  have hS3 : ∃ s3, (if lockDeb > 0 then do
      storeU64 lp LegOff.lockedMm (legLock - lockDeb)
      Program.subU64At fData PflOff.totalLockedMm lockDeb
      else pure ()) s2 = .ok () s3 ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → s3.readU64 (mData + o) = s2.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → s3.readU64 (dData + o) = s2.readU64 (dData + o)) ∧
      (s3.readU64 (lp + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat ∧
      (s3.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat - lockDeb.toNat := by
    by_cases hPos : lockDeb > 0
    · simp only [hPos, ↓reduceIte]
      let u1 := s2.writeU64 (lp + LegOff.lockedMm) (legLock - lockDeb)
      let u2 := u1.writeU64 (fData + PflOff.totalLockedMm) (u1.readU64 (fData + PflOff.totalLockedMm) - lockDeb)
      have hu1TL : u1.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
        (readU64_writeU64_outside_c s2 lp LegOff.lockedMm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans hS2TL
      have hu2Lk : u2.readU64 (lp + LegOff.lockedMm) = legLock - lockDeb :=
        (readU64_writeU64_outside_c u1 fData PflOff.totalLockedMm _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
        (SvmState.readU64_writeU64_same s2 _ _)
      have hu2TL : u2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) - lockDeb :=
        (SvmState.readU64_writeU64_same u1 _ _).trans (by rw [hu1TL])
      have hLkLeNat : legLock.toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
        rw [hLegLockEq]; exact hLkLe
      refine ⟨u2, (do_bind_ok_iff ..).mpr ⟨(), u1, (storeU64_ok_iff ..).mpr rfl,
          (prog_subU64At_ok_iff ..).mpr ⟨by rw [hu1TL]; exact Nat.le_trans hLockDebLe hLkLeNat, rfl⟩⟩,
        fun o ho => (readU64_writeU64_outside_c u1 fData PflOff.totalLockedMm _ mData o (by omega) (by omega) (by rcases hMFNat with h | h <;> omega)).trans
          (readU64_writeU64_outside_c s2 lp LegOff.lockedMm _ mData o (by omega) (by omega) (by rcases hMFNat with h | h <;> omega)),
        fun o ho => (readU64_writeU64_outside_c u1 fData PflOff.totalLockedMm _ dData o (by omega) (by omega) (by rcases hDFNat with h | h <;> omega)).trans
          (readU64_writeU64_outside_c s2 lp LegOff.lockedMm _ dData o (by omega) (by omega) (by rcases hDFNat with h | h <;> omega)),
        by rw [hu2Lk, u64_sub_toNat_noWrap hLockDebLe],
        by rw [hu2TL, u64_sub_toNat_noWrap (Nat.le_trans hLockDebLe hLkLeNat)]⟩
    · have hLd0 : lockDeb.toNat = 0 := Nat.eq_zero_of_not_pos fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      exact ⟨s2, by simp only [hPos, ↓reduceIte]; rfl, fun _ _ => rfl, fun _ _ => rfl,
        by show legLock.toNat = legLock.toNat - lockDeb.toNat; omega, by rw [hS2TL]; omega⟩
  obtain ⟨s3, hOk3, hS3M32, hS3D32, hS3LkN, hS3TLN⟩ := hS3
  have hS3D : ∀ o : UInt64, o.toNat + 8 ≤ 136 → s3.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho =>
    (hS3D32 o ho).trans ((hS2D o ho).trans (hS1D o ho))
  have hS3M : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 192 ∨ 200 ≤ o.toNat) → s3.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep =>
    (hS3M32 o ho).trans ((hS2M o ho).trans (hS1M o ho hsep))
  -- Step 4: writeOffShortfall
  let sfArg := rem2 - lockDeb
  obtain ⟨s4, hWoff⟩ := writeOffShortfall_succeeds hd hm hDM (s := s3) (sf := sfArg)
    (by rw [hS3M MktOff.buffer (by decide) (by decide), hS3D DexOff.totalBuffer (by decide)]; exact hBGe)
    (by rw [hS3M MktOff.insurance (by decide) (by decide), hS3D DexOff.totalInsurance (by decide)]; exact hIGe)
    (by rw [hS3M MktOff.realizedPool (by decide) (by decide), hS3D DexOff.totalResidual (by decide)]; exact hRGe)
    (by rw [hS3D DexOff.totalCapital (by decide), hS3D DexOff.totalInsurance (by decide), hS3D DexOff.totalResidual (by decide), hS3D DexOff.totalRewards (by decide), hS3D DexOff.totalBuffer (by decide)]; exact h5Ov)
  obtain ⟨hWOut, _, _, _, _, hWMB, hWDB, hWDIR, hWDIRB, hWMIF, hWDIF, hWMRF, _⟩ :=
    kernel_writeOffShortfall_spec dData mData sfArg sfArg true s3 s4 hd hm hDM hWoff
  have cCBD : MktOff.cumBadDebtPaid.toNat = 456 := rfl
  have cIF : MktOff.insFronted.toNat = 360 := rfl
  have cCR : MktOff.cumRepaid.toNat = 448 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c104N : (104 : UInt64).toNat = 104 := rfl
  have c120N : (120 : UInt64).toNat = 120 := rfl
  have c128N : (128 : UInt64).toNat = 128 := rfl
  have hDisjW_M192 : ∀ x, inSpan (mData + MktOff.totalPosPnl) 8 x → ¬ WriteOffShortfallFootprint dData mData true x := fun x hx ⟨_, hW⟩ => by
    have hxb := inSpan_add_bounds (by omega) hx
    rcases hW with h | h | h | h
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
    · have := inSpan_add_bounds (by omega) h; omega
    · rcases h with h | h | h | h | h | h <;> (have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega)
  have hDisjW_D : ∀ o : UInt64, o.toNat + 8 ≤ 104 ∨ (120 ≤ o.toNat ∧ o.toNat + 8 ≤ 128) →
      ∀ x, inSpan (dData + o) 8 x → ¬ WriteOffShortfallFootprint dData mData true x := fun o hsep x hx ⟨_, hW⟩ => by
    have hxb := inSpan_add_bounds (by omega) hx
    rcases hW with h | h | h | h
    · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
    · have := inSpan_add_bounds (by omega) h; rcases hsep with _ | ⟨_, _⟩ <;> omega
    · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
    · rcases h with h | h | h | h | h | h <;> (have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> rcases hsep with _ | ⟨_, _⟩ <;> omega)
  have hS4TP : s4.readU64 (mData + MktOff.totalPosPnl) = s3.readU64 (mData + MktOff.totalPosPnl) :=
    readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hWOut x (hDisjW_M192 x hx)
  have hS4DC : s4.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) :=
    (readU64_eq_of_memEqRange (hd.off_noWrap (off := DexOff.totalCapital) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hWOut x (hDisjW_D DexOff.totalCapital (Or.inl (by decide)) x hx)).trans (hS3D DexOff.totalCapital (by decide))
  have hS4DW : s4.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
    (readU64_eq_of_memEqRange (hd.off_noWrap (off := DexOff.totalRewards) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hWOut x (hDisjW_D DexOff.totalRewards (Or.inr ⟨by decide, by decide⟩) x hx)).trans (hS3D DexOff.totalRewards (by decide))
  have hS4MI : (s4.readU64 (mData + MktOff.insurance)).toNat ≤ (s4.readU64 (dData + DexOff.totalInsurance)).toNat := by
    rw [hS3M MktOff.insurance (by decide) (by decide)] at hWMIF
    rw [hS3D DexOff.totalInsurance (by decide)] at hWDIF
    omega
  have hS4MR : (s4.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s4.readU64 (dData + DexOff.totalResidual)).toNat := by
    rw [hS3M MktOff.realizedPool (by decide) (by decide)] at hWMRF
    rw [hS3D DexOff.totalResidual (by decide), hS3D DexOff.totalInsurance (by decide)] at hWDIR
    rw [hS3D DexOff.totalInsurance (by decide)] at hWDIF
    omega
  have hS4MB : (s4.readU64 (mData + MktOff.buffer)).toNat ≤ (s4.readU64 (dData + DexOff.totalBuffer)).toNat := by
    rw [hS3M MktOff.buffer (by decide) (by decide)] at hWMB hWDB
    rw [hS3D DexOff.totalBuffer (by decide)] at hWDB
    omega
  have hS4Sum : (s4.readU64 (dData + DexOff.totalCapital)).toNat + (s4.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s4.readU64 (dData + DexOff.totalResidual)).toNat + (s4.readU64 (dData + DexOff.totalRewards)).toNat +
      (s4.readU64 (dData + DexOff.totalBuffer)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat := by
    rw [hS4DC, hS4DW]; rw [hS3D DexOff.totalInsurance (by decide), hS3D DexOff.totalResidual (by decide), hS3D DexOff.totalBuffer (by decide)] at hWDIRB; omega
  -- Step 5: debit capDeb = freeDeb + lockDeb from dData.totalCapital and creditMarketFromLoser
  have hCapDebOv : freeDeb.toNat + lockDeb.toNat < 2 ^ 64 := by
    rw [← hFreeCapEq] at hCapLeD; rw [← hLegLockEq] at hLkLe; have := (s.readU64 (dData + DexOff.totalCapital)).toNat_lt; omega
  let capDeb := freeDeb + lockDeb
  have hCapDebN : capDeb.toNat = freeDeb.toNat + lockDeb.toNat := u64_add_toNat_noWrap hCapDebOv
  have hCapDebLeD : capDeb.toNat ≤ (s4.readU64 (dData + DexOff.totalCapital)).toNat := by
    rw [hS4DC, hCapDebN]; rw [← hFreeCapEq] at hCapLeD; rw [← hLegLockEq] at hLkLe; omega
  have hDisjCr_F : ∀ x, inSpan fData PflOff.size x → ¬ CreditLoserFootprint dData mData x := fun x hxf hCr => by
    have hSubD : ∀ o : UInt64, o.toNat + 8 ≤ 136 → inSpan (dData + o) 8 x → inSpan dData DexOff.size x := fun o ho => hd.inSpan_sub (by rw [hDSz]; exact ho)
    have hSubM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → inSpan (mData + o) 8 x → inSpan mData MktOff.size x := fun o ho => hm.inSpan_sub (by rw [hMSz]; exact ho)
    rcases hCr with h | h | h | h | h | h
    · exact not_inSpan_of_spansDisjoint hMF hxf (hSubM _ (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hSubM _ (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDF hxf (hSubD _ (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hSubM _ (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hSubM _ (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDF hxf (hSubD _ (by decide) h)
  have hDisjCr_MBuf : ∀ x, inSpan (mData + MktOff.buffer) 8 x → ¬ CreditLoserFootprint dData mData x := fun x hx hCr => by
    have := inSpan_add_bounds (by omega) hx
    rcases hCr with h | h | h | h | h | h <;> (have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega)
  have hDisjCr_MTP : ∀ x, inSpan (mData + MktOff.totalPosPnl) 8 x → ¬ CreditLoserFootprint dData mData x := fun x hx hCr => by
    have := inSpan_add_bounds (by omega) hx
    rcases hCr with h | h | h | h | h | h <;> (have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega)
  have hDisjCr_DBuf : ∀ x, inSpan (dData + DexOff.totalBuffer) 8 x → ¬ CreditLoserFootprint dData mData x := fun x hx hCr => by
    have := inSpan_add_bounds (by omega) hx
    rcases hCr with h | h | h | h | h | h <;> (have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega)
  have hStep5 : ∃ sFin, (if capDeb > 0 then do
      Program.subU64At dData DexOff.totalCapital capDeb
      Program.creditMarketFromLoser dData mData capDeb
      else pure ()) s4 = .ok () sFin ∧
      (sFin.readU64 (mData + MktOff.realizedPool)).toNat ≤ (sFin.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (sFin.readU64 (mData + MktOff.insurance)).toNat ≤ (sFin.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (sFin.readU64 (mData + MktOff.buffer)).toNat ≤ (sFin.readU64 (dData + DexOff.totalBuffer)).toNat := by
    by_cases hPos : capDeb > 0
    · simp only [hPos, ↓reduceIte]
      let u1 := s4.writeU64 (dData + DexOff.totalCapital) (s4.readU64 (dData + DexOff.totalCapital) - capDeb)
      have hu1KeepD : ∀ o : UInt64, o.toNat + 8 ≤ 136 → 104 ≤ o.toNat → u1.readU64 (dData + o) = s4.readU64 (dData + o) := fun o ho hsep =>
        readU64_writeU64_outside_c s4 dData DexOff.totalCapital _ dData o (by omega) (by omega) (by omega)
      have hu1KeepM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → u1.readU64 (mData + o) = s4.readU64 (mData + o) := fun o ho =>
        readU64_writeU64_outside_c s4 dData DexOff.totalCapital _ mData o (by omega) (by omega) (by rcases hDMNat with h | h <;> omega)
      obtain ⟨sFin, hCr⟩ := creditMarketFromLoser_succeeds hd hm hDM (s := u1) (capDeb := capDeb)
        (by rw [hu1KeepM MktOff.insurance (by decide), hu1KeepD DexOff.totalInsurance (by decide) (by decide)]; exact hS4MI)
        (by rw [hu1KeepM MktOff.realizedPool (by decide), hu1KeepD DexOff.totalResidual (by decide) (by decide)]; exact hS4MR)
        (by rw [hu1KeepD DexOff.totalInsurance (by decide) (by decide)]; omega)
        (by rw [hu1KeepD DexOff.totalResidual (by decide) (by decide)]; omega)
      obtain ⟨hCrOut, _, _, hMI, hDI, hMR, hDR, _, _, _, _, _⟩ :=
        kernel_creditMarketFromLoser_spec dData mData capDeb u1 sFin hd hm hDM hCr
      have hFinMB : sFin.readU64 (mData + MktOff.buffer) = s4.readU64 (mData + MktOff.buffer) :=
        (readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.buffer) (w := 8) (by decide) (by decide)).2.1
          fun x hx => hCrOut x (hDisjCr_MBuf x hx)).trans (hu1KeepM MktOff.buffer (by decide))
      have hFinDB : sFin.readU64 (dData + DexOff.totalBuffer) = s4.readU64 (dData + DexOff.totalBuffer) :=
        (readU64_eq_of_memEqRange (hd.off_noWrap (off := DexOff.totalBuffer) (w := 8) (by decide) (by decide)).2.1
          fun x hx => hCrOut x (hDisjCr_DBuf x hx)).trans (hu1KeepD DexOff.totalBuffer (by decide) (by decide))
      refine ⟨sFin, (do_bind_ok_iff ..).mpr ⟨(), u1, (prog_subU64At_ok_iff ..).mpr ⟨hCapDebLeD, rfl⟩, hCr⟩, ?_, ?_, ?_⟩
      · rw [hu1KeepM MktOff.realizedPool (by decide)] at hMR
        rw [hu1KeepD DexOff.totalResidual (by decide) (by decide)] at hDR
        omega
      · rw [hu1KeepM MktOff.insurance (by decide)] at hMI
        rw [hu1KeepD DexOff.totalInsurance (by decide) (by decide)] at hDI
        omega
      · rw [hFinMB, hFinDB]; exact hS4MB
    · exact ⟨s4, by simp only [hPos, ↓reduceIte]; rfl, hS4MR, hS4MI, hS4MB⟩
  obtain ⟨sFin, hOk5, hFinMR, hFinMI, hFinMB⟩ := hStep5
  have hCall : Program.settleFirewallLoss dData mData fData lp posPnl loss true s = .ok (posPnl1, sfArg) sFin := by
    unfold Program.settleFirewallLoss
    refine ite_unit_bind_ok _ _ _ hOk1 (step_ld64 (ite_unit_bind_ok _ _ _ hOk2 (step_ld64 (ite_unit_bind_ok _ _ _ hOk3
      ((do_bind_ok_iff ..).mpr ⟨sfArg, s4, hWoff, ?_⟩)))))
    by_cases hPos : capDeb > 0
    · simp only [hPos, ↓reduceIte] at hOk5
      dsimp only [capDeb, lockDeb, legLock, rem2, freeDeb, rem1, freeCap, posPnl1, pnlBurned] at hPos hOk5 ⊢
      simp only [hPos, ↓reduceIte]
      rcases (bind_ok_iff ..).mp hOk5 with ⟨_, u1, hSub, hCr⟩
      exact step_ok hSub (step_ok hCr rfl)
    · simp only [hPos, ↓reduceIte, pure_ok_iff] at hOk5
      rcases hOk5 with ⟨_, hs⟩; subst hs
      dsimp only [capDeb, lockDeb, legLock, rem2, freeDeb, rem1, freeCap, posPnl1, pnlBurned] at hPos ⊢
      simp only [hPos, ↓reduceIte]; rfl
  obtain ⟨hOut, hSp, hDC', _, _, _, h5Eq, _, _, _, _, hCapDebLe, _, hCapLockEq, _, _, _, _⟩ :=
    kernel_settleFirewallLoss_spec dData mData fData lp posPnl loss posPnl1 sfArg true s sFin
      hd hm hf slotIdx hIdx rfl hDM hDF hMF hCall
  have hFinDW : sFin.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
    readU64_eq_of_memEqRange (hd.off_noWrap (off := DexOff.totalRewards) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hOut x fun hSF => by
        have := inSpan_add_bounds (by omega) hx
        rcases hSF with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
        · have := inSpan_add_bounds (by omega) h; omega
        · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases hDFNat with hd1 | hd1 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases hDFNat with hd1 | hd1 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases hDFNat with hd1 | hd1 <;> omega
        · have := inSpan_add_bounds (by omega) h; omega
        · have := inSpan_add_bounds (by omega) h; omega
        · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
        · rcases h with h | h | h
          · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
          · have := inSpan_add_bounds (by omega) h; omega
          · have := inSpan_add_bounds (by omega) h; rcases hDMNat with hd1 | hd1 <;> omega
  have hFinTP : sFin.readU64 (mData + MktOff.totalPosPnl) = s1.readU64 (mData + MktOff.totalPosPnl) := by
    have h45TP : sFin.readU64 (mData + MktOff.totalPosPnl) = s4.readU64 (mData + MktOff.totalPosPnl) := by
      by_cases hPos : capDeb > 0
      · simp only [hPos, ↓reduceIte] at hOk5
        rcases (do_bind_ok_iff ..).mp hOk5 with ⟨_, u1, hSub, hCr⟩
        rcases (prog_subU64At_ok_iff ..).mp hSub with ⟨_, rfl⟩
        obtain ⟨hCrOut, _⟩ := kernel_creditMarketFromLoser_spec dData mData capDeb _ sFin hd hm hDM hCr
        exact (readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
          fun x hx => hCrOut x (hDisjCr_MTP x hx)).trans
          (readU64_writeU64_outside_c s4 dData DexOff.totalCapital _ mData MktOff.totalPosPnl (by omega) (by omega) (by rcases hDMNat with hd1 | hd1 <;> omega))
      · simp only [hPos, ↓reduceIte, pure_ok_iff] at hOk5; rw [hOk5.2]
    have h34TP : s4.readU64 (mData + MktOff.totalPosPnl) = s3.readU64 (mData + MktOff.totalPosPnl) :=
      readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
        fun x hx => hWOut x (hDisjW_M192 x hx)
    exact h45TP.trans (h34TP.trans ((hS3M32 MktOff.totalPosPnl (by decide)).trans (hS2M MktOff.totalPosPnl (by decide))))
  have hFinLk : (sFin.readU64 (lp + LegOff.lockedMm)).toNat ≤ (sFin.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    have hInS3 : ∀ x, inSpan fData PflOff.size x → sFin.mem x = s3.mem x := fun x hxf => by
      have hxNoW : ¬ WriteOffShortfallFootprint dData mData true x := fun ⟨_, hw⟩ => by
        rcases hw with h | h | h | h
        · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · exact hDisjCr_F x hxf h
      have hx5 : sFin.mem x = s4.mem x := by
        by_cases hPos : capDeb > 0
        · simp only [hPos, ↓reduceIte] at hOk5
          rcases (do_bind_ok_iff ..).mp hOk5 with ⟨_, u1, hSub, hCr⟩
          rcases (prog_subU64At_ok_iff ..).mp hSub with ⟨_, rfl⟩
          obtain ⟨hCrOut, _⟩ := kernel_creditMarketFromLoser_spec dData mData capDeb _ sFin hd hm hDM hCr
          exact (hCrOut x (hDisjCr_F x hxf)).trans (mem_writeU64_outside_span _ _ x _ (hd.off_noWrap (by decide) (by decide)).2.1
            (fun hi => not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) hi)))
        · simp only [hPos, ↓reduceIte, pure_ok_iff] at hOk5; rw [hOk5.2]
      exact hx5.trans (hWOut x hxNoW)
    have hEqL : sFin.readU64 (lp + LegOff.lockedMm) = s3.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1
        fun x hx => hInS3 x (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx))
    have hEqTL : sFin.readU64 (fData + PflOff.totalLockedMm) = s3.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hf.off_noWrap (by decide) (by decide)).2.1
        fun x hx => hInS3 x (hf.inSpan_sub (by decide) hx)
    rw [hEqL, hEqTL, hS3LkN, hS3TLN]
    have hLkLeNat : legLock.toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
      rw [hLegLockEq]; exact hLkLe
    exact Nat.sub_le_sub_right hLkLeNat lockDeb.toNat
  have h5Cons : (sFin.readU64 (dData + DexOff.totalCapital)).toNat + (sFin.readU64 (dData + DexOff.totalInsurance)).toNat +
      (sFin.readU64 (dData + DexOff.totalResidual)).toNat + (sFin.readU64 (dData + DexOff.totalRewards)).toNat +
      (sFin.readU64 (dData + DexOff.totalBuffer)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat := by
    rw [hFinDW]; omega
  have hCapDebRel : (s.readU64 (dData + DexOff.totalCapital)).toNat - (sFin.readU64 (dData + DexOff.totalCapital)).toNat =
      ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
      ((sFin.readU64 (fData + PflOff.capital)).toNat + (sFin.readU64 (fData + PflOff.totalLockedMm)).toNat) ∧
      (sFin.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (sFin.readU64 (fData + PflOff.capital)).toNat + (sFin.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat :=
    ⟨by omega, by omega, by omega⟩
  have hTpRel : (sFin.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl1.toNat := by
    rw [hFinTP]; have hP1N : posPnl1.toNat = posPnl.toNat - pnlBurned.toNat := u64_sub_toNat_noWrap hBurnLe
    omega
  exact ⟨posPnl1, sfArg, sFin, hCall, hOut, hSp, h5Cons, hFinMR, hFinMI, hFinMB, hTpRel,
    hCapDebRel.1, hCapDebRel.2.1, hCapDebRel.2.2, hFinLk⟩

private theorem settleFirewallFootprint_sub_clear {dData mData fData slotIdx x : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8)
    (h : SettleFirewallFootprint dData mData fData (Program.legPtrAt fData slotIdx) true x) :
    ClearDexW dData x ∨ ClearMktW mData x ∨ ClearPflW fData slotIdx x := by
  have h8N : (8 : UInt64).toNat = 8 := rfl
  have h24N : (24 : UInt64).toNat = 24 := rfl
  have h40N : (40 : UInt64).toNat = 40 := rfl
  have h96N : (96 : UInt64).toNat = 96 := rfl
  have h176N : (176 : UInt64).toNat = 176 := rfl
  have h440N : (440 : UInt64).toNat = 440 := rfl
  have h88N : (88 : UInt64).toNat = 88 := rfl
  have hSubD : ∀ o : UInt64, 96 ≤ o.toNat → o.toNat + 8 ≤ 136 → inSpan (dData + o) 8 x → ClearDexW dData x := fun o ho1 ho2 hx => by
    unfold inSpan at hx; unfold ClearDexW inSpan
    rw [u64_add_toNat_noWrap (by have := hd.2; change dData.toNat + 136 < _ at this; omega)] at hx
    rw [u64_add_toNat_noWrap (by have := hd.2; change dData.toNat + 136 < _ at this; omega)]
    exact ⟨by omega, by omega⟩
  have hSubM176 : ∀ o : UInt64, 176 ≤ o.toNat → o.toNat + 8 ≤ 200 → inSpan (mData + o) 8 x → inSpan (mData + 176) 24 x := fun o ho1 ho2 hx => by
    unfold inSpan at hx ⊢
    rw [u64_add_toNat_noWrap (by have := hm.2; change mData.toNat + 464 < _ at this; omega)] at hx
    rw [u64_add_toNat_noWrap (by have := hm.2; change mData.toNat + 464 < _ at this; omega)]
    exact ⟨by omega, by omega⟩
  have hSubM440 : ∀ o : UInt64, 440 ≤ o.toNat → o.toNat + 8 ≤ 464 → inSpan (mData + o) 8 x → inSpan (mData + 440) 24 x := fun o ho1 ho2 hx => by
    unfold inSpan at hx ⊢
    rw [u64_add_toNat_noWrap (by have := hm.2; change mData.toNat + 464 < _ at this; omega)] at hx
    rw [u64_add_toNat_noWrap (by have := hm.2; change mData.toNat + 464 < _ at this; omega)]
    exact ⟨by omega, by omega⟩
  have hSubP88 : ∀ o : UInt64, 88 ≤ o.toNat → o.toNat + 8 ≤ 112 → inSpan (fData + o) 8 x → inSpan (fData + 88) 24 x := fun o ho1 ho2 hx => by
    unfold inSpan at hx ⊢
    rw [u64_add_toNat_noWrap (by have := hf.2; change fData.toNat + 976 < _ at this; omega)] at hx
    rw [u64_add_toNat_noWrap (by have := hf.2; change fData.toNat + 976 < _ at this; omega)]
    exact ⟨by omega, by omega⟩
  have hLpV := legPtrAt_spanValid hf hSlot
  rcases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
  · exact Or.inl (hSubD DexOff.totalInsurance (by decide) (by decide) h)
  · exact Or.inr (Or.inl (Or.inl (hSubM176 MktOff.insurance (by decide) (by decide) h)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hSubM440 MktOff.cumRepaid (by decide) (by decide) h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hSubP88 PflOff.capital (by decide) (by decide) h))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h))))
  · exact Or.inl (hSubD DexOff.totalCapital (by decide) (by decide) h)
  · exact Or.inl (hSubD DexOff.totalResidual (by decide) (by decide) h)
  · exact Or.inr (Or.inl (Or.inl (hSubM176 MktOff.realizedPool (by decide) (by decide) h)))
  · exact Or.inr (Or.inl (Or.inl (hSubM176 MktOff.totalPosPnl (by decide) (by decide) h)))
  · rcases h with h | h | h
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inl (hSubD DexOff.totalBuffer (by decide) (by decide) h)
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hSubM440 MktOff.cumBadDebtPaid (by decide) (by decide) h)))))))

private theorem legEffectiveQty_succeeds_c {mData lp : Ptr} {s : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAdlLe : (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat) :
    ∃ eff s', Program.legEffectiveQty mData lp s = .ok eff s' ∧
      eff.toNat ≤ (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
      s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold Program.legEffectiveQty
  by_cases hFlat : (s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0) = true
  · refine ⟨0, s, step_ld8 (step_ld64 (by simp only [hFlat, ↓reduceIte]; rfl)),
      Nat.zero_le _, by omega, Nat.le_refl _, fun _ _ => rfl⟩
  · have hFlatF : (s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0) = false :=
      Bool.eq_false_iff.mpr hFlat
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let adl := s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    have hLeRaw : rawB.toNat * adl.toNat / ADL_ONE.toNat ≤ rawB.toNat :=
      MathSpecs.floorMulDiv_le_left rawB.toNat adl.toNat ADL_ONE.toNat hAdlLe
    have hNoOv : rawB.toNat * adl.toNat / ADL_ONE.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLeRaw rawB.toNat_lt
    obtain ⟨eff, s', hMd, hEffN, hSp, hMem⟩ := Math.mulDiv64_succeeds rawB adl ADL_ONE s (by decide) hNoOv hSpLo
    have hSpB : s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hSp with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    exact ⟨eff, s', step_ld8 (step_ld64 (by simp only [hFlatF, Bool.false_eq_true, ↓reduceIte]; exact step_ld64 hMd)),
      by rw [hEffN]; exact hLeRaw, hSpB.1, hSpB.2,
      fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩

private theorem computeMarginWithFloor_succeeds_c
    (effRaw markP mmBps floor : UInt64) (s : SvmState)
    (hSpLo : 16 ≤ s.stackSp.toNat) (_hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNoOv1 : (effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hNoOv2 : (((effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat +
                BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64) :
    ∃ r s', Program.computeMarginWithFloor effRaw markP mmBps floor s = .ok r s' ∧
      r.toNat = specMarginWithFloor effRaw markP mmBps floor ∧
      s.stackSp.toNat - 16 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold Program.computeMarginWithFloor Program.computeMarginReq specMarginWithFloor
  by_cases hz : effRaw == 0
  · simp only [hz, ↓reduceIte, Pure.pure, SolanaM.pure]
    exact ⟨0, s, rfl, rfl, by omega, Nat.le_refl _, fun _ _ => rfl⟩
  · have hzF : (effRaw == 0) = false := Bool.eq_false_iff.mpr hz
    simp only [hzF, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n1, s1, hmd1, hn1, hsp1, hmem1⟩ := Math.mulDiv64Ceil_succeeds effRaw markP POS_SCALE s (by decide) hNoOv1 (by omega)
    have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hsp1 with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    obtain ⟨r0, s2, hmd2, hr0, hsp2, hmem2⟩ := Math.mulDiv64Ceil_succeeds n1 mmBps BPS_DEN s1 (by decide) (by rw [hn1]; exact hNoOv2) (by omega)
    have hSp2B : s.stackSp.toNat - 16 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hsp2 with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    refine ⟨if r0 < floor then floor else r0, s2, step_ok (step_ok hmd1 hmd2) rfl, ?_, hSp2B.1, hSp2B.2,
      fun x hx => (hmem2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))).trans (hmem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)))⟩
    by_cases hlt : r0 < floor
    · have hltN := UInt64.lt_iff_toNat_lt.mp hlt; simp only [hlt, ↓reduceIte]; rw [hr0, hn1] at hltN; omega
    · have hgeN : floor.toNat ≤ r0.toNat := Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
      simp only [hlt, ↓reduceIte]; rw [hr0, hn1] at hgeN ⊢; omega

private theorem syncLegMargins_rebalance_succeeds_c
    {fData lp newMm : UInt64} {s10 : SvmState}
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLpLo : fData.toNat + 144 ≤ lp.toNat) (hLpHi : lp.toNat + 104 ≤ fData.toNat + 976)
    (hLkLe : (s10.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s10.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLkOv : (s10.readU64 (fData + PflOff.capital)).toNat + (s10.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    let oldLock := s10.readU64 (lp + LegOff.lockedMm)
    ∃ sFin,
      (if oldLock > newMm then do
          let rel := oldLock - newMm
          storeU64 lp LegOff.lockedMm newMm
          Program.subU64At fData PflOff.totalLockedMm rel
          Program.addU64At fData PflOff.capital rel
       else if newMm > oldLock then do
          let need := newMm - oldLock
          let freeCap ← loadU64 fData PflOff.capital
          let topUp := if need < freeCap then need else freeCap
          if topUp > 0 then do
            storeU64 fData PflOff.capital (freeCap - topUp)
            Program.addU64At fData PflOff.totalLockedMm topUp
            storeU64 lp LegOff.lockedMm (oldLock + topUp)
       else pure ()) s10 = .ok () sFin ∧
      sFin.stackSp = s10.stackSp ∧
      (∀ x : UInt64, ¬ inSpan fData PflOff.size x → sFin.mem x = s10.mem x) ∧
      sFin.readU8 (lp + LegOff.side) = s10.readU8 (lp + LegOff.side) ∧
      sFin.readU64 (lp + LegOff.rawBasis) = s10.readU64 (lp + LegOff.rawBasis) ∧
      sFin.readU64 (lp + LegOff.posPnl) = s10.readU64 (lp + LegOff.posPnl) ∧
      sFin.readU64 (fData + PflOff.totalMm) = s10.readU64 (fData + PflOff.totalMm) ∧
      sFin.readU64 (fData + PflOff.totalIm) = s10.readU64 (fData + PflOff.totalIm) ∧
      sFin.readU64 (lp + LegOff.cachedMm) = s10.readU64 (lp + LegOff.cachedMm) ∧
      sFin.readU64 (lp + LegOff.cachedIm) = s10.readU64 (lp + LegOff.cachedIm) ∧
      (sFin.readU64 (lp + LegOff.lockedMm)).toNat ≤ (sFin.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (newMm = 0 → sFin.readU64 (lp + LegOff.lockedMm) = 0) ∧
      (sFin.readU64 (fData + PflOff.capital)).toNat + (sFin.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s10.readU64 (fData + PflOff.capital)).toNat + (s10.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      readPubkey sFin (lp + LegOff.market) = readPubkey s10 (lp + LegOff.market) := by
  intro oldLock
  have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have cTL : PflOff.totalLockedMm.toNat = 16 := rfl; have cPC : PflOff.capital.toNat = 88 := rfl
  have cTM : PflOff.totalMm.toNat = 96 := rfl; have cTI : PflOff.totalIm.toNat = 104 := rfl
  have cLS : LegOff.side.toNat = 1 := rfl; have cLM : LegOff.market.toNat = 16 := rfl
  have cLR : LegOff.rawBasis.toNat = 48 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
  have cCM : LegOff.cachedMm.toNat = 72 := rfl; have cCI : LegOff.cachedIm.toNat = 80 := rfl
  have cLL : LegOff.lockedMm.toNat = 96 := rfl
  have hMktNW : (lp + LegOff.market).toNat + 32 ≤ 2 ^ 64 := by
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.market) (by omega); omega
  let hWrOut64 := readU64_writeU64_outside_c
  let hWrOut8 := readU8_writeU64_outside_c
  have hOldLkLe : oldLock.toNat ≤ (s10.readU64 (fData + PflOff.totalLockedMm)).toNat := hLkLe
  by_cases hGt : oldLock > newMm
  · have hGtN : newMm.toNat < oldLock.toNat := UInt64.lt_iff_toNat_lt.mp hGt
    let rel := oldLock - newMm
    have hRelN : rel.toNat = oldLock.toNat - newMm.toNat := u64_sub_toNat_noWrap (by omega)
    let u1 := s10.writeU64 (lp + LegOff.lockedMm) newMm
    let u2 := u1.writeU64 (fData + PflOff.totalLockedMm) (u1.readU64 (fData + PflOff.totalLockedMm) - rel)
    let u3 := u2.writeU64 (fData + PflOff.capital) (u2.readU64 (fData + PflOff.capital) + rel)
    have hu1TL : u1.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) :=
      hWrOut64 s10 lp LegOff.lockedMm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)
    have hu2Cap : u2.readU64 (fData + PflOff.capital) = s10.readU64 (fData + PflOff.capital) :=
      (hWrOut64 u1 fData PflOff.totalLockedMm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
      (hWrOut64 s10 lp LegOff.lockedMm _ fData PflOff.capital (by omega) (by omega) (by omega))
    have hu3Lk : u3.readU64 (lp + LegOff.lockedMm) = newMm :=
      (hWrOut64 u2 fData PflOff.capital _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
      ((hWrOut64 u1 fData PflOff.totalLockedMm _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
        (SvmState.readU64_writeU64_same s10 _ _))
    have hu3TL : u3.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) - rel :=
      (hWrOut64 u2 fData PflOff.capital _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
        ((SvmState.readU64_writeU64_same u1 _ _).trans (by rw [hu1TL]))
    have hu3Cap : u3.readU64 (fData + PflOff.capital) = s10.readU64 (fData + PflOff.capital) + rel :=
      (SvmState.readU64_writeU64_same u2 _ _).trans (by rw [hu2Cap])
    have hU3Keep64 : ∀ (b o : UInt64), b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
        (b.toNat + o.toNat + 8 ≤ fData.toNat + 16 ∨ (fData.toNat + 24 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ fData.toNat + 88) ∨
         (fData.toNat + 96 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ lp.toNat + 96) ∨ lp.toNat + 104 ≤ b.toNat + o.toNat) →
        u3.readU64 (b + o) = s10.readU64 (b + o) := fun b o hnw hsep =>
      (hWrOut64 u2 fData PflOff.capital _ b o (by omega) hnw (by omega)).trans
      ((hWrOut64 u1 fData PflOff.totalLockedMm _ b o (by omega) hnw (by omega)).trans
        (hWrOut64 s10 lp LegOff.lockedMm _ b o (by omega) hnw (by omega)))
    refine ⟨u3, ?_, rfl, ?_, ?_, hU3Keep64 lp LegOff.rawBasis (by omega) (by omega),
      hU3Keep64 lp LegOff.posPnl (by omega) (by omega),
      hU3Keep64 fData PflOff.totalMm (by omega) (by omega), hU3Keep64 fData PflOff.totalIm (by omega) (by omega),
      hU3Keep64 lp LegOff.cachedMm (by omega) (by omega), hU3Keep64 lp LegOff.cachedIm (by omega) (by omega), ?_, ?_, ?_, ?_⟩
    · simp only [hGt, ↓reduceIte]
      have hRelN : (oldLock - newMm).toNat = oldLock.toNat - newMm.toNat := u64_sub_toNat_noWrap (by omega)
      exact step_st64 (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hu1TL]; omega, rfl⟩)
        ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu2Cap]; omega, rfl⟩))
    · intro x hnf
      have hW : ∀ (st : SvmState) (b o v : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
          (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v h1 h2 => by
        have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
        exact mem_writeU64_outside_span st _ x v (by omega) fun hin =>
          hnf ⟨by have := hin.1; rw [hbo] at this; omega, by have := hin.2; rw [hbo, h8] at this; omega⟩
      exact (hW u2 fData PflOff.capital _ (Nat.le_refl _) (by omega)).trans
        ((hW u1 fData PflOff.totalLockedMm _ (Nat.le_refl _) (by omega)).trans (hW s10 lp LegOff.lockedMm _ (by omega) (by omega)))
    · exact (hWrOut8 u2 fData PflOff.capital _ lp LegOff.side (by omega) (by omega) (by omega)).trans
        ((hWrOut8 u1 fData PflOff.totalLockedMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
        (hWrOut8 s10 lp LegOff.lockedMm _ lp LegOff.side (by omega) (by omega) (by omega)))
    · rw [hu3Lk, hu3TL, u64_sub_toNat_noWrap (by omega)]; omega
    · intro hz; rw [hu3Lk, hz]
    · have hRelN : rel.toNat = oldLock.toNat - newMm.toNat := u64_sub_toNat_noWrap (by omega)
      rw [hu3Cap, hu3TL,
        u64_add_toNat_noWrap (a := s10.readU64 (fData + PflOff.capital)) (b := rel) (by omega),
        u64_sub_toNat_noWrap (a := s10.readU64 (fData + PflOff.totalLockedMm)) (b := rel) (by omega)]; omega
    · exact readPubkey_eq_of_memEqRange hMktNW fun x hx => by
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hxb := u64_add_toNat_noWrap (a := lp) (b := LegOff.market) (by omega)
        have hx1 := hx.1; have hx2 := hx.2; rw [hxb, cLM] at hx1 hx2; rw [h32] at hx2
        have hW : ∀ (st : SvmState) (b o v : UInt64), b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
            (b.toNat + o.toNat + 8 ≤ lp.toNat + 16 ∨ lp.toNat + 48 ≤ b.toNat + o.toNat) →
            (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v hnw hsep => by
          have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
          exact mem_writeU64_outside_span st _ x v (by omega) fun hin => by
            have hi1 : b.toNat + o.toNat ≤ x.toNat := by rw [← hbo]; exact hin.1
            have hi2 : x.toNat < b.toNat + o.toNat + 8 := by rw [← hbo, ← h8]; exact hin.2
            rcases hsep with h | h <;> omega
        exact (hW u2 fData PflOff.capital _ (by omega) (by omega)).trans
          ((hW u1 fData PflOff.totalLockedMm _ (by omega) (by omega)).trans (hW s10 lp LegOff.lockedMm _ (by omega) (by omega)))
  · by_cases hLt : newMm > oldLock
    · have hLtN : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
      let need := newMm - oldLock
      let freeCap := s10.readU64 (fData + PflOff.capital)
      let topUp := if need < freeCap then need else freeCap
      by_cases hTuPos : topUp > 0
      · have hTuLeCap : topUp.toNat ≤ (s10.readU64 (fData + PflOff.capital)).toNat := by
          dsimp only [topUp, freeCap]; split
          · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
          · exact Nat.le_refl _
        let u1 := s10.writeU64 (fData + PflOff.capital) (freeCap - topUp)
        let u2 := u1.writeU64 (fData + PflOff.totalLockedMm) (u1.readU64 (fData + PflOff.totalLockedMm) + topUp)
        let u3 := u2.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)
        have hu1TL : u1.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) :=
          hWrOut64 s10 fData PflOff.capital _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)
        have hu3Cap : u3.readU64 (fData + PflOff.capital) = s10.readU64 (fData + PflOff.capital) - topUp :=
          (hWrOut64 u2 lp LegOff.lockedMm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
          ((hWrOut64 u1 fData PflOff.totalLockedMm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
            (SvmState.readU64_writeU64_same s10 _ _))
        have hu3TL : u3.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) + topUp :=
          (hWrOut64 u2 lp LegOff.lockedMm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
            ((SvmState.readU64_writeU64_same u1 _ _).trans (by rw [hu1TL]))
        have hu3Lk : u3.readU64 (lp + LegOff.lockedMm) = oldLock + topUp := SvmState.readU64_writeU64_same u2 _ _
        have hU3Keep64 : ∀ (b o : UInt64), b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
            (b.toNat + o.toNat + 8 ≤ fData.toNat + 16 ∨ (fData.toNat + 24 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ fData.toNat + 88) ∨
             (fData.toNat + 96 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ lp.toNat + 96) ∨ lp.toNat + 104 ≤ b.toNat + o.toNat) →
            u3.readU64 (b + o) = s10.readU64 (b + o) := fun b o hnw hsep =>
          (hWrOut64 u2 lp LegOff.lockedMm _ b o (by omega) hnw (by omega)).trans
          ((hWrOut64 u1 fData PflOff.totalLockedMm _ b o (by omega) hnw (by omega)).trans
            (hWrOut64 s10 fData PflOff.capital _ b o (by omega) hnw (by omega)))
        refine ⟨u3, ?_, rfl, ?_, ?_, hU3Keep64 lp LegOff.rawBasis (by omega) (by omega),
          hU3Keep64 lp LegOff.posPnl (by omega) (by omega),
          hU3Keep64 fData PflOff.totalMm (by omega) (by omega), hU3Keep64 fData PflOff.totalIm (by omega) (by omega),
          hU3Keep64 lp LegOff.cachedMm (by omega) (by omega), hU3Keep64 lp LegOff.cachedIm (by omega) (by omega), ?_, ?_, ?_, ?_⟩
        · simp only [hGt, hLt, ↓reduceIte]
          have hTuLeCap' : (if newMm - oldLock < s10.readU64 (fData + PflOff.capital) then newMm - oldLock else s10.readU64 (fData + PflOff.capital)).toNat ≤ (s10.readU64 (fData + PflOff.capital)).toNat := hTuLeCap
          exact step_ld64 (by dsimp only [topUp, need, freeCap] at hTuPos; simp only [hTuPos, ↓reduceIte]; exact step_st64 (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu1TL]; omega, rfl⟩) ((storeU64_ok_iff ..).mpr rfl)))
        · intro x hnf
          have hW : ∀ (st : SvmState) (b o v : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
              (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v h1 h2 => by
            have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
            exact mem_writeU64_outside_span st _ x v (by omega) fun hin =>
              hnf ⟨by have := hin.1; rw [hbo] at this; omega, by have := hin.2; rw [hbo, h8] at this; omega⟩
          exact (hW u2 lp LegOff.lockedMm _ (by omega) (by omega)).trans
            ((hW u1 fData PflOff.totalLockedMm _ (Nat.le_refl _) (by omega)).trans (hW s10 fData PflOff.capital _ (Nat.le_refl _) (by omega)))
        · exact (hWrOut8 u2 lp LegOff.lockedMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
            ((hWrOut8 u1 fData PflOff.totalLockedMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
            (hWrOut8 s10 fData PflOff.capital _ lp LegOff.side (by omega) (by omega) (by omega)))
        · rw [hu3Lk, hu3TL, u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]; omega
        · intro hz; subst hz; exfalso; have := UInt64.lt_iff_toNat_lt.mp hLt; have h0 : (0 : UInt64).toNat = 0 := rfl; omega
        · rw [hu3Cap, hu3TL, u64_sub_toNat_noWrap hTuLeCap, u64_add_toNat_noWrap (by omega)]; omega
        · exact readPubkey_eq_of_memEqRange hMktNW fun x hx => by
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hxb := u64_add_toNat_noWrap (a := lp) (b := LegOff.market) (by omega)
            have hx1 := hx.1; have hx2 := hx.2; rw [hxb, cLM] at hx1 hx2; rw [h32] at hx2
            have hW : ∀ (st : SvmState) (b o v : UInt64), b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
                (b.toNat + o.toNat + 8 ≤ lp.toNat + 16 ∨ lp.toNat + 48 ≤ b.toNat + o.toNat) →
                (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v hnw hsep => by
              have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
              exact mem_writeU64_outside_span st _ x v (by omega) fun hin => by
                have hi1 : b.toNat + o.toNat ≤ x.toNat := by rw [← hbo]; exact hin.1
                have hi2 : x.toNat < b.toNat + o.toNat + 8 := by rw [← hbo, ← h8]; exact hin.2
                rcases hsep with h | h <;> omega
            exact (hW u2 lp LegOff.lockedMm _ (by omega) (by omega)).trans
              ((hW u1 fData PflOff.totalLockedMm _ (by omega) (by omega)).trans (hW s10 fData PflOff.capital _ (by omega) (by omega)))
      · refine ⟨s10, by simp only [hGt, hLt, ↓reduceIte]; exact step_ld64 (by dsimp only [topUp, need, freeCap] at hTuPos; simp only [hTuPos, ↓reduceIte]; rfl),
          rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLkLe,
          fun hz => by subst hz; exfalso; have := UInt64.lt_iff_toNat_lt.mp hLt; have h0 : (0 : UInt64).toNat = 0 := rfl; omega, rfl, rfl⟩
    · have hEqZ : newMm = 0 → oldLock = 0 := fun hz => by
        subst hz
        have h1 : ¬ (0 : UInt64).toNat < oldLock.toNat := fun h => hGt (UInt64.lt_iff_toNat_lt.mpr h)
        exact UInt64.toNat_inj.mp (by have : (0 : UInt64).toNat = 0 := rfl; omega)
      refine ⟨s10, by simp only [hGt, hLt, ↓reduceIte]; rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLkLe, hEqZ, rfl, rfl⟩

private theorem syncLegMargins_succeeds_c {mData fData slotIdx curSlot rawMax : UInt64} {s : SvmState}
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSlot : slotIdx.toNat < 8)
    (hRawLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ≤ rawMax.toNat)
    (hAdlLe : (s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hNotOv : (rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmOv  : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                (s.readU64 (mData + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hImOv  : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                (s.readU64 (mData + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hBaseMmOv : let lp := Program.legPtrAt fData slotIdx
                 let totMm := s.readU64 (fData + PflOff.totalMm)
                 let oldMm := s.readU64 (lp + LegOff.cachedMm)
                 let baseMm := if totMm ≥ oldMm then (totMm - oldMm).toNat else 0
                 baseMm + specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.mmBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hBaseImOv : let lp := Program.legPtrAt fData slotIdx
                 let totIm := s.readU64 (fData + PflOff.totalIm)
                 let oldIm := s.readU64 (lp + LegOff.cachedIm)
                 let baseIm := if totIm ≥ oldIm then (totIm - oldIm).toNat else 0
                 baseIm + specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.imBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLockOv : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    let lp := Program.legPtrAt fData slotIdx
    let baseMm0 := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm)
                   then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
    let baseIm0 := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm)
                   then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
    ∃ s', Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s' ∧
      s.stackSp.toNat - 40 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan fData PflOff.size x → s'.mem x = s.mem x) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) ∧
      (if s'.readU64 (fData + PflOff.totalMm) ≥ s'.readU64 (lp + LegOff.cachedMm)
       then (s'.readU64 (fData + PflOff.totalMm) - s'.readU64 (lp + LegOff.cachedMm)).toNat else 0) = baseMm0 ∧
      (if s'.readU64 (fData + PflOff.totalIm) ≥ s'.readU64 (lp + LegOff.cachedIm)
       then (s'.readU64 (fData + PflOff.totalIm) - s'.readU64 (lp + LegOff.cachedIm)).toNat else 0) = baseIm0 ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      ((s.readU8 (lp + LegOff.side) = SIDE_FLAT ∨ s.readU64 (lp + LegOff.rawBasis) = 0) → s'.readU64 (lp + LegOff.lockedMm) = 0) ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) := by
  intro lp baseMm0 baseIm0
  have hMSz : MktOff.size.toNat = 464 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq_c fData slotIdx hFNW hSlot
  have cTL : PflOff.totalLockedMm.toNat = 16 := rfl; have cPC : PflOff.capital.toNat = 88 := rfl
  have cTM : PflOff.totalMm.toNat = 96 := rfl; have cTI : PflOff.totalIm.toNat = 104 := rfl
  have cLS : LegOff.side.toNat = 1 := rfl; have cLB : LegOff.bankruptMark.toNat = 2 := rfl; have cLP : LegOff.postOracle.toNat = 3 := rfl
  have cLM : LegOff.market.toNat = 16 := rfl
  have cLR : LegOff.rawBasis.toNat = 48 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
  have cCM : LegOff.cachedMm.toNat = 72 := rfl; have cCI : LegOff.cachedIm.toNat = 80 := rfl
  have cRS : LegOff.lastRefreshSlot.toNat = 88 := rfl; have cLL : LegOff.lockedMm.toNat = 96 := rfl
  let markP := s.readU64 (mData + MktOff.markPrice)
  let minMm := s.readU64 (mData + MktOff.minMm)
  let mmBps := s.readU64 (mData + MktOff.mmBps)
  let imBps := s.readU64 (mData + MktOff.imBps)
  obtain ⟨eff, s1, hEffOk, hEffLeRaw, hSp1Lo, hSp1Hi, hMem1⟩ := legEffectiveQty_succeeds_c (by omega) hSpHi hAdlLe
  have hEffLeMax : eff.toNat ≤ rawMax.toNat := Nat.le_trans hEffLeRaw hRawLe
  have hNotMono : (eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
                  (rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat :=
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right markP.toNat hEffLeMax; omega)
  have hMmMono : (((eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ≤
                 (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat :=
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right mmBps.toNat hNotMono; omega)
  have hImMono : (((eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ≤
                 (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat :=
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right imBps.toNat hNotMono; omega)
  obtain ⟨newMm0, s2, hMmOk, hMmNat, hSp2Lo, hSp2Hi, hMem2⟩ :=
    computeMarginWithFloor_succeeds_c eff markP mmBps minMm s1 (by omega) (by omega)
      (Nat.lt_of_le_of_lt hNotMono hNotOv) (Nat.lt_of_le_of_lt hMmMono hMmOv)
  obtain ⟨newIm0, s3, hImOk, hImNat, hSp3Lo, hSp3Hi, hMem3⟩ :=
    computeMarginWithFloor_succeeds_c eff markP imBps minMm s2 (by omega) (by omega)
      (Nat.lt_of_le_of_lt hNotMono hNotOv) (Nat.lt_of_le_of_lt hImMono hImOv)
  have hMem3All : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s3.mem x = s.mem x := fun x hx =>
    (hMem3 x (by omega)).trans ((hMem2 x (by omega)).trans (hMem1 x hx))
  have hMem2All : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s.mem x := fun x hx =>
    (hMem2 x (by omega)).trans (hMem1 x hx)
  have hRdHi : ∀ (st : SvmState) (b o : UInt64), (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s.mem x) →
      STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ 2 ^ 64 → st.readU64 (b + o) = s.readU64 (b + o) :=
    fun _ b o hEq hb hnw => readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  let side := s.readU8 (lp + LegOff.side); let rawB := s.readU64 (lp + LegOff.rawBasis)
  let isActivePos := side != SIDE_FLAT && rawB > 0
  let newMm := if isActivePos && newMm0 < minMm then minMm else newMm0
  let newIm := if isActivePos && newIm0 < minMm then minMm else newIm0
  have hNewMmLe : newMm.toNat ≤ specMarginUpper rawMax markP mmBps minMm := by
    have h0 : newMm0.toNat ≤ specMarginUpper rawMax markP mmBps minMm := by
      rw [hMmNat]; unfold specMarginWithFloor specMarginUpper; split
      · exact Nat.zero_le _
      · exact Nat.max_le.mpr ⟨Nat.le_trans hMmMono (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    dsimp only [newMm]; split
    · unfold specMarginUpper; exact Nat.le_max_right _ _
    · exact h0
  have hNewImLe : newIm.toNat ≤ specMarginUpper rawMax markP imBps minMm := by
    have h0 : newIm0.toNat ≤ specMarginUpper rawMax markP imBps minMm := by
      rw [hImNat]; unfold specMarginWithFloor specMarginUpper; split
      · exact Nat.zero_le _
      · exact Nat.max_le.mpr ⟨Nat.le_trans hImMono (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    dsimp only [newIm]; split
    · unfold specMarginUpper; exact Nat.le_max_right _ _
    · exact h0
  let totMm := s.readU64 (fData + PflOff.totalMm); let oldMm := s.readU64 (lp + LegOff.cachedMm)
  let totIm := s.readU64 (fData + PflOff.totalIm); let oldIm := s.readU64 (lp + LegOff.cachedIm)
  let baseMm := if totMm >= oldMm then totMm - oldMm else 0
  let baseIm := if totIm >= oldIm then totIm - oldIm else 0
  have hBMmEq : baseMm.toNat = baseMm0 := by dsimp only [baseMm, baseMm0, totMm, oldMm]; split <;> rfl
  have hBImEq : baseIm.toNat = baseIm0 := by dsimp only [baseIm, baseIm0, totIm, oldIm]; split <;> rfl
  have hAddMmOv : baseMm.toNat + newMm.toNat < 2 ^ 64 := by have : baseMm0 + specMarginUpper rawMax markP mmBps minMm < 2 ^ 64 := hBaseMmOv; omega
  have hAddImOv : baseIm.toNat + newIm.toNat < 2 ^ 64 := by have : baseIm0 + specMarginUpper rawMax markP imBps minMm < 2 ^ 64 := hBaseImOv; omega
  let hWrOut64 := readU64_writeU64_outside_c
  let hWr8Out64 := readU64_writeU8_outside_c
  let hWrOut8 := readU8_writeU64_outside_c
  let hWr8Out8 := readU8_writeU8_outside_c
  let s4  := s3.writeU64 (fData + PflOff.totalMm) (baseMm + newMm)
  let s5  := s4.writeU64 (fData + PflOff.totalIm) (baseIm + newIm)
  let s6  := s5.writeU64 (lp + LegOff.cachedMm) newMm
  let s7  := s6.writeU64 (lp + LegOff.cachedIm) newIm
  let s8  := s7.writeU64 (lp + LegOff.lastRefreshSlot) curSlot
  let s9  := s8.writeU8  (lp + LegOff.bankruptMark) 0
  let postOrac : UInt8 := if s9.readU64 (mData + MktOff.lastOracleSlot) == curSlot then 1 else 0
  let s10 := s9.writeU8  (lp + LegOff.postOracle) postOrac
  have hS10Out : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan fData PflOff.size x → s10.mem x = s.mem x := fun x hx hnf => by
    have hNe8 : ∀ (b o : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat < fData.toNat + 976 → x ≠ b + o := fun b o h1 h2 heq => by
      apply hnf; have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
      have hxn := congrArg UInt64.toNat heq; exact ⟨by omega, by omega⟩
    have hW64 : ∀ (st : SvmState) (b o v : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
        (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v h1 h2 => by
      have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
      exact mem_writeU64_outside_span st _ x v (by omega) fun hin =>
        hnf ⟨by have := hin.1; rw [hbo] at this; omega, by have := hin.2; rw [hbo, h8] at this; omega⟩
    exact (mem_writeU8_ne s9 _ x _ (hNe8 lp LegOff.postOracle (by omega) (by omega))).trans
      ((mem_writeU8_ne s8 _ x _ (hNe8 lp LegOff.bankruptMark (by omega) (by omega))).trans
      ((hW64 s7 lp LegOff.lastRefreshSlot _ (by omega) (by omega)).trans
      ((hW64 s6 lp LegOff.cachedIm _ (by omega) (by omega)).trans
      ((hW64 s5 lp LegOff.cachedMm _ (by omega) (by omega)).trans
      ((hW64 s4 fData PflOff.totalIm _ (Nat.le_refl _) (by omega)).trans
      ((hW64 s3 fData PflOff.totalMm _ (Nat.le_refl _) (by omega)).trans (hMem3All x hx)))))))
  have h10Keep64 : ∀ (b o : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
      (b.toNat + o.toNat + 8 ≤ fData.toNat + 96 ∨
       (fData.toNat + 112 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ lp.toNat + 2) ∨
       (lp.toNat + 4 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ lp.toNat + 72) ∨
       (lp.toNat + 96 ≤ b.toNat + o.toNat)) → s10.readU64 (b + o) = s.readU64 (b + o) := fun b o hlo hhi hsep =>
    (hWr8Out64 s9 lp LegOff.postOracle _ b o (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ b o (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ b o (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ b o (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ b o (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s4 fData PflOff.totalIm _ b o (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s3 fData PflOff.totalMm _ b o (by omega) (by omega) (by omega)).trans
      (hRdHi s3 b o hMem3All (by omega) (by omega))))))))
  have h10Side : s10.readU8 (lp + LegOff.side) = side :=
    (hWr8Out8 s9 lp LegOff.postOracle _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWr8Out8 s8 lp LegOff.bankruptMark _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s7 lp LegOff.lastRefreshSlot _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s6 lp LegOff.cachedIm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s5 lp LegOff.cachedMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s4 fData PflOff.totalIm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s3 fData PflOff.totalMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
      (hMem3All (lp + LegOff.side) (by rw [u64_add_toNat_noWrap (by omega)]; omega))))))))
  have h10TotMm : s10.readU64 (fData + PflOff.totalMm) = baseMm + newMm :=
    (hWr8Out64 s9 lp LegOff.postOracle _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s4 fData PflOff.totalIm _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same s3 _ _))))))
  have h10TotIm : s10.readU64 (fData + PflOff.totalIm) = baseIm + newIm :=
    (hWr8Out64 s9 lp LegOff.postOracle _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same s4 _ _)))))
  have h10CM : s10.readU64 (lp + LegOff.cachedMm) = newMm :=
    (hWr8Out64 s9 lp LegOff.postOracle _ lp LegOff.cachedMm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ lp LegOff.cachedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ lp LegOff.cachedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ lp LegOff.cachedMm (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same s5 _ _))))
  have h10CI : s10.readU64 (lp + LegOff.cachedIm) = newIm :=
    (hWr8Out64 s9 lp LegOff.postOracle _ lp LegOff.cachedIm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ lp LegOff.cachedIm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ lp LegOff.cachedIm (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same s6 _ _)))
  have h10RawB := h10Keep64 lp LegOff.rawBasis (by omega) (by omega) (by omega)
  have h10Pnl := h10Keep64 lp LegOff.posPnl (by omega) (by omega) (by omega)
  have h10Lk := h10Keep64 lp LegOff.lockedMm (by omega) (by omega) (by omega)
  have h10TL := h10Keep64 fData PflOff.totalLockedMm (Nat.le_refl _) (by omega) (by omega)
  have h10Cap := h10Keep64 fData PflOff.capital (Nat.le_refl _) (by omega) (by omega)
  obtain ⟨sFin, hRebOk, hFinSp, hFinOut10, hFinSide10, hFinRawB10, hFinPnl10, hFinTotMm10, hFinTotIm10, hFinCM10, hFinCI10, hFinLkLe, hFinLkZ, hFinCapLk10, hFinMkt10⟩ :=
    syncLegMargins_rebalance_succeeds_c (fData := fData) (lp := lp) (newMm := newMm) (s10 := s10)
      hFNW (by omega) (by omega) (by rw [h10Lk, h10TL]; exact hLockLe) (by rw [h10Cap, h10TL]; exact hCapLockOv)
  have hS10Mkt : readPubkey s10 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) := by
    have hMktNW : (lp + LegOff.market).toNat + 32 ≤ 2 ^ 64 := by
      have := u64_add_toNat_noWrap (a := lp) (b := LegOff.market) (by omega); omega
    refine readPubkey_eq_of_memEqRange hMktNW fun x hx => ?_
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hxb := u64_add_toNat_noWrap (a := lp) (b := LegOff.market) (by omega)
    have hx1 := hx.1; have hx2 := hx.2; rw [hxb, cLM] at hx1 hx2; rw [h32] at hx2
    have hW64 : ∀ (st : SvmState) (b o v : UInt64), b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
        (b.toNat + o.toNat + 8 ≤ lp.toNat + 16 ∨ lp.toNat + 48 ≤ b.toNat + o.toNat) →
        (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v hnw hsep => by
      have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
      exact mem_writeU64_outside_span st _ x v (by omega) fun hin => by
        have hi1 : b.toNat + o.toNat ≤ x.toNat := by rw [← hbo]; exact hin.1
        have hi2 : x.toNat < b.toNat + o.toNat + 8 := by rw [← hbo, ← h8]; exact hin.2
        rcases hsep with h | h <;> omega
    have hW8 : ∀ (st : SvmState) (b o : UInt64) (v : UInt8), b.toNat + o.toNat < 2 ^ 64 →
        (b.toNat + o.toNat < lp.toNat + 16 ∨ lp.toNat + 48 ≤ b.toNat + o.toNat) →
        (st.writeU8 (b + o) v).mem x = st.mem x := fun st b o v hnw hsep => by
      have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
      exact mem_writeU8_ne st _ x v fun heq => by
        have hxn := congrArg UInt64.toNat heq; rw [hbo] at hxn; rcases hsep with h | h <;> omega
    exact (hW8 s9 lp LegOff.postOracle _ (by omega) (by omega)).trans
      ((hW8 s8 lp LegOff.bankruptMark _ (by omega) (by omega)).trans
      ((hW64 s7 lp LegOff.lastRefreshSlot _ (by omega) (by omega)).trans
      ((hW64 s6 lp LegOff.cachedIm _ (by omega) (by omega)).trans
      ((hW64 s5 lp LegOff.cachedMm _ (by omega) (by omega)).trans
      ((hW64 s4 fData PflOff.totalIm _ (by omega) (by omega)).trans
      ((hW64 s3 fData PflOff.totalMm _ (by omega) (by omega)).trans (hMem3All x (by omega))))))))
  refine ⟨sFin, ?_, by change s.stackSp.toNat - 40 ≤ sFin.stackSp.toNat; rw [hFinSp]; change _ ≤ s3.stackSp.toNat; omega,
    by rw [hFinSp]; change s3.stackSp.toNat ≤ _; omega,
    fun x hx hnf => (hFinOut10 x hnf).trans (hS10Out x hx hnf),
    hFinSide10.trans h10Side, hFinRawB10.trans h10RawB, hFinPnl10.trans h10Pnl, ?_, ?_, hFinLkLe, ?_, by rw [hFinCapLk10, h10Cap, h10TL],
    hFinMkt10.trans hS10Mkt⟩
  · unfold Program.syncLegMargins
    refine step_ld64 (step_ld64 (step_ld8 (step_ld64 (step_ok hEffOk (step_ld64 (step_ld64 (step_ld64 ?_)))))))
    rw [hRdHi s1 mData MktOff.markPrice hMem1 hMHi (by have : MktOff.markPrice.toNat + 8 ≤ 464 := (by decide); omega),
        hRdHi s1 mData MktOff.minMm hMem1 hMHi (by have : MktOff.minMm.toNat + 8 ≤ 464 := (by decide); omega),
        hRdHi s1 mData MktOff.mmBps hMem1 hMHi (by have : MktOff.mmBps.toNat + 8 ≤ 464 := (by decide); omega)]
    refine step_ok hMmOk (step_ld64 ?_)
    rw [hRdHi s2 mData MktOff.imBps hMem2All hMHi (by have : MktOff.imBps.toNat + 8 ≤ 464 := (by decide); omega)]
    refine step_ok hImOk (step_ld64 (step_ld64 ?_))
    rw [hRdHi s3 fData PflOff.totalMm hMem3All hFHi (by omega),
        hRdHi s3 fData PflOff.totalIm hMem3All hFHi (by omega)]
    refine step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hAddMmOv, rfl, u64_add_toNat_noWrap hAddMmOv, rfl⟩)
      (step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hAddImOv, rfl, u64_add_toNat_noWrap hAddImOv, rfl⟩)
      (step_st64 (step_st64 (step_st64 (step_st64 (step_st64 (step_st8 (step_ld64 (step_st8 (step_ld64 hRebOk))))))))))
  · rw [hFinTotMm10, h10TotMm, hFinCM10, h10CM]
    have hGe : baseMm + newMm ≥ newMm := UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hAddMmOv]; omega)
    simp only [hGe, ↓reduceIte]
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hGe), u64_add_toNat_noWrap hAddMmOv]; omega
  · rw [hFinTotIm10, h10TotIm, hFinCI10, h10CI]
    have hGe : baseIm + newIm ≥ newIm := UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hAddImOv]; omega)
    simp only [hGe, ↓reduceIte]
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hGe), u64_add_toNat_noWrap hAddImOv]; omega
  · intro hInact
    have hActF : isActivePos = false := by
      cases hInact with
      | inl hs => simp only [isActivePos, side, hs, show (SIDE_FLAT != SIDE_FLAT) = false from rfl, Bool.false_and]
      | inr hr => simp only [isActivePos, rawB, hr, show decide ((0 : UInt64) > 0) = false from rfl, Bool.and_false]
    have hEff0 : eff = 0 := by
      unfold Program.legEffectiveQty at hEffOk
      have hEffOk := bind_loadU64_ok (bind_loadU8_ok hEffOk)
      cases hInact with
      | inl hs => change s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT at hs
                  rw [hs] at hEffOk; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, pure_ok_iff] at hEffOk; exact hEffOk.1
      | inr hr => change s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0 at hr
                  rw [hr] at hEffOk; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, pure_ok_iff] at hEffOk; exact hEffOk.1
    have hNewMm0 : newMm0 = 0 := by
      unfold Program.computeMarginWithFloor at hMmOk
      simp only [hEff0, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hMmOk; exact hMmOk.1
    have hNM0 : newMm = 0 := by simp [newMm, hActF, hNewMm0]
    exact hFinLkZ hNM0

private theorem settleAndRefreshLeg_windDown_general_succeeds
    {dData mData fData slotIdx curSlot rawMax : UInt64} {s : SvmState}
    (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDHi : STACK_MEM_HI.toNat ≤ dData.toNat) (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSlot : slotIdx.toNat < 8)
    (hWD : s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)
    (hSideNe : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hRawLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ≤ rawMax.toNat)
    (hAdlLe : (s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hPnlLeT : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hBGe : (s.readU64 (mData + MktOff.buffer)).toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hRewGe : (s.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s.readU64 (dData + DexOff.totalRewards)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64)
    (hCapLeD : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hNotOv : (rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmOv  : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                (s.readU64 (mData + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hImOv  : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                (s.readU64 (mData + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hBaseMmOv : let lp := Program.legPtrAt fData slotIdx
                 let baseMm := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm)
                               then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
                 baseMm + specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.mmBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hBaseImOv : let lp := Program.legPtrAt fData slotIdx
                 let baseIm := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm)
                               then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
                 baseIm + specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.imBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64) :
    let lp := Program.legPtrAt fData slotIdx
    let posPnl := s.readU64 (lp + LegOff.posPnl)
    let baseMm0 := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm)
                   then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
    let baseIm0 := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm)
                   then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
    ∃ sf s', Program.settleAndRefreshLeg dData mData fData slotIdx curSlot true s = .ok sf s' ∧
      s.stackSp.toNat - 48 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → s'.mem x = s.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat +
        (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
        (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (s'.readU64 (mData + MktOff.buffer)).toNat ≤ (s'.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s'.readU64 (dData + DexOff.totalRewards)).toNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (lp + LegOff.posPnl)).toNat ∧
      ((s.readU64 (dData + DexOff.totalCapital)).toNat - (s'.readU64 (dData + DexOff.totalCapital)).toNat =
        ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side)) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      (if s'.readU64 (fData + PflOff.totalMm) ≥ s'.readU64 (lp + LegOff.cachedMm)
       then (s'.readU64 (fData + PflOff.totalMm) - s'.readU64 (lp + LegOff.cachedMm)).toNat else 0) = baseMm0 ∧
      (if s'.readU64 (fData + PflOff.totalIm) ≥ s'.readU64 (lp + LegOff.cachedIm)
       then (s'.readU64 (fData + PflOff.totalIm) - s'.readU64 (lp + LegOff.cachedIm)).toNat else 0) = baseIm0 ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) := by
  intro lp posPnl baseMm0 baseIm0
  have hd : DexPtrValid dData := ⟨hDHi, hDNW⟩
  have hm : MktPtrValid mData := ⟨hMHi, hMNW⟩
  have hf : PflPtrValid fData := ⟨hFHi, hFNW⟩
  have hLpV := legPtrAt_spanValid hf hSlot
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq_c fData slotIdx hFNW hSlot
  have hDSz : DexOff.size.toNat = 136 := rfl; have hMSz : MktOff.size.toNat = 464 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have hDMNat : mData.toNat + 464 ≤ dData.toNat ∨ dData.toNat + 136 ≤ mData.toNat := by rcases hDisjDM with h | h; exact Or.inr (by rw [← hDSz]; exact h); exact Or.inl (by rw [← hMSz]; exact h)
  have hDFNat : fData.toNat + 976 ≤ dData.toNat ∨ dData.toNat + 136 ≤ fData.toNat := by rcases hDisjDF with h | h; exact Or.inr (by rw [← hDSz]; exact h); exact Or.inl (by rw [← hFSz]; exact h)
  have hMFNat : fData.toNat + 976 ≤ mData.toNat ∨ mData.toNat + 464 ≤ fData.toNat := by rcases hDisjMF with h | h; exact Or.inr (by rw [← hMSz]; exact h); exact Or.inl (by rw [← hFSz]; exact h)
  let side := s.readU8 (lp + LegOff.side)
  let rawB := s.readU64 (lp + LegOff.rawBasis)
  let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
  let entryK := s.readU64 (lp + LegOff.entryK)
  have hOpenB : (side != SIDE_FLAT && decide (rawB > 0)) = true := by
    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    exact ⟨hSideNe, UInt64.lt_iff_toNat_lt.mpr hRawPos⟩
  have hMidStep : ∃ posPnl1 sf sMid,
      ((kSide > entryK ∧ ∃ rawGain s1,
          Program.mulDiv64Sat rawB (kSide - entryK) (POS_SCALE * K_SCALE) s = .ok rawGain s1 ∧
          Program.creditSatGain mData posPnl rawGain s1 = .ok posPnl1 sMid ∧ sf = 0) ∨
       (¬ kSide > entryK ∧ entryK > kSide ∧ ∃ loss s1,
          Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE) s = .ok loss s1 ∧
          Program.settleFirewallLoss dData mData fData lp posPnl loss true s1 = .ok (posPnl1, sf) sMid ∧
          sMid.readU8 (mData + MktOff.status) = STATUS_WINDDOWN) ∨
       (¬ kSide > entryK ∧ ¬ entryK > kSide ∧ sMid = s ∧ posPnl1 = posPnl ∧ sf = 0)) ∧
      s.stackSp.toNat - 8 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sMid.mem x = s.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sMid.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      sMid.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) ∧
      (sMid.readU64 (dData + DexOff.totalCapital)).toNat + (sMid.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sMid.readU64 (dData + DexOff.totalResidual)).toNat + (sMid.readU64 (dData + DexOff.totalRewards)).toNat +
        (sMid.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
        (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (sMid.readU64 (mData + MktOff.realizedPool)).toNat ≤ (sMid.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (sMid.readU64 (mData + MktOff.insurance)).toNat ≤ (sMid.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (sMid.readU64 (mData + MktOff.buffer)).toNat ≤ (sMid.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl1.toNat ∧
      ((s.readU64 (dData + DexOff.totalCapital)).toNat - (sMid.readU64 (dData + DexOff.totalCapital)).toNat =
        ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (sMid.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sMid.readU64 (lp + LegOff.lockedMm)).toNat ≤ (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      sMid.readU8 (lp + LegOff.side) = side ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 96 → sMid.readU64 (lp + o) = s.readU64 (lp + o)) ∧
      sMid.readU64 (fData + PflOff.totalMm) = s.readU64 (fData + PflOff.totalMm) ∧
      sMid.readU64 (fData + PflOff.totalIm) = s.readU64 (fData + PflOff.totalIm) ∧
      readPubkey sMid (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      sMid.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) := by
    by_cases hGt : kSide > entryK
    · obtain ⟨rawGain, s1, hMul, hAcc1, hSt1⟩ := mulDiv64Sat_succeeds rawB (kSide - entryK) (POS_SCALE * K_SCALE) s (by decide) ⟨by omega, hSpHi⟩
      have hS1MTP : s1.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
        hm.memEqOutside_readU64 (by decide) (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h)
      let curTot := s1.readU64 (mData + MktOff.totalPosPnl)
      let gain := Program.satAddGain rawGain posPnl curTot
      let s2 := s1.writeU64 (mData + MktOff.totalPosPnl) (curTot + gain)
      have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := ⟨by have := hSt1.1; omega, hSt1.2⟩
      have hCrOk : Program.creditSatGain mData posPnl rawGain s1 = .ok (posPnl + gain) s2 := by
        unfold Program.creditSatGain; exact step_ld64 (step_ok ((storeU64_ok_iff mData MktOff.totalPosPnl _ () s1 s2).mpr rfl) rfl)
      have hCrSp := creditSatGain_spec mData posPnl rawGain (posPnl + gain) s1 s2 hm hCrOk
      have hOutMid : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → s2.mem x = s.mem x := fun x hx _ hnm _ => by
        rw [mem_writeU64_outside_span s1 _ x _ (hm.off_noWrap (by decide) (by decide)).2.1
              fun hi => hnm (Or.inl (by
                unfold inSpan at hi ⊢
                have c192 : MktOff.totalPosPnl.toNat = 192 := rfl
                have c8 : (8 : UInt64).toNat = 8 := rfl
                have c176 : (176 : UInt64).toNat = 176 := rfl
                have c24 : (24 : UInt64).toNat = 24 := rfl
                have hm2 := hm.2
                rw [u64_add_toNat_noWrap (by omega)] at hi
                rw [u64_add_toNat_noWrap (by omega)]
                exact ⟨by omega, by omega⟩)),
            hAcc1 x (by omega)]
      have hS2D : ∀ o : UInt64, o.toNat + 8 ≤ 136 → s2.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho =>
        (readU64_eq_of_memEqRange (hd.off_noWrap ho (by decide)).2.1 fun x hx =>
          mem_writeU64_outside_span s1 _ x _ (hm.off_noWrap (by decide) (by decide)).2.1
            fun hi => not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) hi) (hd.inSpan_sub ho hx)).trans
        (hd.memEqOutside_readU64 ho (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h))
      have hS2F : ∀ o : UInt64, o.toNat + 8 ≤ 976 → s2.readU64 (fData + o) = s.readU64 (fData + o) := fun o ho =>
        (readU64_eq_of_memEqRange (hf.off_noWrap ho (by decide)).2.1 fun x hx =>
          mem_writeU64_outside_span s1 _ x _ (hm.off_noWrap (by decide) (by decide)).2.1
            fun hi => not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub ho hx) (hm.inSpan_sub (by decide) hi)).trans
        (hf.memEqOutside_readU64 ho (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h))
      have hS2Lp64 : ∀ o : UInt64, o.toNat + 8 ≤ 104 → s2.readU64 (lp + o) = s.readU64 (lp + o) := fun o ho =>
        (readU64_eq_of_memEqRange (hLpV.off_noWrap ho (by decide)).2.1 fun x hx =>
          mem_writeU64_outside_span s1 _ x _ (hm.off_noWrap (by decide) (by decide)).2.1
            fun hi => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) hi)).trans
        (hLpV.memEqOutside_readU64 ho (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h))
      have hS2Side : s2.readU8 (lp + LegOff.side) = side := by
        change s2.mem (lp + LegOff.side) = s.mem (lp + LegOff.side)
        have c1 : (1 : UInt64).toNat = 1 := rfl
        have cLS : LegOff.side.toNat = 1 := rfl
        have cStr : PflOff.legStride.toNat = 104 := rfl
        have hLp1 := legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hLpV.2; omega), c1]; omega⟩)
        rw [mem_writeU64_outside_span s1 _ _ _ (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
              fun hi => not_inSpan_of_spansDisjoint hDisjMF hLp1 (hm.inSpan_sub (off := MktOff.totalPosPnl) (w := 8) (by decide) hi),
            hAcc1 _ (by have := hLp1.1; omega)]
      have c192 : MktOff.totalPosPnl.toNat = 192 := rfl
      have c8 : (8 : UInt64).toNat = 8 := rfl
      have hS2M_raw : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 192 ∨ 200 ≤ o.toNat) → s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep =>
        (readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
          mem_writeU64_outside_span s1 _ x _ (hm.off_noWrap (by decide) (by decide)).2.1
            (spanValid_field_disj hm ho (by decide) (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, c192, c8]; exact hsep) hx)).trans
        (hm.memEqOutside_readU64 ho (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h))
      have hS2M : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep =>
        hS2M_raw o ho (hsep.elim (fun h => Or.inl (by omega)) (fun ⟨h1, _⟩ => Or.inr h1))
      have hS2Act : s2.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) := by
        change s2.mem (lp + LegOff.active) = s.mem (lp + LegOff.active)
        have c1 : (1 : UInt64).toNat = 1 := rfl; have cLA : LegOff.active.toNat = 0 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
        have hLp1 := legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hLpV.2; omega), c1]; omega⟩)
        rw [mem_writeU64_outside_span s1 _ _ _ (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
              fun hi => not_inSpan_of_spansDisjoint hDisjMF hLp1 (hm.inSpan_sub (off := MktOff.totalPosPnl) (w := 8) (by decide) hi),
            hAcc1 _ (by have := hLp1.1; omega)]
      refine ⟨posPnl + gain, 0, s2, Or.inl ⟨hGt, rawGain, s1, hMul, hCrOk, rfl⟩, hSp1B.1, hSp1B.2, hOutMid, hS2M, hS2D DexOff.totalRewards (by decide),
        by rw [hS2D DexOff.totalCapital (by decide), hS2D DexOff.totalInsurance (by decide), hS2D DexOff.totalResidual (by decide), hS2D DexOff.totalRewards (by decide), hS2D DexOff.totalBuffer (by decide)],
        by rw [hS2M_raw MktOff.realizedPool (by decide) (by decide), hS2D DexOff.totalResidual (by decide)]; exact hRGe,
        by rw [hS2M_raw MktOff.insurance (by decide) (by decide), hS2D DexOff.totalInsurance (by decide)]; exact hIGe,
        by rw [hS2M_raw MktOff.buffer (by decide) (by decide), hS2D DexOff.totalBuffer (by decide)]; exact hBGe,
        by dsimp only at hCrSp; rw [hS1MTP] at hCrSp; omega,
        by rw [hS2D DexOff.totalCapital (by decide), hS2F PflOff.capital (by decide), hS2F PflOff.totalLockedMm (by decide)]; omega,
        by rw [hS2D DexOff.totalCapital (by decide)]; exact Nat.le_refl _,
        by rw [hS2F PflOff.capital (by decide), hS2F PflOff.totalLockedMm (by decide)]; exact Nat.le_refl _,
        by rw [hS2Lp64 LegOff.lockedMm (by decide), hS2F PflOff.totalLockedMm (by decide)]; exact hLockLe,
        hS2Side, fun o ho => hS2Lp64 o (by omega), hS2F PflOff.totalMm (by decide), hS2F PflOff.totalIm (by decide),
        readPubkey_eq_of_memEqRange (by have := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1; exact this) fun x hx =>
          (mem_writeU64_outside_span s1 _ x _ (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
            fun hi => not_inSpan_of_spansDisjoint hDisjMF
              (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx))
              (hm.inSpan_sub (off := MktOff.totalPosPnl) (w := 8) (by decide) hi)).trans
          (hAcc1 x (by have := (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx)).1; omega)),
        hS2Act⟩
    · by_cases hLt : entryK > kSide
      · have c1 : (1 : UInt64).toNat = 1 := rfl
        have c8 : (8 : UInt64).toNat = 8 := rfl
        have c24 : (24 : UInt64).toNat = 24 := rfl
        have c40 : (40 : UInt64).toNat = 40 := rfl
        have c48 : (48 : UInt64).toNat = 48 := rfl
        have c176 : (176 : UInt64).toNat = 176 := rfl
        have c208 : (208 : UInt64).toNat = 208 := rfl
        have c288 : (288 : UInt64).toNat = 288 := rfl
        have c360 : (360 : UInt64).toNat = 360 := rfl
        have c400 : (400 : UInt64).toNat = 400 := rfl
        have c440 : (440 : UInt64).toNat = 440 := rfl
        have cSt : MktOff.status.toNat = 4 := rfl
        have cLS : LegOff.side.toNat = 1 := rfl
        have cStr : PflOff.legStride.toNat = 104 := rfl
        have cHdrP : PflOff.headerSize.toNat = 144 := rfl
        have cTL : PflOff.totalLockedMm.toNat = 16 := rfl
        have cPC : PflOff.capital.toNat = 88 := rfl
        have cTM : PflOff.totalMm.toNat = 96 := rfl
        have cTI : PflOff.totalIm.toNat = 104 := rfl
        have cLL : LegOff.lockedMm.toNat = 96 := rfl
        have cMI : MktOff.insurance.toNat = 184 := rfl
        have cMR : MktOff.realizedPool.toNat = 176 := rfl
        have cTP : MktOff.totalPosPnl.toNat = 192 := rfl
        have cIF : MktOff.insFronted.toNat = 360 := rfl
        have cMB : MktOff.buffer.toNat = 400 := rfl
        have cCF : MktOff.cumFronted.toNat = 440 := rfl
        have cCR : MktOff.cumRepaid.toNat = 448 := rfl
        have cCBD : MktOff.cumBadDebtPaid.toNat = 456 := rfl
        have cDI : DexOff.totalInsurance.toNat = 104 := rfl
        have cDC : DexOff.totalCapital.toNat = 96 := rfl
        have cDR : DexOff.totalResidual.toNat = 112 := rfl
        have cDW : DexOff.totalRewards.toNat = 120 := rfl
        have cDB : DexOff.totalBuffer.toNat = 128 := rfl
        have hLpGe : fData.toNat + 96 ≤ lp.toNat ∧ lp.toNat + 96 ≤ fData.toNat + 976 := by
          have := hLpN; omega
        obtain ⟨loss, s1, hMul, hAcc1, hSt1⟩ := mulDiv64CeilSat_succeeds rawB (entryK - kSide) (POS_SCALE * K_SCALE) s (by decide) ⟨by omega, hSpHi⟩
        have hS1D : ∀ o : UInt64, o.toNat + 8 ≤ 136 → s1.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho =>
          hd.memEqOutside_readU64 ho (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h)
        have hS1M : ∀ o : UInt64, o.toNat + 8 ≤ 464 → s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
          hm.memEqOutside_readU64 ho (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h)
        have hS1F : ∀ o : UInt64, o.toNat + 8 ≤ 976 → s1.readU64 (fData + o) = s.readU64 (fData + o) := fun o ho =>
          hf.memEqOutside_readU64 ho (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h)
        have hS1L : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (by decide) (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h)
        obtain ⟨posPnl1, sf, s2, hSF, hSFOut, hSFSp, h5Cons, h2MR, h2MI, h2MB, h2TP, h2CapDeb, h2DCLe, h2FCapLe, h2LkLe⟩ :=
          settleFirewallLoss_winddown_succeeds (s := s1) (slotIdx := slotIdx) (posPnl := posPnl) (loss := loss)
            hd hm hf hSlot hDisjDM hDisjDF hDisjMF
            (by rw [hS1M MktOff.totalPosPnl (by decide)]; exact hPnlLeT)
            (by rw [hS1L, hS1F PflOff.totalLockedMm (by decide)]; exact hLockLe)
            (by rw [hS1F PflOff.capital (by decide), hS1F PflOff.totalLockedMm (by decide), hS1D DexOff.totalCapital (by decide)]; exact hCapLeD)
            (by rw [hS1M MktOff.buffer (by decide), hS1D DexOff.totalBuffer (by decide)]; exact hBGe)
            (by rw [hS1M MktOff.insurance (by decide), hS1D DexOff.totalInsurance (by decide)]; exact hIGe)
            (by rw [hS1M MktOff.realizedPool (by decide), hS1D DexOff.totalResidual (by decide)]; exact hRGe)
            (by rw [hS1D DexOff.totalCapital (by decide), hS1D DexOff.totalInsurance (by decide), hS1D DexOff.totalResidual (by decide), hS1D DexOff.totalRewards (by decide), hS1D DexOff.totalBuffer (by decide)]; exact h5Ov)
        have hS2St : s2.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
          have h1 : s2.readU8 (mData + MktOff.status) = s1.readU8 (mData + MktOff.status) := by
            change s2.mem (mData + MktOff.status) = s1.mem (mData + MktOff.status)
            apply hSFOut; intro hi
            have hMSt := (hm.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1
            rcases settleFirewallFootprint_sub_clear hd hm hf hSlot hi with hd1 | hm1 | hp1
            · exact not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hm.2; omega), c1]; omega⟩) (clearDexW_sub hd hd1)
            · unfold ClearMktW at hm1
              have hhm2 := hm.2
              rcases hm1 with h | h | h | h | h | h <;> (have h1a := h.1; have h2a := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1a h2a; omega)
            · exact not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hf hSlot hp1) (hm.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hm.2; omega), c1]; omega⟩)
          exact h1.trans ((hm.memEqOutside_readU8 (by decide) (hAcc1.to_memStackOr (R := fun _ => False)) id).trans hWD)
        have hOutMid : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → s2.mem x = s.mem x := fun x hx hnd hnm hnp =>
          (hSFOut x (fun hi => by rcases settleFirewallFootprint_sub_clear hd hm hf hSlot hi with a | a | a; exact hnd a; exact hnm a; exact hnp a)).trans
          (hAcc1 x (by omega))
        have hNotSF_F : ∀ (b o w : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + w.toNat ≤ fData.toNat + 976 →
            (b.toNat + o.toNat + w.toNat ≤ fData.toNat + 16 ∨ (fData.toNat + 24 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + w.toNat ≤ fData.toNat + 88) ∨
             (fData.toNat + 96 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + w.toNat ≤ lp.toNat + 96)) →
            ∀ x, inSpan (b + o) w x → ¬ SettleFirewallFootprint dData mData fData lp true x := fun b o w hlo hhi hsep x hx hSF => by
          have hf2 := hf.2; have hLp2 := hLpV.2
          have hbo := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
          have hxf : inSpan fData PflOff.size x := by
            unfold inSpan at hx ⊢; rw [hFSz]
            have hx1 := hx.1; have hx2 := hx.2; rw [hbo] at hx1 hx2; exact ⟨by omega, by omega⟩
          have hxB : b.toNat + o.toNat ≤ x.toNat ∧ x.toNat < b.toNat + o.toNat + w.toNat := by
            have hx1 := hx.1; have hx2 := hx.2; rw [hbo] at hx1 hx2; exact ⟨by omega, by omega⟩
          rcases hSF with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
          · exact not_inSpan_of_spansDisjoint hDisjDF hxf (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMF hxf (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMF hxf (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMF hxf (hm.inSpan_sub (by decide) h)
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · exact not_inSpan_of_spansDisjoint hDisjDF hxf (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjDF hxf (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMF hxf (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMF hxf (hm.inSpan_sub (by decide) h)
          · rcases h with h | h | h
            · exact not_inSpan_of_spansDisjoint hDisjMF hxf (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDisjDF hxf (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDisjMF hxf (hm.inSpan_sub (by decide) h)
        have hNotSF_M : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) →
            ∀ x, inSpan (mData + o) 8 x → ¬ SettleFirewallFootprint dData mData fData lp true x := by
          intro o ho hsep x hx hSF
          have hm2 := hm.2
          have hxm := hm.inSpan_sub ho hx
          have hmo := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
          have hxB : mData.toNat + o.toNat ≤ x.toNat ∧ x.toNat < mData.toNat + o.toNat + 8 := by
            have hx1 := hx.1; have hx2 := hx.2; rw [hmo] at hx1 hx2; exact ⟨by omega, by omega⟩
          rcases hSF with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
          · exact not_inSpan_of_spansDisjoint hDisjDM hxm (hd.inSpan_sub (by decide) h)
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ <;> omega
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ <;> omega
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ <;> omega
          · exact not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (by decide) h) hxm
          · exact not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (by decide) h) hxm
          · exact not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (by decide) h)) hxm
          · exact not_inSpan_of_spansDisjoint hDisjDM hxm (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjDM hxm (hd.inSpan_sub (by decide) h)
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ <;> omega
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ <;> omega
          · rcases h with h | h | h
            · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ <;> omega
            · exact not_inSpan_of_spansDisjoint hDisjDM hxm (hd.inSpan_sub (by decide) h)
            · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; rcases hsep with _ | ⟨_, _⟩ <;> omega
        have hNotSF_DRew : ∀ x, inSpan (dData + DexOff.totalRewards) 8 x → ¬ SettleFirewallFootprint dData mData fData lp true x := by
          intro x hx hSF
          have hd2 := hd.2
          have hxd := hd.inSpan_sub (by decide) hx
          have hx1 := hx.1; have hx2 := hx.2; rw [u64_add_toNat_noWrap (by omega)] at hx1 hx2
          rcases hSF with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; omega
          · exact not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) h) hxd
          · exact not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) h) hxd
          · exact not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) h) hxd
          · exact not_inSpan_of_spansDisjoint hDisjDF (hf.inSpan_sub (by decide) h) hxd
          · exact not_inSpan_of_spansDisjoint hDisjDF (hf.inSpan_sub (by decide) h) hxd
          · exact not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (by decide) h)) hxd
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; omega
          · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; omega
          · exact not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) h) hxd
          · exact not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) h) hxd
          · rcases h with h | h | h
            · exact not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) h) hxd
            · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; omega
            · exact not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (by decide) h) hxd
        have cLM : LegOff.market.toNat = 16 := rfl
        have c32 : (32 : UInt64).toNat = 32 := rfl
        have hS2Side : s2.readU8 (lp + LegOff.side) = side := by
          have h1 : s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) := by
            change s2.mem (lp + LegOff.side) = s1.mem (lp + LegOff.side)
            exact hSFOut _ (hNotSF_F lp LegOff.side 1 (by omega) (by omega) (by omega) _
              ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hLpV.2; omega), c1]; omega⟩)
          exact h1.trans (hLpV.memEqOutside_readU8 (by decide) (hAcc1.to_memStackOr (R := fun _ => False)) id)
        have hS2Lp64 : ∀ o : UInt64, o.toNat + 8 ≤ 96 → s2.readU64 (lp + o) = s.readU64 (lp + o) := fun o ho =>
          (readU64_eq_of_memEqRange (hLpV.off_noWrap (by omega) (by decide)).2.1 fun x hx =>
            hSFOut x (hNotSF_F lp o 8 (by omega) (by omega) (by omega) x hx)).trans
          (hLpV.memEqOutside_readU64 (by omega) (hAcc1.to_memStackOr (R := fun _ => False)) (fun _ _ h => h))
        have hS2TM : s2.readU64 (fData + PflOff.totalMm) = s.readU64 (fData + PflOff.totalMm) :=
          (readU64_eq_of_memEqRange (hf.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
            hSFOut x (hNotSF_F fData PflOff.totalMm 8 (Nat.le_refl _) (by omega) (by omega) x hx)).trans (hS1F PflOff.totalMm (by decide))
        have hS2TI : s2.readU64 (fData + PflOff.totalIm) = s.readU64 (fData + PflOff.totalIm) :=
          (readU64_eq_of_memEqRange (hf.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
            hSFOut x (hNotSF_F fData PflOff.totalIm 8 (Nat.le_refl _) (by omega) (by omega) x hx)).trans (hS1F PflOff.totalIm (by decide))
        have hS2MKeep : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep =>
          (readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
            hSFOut x (hNotSF_M o ho hsep x hx)).trans (hS1M o ho)
        have hS2DRew : s2.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
          (readU64_eq_of_memEqRange (hd.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
            hSFOut x (hNotSF_DRew x hx)).trans (hS1D DexOff.totalRewards (by decide))
        have hS2Act : s2.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) := by
          have h1 : s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) := by
            change s2.mem (lp + LegOff.active) = s1.mem (lp + LegOff.active)
            have cLA : LegOff.active.toNat = 0 := rfl
            exact hSFOut _ (hNotSF_F lp LegOff.active 1 (by rw [hLpN]; omega) (by rw [hLpN, cLA, c1]; omega)
              (Or.inr (Or.inr ⟨by rw [hLpN, cLA]; omega, by rw [cLA, c1]; omega⟩)) _
              ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hLpV.2; rw [cLA]; omega), cLA, c1]; omega⟩)
          exact h1.trans (hLpV.memEqOutside_readU8 (by decide) (hAcc1.to_memStackOr (R := fun _ => False)) id)
        refine ⟨posPnl1, sf, s2, Or.inr (Or.inl ⟨hGt, hLt, loss, s1, hMul, hSF, hS2St⟩),
          by rw [hSFSp]; have := hSt1.1; omega, by rw [hSFSp]; exact hSt1.2,
          hOutMid, hS2MKeep, hS2DRew,
          by rw [h5Cons, hS1D DexOff.totalCapital (by decide), hS1D DexOff.totalInsurance (by decide), hS1D DexOff.totalResidual (by decide), hS1D DexOff.totalRewards (by decide), hS1D DexOff.totalBuffer (by decide)],
          h2MR, h2MI, h2MB,
          by rw [h2TP, hS1M MktOff.totalPosPnl (by decide)],
          by rw [hS1D DexOff.totalCapital (by decide), hS1F PflOff.capital (by decide), hS1F PflOff.totalLockedMm (by decide)] at h2CapDeb; exact h2CapDeb,
          by rw [← hS1D DexOff.totalCapital (by decide)]; exact h2DCLe,
          by rw [← hS1F PflOff.capital (by decide), ← hS1F PflOff.totalLockedMm (by decide)]; exact h2FCapLe,
          h2LkLe, hS2Side, hS2Lp64, hS2TM, hS2TI,
          readPubkey_eq_of_memEqRange (by have := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1; exact this) fun x hx =>
            (hSFOut x (hNotSF_F lp LegOff.market 32 (by omega) (by omega) (by omega) x hx)).trans
            (hAcc1 x (by have := (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (w := 32) (by decide) hx)).1; omega)),
          hS2Act⟩
      · exact ⟨posPnl, 0, s, Or.inr (Or.inr ⟨hGt, hLt, rfl, rfl, rfl⟩), by omega, Nat.le_refl _,
          fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, hRGe, hIGe, hBGe, rfl, by simp,
          Nat.le_refl _, Nat.le_refl _, hLockLe, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨posPnl1, sf, sMid, hMidBranch, hSpMidLo, hSpMidHi, hMidOut, hMidM, hMidDRew, hMid5, hMidMR, hMidMI, hMidMB, hMidTP, hMidCapDeb, hMidDCLe, hMidFCapLe, hMidLkLe, hMidSide, hMidLp64, hMidTM, hMidTI, hMidMkt, hMidAct⟩ := hMidStep
  have hMidM8 : sMid.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
    change sMid.mem (mData + MktOff.status) = s.mem (mData + MktOff.status)
    have cSt : MktOff.status.toNat = 4 := rfl
    have hMSt := (hm.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1
    rw [cSt] at hMSt
    have hSub1 : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) := ⟨Nat.le_refl _, by rw [hMSt]; have c1 : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hMidOut _ (by omega)
      (fun hd1 => not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (off := MktOff.status) (w := 1) (by decide) hSub1) (clearDexW_sub hd hd1))
      (fun hm1 => by
        have hm2 := hm.2
        have c8 : (8 : UInt64).toNat = 8 := rfl; have c24 : (24 : UInt64).toNat = 24 := rfl
        have c176 : (176 : UInt64).toNat = 176 := rfl; have c208 : (208 : UInt64).toNat = 208 := rfl
        have c288 : (288 : UInt64).toNat = 288 := rfl; have c360 : (360 : UInt64).toNat = 360 := rfl
        have c400 : (400 : UInt64).toNat = 400 := rfl; have c440 : (440 : UInt64).toNat = 440 := rfl
        have c48 : (48 : UInt64).toNat = 48 := rfl
        rcases hm1 with h | h | h | h | h | h <;> (have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega)] at h1 h2; omega))
      (fun hp1 => not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hf hSlot hp1) (hm.inSpan_sub (off := MktOff.status) (w := 1) (by decide) hSub1))
  let s3 := sMid.writeU64 (lp + LegOff.entryK) kSide
  have hS3St : s3.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
    have h1 : s3.readU8 (mData + MktOff.status) = sMid.readU8 (mData + MktOff.status) := by
      change s3.mem (mData + MktOff.status) = sMid.mem (mData + MktOff.status)
      have cSt : MktOff.status.toNat = 4 := rfl
      have hSub1 : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) := ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hm.2; omega)]; have c1 : (1 : UInt64).toNat = 1 := rfl; omega⟩
      exact mem_writeU64_outside_span sMid _ _ _ (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
        fun hi => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := LegOff.entryK) (w := 8) (by decide) hi)) (hm.inSpan_sub (off := MktOff.status) (w := 1) (by decide) hSub1)
    exact h1.trans (hMidM8.trans hWD)
  have hRealOk : Program.realizeWinnerPnl dData mData fData posPnl1 s3 = .ok posPnl1 s3 := by
    unfold Program.realizeWinnerPnl
    by_cases hZ : posPnl1 == 0
    · simp only [hZ, ↓reduceIte]; rw [beq_iff_eq.mp hZ]; rfl
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      exact step_ld64 (step_ld64 (step_ld8 (by simp only [hS3St, show (STATUS_WINDDOWN != STATUS_ACTIVE) = true from rfl, ↓reduceIte]; rfl)))
  let s4 := s3.writeU64 (lp + LegOff.posPnl) posPnl1
  let hWrOut64 := readU64_writeU64_outside_c
  have hS4Side : s4.readU8 (lp + LegOff.side) = side := by
    have c1 : (1 : UInt64).toNat = 1 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl
    have cLS : LegOff.side.toNat = 1 := rfl; have cEK : LegOff.entryK.toNat = 56 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
    have hLp2 := hLpV.2
    have hLpEq : Program.legPtrAt fData slotIdx = lp := rfl
    have h1 := (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
    have h2 := (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1
    have hS := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1
    rw [hLpEq] at hS h1 h2
    exact (mem_writeU64_outside_span s3 _ _ _ h2 fun hin => by have a := hin.1; rw [u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega), hS, cLS, cPP] at a; omega).trans
      ((mem_writeU64_outside_span sMid _ _ _ h1 fun hin => by have a := hin.1; rw [u64_add_toNat_noWrap (a := lp) (b := LegOff.entryK) (by omega), hS, cLS, cEK] at a; omega).trans hMidSide)
  have hS4Act : s4.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) := by
    have c1 : (1 : UInt64).toNat = 1 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl
    have cLA : LegOff.active.toNat = 0 := rfl; have cEK : LegOff.entryK.toNat = 56 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
    have hLp2 := hLpV.2
    have hLpEq : Program.legPtrAt fData slotIdx = lp := rfl
    have h1 := (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
    have h2 := (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1
    have hA := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1
    rw [hLpEq] at hA h1 h2
    exact (mem_writeU64_outside_span s3 _ _ _ h2 fun hin => by have a := hin.1; rw [u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega), hA, cLA, cPP] at a; omega).trans
      ((mem_writeU64_outside_span sMid _ _ _ h1 fun hin => by have a := hin.1; rw [u64_add_toNat_noWrap (a := lp) (b := LegOff.entryK) (by omega), hA, cLA, cEK] at a; omega).trans hMidAct)
  have hS4LpKeep : ∀ o : UInt64, o.toNat + 8 ≤ 104 → (o.toNat + 8 ≤ 56 ∨ 72 ≤ o.toNat) → s4.readU64 (lp + o) = sMid.readU64 (lp + o) := fun o ho hsep => by
    have cEK : LegOff.entryK.toNat = 56 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
    have cStr : PflOff.legStride.toNat = 104 := rfl; have hLp2 := hLpV.2
    exact (hWrOut64 s3 lp LegOff.posPnl _ lp o (by omega) (by omega) (by rcases hsep with h | h <;> omega)).trans
      (hWrOut64 sMid lp LegOff.entryK _ lp o (by omega) (by omega) (by rcases hsep with h | h <;> omega))
  have hS4FKeep : ∀ o : UInt64, o.toNat + 8 ≤ 144 → s4.readU64 (fData + o) = sMid.readU64 (fData + o) := fun o ho => by
    have cEK : LegOff.entryK.toNat = 56 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
    have cStr : PflOff.legStride.toNat = 104 := rfl; have hf2 := hf.2; have hLp2 := hLpV.2; have := hLpN
    exact (hWrOut64 s3 lp LegOff.posPnl _ fData o (by omega) (by omega) (by omega)).trans
      (hWrOut64 sMid lp LegOff.entryK _ fData o (by omega) (by omega) (by omega))
  have hS4MKeep : ∀ o : UInt64, o.toNat + 8 ≤ 464 → s4.readU64 (mData + o) = sMid.readU64 (mData + o) := fun o ho => by
    have cEK : LegOff.entryK.toNat = 56 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
    have cStr : PflOff.legStride.toNat = 104 := rfl; have hm2 := hm.2; have hLp2 := hLpV.2; have := hLpN
    exact (hWrOut64 s3 lp LegOff.posPnl _ mData o (by omega) (by omega) (by rcases hMFNat with h | h <;> omega)).trans
      (hWrOut64 sMid lp LegOff.entryK _ mData o (by omega) (by omega) (by rcases hMFNat with h | h <;> omega))
  have hS4DKeep : ∀ o : UInt64, o.toNat + 8 ≤ 136 → s4.readU64 (dData + o) = sMid.readU64 (dData + o) := fun o ho => by
    have cEK : LegOff.entryK.toNat = 56 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
    have cStr : PflOff.legStride.toNat = 104 := rfl; have hd2 := hd.2; have hLp2 := hLpV.2; have := hLpN
    exact (hWrOut64 s3 lp LegOff.posPnl _ dData o (by omega) (by omega) (by rcases hDFNat with h | h <;> omega)).trans
      (hWrOut64 sMid lp LegOff.entryK _ dData o (by omega) (by omega) (by rcases hDFNat with h | h <;> omega))
  have hS4Pnl : s4.readU64 (lp + LegOff.posPnl) = posPnl1 := SvmState.readU64_writeU64_same s3 _ _
  have hS4CapLkOv : (s4.readU64 (fData + PflOff.capital)).toNat + (s4.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
    rw [hS4FKeep PflOff.capital (by decide), hS4FKeep PflOff.totalLockedMm (by decide)]
    have := (s.readU64 (dData + DexOff.totalCapital)).toNat_lt; omega
  have hS4AdlEq : (s4.readU64 (mData + if s4.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
    rw [hS4Side]; split
    · rename_i hEq; rw [show s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side from rfl] at hAdlLe; simp only [hEq, ↓reduceIte] at hAdlLe
      rw [hS4MKeep MktOff.adlLong (by decide), hMidM MktOff.adlLong (by decide) (by decide)]; exact hAdlLe
    · rename_i hEq; rw [show s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side from rfl] at hAdlLe; simp only [hEq] at hAdlLe
      rw [hS4MKeep MktOff.adlShort (by decide), hMidM MktOff.adlShort (by decide) (by decide)]; exact hAdlLe
  have hS4MP := (hS4MKeep MktOff.markPrice (by decide)).trans (hMidM MktOff.markPrice (by decide) (by decide))
  have hS4MmB := (hS4MKeep MktOff.mmBps (by decide)).trans (hMidM MktOff.mmBps (by decide) (by decide))
  have hS4ImB := (hS4MKeep MktOff.imBps (by decide)).trans (hMidM MktOff.imBps (by decide) (by decide))
  have hS4MinM := (hS4MKeep MktOff.minMm (by decide)).trans (hMidM MktOff.minMm (by decide) (by decide))
  have hS4TM := (hS4FKeep PflOff.totalMm (by decide)).trans hMidTM
  have hS4TI := (hS4FKeep PflOff.totalIm (by decide)).trans hMidTI
  have hS4CM := (hS4LpKeep LegOff.cachedMm (by decide) (by decide)).trans (hMidLp64 LegOff.cachedMm (by decide))
  have hS4CI := (hS4LpKeep LegOff.cachedIm (by decide) (by decide)).trans (hMidLp64 LegOff.cachedIm (by decide))
  have hSp4Room : StackRoom s4 40 := ⟨by change _ ≤ sMid.stackSp.toNat; omega, by change sMid.stackSp.toNat ≤ _; omega⟩
  obtain ⟨sFin, hSyncOk, hSpSyLo, hSpSyHi, _, hFinSide, hFinRawB, hFinPnl, hFinBMm, hFinBIm, hFinLkLe, _, hFinCapLk, hFinMktSy⟩ :=
    syncLegMargins_succeeds_c (mData := mData) (fData := fData) (slotIdx := slotIdx) (curSlot := curSlot) (rawMax := rawMax) (s := s4)
      hSp4Room.1 hSp4Room.2 hMHi hMNW hFHi hFNW hSlot
      (by rw [hS4LpKeep LegOff.rawBasis (by decide) (by decide), hMidLp64 LegOff.rawBasis (by decide)]; exact hRawLe)
      hS4AdlEq
      (by rw [hS4MP]; exact hNotOv) (by rw [hS4MP, hS4MmB]; exact hMmOv) (by rw [hS4MP, hS4ImB]; exact hImOv)
      (by dsimp only; rw [hS4TM, hS4CM, hS4MP, hS4MmB, hS4MinM]; exact hBaseMmOv)
      (by dsimp only; rw [hS4TI, hS4CI, hS4MP, hS4ImB, hS4MinM]; exact hBaseImOv)
      (by rw [hS4LpKeep LegOff.lockedMm (by decide) (by decide), hS4FKeep PflOff.totalLockedMm (by decide)]; exact hMidLkLe)
      hS4CapLkOv
  obtain ⟨hSyKOut, _, _⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot s4 sFin hf hSlot hSp4Room hSyncOk
  have hOutAll : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sFin.mem x = s.mem x := fun x hx hnd hnm hnp => by
    have cStr : PflOff.legStride.toNat = 104 := rfl
    rw [hSyKOut x (fun h => h.elim (fun hlt => by omega) (fun h2 => hnp ((syncOrFree_sub_clearPflW hf).1 h2))),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1 (fun hi => hnp (Or.inr (Or.inr (hLpV.inSpan_sub (off := LegOff.posPnl) (w := 8) (by decide) hi)))),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 (fun hi => hnp (Or.inr (Or.inr (hLpV.inSpan_sub (off := LegOff.entryK) (w := 8) (by decide) hi)))),
        hMidOut x hx hnd hnm hnp]
  have hSyncFootNotD : ∀ x, inSpan dData DexOff.size x → ¬ (x.toNat < STACK_MEM_HI.toNat ∨ SyncLegFootprint fData slotIdx x) := fun x hx h =>
    h.elim (fun hlt => by have := hd.1; have := hx.1; omega)
      (fun hs => by
        rcases hs with h1 | h1 | h1 | h1 | h1
        · exact not_inSpan_of_spansDisjoint hDisjDF (hf.inSpan_sub (by decide) h1) hx
        · exact not_inSpan_of_spansDisjoint hDisjDF (hf.inSpan_sub (by decide) h1) hx
        · exact not_inSpan_of_spansDisjoint hDisjDF (hf.inSpan_sub (by decide) h1) hx
        · exact not_inSpan_of_spansDisjoint hDisjDF (hf.inSpan_sub (by decide) h1) hx
        · exact not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hf hSlot h1) hx)
  have hSyncFootNotM : ∀ x, inSpan mData MktOff.size x → ¬ (x.toNat < STACK_MEM_HI.toNat ∨ SyncLegFootprint fData slotIdx x) := fun x hx h =>
    h.elim (fun hlt => by have := hm.1; have := hx.1; omega)
      (fun hs => by
        rcases hs with h1 | h1 | h1 | h1 | h1
        · exact not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (by decide) h1) hx
        · exact not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (by decide) h1) hx
        · exact not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (by decide) h1) hx
        · exact not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub (by decide) h1) hx
        · exact not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot h1) hx)
  have hFinD : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sFin.readU64 (dData + o) = sMid.readU64 (dData + o) := fun o ho =>
    (hd.memEqOutside_readU64 ho hSyKOut fun x hx hm2 => hSyncFootNotD x (hd.inSpan_sub ho hx) (Or.inr hm2)).trans (hS4DKeep o ho)
  have hFinM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sFin.readU64 (mData + o) = sMid.readU64 (mData + o) := fun o ho =>
    (hm.memEqOutside_readU64 ho hSyKOut fun x hx hm2 => hSyncFootNotM x (hm.inSpan_sub ho hx) (Or.inr hm2)).trans (hS4MKeep o ho)
  have hCall : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot true s = .ok sf sFin := by
    unfold Program.settleAndRefreshLeg
    dsimp only [side, rawB, lp] at hOpenB
    refine step_ld8 (step_ld64 (step_ld64 ?_))
    simp only [hOpenB, ↓reduceIte]
    refine step_ld64 (step_ld64 ?_)
    rcases hMidBranch with ⟨hGt, rawGain, s1, hMul, hCr, rfl⟩ | ⟨hNGt, hLt, loss, s1, hMul, hSF, hSt⟩ | ⟨hNGt, hNLt, rfl, rfl, rfl⟩
    · dsimp only [kSide, entryK, side, lp] at hGt
      simp only [hGt, ↓reduceIte]
      exact step_ok hMul (step_ok hCr (step_st64 (step_ok hRealOk (step_st64 (step_ok hSyncOk rfl)))))
    · dsimp only [kSide, entryK, side, lp] at hNGt hLt
      simp only [hNGt, hLt, ↓reduceIte]
      refine step_ok hMul (step_ok hSF ?_)
      by_cases hPos : sf > 0
      · simp only [hPos, ↓reduceIte]
        exact step_ld8 (step_ld64 (by simp only [hSt, show (STATUS_WINDDOWN == STATUS_ACTIVE) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact step_st64 (step_ok hRealOk (step_st64 (step_ok hSyncOk rfl)))))
      · simp only [hPos, ↓reduceIte]
        exact step_st64 (step_ok hRealOk (step_st64 (step_ok hSyncOk rfl)))
    · dsimp only [kSide, entryK, side, lp] at hNGt hNLt
      simp only [hNGt, hNLt, ↓reduceIte]
      exact step_st64 (step_ok hRealOk (step_st64 (step_ok hSyncOk rfl)))
  refine ⟨sf, sFin, hCall,
    by have : s4.stackSp.toNat - 40 ≤ sFin.stackSp.toNat := hSpSyLo; have : sMid.stackSp.toNat = s4.stackSp.toNat := rfl; omega,
    by have : sFin.stackSp.toNat ≤ s4.stackSp.toNat := hSpSyHi; have : sMid.stackSp.toNat = s4.stackSp.toNat := rfl; omega,
    hOutAll,
    fun o ho hsep => (hFinM o ho).trans (hMidM o ho hsep),
    by rw [hFinD DexOff.totalCapital (by decide), hFinD DexOff.totalInsurance (by decide), hFinD DexOff.totalResidual (by decide), hFinD DexOff.totalRewards (by decide), hFinD DexOff.totalBuffer (by decide)]; exact hMid5,
    by rw [hFinM MktOff.realizedPool (by decide), hFinD DexOff.totalResidual (by decide)]; exact hMidMR,
    by rw [hFinM MktOff.insurance (by decide), hFinD DexOff.totalInsurance (by decide)]; exact hMidMI,
    by rw [hFinM MktOff.buffer (by decide), hFinD DexOff.totalBuffer (by decide)]; exact hMidMB,
    by rw [hFinM MktOff.rewardAccrued (by decide), hFinD DexOff.totalRewards (by decide), hMidM MktOff.rewardAccrued (by decide) (by decide), hMidDRew]; exact hRewGe,
    by rw [hFinM MktOff.totalPosPnl (by decide), hFinPnl, hS4Pnl]; exact hMidTP,
    by rw [hFinD DexOff.totalCapital (by decide), hFinCapLk, hS4FKeep PflOff.capital (by decide), hS4FKeep PflOff.totalLockedMm (by decide)]; exact hMidCapDeb,
    by rw [hFinD DexOff.totalCapital (by decide)]; exact hMidDCLe,
    by rw [hFinCapLk, hS4FKeep PflOff.capital (by decide), hS4FKeep PflOff.totalLockedMm (by decide)]; exact hMidFCapLe,
    hFinSide.trans hS4Side, hFinRawB.trans (by rw [hS4LpKeep LegOff.rawBasis (by decide) (by decide)]; exact hMidLp64 LegOff.rawBasis (by decide)),
    by rw [hFinBMm, hS4TM, hS4CM], by rw [hFinBIm, hS4TI, hS4CI], hFinLkLe,
    by rw [hFinCapLk, hS4FKeep PflOff.capital (by decide), hS4FKeep PflOff.totalLockedMm (by decide)]; have := (s.readU64 (dData + DexOff.totalCapital)).toNat_lt; omega,
      hFinMktSy.trans ((readPubkey_eq_of_memEqRange (by have := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1; exact this) fun x hx => by
      have cLM : LegOff.market.toNat = 16 := rfl; have cEK : LegOff.entryK.toNat = 56 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl; have hLp2 := hLpV.2
      exact (mem_writeU64_outside_span s3 _ x _ (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1 fun hin => by
        have b := hx.2; rw [u64_add_toNat_noWrap (a := lp) (b := LegOff.market) (by omega), cLM, h32] at b
        have a := hin.1; rw [u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega), cPP] at a; omega).trans
        (mem_writeU64_outside_span sMid _ x _ (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 fun hin => by
          have b := hx.2; rw [u64_add_toNat_noWrap (a := lp) (b := LegOff.market) (by omega), cLM, h32] at b
          have a := hin.1; rw [u64_add_toNat_noWrap (a := lp) (b := LegOff.entryK) (by omega), cEK] at a; omega)).trans hMidMkt),
    (kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot s4 sFin hf hSlot hSp4Room hSyncOk).1.trans hS4Act⟩

private theorem findLegLoop_succeeds_c (fData mid : UInt64) (s : SvmState) (slotIdx : UInt64)
    (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hFirst : ∀ j : Nat, j < slotIdx.toNat →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 ∨
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ mid) :
    Program.findLegLoop fData mid 0 s = .ok slotIdx s :=
  findLegLoop_eq_of_first fData mid slotIdx s hSlot hAct hMid hFirst

private theorem zeroWordsLoop_succeeds_c :
    ∀ (n : Nat) (base off nWords : UInt64) (s : SvmState),
      nWords.toNat = n → base.toNat + off.toNat + n * 8 < 2 ^ 64 →
      ∃ s', Program.zeroWordsLoop base off nWords s = .ok () s' := by
  intro n; induction n with
  | zero =>
    intro base off nWords s hn _
    have hz : nWords = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    subst hz; unfold Program.zeroWordsLoop; simp only [beq_self_eq_true, ↓reduceDIte]; exact ⟨s, rfl⟩
  | succ k ih =>
    intro base off nWords s hn hNW
    have hne : (nWords == 0) = false := beq_eq_false_iff_ne.mpr (fun hz => by subst hz; simp at hn)
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nWords - 1).toNat = k := by rw [u64_sub_toNat_noWrap (by omega), hn, h1]; omega
    have hOff8 : (off + 8).toNat = off.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
    obtain ⟨s2, hRec⟩ := ih base (off + 8) (nWords - 1) (s.writeU64 (base + off) 0) hSub (by omega)
    refine ⟨s2, by unfold Program.zeroWordsLoop; simp only [hne, Bool.false_eq_true, ↓reduceDIte]; exact step_st64 hRec⟩

private theorem freeLegIfEmpty_total_c {fData slotIdx : UInt64} {s : SvmState}
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlot : slotIdx.toNat < 8) :
    ∃ s', Program.freeLegIfEmpty fData slotIdx s = .ok () s' := by
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hLpN := legPtrAt_u64_eq_c fData slotIdx hFNW hSlot
  unfold Program.freeLegIfEmpty
  by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
  · by_cases hEmp : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
                     s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
                     s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
                     s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
    · obtain ⟨s1, hZ⟩ := zeroWordsLoop_succeeds_c 13 (Program.legPtrAt fData slotIdx) 0 (PflOff.legStride >>> 3) s
        (by decide) (by have : (0 : UInt64).toNat = 0 := rfl; omega)
      exact ⟨s1, step_ld8 (by simp only [hAct, ↓reduceIte]; exact step_ld8 (step_ld64 (step_ld64 (step_ld64 (by simp only [hEmp, ↓reduceIte]; exact hZ)))))⟩
    · have hEmpF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
                    s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
                    s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
                    s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = false := Bool.eq_false_iff.mpr hEmp
      exact ⟨s, step_ld8 (by simp only [hAct, ↓reduceIte]; exact step_ld8 (step_ld64 (step_ld64 (step_ld64 (by simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]; rfl)))))⟩
  · have hActF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = false := Bool.eq_false_iff.mpr hAct
    exact ⟨s, step_ld8 (by simp only [hActF, Bool.false_eq_true, ↓reduceIte]; rfl)⟩

private theorem deriveAdlU64_succeeds_c (oi rawB : UInt64) (s : SvmState)
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ adl s', Program.deriveAdlU64 oi rawB s = .ok adl s' ∧
      adl.toNat ≤ ADL_ONE.toNat ∧
      s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold Program.deriveAdlU64
  by_cases hC : (rawB == 0 || decide (oi ≥ rawB)) = true
  · refine ⟨ADL_ONE, s, by simp only [hC, ↓reduceIte]; rfl, Nat.le_refl _, by omega, Nat.le_refl _, fun _ _ => rfl⟩
  · have hCF : (rawB == 0 || decide (oi ≥ rawB)) = false := Bool.eq_false_iff.mpr hC
    have hRawNe : rawB ≠ 0 := fun h => by rw [h] at hCF; simp at hCF
    have hLt : oi.toNat < rawB.toNat := by
      have hNotGe : ¬ (oi ≥ rawB) := fun hge => by have : decide (oi ≥ rawB) = true := decide_eq_true hge; rw [this] at hCF; simp at hCF
      exact Nat.lt_of_not_ge fun h => hNotGe (UInt64.le_iff_toNat_le.mpr h)
    have hLeOne : ADL_ONE.toNat * oi.toNat / rawB.toNat ≤ ADL_ONE.toNat :=
      MathSpecs.floorMulDiv_le_left ADL_ONE.toNat oi.toNat rawB.toNat (Nat.le_of_lt hLt)
    have hNoOv : ADL_ONE.toNat * oi.toNat / rawB.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLeOne ADL_ONE.toNat_lt
    obtain ⟨adl, s', hMd, hAdlN, hSp, hMem⟩ := Math.mulDiv64_succeeds ADL_ONE oi rawB s hRawNe hNoOv hSpLo
    have hSpB : s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hSp with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    exact ⟨adl, s', by simp only [hCF, Bool.false_eq_true, ↓reduceIte]; exact hMd,
      by rw [hAdlN]; exact hLeOne, hSpB.1, hSpB.2,
      fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩

private theorem closeSingleLegSide_winddown_succeeds_c
    {mData oiOff rawOff adlOff rawB : UInt64} {s : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hOiOff : 208 ≤ oiOff.toNat ∧ oiOff.toNat + 8 ≤ 256)
    (hROff : 208 ≤ rawOff.toNat ∧ rawOff.toNat + 8 ≤ 256)
    (hAdlOff : 208 ≤ adlOff.toNat ∧ adlOff.toNat + 8 ≤ 256)
    (hDisjOR : oiOff.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjOA : oiOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjRA : rawOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ rawOff.toNat)
    (hRawPos : 0 < rawB.toNat)
    (hRawLe : rawB.toNat ≤ (s.readU64 (mData + rawOff)).toNat)
    (hOiLe : (s.readU64 (mData + oiOff)).toNat ≤ (s.readU64 (mData + rawOff)).toNat) :
    let oi0 := s.readU64 (mData + oiOff)
    let r0 := s.readU64 (mData + rawOff)
    let oiRedNat := if oi0.toNat = 0 ∨ r0.toNat = 0 then 0
                    else if rawB.toNat = r0.toNat then oi0.toNat
                    else mulDivNat rawB.toNat oi0.toNat r0.toNat
    ∃ s', Program.closeSingleLegSide mData oiOff rawOff adlOff rawB true s = .ok () s' ∧
      s.stackSp.toNat - 16 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearMktW mData x → s'.mem x = s.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 →
        (o.toNat + 8 ≤ oiOff.toNat ∨ oiOff.toNat + 8 ≤ o.toNat) →
        (o.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ o.toNat) →
        (o.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ o.toNat) →
        s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      s'.readU64 (mData + rawOff) = r0 - rawB ∧
      (s'.readU64 (mData + oiOff)).toNat = oi0.toNat - oiRedNat ∧
      (s'.readU64 (mData + oiOff)).toNat ≤ (s'.readU64 (mData + rawOff)).toNat ∧
      (s'.readU64 (mData + adlOff)).toNat ≤ ADL_ONE.toNat ∧
      (rawB = r0 → (s'.readU64 (mData + oiOff)).toNat = 0 ∧ (s'.readU64 (mData + rawOff)).toNat = 0) := by
  intro oi0 r0 oiRedNat
  have hMSz : MktOff.size.toNat = 464 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hm : MktPtrValid mData := ⟨hMHi, hMNW⟩
  have hRPos : 0 < r0.toNat := Nat.lt_of_lt_of_le hRawPos hRawLe
  have hOiRedEqDiv : oiRedNat = (rawB.toNat * oi0.toNat) / r0.toNat := by
    dsimp only [oiRedNat]
    by_cases hZero : oi0.toNat = 0 ∨ r0.toNat = 0
    · simp only [hZero, ↓reduceIte]; rcases hZero with h0 | h0; rw [h0, Nat.mul_zero, Nat.zero_div]; omega
    · simp only [hZero, ↓reduceIte]; by_cases hEq : rawB.toNat = r0.toNat
      · simp only [hEq, ↓reduceIte]; rw [Nat.mul_comm, Nat.mul_div_cancel _ hRPos]
      · simp only [hEq, ↓reduceIte]; rfl
  have hOiRedLe : oiRedNat ≤ oi0.toNat := by rw [hOiRedEqDiv]; exact singleLegClose_cap_le_oi oi0.toNat rawB.toNat r0.toNat hRawLe
  let r' := r0 - rawB
  have hR'Nat : r'.toNat = r0.toNat - rawB.toNat := u64_sub_toNat_noWrap hRawLe
  have hOiRedStep : ∃ oiRed s1,
      (if oi0 == 0 || r0 == 0 then pure (0 : UInt64)
       else if rawB == r0 then pure oi0
       else Math.mulDiv64 rawB oi0 r0) s = .ok oiRed s1 ∧
      oiRed.toNat = oiRedNat ∧
      s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) := by
    by_cases hZ : (oi0 == 0 || r0 == 0) = true
    · have hOi0 : oi0.toNat = 0 := by
        rcases (Bool.or_eq_true _ _).mp hZ with h | h
        · rw [beq_iff_eq.mp h]; rfl
        · have : r0.toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
          omega
      refine ⟨0, s, by simp only [hZ, ↓reduceIte]; rfl, by dsimp only [oiRedNat]; simp [hOi0], by omega, Nat.le_refl _, fun _ _ => rfl⟩
    · have hZF : (oi0 == 0 || r0 == 0) = false := Bool.eq_false_iff.mpr hZ
      have hOiNe : oi0 ≠ 0 := fun h => hZ (by simp [h]); have hRNe : r0 ≠ 0 := fun h => hZ (by simp [h])
      have hNotZ : ¬ (oi0.toNat = 0 ∨ r0.toNat = 0) := fun h => h.elim (fun h0 => hOiNe (UInt64.toNat_inj.mp h0)) (fun h0 => hRNe (UInt64.toNat_inj.mp h0))
      by_cases hEq : (rawB == r0) = true
      · have hEqN : rawB.toNat = r0.toNat := congrArg UInt64.toNat (beq_iff_eq.mp hEq)
        refine ⟨oi0, s, by simp only [hZF, Bool.false_eq_true, ↓reduceIte, hEq]; rfl, by dsimp only [oiRedNat]; simp [hNotZ, hEqN], by omega, Nat.le_refl _, fun _ _ => rfl⟩
      · have hEqF : (rawB == r0) = false := Bool.eq_false_iff.mpr hEq
        have hNeN : rawB.toNat ≠ r0.toNat := fun h => hEq (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
        have hMdLe : (rawB.toNat * oi0.toNat) / r0.toNat ≤ oi0.toNat := singleLegClose_cap_le_oi oi0.toNat rawB.toNat r0.toNat hRawLe
        obtain ⟨oiRed, s1, hMd, hRedN, hSp, hMem⟩ := Math.mulDiv64_succeeds rawB oi0 r0 s hRNe (Nat.lt_of_le_of_lt hMdLe oi0.toNat_lt) (by omega)
        have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
          rcases hSp with he | he
          · rw [he]; omega
          · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
        refine ⟨oiRed, s1, by simp only [hZF, Bool.false_eq_true, ↓reduceIte, hEqF]; exact hMd, by dsimp only [oiRedNat]; simp only [hNotZ, hNeN, ↓reduceIte]; exact hRedN,
          hSp1B.1, hSp1B.2, fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
  obtain ⟨oiRed, s1, hOiRedOk, hOiRedN, hSp1Lo, hSp1Hi, hMem1⟩ := hOiRedStep
  have hOiRedLeU : oiRed.toNat ≤ oi0.toNat := by rw [hOiRedN]; exact hOiRedLe
  let oi' := oi0 - oiRed
  have hOi'Nat : oi'.toNat = oi0.toNat - oiRedNat := by rw [u64_sub_toNat_noWrap hOiRedLeU, hOiRedN]
  have hOi'LeR' : oi'.toNat ≤ r'.toNat := by rw [hOi'Nat, hOiRedEqDiv, hR'Nat]; exact singleLegClose_oi_le_raw oi0.toNat rawB.toNat r0.toNat hRawPos hRawLe hOiLe
  have hLastZero : rawB = r0 → oi'.toNat = 0 ∧ r'.toNat = 0 := fun hEq => by rw [hOi'Nat, hOiRedEqDiv, hR'Nat, hEq]; exact singleLegClose_last_leg_zeroes oi0.toNat r0.toNat hRPos hOiLe
  let sW1 := s1.writeU64 (mData + oiOff) oi'
  let sW2 := sW1.writeU64 (mData + rawOff) r'
  have hW2Sp : sW2.stackSp = s1.stackSp := rfl
  obtain ⟨adl', sAd, hAdOk, hAdLe, hSpAdLo, hSpAdHi, hAdMem⟩ := deriveAdlU64_succeeds_c oi' r' sW2 (by rw [hW2Sp]; omega) (by rw [hW2Sp]; omega)
  let sFin := sAd.writeU64 (mData + adlOff) adl'
  have hMONW := u64_add_toNat_noWrap (a := mData) (b := oiOff) (by omega)
  have hMRNW := u64_add_toNat_noWrap (a := mData) (b := rawOff) (by omega)
  have hMANW := u64_add_toNat_noWrap (a := mData) (b := adlOff) (by omega)
  have hInCM : ∀ o : UInt64, 208 ≤ o.toNat ∧ o.toNat + 8 ≤ 256 → ∀ x, inSpan (mData + o) 8 x → ClearMktW mData x := fun o ho x hx =>
    Or.inr (Or.inl (by unfold inSpan at hx ⊢; have h208 : (208 : UInt64).toNat = 208 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
                       rw [u64_add_toNat_noWrap (by omega)] at hx; rw [u64_add_toNat_noWrap (by omega)]; exact ⟨by omega, by omega⟩))
  have hFinOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearMktW mData x → sFin.mem x = s.mem x := fun x hx hnm => by
    rw [mem_writeU64_outside_span sAd _ x adl' (by omega) (fun hi => hnm (hInCM adlOff hAdlOff x hi)), hAdMem x hx,
        mem_writeU64_outside_span sW1 _ x r' (by omega) (fun hi => hnm (hInCM rawOff hROff x hi)),
        mem_writeU64_outside_span s1 _ x oi' (by omega) (fun hi => hnm (hInCM oiOff hOiOff x hi)), hMem1 x hx]
  have hFinKeep : ∀ o : UInt64, o.toNat + 8 ≤ 464 →
      (o.toNat + 8 ≤ oiOff.toNat ∨ oiOff.toNat + 8 ≤ o.toNat) →
      (o.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ o.toNat) →
      (o.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ o.toNat) →
      sFin.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hso hsr hsa => by
    have hmo := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx => by
      have c8 : (8 : UInt64).toNat = 8 := rfl
      have hx1 := hx.1; have hx2 := hx.2; rw [hmo] at hx1 hx2
      rw [mem_writeU64_outside_span sAd _ x adl' (by omega) (fun hin => by have a := hin.1; have b := hin.2; rw [hMANW] at a b; rcases hsa with _ | _ <;> omega),
          hAdMem x (by have := (hm.inSpan_sub ho hx).1; omega),
          mem_writeU64_outside_span sW1 _ x r' (by omega) (fun hin => by have a := hin.1; have b := hin.2; rw [hMRNW] at a b; rcases hsr with _ | _ <;> omega),
          mem_writeU64_outside_span s1 _ x oi' (by omega) (fun hin => by have a := hin.1; have b := hin.2; rw [hMONW] at a b; rcases hso with _ | _ <;> omega),
          hMem1 x (by have := (hm.inSpan_sub ho hx).1; omega)]
  have hFinR : sFin.readU64 (mData + rawOff) = r' := by
    have h1 : sFin.readU64 (mData + rawOff) = sAd.readU64 (mData + rawOff) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span sAd _ x adl' (by omega) fun hin => by
        have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjRA with d | d <;> omega
    rw [h1, readU64_eq_of_memEqRange (by omega) fun x hx => hAdMem x (by have := hx.1; omega)]; exact SvmState.readU64_writeU64_same _ _ _
  have hFinOi : sFin.readU64 (mData + oiOff) = oi' := by
    have h1 : sFin.readU64 (mData + oiOff) = sAd.readU64 (mData + oiOff) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span sAd _ x adl' (by omega) fun hin => by
        have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjOA with d | d <;> omega
    have h2 : sAd.readU64 (mData + oiOff) = sW2.readU64 (mData + oiOff) := readU64_eq_of_memEqRange (by omega) fun x hx => hAdMem x (by have := hx.1; omega)
    have h3 : sW2.readU64 (mData + oiOff) = sW1.readU64 (mData + oiOff) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span sW1 _ x r' (by omega) fun hin => by
        have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjOR with d | d <;> omega
    rw [h1, h2, h3]; exact SvmState.readU64_writeU64_same _ _ _
  have hFinAdl : sFin.readU64 (mData + adlOff) = adl' := SvmState.readU64_writeU64_same _ _ _
  have hFinSp : sFin.stackSp = sAd.stackSp := rfl
  rw [hW2Sp] at hSpAdLo hSpAdHi
  refine ⟨sFin, ?_, by rw [hFinSp]; omega, by rw [hFinSp]; omega, hFinOut, hFinKeep, hFinR, by rw [hFinOi]; exact hOi'Nat,
    by rw [hFinOi, hFinR]; exact hOi'LeR', by rw [hFinAdl]; exact hAdLe, fun hEq => by rw [hFinOi, hFinR]; exact hLastZero hEq⟩
  have hSubR : (checkedSub64 r0 rawB) s = .ok r' s := (checkedSub64_ok_iff ..).mpr ⟨hRawLe, rfl, hR'Nat, rfl⟩
  have hSubOi : (checkedSub64 oi0 oiRed) s1 = .ok oi' s1 := (checkedSub64_ok_iff ..).mpr ⟨hOiRedLeU, rfl, u64_sub_toNat_noWrap hOiRedLeU, rfl⟩
  have hTailStores : (do storeU64 mData oiOff oi'; storeU64 mData rawOff r'; storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () sFin :=
    step_st64 (step_st64 (step_ok hAdOk ((storeU64_ok_iff mData adlOff adl' () sAd sFin).mpr rfl)))
  unfold Program.closeSingleLegSide
  refine step_ld64 (step_ld64 ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine step_ok hSubR ?_
  dsimp only [oi0, r0] at hOiRedOk hSubOi ⊢
  by_cases hZ : (s.readU64 (mData + oiOff) == 0 || s.readU64 (mData + rawOff) == 0) = true
  · simp only [hZ, ↓reduceIte] at hOiRedOk ⊢; exact step_ok hOiRedOk (step_ok hSubOi hTailStores)
  · have hZF : (s.readU64 (mData + oiOff) == 0 || s.readU64 (mData + rawOff) == 0) = false := Bool.eq_false_iff.mpr hZ
    simp only [hZF, Bool.false_eq_true, ↓reduceIte] at hOiRedOk ⊢
    by_cases hEq : (rawB == s.readU64 (mData + rawOff)) = true
    · simp only [hEq, ↓reduceIte] at hOiRedOk ⊢; exact step_ok hOiRedOk (step_ok hSubOi hTailStores)
    · have hEqF : (rawB == s.readU64 (mData + rawOff)) = false := Bool.eq_false_iff.mpr hEq
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hOiRedOk ⊢; exact step_ok hOiRedOk (step_ok hSubOi hTailStores)

private theorem op13_freeLeg_finPnl {fData slotIdx : UInt64} {sSy2 sFin : SvmState}
    (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8)
    (hActNZ : sSy2.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hFrOk : Program.freeLegIfEmpty fData slotIdx sSy2 = .ok () sFin) :
    (if sFin.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 then 0
     else (sFin.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat) =
      (sSy2.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hSlot
  unfold Program.freeLegIfEmpty at hFrOk
  have hFrOk := bind_loadU8_ok hFrOk
  simp only [bne_iff_ne.mpr hActNZ, ↓reduceIte] at hFrOk
  have hFrOk := bind_loadU8_ok hFrOk; have hFrOk := bind_loadU64_ok hFrOk
  have hFrOk := bind_loadU64_ok hFrOk; have hFrOk := bind_loadU64_ok hFrOk
  by_cases hEmp : (sSy2.readU8 (lp + LegOff.side) == SIDE_FLAT &&
                   sSy2.readU64 (lp + LegOff.rawBasis) == 0 &&
                   sSy2.readU64 (lp + LegOff.posPnl) == 0 &&
                   sSy2.readU64 (lp + LegOff.lockedMm) == 0) = true
  · have hEmp' : (sSy2.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
                  sSy2.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
                  sSy2.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
                  sSy2.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true := hEmp
    simp only [hEmp', ↓reduceIte] at hFrOk
    have hP0 : sSy2.readU64 (lp + LegOff.posPnl) = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hEmp; exact hEmp.1.2
    have hA0 : sFin.readU8 (lp + LegOff.active) = 0 := by
      unfold Program.zeroWordsLoop at hFrOk
      split at hFrOk
      · rename_i h0; exact absurd h0 (by decide)
      · rw [bind_ok_iff] at hFrOk; rcases hFrOk with ⟨_, s0, hSt0, hRest⟩
        rw [storeU64_ok_iff] at hSt0; subst s0
        have hNWrest : (lp + (0 + 8)).toNat + ((PflOff.legStride >>> 3) - 1).toNat * 8 ≤ 2 ^ 64 := by
          have h2 : ((PflOff.legStride >>> 3) - 1 : UInt64).toNat = 12 := by decide
          have h3 : (lp + 8).toNat = lp.toNat + 8 := (hLpV.off_noWrap (off := 8) (w := 8) (by decide) (by decide)).1
          have hL2 : lp.toNat + PflOff.legStride.toNat < 2 ^ 64 := hLpV.2
          have : PflOff.legStride.toNat = 104 := rfl; rw [show (0 + 8 : UInt64) = 8 from rfl, h3, h2]; omega
        have hOutRest := zeroWordsLoop_writesWithin lp (0 + 8) ((PflOff.legStride >>> 3) - 1) hNWrest (by decide) _ () sFin hRest
        have hNotIn : ¬ inSpanNat (lp + (0 + 8)) (((PflOff.legStride >>> 3) - 1).toNat * 8) (lp + LegOff.active) := by
          unfold inSpanNat
          have h3 : (lp + 8).toNat = lp.toNat + 8 := (hLpV.off_noWrap (off := 8) (w := 8) (by decide) (by decide)).1
          have hAct0 : lp + LegOff.active = lp := by change lp + 0 = lp; exact u64_add_0 lp
          rw [show (0 + 8 : UInt64) = 8 from rfl, h3, hAct0]; omega
        change sFin.mem (lp + LegOff.active) = 0
        rw [hOutRest (lp + LegOff.active) hNotIn]
        change (sSy2.writeU64 (lp + 0) 0).mem (lp + 0) = 0
        unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8; simp
    simp only [show sFin.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = 0 from hA0, ↓reduceIte, show sSy2.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) = 0 from hP0]; rfl
  · have hEmpF : (sSy2.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
                  sSy2.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
                  sSy2.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
                  sSy2.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = false := Bool.eq_false_iff.mpr hEmp
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hFrOk
    rcases hFrOk with ⟨_, hEq⟩; subst sFin
    simp only [hActNZ, ↓reduceIte]

private theorem op13_step4_to_t3 {dData mData fData slotIdx : UInt64} {s sClk sSet sCls : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hSlot : slotIdx.toNat < 8)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hActGe1 : 1 ≤ (sSet.readU64 (mData + MktOff.activeLegs)).toNat)
    (hSetOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sSet.mem x = sClk.mem x)
    (hClsOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearMktW mData x → sCls.mem x = sSet.mem x)
    (hClkHi : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sClk.mem x = s.mem x)
    (hClsAct : sCls.readU64 (mData + MktOff.activeLegs) = sSet.readU64 (mData + MktOff.activeLegs))
    (hActNZ : sSet.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hSetMkt : readPubkey sSet (Program.legPtrAt fData slotIdx + LegOff.market) = readPubkey sClk (Program.legPtrAt fData slotIdx + LegOff.market)) :
    let lp := Program.legPtrAt fData slotIdx
    ∃ sT3 : SvmState,
      (do storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0; Program.subU64At mData MktOff.activeLegs 1) sCls = .ok () sT3 ∧
      sT3.stackSp = sCls.stackSp ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sT3.mem x = s.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 976 → (o.toNat + 8 ≤ 144 ∨ (o.toNat + 8 ≤ 144 + slotIdx.toNat * 104) ∨ 144 + (slotIdx.toNat + 1) * 104 ≤ o.toNat) → sT3.readU64 (fData + o) = sSet.readU64 (fData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 104 → (o.toNat + 8 ≤ 1 ∨ (2 ≤ o.toNat ∧ o.toNat + 8 ≤ 48) ∨ 56 ≤ o.toNat) → sT3.readU64 (lp + o) = sSet.readU64 (lp + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) → sT3.readU64 (mData + o) = sCls.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → sT3.readU64 (dData + o) = sSet.readU64 (dData + o)) ∧
      sT3.readU8 (lp + LegOff.active) ≠ 0 ∧
      sT3.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      sT3.readU64 (lp + LegOff.rawBasis) = 0 ∧
      readPubkey sT3 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      (sT3.readU64 (mData + MktOff.activeLegs)).toNat = (sSet.readU64 (mData + MktOff.activeLegs)).toNat - 1 := by
  intro lp
  have hLpV := legPtrAt_spanValid hf hSlot
  have hdHi := hd.1; have hmHi := hm.1; have hfHi := hf.1
  have hdN := hd.2; have hmN := hm.2; have hfN := hf.2
  have hDSz : DexOff.size.toNat = 136 := rfl; have hMSz : MktOff.size.toNat = 464 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have cStr : PflOff.legStride.toNat = 104 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have cLA : LegOff.active.toNat = 0 := rfl; have cLS : LegOff.side.toNat = 1 := rfl
  have cLM : LegOff.market.toNat = 16 := rfl; have cLR : LegOff.rawBasis.toNat = 48 := rfl
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq_c fData slotIdx hfN hSlot
  have hLp2 : lp.toNat + 104 < 2 ^ 64 := by have := hLpV.2; rw [cStr] at this; exact this
  have hSubSide1 : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) := ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1]; omega⟩
  have hLpSideInPfl : inSpan fData PflOff.size (lp + LegOff.side) := legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (w := 1) (by decide) hSubSide1)
  have hClsOutF : ∀ x, inSpan fData PflOff.size x → sCls.mem x = sSet.mem x := fun x hx =>
    hClsOut x (by have := hx.1; omega) (fun hcm => not_inSpan_of_spansDisjoint hDisjMF hx (clearMktW_sub hm hcm))
  have hClsOutD : ∀ x, inSpan dData DexOff.size x → sCls.mem x = sSet.mem x := fun x hx =>
    hClsOut x (by have := hx.1; omega) (fun hcm => not_inSpan_of_spansDisjoint hDisjDM (clearMktW_sub hm hcm) hx)
  let sT1 := sCls.writeU8 (lp + LegOff.side) SIDE_FLAT
  let sT2 := sT1.writeU64 (lp + LegOff.rawBasis) 0
  let sT3 := sT2.writeU64 (mData + MktOff.activeLegs) (sT2.readU64 (mData + MktOff.activeLegs) - 1)
  have hT2Act : sT2.readU64 (mData + MktOff.activeLegs) = sSet.readU64 (mData + MktOff.activeLegs) := by
    have hT2a : sT2.readU64 (mData + MktOff.activeLegs) = sCls.readU64 (mData + MktOff.activeLegs) :=
      readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.activeLegs) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        (mem_writeU64_outside_span sT1 _ x _ (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          fun hi => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hi)) (hm.inSpan_sub (off := MktOff.activeLegs) (w := 8) (by decide) hx)).trans
        (mem_writeU8_ne sCls _ x _ fun heq => not_inSpan_of_spansDisjoint hDisjMF (by subst heq; exact hLpSideInPfl) (hm.inSpan_sub (off := MktOff.activeLegs) (w := 8) (by decide) hx))
    rw [hT2a, hClsAct]
  have hSubActOk : Program.subU64At mData MktOff.activeLegs 1 sT2 = .ok () sT3 :=
    (prog_subU64At_ok_iff ..).mpr ⟨by rw [hT2Act]; exact hActGe1, rfl⟩
  have hT3Mkt : readPubkey sT3 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) := by
    have hMktNW : (lp + LegOff.market).toNat + 32 ≤ 2 ^ 64 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
    have hT3S : readPubkey sT3 (lp + LegOff.market) = readPubkey sSet (lp + LegOff.market) :=
      readPubkey_eq_of_memEqRange hMktNW fun x hx =>
        (mem_writeU64_outside_span sT2 _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 fun hi =>
          not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (w := 32) (by decide) hx)) (hm.inSpan_sub (by decide) hi)).trans
        ((mem_writeU64_outside_span sT1 _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
          (spanValid_field_disj hLpV (w1 := 32) (w2 := 8) (by decide) (by decide) (by decide) hx)).trans
        ((mem_writeU8_ne sCls _ x _ fun heq =>
          absurd (by subst heq; exact ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1]; omega⟩)
            (spanValid_field_disj hLpV (w1 := 32) (w2 := 1) (by decide) (by decide) (by decide) hx)).trans
        (hClsOutF x (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (w := 32) (by decide) hx)))))
    exact hT3S.trans (hSetMkt.trans (readPubkey_eq_of_memEqRange hMktNW fun x hx => hClkHi x (Nat.le_trans hfHi (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (w := 32) (by decide) hx)).1)))
  have hT3_mem_cls : ∀ x, ¬ inSpan (mData + MktOff.activeLegs) 8 x → ¬ inSpan (lp + LegOff.rawBasis) 8 x →
      x ≠ lp + LegOff.side → sT3.mem x = sCls.mem x := fun x hM hR hS => by
    dsimp only [sT3, sT2, sT1]
    rw [mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.activeLegs) (w := 8) (by decide) (by decide)).2.1 hM,
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 hR,
        mem_writeU8_ne sCls _ x _ hS]
  refine ⟨sT3, step_st8 (step_st64 hSubActOk), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT3Mkt, ?_⟩
  · intro x hx hnd hnm hnp
    rw [hT3_mem_cls x (fun hi => hnm (Or.inr (Or.inr (Or.inl hi))))
          (fun hi => hnp (Or.inr (Or.inr (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hi))))
          (fun e => hnp (Or.inr (Or.inr (by subst e; exact hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide) hSubSide1)))),
        hClsOut x hx hnm, hSetOut x hx hnd hnm hnp, hClkHi x hx]
  · intro o ho hsep; exact readU64_eq_of_memEqRange (hf.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx => by
      have hAddF := u64_add_toNat_noWrap (a := fData) (b := o) (by omega)
      have hAddR := u64_add_toNat_noWrap (a := lp) (b := LegOff.rawBasis) (by omega)
      have hAddS := u64_add_toNat_noWrap (a := lp) (b := LegOff.side) (by omega)
      refine (hT3_mem_cls x
        (fun hi => not_inSpan_of_spansDisjoint hDisjMF (hf.inSpan_sub ho hx) (hm.inSpan_sub (off := MktOff.activeLegs) (w := 8) (by decide) hi))
        (fun hi => by have a := hx.1; have b := hx.2; have c := hi.1; have d := hi.2; rw [hAddF] at a b; rw [h8] at b; rw [hAddR] at c d; rw [h8] at d; rcases hsep with _ | _ | _ <;> omega)
        (fun e => by subst e; have a := hx.1; have b := hx.2; rw [hAddF, hAddS] at a b; rw [h8] at b; rcases hsep with _ | _ | _ <;> omega)).trans ?_
      exact hClsOutF x (hf.inSpan_sub ho hx)
  · intro o ho hsep; exact readU64_eq_of_memEqRange (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx => by
      have hAddO := u64_add_toNat_noWrap (a := lp) (b := o) (by omega)
      have hAddS := u64_add_toNat_noWrap (a := lp) (b := LegOff.side) (by omega)
      refine (hT3_mem_cls x
        (fun hi => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (off := MktOff.activeLegs) (w := 8) (by decide) hi))
        (spanValid_field_disj hLpV (w1 := 8) (w2 := 8) ho (by decide) (by unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, cLR, h8]; rcases hsep with _ | ⟨_, _⟩ | _ <;> omega) hx)
        (fun e => by subst e; have a := hx.1; have b := hx.2; rw [hAddO, hAddS] at a b; rw [h8] at b; rcases hsep with _ | ⟨_, _⟩ | _ <;> omega)).trans ?_
      exact hClsOutF x (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub ho hx))
  · intro o ho hsep; exact readU64_eq_of_memEqRange (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hT3_mem_cls x
        (spanValid_field_disj hm ho (by decide) (by unfold FieldSpan.disjoint; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hsep) hx)
        (fun hi => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hi)) (hm.inSpan_sub ho hx))
        (fun e => not_inSpan_of_spansDisjoint hDisjMF (by subst e; exact hLpSideInPfl) (hm.inSpan_sub ho hx))
  · intro o ho; exact readU64_eq_of_memEqRange (hd.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      (hT3_mem_cls x
        (fun hi => not_inSpan_of_spansDisjoint hDisjDM (hm.inSpan_sub (off := MktOff.activeLegs) (w := 8) (by decide) hi) (hd.inSpan_sub ho hx))
        (fun hi => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hi)) (hd.inSpan_sub ho hx))
        (fun e => not_inSpan_of_spansDisjoint hDisjDF (by subst e; exact hLpSideInPfl) (hd.inSpan_sub ho hx))).trans
      (hClsOutD x (hd.inSpan_sub ho hx))
  · have hActIn1 : inSpan (lp + LegOff.active) 1 (lp + LegOff.active) := ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1]; omega⟩
    have h1a : sT3.readU8 (lp + LegOff.active) = sSet.readU8 (lp + LegOff.active) :=
      (hT3_mem_cls (lp + LegOff.active)
        (fun hi => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (w := 1) (by decide) hActIn1)) (hm.inSpan_sub (by decide) hi))
        (spanValid_field_disj hLpV (w1 := 1) (by decide) (by decide) (by decide) hActIn1)
        (fun e => by have := congrArg UInt64.toNat e; rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), cLA, cLS] at this; omega)).trans
      (hClsOutF _ (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (w := 1) (by decide) hActIn1)))
    rw [h1a]; exact hActNZ
  · exact (mem_writeU64_outside_span sT2 _ _ _ (hm.off_noWrap (by decide) (by decide)).2.1 fun hi => not_inSpan_of_spansDisjoint hDisjMF hLpSideInPfl (hm.inSpan_sub (by decide) hi)).trans
      ((mem_writeU64_outside_span sT1 _ _ _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (w1 := 1) (by decide) (by decide) (by decide) hSubSide1)).trans (mem_writeU8_same sCls _ _))
  · exact (readU64_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1 fun x hx => mem_writeU64_outside_span sT2 _ x _ (hm.off_noWrap (by decide) (by decide)).2.1
      fun hi => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) hi)).trans (SvmState.readU64_writeU64_same sT1 _ _)
  · show (sT3.readU64 (mData + MktOff.activeLegs)).toNat = (sSet.readU64 (mData + MktOff.activeLegs)).toNat - 1
    have h1_le : (1 : UInt64).toNat ≤ (sSet.readU64 (mData + MktOff.activeLegs)).toNat := by rw [h1]; exact hActGe1
    rw [SvmState.readU64_writeU64_same, hT2Act, u64_sub_toNat_noWrap h1_le, h1]

private theorem op13_settle_to_cls {dData mData fData slotIdx : UInt64} {s : SvmState}
    (hSpLo : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi : STACK_MEM_HI.toNat ≤ dData.toNat) (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hPflHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hWD : s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)
    (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hFirst : ∀ j : Nat, j < slotIdx.toNat →
        s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ s.readU64 (mData + MktOff.marketId))
    (hSideNe : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hAdlLLe : (s.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe : (s.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hPnlLeT : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hBGe : (s.readU64 (mData + MktOff.buffer)).toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hRewGe : (s.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s.readU64 (dData + DexOff.totalRewards)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64)
    (hFCapLeD : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
      (s.readU64 (dData + DexOff.totalCapital)).toNat)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hSyncB : LegSyncBounds mData fData slotIdx (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)) s)
    (hRawLeSide : let lp := Program.legPtrAt fData slotIdx
      let rOff := if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort
      (s.readU64 (lp + LegOff.rawBasis)).toNat ≤ (s.readU64 (mData + rOff)).toNat)
    (hOiLeSide : let lp := Program.legPtrAt fData slotIdx
      let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
      (s.readU64 (mData + if isL then MktOff.oiLong else MktOff.oiShort)).toNat ≤
        (s.readU64 (mData + if isL then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat) :
    let lp := Program.legPtrAt fData slotIdx
    let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
    let oiOff := if isL then MktOff.oiLong else MktOff.oiShort
    let rOff := if isL then MktOff.rawBasisLong else MktOff.rawBasisShort
    let otherOiOff := if isL then MktOff.oiShort else MktOff.oiLong
    let otherROff := if isL then MktOff.rawBasisShort else MktOff.rawBasisLong
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide0 := s.readU64 (mData + oiOff)
    let rSide0 := s.readU64 (mData + rOff)
    let posPnl0 := s.readU64 (lp + LegOff.posPnl)
    let oiRedNat := if oiSide0.toNat = 0 ∨ rSide0.toNat = 0 then 0
                    else if rawB.toNat = rSide0.toNat then oiSide0.toNat
                    else mulDivNat rawB.toNat oiSide0.toNat rSide0.toNat
    ∃ (sfSet : UInt64) (sClk sSet sCls : SvmState),
      Program.getClockSlot s = .ok s.slot sClk ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sClk.mem x = s.mem x) ∧
      Program.findLegLoop fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotIdx sClk ∧
      sClk.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      sClk.readU64 (lp + LegOff.rawBasis) = rawB ∧
      sClk.readU8 (mData + MktOff.status) = STATUS_WINDDOWN ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → sClk.readU64 (dData + o) = s.readU64 (dData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → sClk.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 976 → sClk.readU64 (fData + o) = s.readU64 (fData + o)) ∧
      sClk.readU64 (lp + LegOff.posPnl) = posPnl0 ∧
      sClk.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) ∧
      sClk.readU64 (lp + LegOff.cachedIm) = s.readU64 (lp + LegOff.cachedIm) ∧
      Program.settleAndRefreshLeg dData mData fData slotIdx s.slot true sClk = .ok sfSet sSet ∧
      Program.closeSingleLegSide mData oiOff rOff (if isL then MktOff.adlLong else MktOff.adlShort) rawB true sSet = .ok () sCls ∧
      40 ≤ sCls.stackSp.toNat ∧ sCls.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      sSet.readU8 (lp + LegOff.active) ≠ 0 ∧
      readPubkey sSet (lp + LegOff.market) = readPubkey sClk (lp + LegOff.market) ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sSet.mem x = sClk.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sSet.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearMktW mData x → sCls.mem x = sSet.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 208 ∨ 256 ≤ o.toNat) → sCls.readU64 (mData + o) = sSet.readU64 (mData + o)) ∧
      sCls.readU64 (mData + rOff) = rSide0 - rawB ∧
      (sCls.readU64 (mData + oiOff)).toNat = oiSide0.toNat - oiRedNat ∧
      (sCls.readU64 (mData + oiOff)).toNat ≤ (sCls.readU64 (mData + rOff)).toNat ∧
      (rawB = rSide0 → (sCls.readU64 (mData + oiOff)).toNat = 0) ∧
      (sCls.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
      (sCls.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat ∧
      sCls.readU64 (mData + otherOiOff) = sSet.readU64 (mData + otherOiOff) ∧
      sCls.readU64 (mData + otherROff) = sSet.readU64 (mData + otherROff) ∧
      sSet.readU64 (mData + otherOiOff) = s.readU64 (mData + otherOiOff) ∧
      sSet.readU64 (mData + otherROff) = s.readU64 (mData + otherROff) ∧
      ((sSet.readU64 (dData + DexOff.totalCapital)).toNat + (sSet.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sSet.readU64 (dData + DexOff.totalResidual)).toNat + (sSet.readU64 (dData + DexOff.totalRewards)).toNat +
        (sSet.readU64 (dData + DexOff.totalBuffer)).toNat =
        (sClk.readU64 (dData + DexOff.totalCapital)).toNat + (sClk.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sClk.readU64 (dData + DexOff.totalResidual)).toNat + (sClk.readU64 (dData + DexOff.totalRewards)).toNat +
        (sClk.readU64 (dData + DexOff.totalBuffer)).toNat) ∧
      (sSet.readU64 (mData + MktOff.realizedPool)).toNat ≤ (sSet.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (sSet.readU64 (mData + MktOff.insurance)).toNat ≤ (sSet.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (sSet.readU64 (mData + MktOff.buffer)).toNat ≤ (sSet.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (sSet.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (sSet.readU64 (dData + DexOff.totalRewards)).toNat ∧
      ((sSet.readU64 (mData + MktOff.totalPosPnl)).toNat + (sClk.readU64 (lp + LegOff.posPnl)).toNat =
        (sClk.readU64 (mData + MktOff.totalPosPnl)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat) ∧
      ((sClk.readU64 (dData + DexOff.totalCapital)).toNat - (sSet.readU64 (dData + DexOff.totalCapital)).toNat =
        ((sClk.readU64 (fData + PflOff.capital)).toNat + (sClk.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (sSet.readU64 (dData + DexOff.totalCapital)).toNat ≤ (sClk.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (sClk.readU64 (fData + PflOff.capital)).toNat + (sClk.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (if sSet.readU64 (fData + PflOff.totalMm) ≥ sSet.readU64 (lp + LegOff.cachedMm)
       then (sSet.readU64 (fData + PflOff.totalMm) - sSet.readU64 (lp + LegOff.cachedMm)).toNat else 0) =
        (if sClk.readU64 (fData + PflOff.totalMm) ≥ sClk.readU64 (lp + LegOff.cachedMm)
         then (sClk.readU64 (fData + PflOff.totalMm) - sClk.readU64 (lp + LegOff.cachedMm)).toNat else 0) ∧
      (if sSet.readU64 (fData + PflOff.totalIm) ≥ sSet.readU64 (lp + LegOff.cachedIm)
       then (sSet.readU64 (fData + PflOff.totalIm) - sSet.readU64 (lp + LegOff.cachedIm)).toNat else 0) =
        (if sClk.readU64 (fData + PflOff.totalIm) ≥ sClk.readU64 (lp + LegOff.cachedIm)
         then (sClk.readU64 (fData + PflOff.totalIm) - sClk.readU64 (lp + LegOff.cachedIm)).toNat else 0) ∧
      (sSet.readU64 (lp + LegOff.lockedMm)).toNat ≤ (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
  intro lp isL oiOff rOff otherOiOff otherROff rawB oiSide0 rSide0 posPnl0 oiRedNat
  have hd : DexPtrValid dData := ⟨hDexHi, hDNW⟩
  have hm : MktPtrValid mData := ⟨hMktHi, hMNW⟩
  have hf : PflPtrValid fData := ⟨hPflHi, hFNW⟩
  have hLpV := legPtrAt_spanValid hf hSlot
  have hDSz : DexOff.size.toNat = 136 := rfl; have hMSz : MktOff.size.toNat = 464 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  let sideU := s.readU8 (lp + LegOff.side)
  obtain ⟨sClk, hClkOk, hClkSp, hClkHi⟩ := program_getClockSlot_succeeds_c s (by omega) hSpHi
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hClkSp]; have : (40 : UInt64).toNat = 40 := rfl; exact u64_sub_toNat_noWrap (by omega)
  have hdHi := hDexHi; have hmHi := hMktHi; have hfHi := hPflHi
  have hdN := hDNW; have hmN := hMNW; have hfN := hFNW
  have hClkM64 : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sClk.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    readU64_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hClkD64 : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sClk.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho =>
    readU64_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hClkF64 : ∀ o : UInt64, o.toNat + 8 ≤ 976 → sClk.readU64 (fData + o) = s.readU64 (fData + o) := fun o ho =>
    readU64_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hClkL64 : ∀ j < 8, ∀ o : UInt64, o.toNat + 8 ≤ 104 → sClk.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + o) = s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun j hj o ho => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hVj := legPtrAt_spanValid hf hjU; have hStride : PflOff.legStride.toNat = 104 := rfl
    have hAdd := hVj.off_noWrap (off := o) (w := 8) (by omega) (by decide)
    have hSub := legPtrAt_inSpan_pfl hf hjU (hVj.inSpan_sub (off := o) (w := 8) (by omega) ⟨Nat.le_refl _, by rw [hAdd.1, h8]; omega⟩)
    exact readU64_of_eqHi hClkHi (by rw [hAdd.1]; have := hSub.1; omega) hAdd.2.1
  have hClkL8 : ∀ j < 8, ∀ o : UInt64, o.toNat < 104 → sClk.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + o) = s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun j hj o ho => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hVj := legPtrAt_spanValid hf hjU; have hStride : PflOff.legStride.toNat = 104 := rfl
    have hAdd := hVj.off_noWrap (off := o) (w := 1) (by omega) (by decide)
    have hSub := legPtrAt_inSpan_pfl hf hjU (hVj.inSpan_sub (off := o) (w := 1) (by omega) ⟨Nat.le_refl _, by rw [hAdd.1, h1]; omega⟩)
    exact hClkHi _ (by have := hSub.1; omega)
  have hClkFind : Program.findLegLoop fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotIdx sClk := by
    rw [hClkM64 MktOff.marketId (by decide)]
    exact findLegLoop_succeeds_c fData _ sClk slotIdx hSlot
      (by have h := hClkL8 slotIdx.toNat hSlot LegOff.active (by decide); rw [UInt64.ofNat_toNat] at h; rw [h]; exact hAct)
      (by have h := hClkL64 slotIdx.toNat hSlot LegOff.marketId (by decide); rw [UInt64.ofNat_toNat] at h; exact h.trans hMid)
      (fun j hj => by rw [hClkL8 j (by omega) LegOff.active (by decide), hClkL64 j (by omega) LegOff.marketId (by decide)]; exact hFirst j hj)
  have hClkSide : sClk.readU8 (lp + LegOff.side) = sideU := by have h := hClkL8 slotIdx.toNat hSlot LegOff.side (by decide); rw [UInt64.ofNat_toNat] at h; exact h
  have hClkRawB : sClk.readU64 (lp + LegOff.rawBasis) = rawB := by have h := hClkL64 slotIdx.toNat hSlot LegOff.rawBasis (by decide); rw [UInt64.ofNat_toNat] at h; exact h
  have hClkPnl0 : sClk.readU64 (lp + LegOff.posPnl) = posPnl0 := by have h := hClkL64 slotIdx.toNat hSlot LegOff.posPnl (by decide); rw [UInt64.ofNat_toNat] at h; exact h
  have hClkLk0 : sClk.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by have h := hClkL64 slotIdx.toNat hSlot LegOff.lockedMm (by decide); rw [UInt64.ofNat_toNat] at h; exact h
  have hClkCM0 : sClk.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) := by have h := hClkL64 slotIdx.toNat hSlot LegOff.cachedMm (by decide); rw [UInt64.ofNat_toNat] at h; exact h
  have hClkCI0 : sClk.readU64 (lp + LegOff.cachedIm) = s.readU64 (lp + LegOff.cachedIm) := by have h := hClkL64 slotIdx.toNat hSlot LegOff.cachedIm (by decide); rw [UInt64.ofNat_toNat] at h; exact h
  have hClkWD : sClk.readU8 (mData + MktOff.status) = STATUS_WINDDOWN :=
    (hClkHi _ (by have cSt : MktOff.status.toNat = 4 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega)).trans hWD
  obtain ⟨sfSet, sSet, hSetOk, hSpSetLo, hSpSetHi, hSetOut, hSetMKeepRaw, hSet5, hSetMR, hSetMI, hSetMB, hSetRew, hSetTP, hSetCapDeb, hSetDCLe, hSetFCapLe, hSetSide, hSetRawB, hSetBMm, hSetBIm, hSetLkLe, hSetCapLk, hSetMkt, hSetActEq⟩ :=
    settleAndRefreshLeg_windDown_general_succeeds (dData := dData) (mData := mData) (fData := fData)
      (slotIdx := slotIdx) (curSlot := s.slot) (rawMax := rawB) (s := sClk)
      (by omega) (by omega) hDexHi hDNW hMktHi hMNW hPflHi hFNW hDisjDM hDisjDF hDisjMF hSlot
      hClkWD (by rw [hClkSide]; exact hSideNe) (by rw [hClkRawB]; exact hRawPos) (by rw [hClkRawB]; exact Nat.le_refl _)
      (by rw [hClkSide]; split; rw [hClkM64 MktOff.adlLong (by decide)]; exact hAdlLLe; rw [hClkM64 MktOff.adlShort (by decide)]; exact hAdlSLe)
      (by rw [hClkPnl0, hClkM64 MktOff.totalPosPnl (by decide)]; exact hPnlLeT)
      (by rw [hClkM64 MktOff.buffer (by decide), hClkD64 DexOff.totalBuffer (by decide)]; exact hBGe)
      (by rw [hClkM64 MktOff.insurance (by decide), hClkD64 DexOff.totalInsurance (by decide)]; exact hIGe)
      (by rw [hClkM64 MktOff.realizedPool (by decide), hClkD64 DexOff.totalResidual (by decide)]; exact hRGe)
      (by rw [hClkM64 MktOff.rewardAccrued (by decide), hClkD64 DexOff.totalRewards (by decide)]; exact hRewGe)
      (by rw [hClkD64 DexOff.totalCapital (by decide), hClkD64 DexOff.totalInsurance (by decide), hClkD64 DexOff.totalResidual (by decide), hClkD64 DexOff.totalRewards (by decide), hClkD64 DexOff.totalBuffer (by decide)]; exact h5Ov)
      (by rw [hClkF64 PflOff.capital (by decide), hClkF64 PflOff.totalLockedMm (by decide), hClkD64 DexOff.totalCapital (by decide)]; exact hFCapLeD)
      (by rw [hClkLk0, hClkF64 PflOff.totalLockedMm (by decide)]; exact hLockLe)
      (by rw [hClkM64 MktOff.markPrice (by decide)]; exact hSyncB.1)
      (by rw [hClkM64 MktOff.markPrice (by decide), hClkM64 MktOff.mmBps (by decide)]; exact hSyncB.2.1)
      (by rw [hClkM64 MktOff.markPrice (by decide), hClkM64 MktOff.imBps (by decide)]; exact hSyncB.2.2.1)
      (by dsimp only; rw [hClkF64 PflOff.totalMm (by decide), hClkCM0, hClkM64 MktOff.markPrice (by decide), hClkM64 MktOff.mmBps (by decide), hClkM64 MktOff.minMm (by decide)]; exact hSyncB.2.2.2.1)
      (by dsimp only; rw [hClkF64 PflOff.totalIm (by decide), hClkCI0, hClkM64 MktOff.markPrice (by decide), hClkM64 MktOff.imBps (by decide), hClkM64 MktOff.minMm (by decide)]; exact hSyncB.2.2.2.2.1)
  have hSetMKeep : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sSet.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep =>
    (hSetMKeepRaw o ho hsep).trans (hClkM64 o ho)
  have hOiOffB : 208 ≤ oiOff.toNat ∧ oiOff.toNat + 8 ≤ 256 := by dsimp only [oiOff]; split <;> decide
  have hROffB : 208 ≤ rOff.toNat ∧ rOff.toNat + 8 ≤ 256 := by dsimp only [rOff]; split <;> decide
  have hAdlOffB : 208 ≤ (if isL then MktOff.adlLong else MktOff.adlShort).toNat ∧ (if isL then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ 256 := by split <;> decide
  have hDisjOR : oiOff.toNat + 8 ≤ rOff.toNat ∨ rOff.toNat + 8 ≤ oiOff.toNat := by dsimp only [oiOff, rOff]; split <;> decide
  have hDisjOA : oiOff.toNat + 8 ≤ (if isL then MktOff.adlLong else MktOff.adlShort).toNat ∨ (if isL then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ oiOff.toNat := by dsimp only [oiOff]; split <;> decide
  have hDisjRA : rOff.toNat + 8 ≤ (if isL then MktOff.adlLong else MktOff.adlShort).toNat ∨ (if isL then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ rOff.toNat := by dsimp only [rOff]; split <;> decide
  have hROff_le : rOff.toNat + 8 ≤ 464 := by omega
  have hOiOff_le : oiOff.toNat + 8 ≤ 464 := by omega
  have hSetR : sSet.readU64 (mData + rOff) = rSide0 := hSetMKeep rOff hROff_le (by omega)
  have hSetOi : sSet.readU64 (mData + oiOff) = oiSide0 := hSetMKeep oiOff hOiOff_le (by omega)
  have hSetOthOi : sSet.readU64 (mData + otherOiOff) = s.readU64 (mData + otherOiOff) :=
    hSetMKeep otherOiOff (by dsimp only [otherOiOff]; split <;> decide) (by dsimp only [otherOiOff]; split <;> decide)
  have hSetOthR : sSet.readU64 (mData + otherROff) = s.readU64 (mData + otherROff) :=
    hSetMKeep otherROff (by dsimp only [otherROff]; split <;> decide) (by dsimp only [otherROff]; split <;> decide)
  obtain ⟨sCls, hClsOk, hSpClsLo, hSpClsHi, hClsOut, hClsKeep, hClsR, hClsOiN, hClsOiLeR, hClsAdlLe, hClsLastZ⟩ :=
    closeSingleLegSide_winddown_succeeds_c (mData := mData) (oiOff := oiOff) (rawOff := rOff)
      (adlOff := if isL then MktOff.adlLong else MktOff.adlShort) (rawB := rawB) (s := sSet)
      (by omega) (by omega) hMktHi hMNW hOiOffB hROffB hAdlOffB hDisjOR hDisjOA hDisjRA hRawPos
      (by rw [hSetR]; exact hRawLeSide) (by rw [hSetOi, hSetR]; exact hOiLeSide)
  rw [hSetR] at hClsR hClsLastZ; rw [hSetOi, hSetR] at hClsOiN
  have hClsNotCM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 208 ∨ 256 ≤ o.toNat) → sCls.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho hsep =>
    hClsKeep o ho (by rcases hsep with _ | _ <;> omega) (by rcases hsep with _ | _ <;> omega) (by rcases hsep with _ | _ <;> omega)
  have hAdlB : (sCls.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
      (sCls.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat ∧
      sCls.readU64 (mData + otherOiOff) = sSet.readU64 (mData + otherOiOff) ∧
      sCls.readU64 (mData + otherROff) = sSet.readU64 (mData + otherROff) := by
    by_cases hL : isL = true
    · have h1a : (if isL then MktOff.adlLong else MktOff.adlShort) = MktOff.adlLong := by simp [hL]
      have hOiL : oiOff = MktOff.oiLong := by simp [oiOff, hL]
      have hRL : rOff = MktOff.rawBasisLong := by simp [rOff, hL]
      have hOOi : otherOiOff = MktOff.oiShort := by simp [otherOiOff, hL]
      have hOR : otherROff = MktOff.rawBasisShort := by simp [otherROff, hL]
      refine ⟨by rw [← h1a]; exact hClsAdlLe,
              by rw [hClsKeep MktOff.adlShort (by decide) (by rw [hOiL]; decide) (by rw [hRL]; decide) (by rw [h1a]; decide),
                     hSetMKeep MktOff.adlShort (by decide) (Or.inr ⟨by decide, by decide⟩)]; exact hAdlSLe,
              by rw [hOOi]; exact hClsKeep MktOff.oiShort (by decide) (by rw [hOiL]; decide) (by rw [hRL]; decide) (by rw [h1a]; decide),
              by rw [hOR]; exact hClsKeep MktOff.rawBasisShort (by decide) (by rw [hOiL]; decide) (by rw [hRL]; decide) (by rw [h1a]; decide)⟩
    · have hLF : isL = false := Bool.eq_false_iff.mpr hL
      have h1a : (if isL then MktOff.adlLong else MktOff.adlShort) = MktOff.adlShort := by simp [hLF]
      have hOiS : oiOff = MktOff.oiShort := by simp [oiOff, hLF]
      have hRS : rOff = MktOff.rawBasisShort := by simp [rOff, hLF]
      have hOOi : otherOiOff = MktOff.oiLong := by simp [otherOiOff, hLF]
      have hOR : otherROff = MktOff.rawBasisLong := by simp [otherROff, hLF]
      refine ⟨by rw [hClsKeep MktOff.adlLong (by decide) (by rw [hOiS]; decide) (by rw [hRS]; decide) (by rw [h1a]; decide),
                     hSetMKeep MktOff.adlLong (by decide) (Or.inr ⟨by decide, by decide⟩)]; exact hAdlLLe,
              by rw [← h1a]; exact hClsAdlLe,
              by rw [hOOi]; exact hClsKeep MktOff.oiLong (by decide) (by rw [hOiS]; decide) (by rw [hRS]; decide) (by rw [h1a]; decide),
              by rw [hOR]; exact hClsKeep MktOff.rawBasisLong (by decide) (by rw [hOiS]; decide) (by rw [hRS]; decide) (by rw [h1a]; decide)⟩
  have hSetActNZ : sSet.readU8 (lp + LegOff.active) ≠ 0 := by
    have hClkAct : sClk.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) := by
      have h := hClkL8 slotIdx.toNat hSlot LegOff.active (by decide); rw [UInt64.ofNat_toNat] at h; exact h
    rw [hSetActEq, hClkAct]; exact hAct
  exact ⟨sfSet, sClk, sSet, sCls, hClkOk, hClkHi, hClkFind, hClkSide, hClkRawB, hClkWD, hClkD64, hClkM64, hClkF64, hClkPnl0, hClkCM0, hClkCI0,
    hSetOk, hClsOk, by omega, by omega, hSetActNZ, hSetMkt, hSetOut, hSetMKeep, hClsOut, hClsNotCM, hClsR, hClsOiN, hClsOiLeR, fun hEq => (hClsLastZ hEq).1,
    hAdlB.1, hAdlB.2.1, hAdlB.2.2.1, hAdlB.2.2.2, hSetOthOi, hSetOthR, hSet5, hSetMR, hSetMI, hSetMB, hSetRew, hSetTP, hSetCapDeb, hSetDCLe, hSetFCapLe, hSetBMm, hSetBIm, hSetLkLe, hSetCapLk⟩

private theorem op13_settle_close_to_t3 {dData mData fData slotIdx : UInt64} {s : SvmState}
    (hSpLo : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi : STACK_MEM_HI.toNat ≤ dData.toNat) (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hPflHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hWD : s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)
    (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hFirst : ∀ j : Nat, j < slotIdx.toNat →
        s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ s.readU64 (mData + MktOff.marketId))
    (hSideNe : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hAdlLLe : (s.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe : (s.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hActGe1 : 1 ≤ (s.readU64 (mData + MktOff.activeLegs)).toNat)
    (hPnlLeT : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hBGe : (s.readU64 (mData + MktOff.buffer)).toNat ≤ (s.readU64 (dData + DexOff.totalBuffer)).toNat)
    (hIGe : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hRGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hRewGe : (s.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s.readU64 (dData + DexOff.totalRewards)).toNat)
    (h5Ov : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
      (s.readU64 (dData + DexOff.totalBuffer)).toNat < 2 ^ 64)
    (hFCapLeD : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
      (s.readU64 (dData + DexOff.totalCapital)).toNat)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hSyncB : LegSyncBounds mData fData slotIdx (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)) s)
    (hRawLeSide : let lp := Program.legPtrAt fData slotIdx
      let rOff := if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort
      (s.readU64 (lp + LegOff.rawBasis)).toNat ≤ (s.readU64 (mData + rOff)).toNat)
    (hOiLeSide : let lp := Program.legPtrAt fData slotIdx
      let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
      (s.readU64 (mData + if isL then MktOff.oiLong else MktOff.oiShort)).toNat ≤
        (s.readU64 (mData + if isL then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat) :
    let lp := Program.legPtrAt fData slotIdx
    let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
    let oiOff := if isL then MktOff.oiLong else MktOff.oiShort
    let rOff := if isL then MktOff.rawBasisLong else MktOff.rawBasisShort
    let otherOiOff := if isL then MktOff.oiShort else MktOff.oiLong
    let otherROff := if isL then MktOff.rawBasisShort else MktOff.rawBasisLong
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide0 := s.readU64 (mData + oiOff)
    let rSide0 := s.readU64 (mData + rOff)
    let act0 := s.readU64 (mData + MktOff.activeLegs)
    let posPnl0 := s.readU64 (lp + LegOff.posPnl)
    let oiRedNat := if oiSide0.toNat = 0 ∨ rSide0.toNat = 0 then 0
                    else if rawB.toNat = rSide0.toNat then oiSide0.toNat
                    else mulDivNat rawB.toNat oiSide0.toNat rSide0.toNat
    ∃ (sfSet : UInt64) (sClk sSet sCls sT3 : SvmState),
      Program.getClockSlot s = .ok s.slot sClk ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sClk.mem x = s.mem x) ∧
      Program.findLegLoop fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotIdx sClk ∧
      sClk.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      sClk.readU64 (lp + LegOff.rawBasis) = rawB ∧
      sClk.readU8 (mData + MktOff.status) = STATUS_WINDDOWN ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → sClk.readU64 (dData + o) = s.readU64 (dData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → sClk.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 976 → sClk.readU64 (fData + o) = s.readU64 (fData + o)) ∧
      sClk.readU64 (lp + LegOff.posPnl) = posPnl0 ∧
      sClk.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) ∧
      sClk.readU64 (lp + LegOff.cachedIm) = s.readU64 (lp + LegOff.cachedIm) ∧
      Program.settleAndRefreshLeg dData mData fData slotIdx s.slot true sClk = .ok sfSet sSet ∧
      Program.closeSingleLegSide mData oiOff rOff (if isL then MktOff.adlLong else MktOff.adlShort) rawB true sSet = .ok () sCls ∧
      (do storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0; Program.subU64At mData MktOff.activeLegs 1) sCls = .ok () sT3 ∧
      StackRoom sT3 40 ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sT3.mem x = s.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 976 → (o.toNat + 8 ≤ 144 ∨ (o.toNat + 8 ≤ 144 + slotIdx.toNat * 104) ∨ 144 + (slotIdx.toNat + 1) * 104 ≤ o.toNat) → sT3.readU64 (fData + o) = sSet.readU64 (fData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 104 → (o.toNat + 8 ≤ 1 ∨ (2 ≤ o.toNat ∧ o.toNat + 8 ≤ 48) ∨ 56 ≤ o.toNat) → sT3.readU64 (lp + o) = sSet.readU64 (lp + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) → sT3.readU64 (mData + o) = sCls.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 208 ∨ 256 ≤ o.toNat) → (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) → sT3.readU64 (mData + o) = sSet.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 176 ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → sSet.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 136 → sT3.readU64 (dData + o) = sSet.readU64 (dData + o)) ∧
      sT3.readU8 (lp + LegOff.active) ≠ 0 ∧
      sT3.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      sT3.readU64 (lp + LegOff.rawBasis) = 0 ∧
      readPubkey sT3 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      (sT3.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 ∧
      sT3.readU64 (mData + rOff) = rSide0 - rawB ∧
      (sT3.readU64 (mData + oiOff)).toNat = oiSide0.toNat - oiRedNat ∧
      (sT3.readU64 (mData + oiOff)).toNat ≤ (sT3.readU64 (mData + rOff)).toNat ∧
      (rawB = rSide0 → (sT3.readU64 (mData + oiOff)).toNat = 0) ∧
      sCls.readU64 (mData + otherOiOff) = sSet.readU64 (mData + otherOiOff) ∧
      sCls.readU64 (mData + otherROff) = sSet.readU64 (mData + otherROff) ∧
      sSet.readU64 (mData + otherOiOff) = s.readU64 (mData + otherOiOff) ∧
      sSet.readU64 (mData + otherROff) = s.readU64 (mData + otherROff) ∧
      (sT3.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
      (sT3.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat ∧
      ((sSet.readU64 (dData + DexOff.totalCapital)).toNat + (sSet.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sSet.readU64 (dData + DexOff.totalResidual)).toNat + (sSet.readU64 (dData + DexOff.totalRewards)).toNat +
        (sSet.readU64 (dData + DexOff.totalBuffer)).toNat =
        (sClk.readU64 (dData + DexOff.totalCapital)).toNat + (sClk.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sClk.readU64 (dData + DexOff.totalResidual)).toNat + (sClk.readU64 (dData + DexOff.totalRewards)).toNat +
        (sClk.readU64 (dData + DexOff.totalBuffer)).toNat) ∧
      (sSet.readU64 (mData + MktOff.realizedPool)).toNat ≤ (sSet.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (sSet.readU64 (mData + MktOff.insurance)).toNat ≤ (sSet.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (sSet.readU64 (mData + MktOff.buffer)).toNat ≤ (sSet.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (sSet.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (sSet.readU64 (dData + DexOff.totalRewards)).toNat ∧
      ((sSet.readU64 (mData + MktOff.totalPosPnl)).toNat + (sClk.readU64 (lp + LegOff.posPnl)).toNat =
        (sClk.readU64 (mData + MktOff.totalPosPnl)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat) ∧
      ((sClk.readU64 (dData + DexOff.totalCapital)).toNat - (sSet.readU64 (dData + DexOff.totalCapital)).toNat =
        ((sClk.readU64 (fData + PflOff.capital)).toNat + (sClk.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (sSet.readU64 (dData + DexOff.totalCapital)).toNat ≤ (sClk.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (sClk.readU64 (fData + PflOff.capital)).toNat + (sClk.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (if sSet.readU64 (fData + PflOff.totalMm) ≥ sSet.readU64 (lp + LegOff.cachedMm)
       then (sSet.readU64 (fData + PflOff.totalMm) - sSet.readU64 (lp + LegOff.cachedMm)).toNat else 0) =
        (if sClk.readU64 (fData + PflOff.totalMm) ≥ sClk.readU64 (lp + LegOff.cachedMm)
         then (sClk.readU64 (fData + PflOff.totalMm) - sClk.readU64 (lp + LegOff.cachedMm)).toNat else 0) ∧
      (if sSet.readU64 (fData + PflOff.totalIm) ≥ sSet.readU64 (lp + LegOff.cachedIm)
       then (sSet.readU64 (fData + PflOff.totalIm) - sSet.readU64 (lp + LegOff.cachedIm)).toNat else 0) =
        (if sClk.readU64 (fData + PflOff.totalIm) ≥ sClk.readU64 (lp + LegOff.cachedIm)
         then (sClk.readU64 (fData + PflOff.totalIm) - sClk.readU64 (lp + LegOff.cachedIm)).toNat else 0) ∧
      (sSet.readU64 (lp + LegOff.lockedMm)).toNat ≤ (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
  intro lp isL oiOff rOff otherOiOff otherROff rawB oiSide0 rSide0 act0 posPnl0 oiRedNat
  have hd : DexPtrValid dData := ⟨hDexHi, hDNW⟩
  have hm : MktPtrValid mData := ⟨hMktHi, hMNW⟩
  have hf : PflPtrValid fData := ⟨hPflHi, hFNW⟩
  obtain ⟨sfSet, sClk, sSet, sCls, hClkOk, hClkHi, hClkFind, hClkSide, hClkRawB, hClkWD, hClkD64, hClkM64, hClkF64, hClkPnl0, hClkCM0, hClkCI0,
    hSetOk, hClsOk, hClsSpLo, hClsSpHi, hSetActNZ, hSetMkt, hSetOut, hSetMKeep, hClsOut, hClsNotCM, hClsR, hClsOiN, hClsOiLeR, hClsLastZ,
    hClsAdlL, hClsAdlS, hClsOthOi, hClsOthR, hSetOthOi, hSetOthR, hSet5, hSetMR, hSetMI, hSetMB, hSetRew, hSetTP, hSetCapDeb, hSetDCLe, hSetFCapLe, hSetBMm, hSetBIm, hSetLkLe, hSetCapOv⟩ :=
    op13_settle_to_cls hSpLo hSpHi hDexHi hDNW hMktHi hMNW hPflHi hFNW hDisjDM hDisjDF hDisjMF hWD hSlot hAct hMid hFirst
      hSideNe hRawPos hAdlLLe hAdlSLe hPnlLeT hBGe hIGe hRGe hRewGe h5Ov hFCapLeD hLockLe hSyncB hRawLeSide hOiLeSide
  have hSetAct : sSet.readU64 (mData + MktOff.activeLegs) = act0 := hSetMKeep MktOff.activeLegs (by decide) (by decide)
  obtain ⟨sT3, hStep4Ok, hT3SpEq, hT3Out, hT3FKeep, hT3LpKeep, hT3MKeep, hT3DKeep, hT3ActNZ, hT3Side, hT3Raw0, hT3Mkt, hT3ActSub⟩ :=
    op13_step4_to_t3 hd hm hf hSlot hDisjDM hDisjDF hDisjMF (by rw [hSetAct]; exact hActGe1) hSetOut hClsOut hClkHi (hClsNotCM MktOff.activeLegs (by decide) (by decide)) hSetActNZ hSetMkt
  have hROff_le : rOff.toNat + 8 ≤ 464 := by dsimp only [rOff]; split <;> decide
  have hROff_sep : rOff.toNat + 8 ≤ 288 ∨ 296 ≤ rOff.toNat := by dsimp only [rOff]; split <;> decide
  have hOiOff_le : oiOff.toNat + 8 ≤ 464 := by dsimp only [oiOff]; split <;> decide
  have hOiOff_sep : oiOff.toNat + 8 ≤ 288 ∨ 296 ≤ oiOff.toNat := by dsimp only [oiOff]; split <;> decide
  have hT3_rOff := hT3MKeep rOff hROff_le hROff_sep
  have hT3_oiOff := hT3MKeep oiOff hOiOff_le hOiOff_sep
  have hT3AdlL : (sT3.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat := by
    rw [hT3MKeep MktOff.adlLong (by decide) (by decide)]; exact hClsAdlL
  have hT3AdlS : (sT3.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
    rw [hT3MKeep MktOff.adlShort (by decide) (by decide)]; exact hClsAdlS
  have hT3MktSt : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 208 ∨ 256 ≤ o.toNat) → (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) → sT3.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho h1a h2a =>
    (hT3MKeep o ho h2a).trans (hClsNotCM o ho h1a)
  have hT3SpLo : 40 ≤ sT3.stackSp.toNat := by rw [hT3SpEq]; exact hClsSpLo
  have hT3SpHi : sT3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hT3SpEq]; exact hClsSpHi
  have hActFin : (sT3.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 := by rw [hT3ActSub, hSetAct]
  have hRFin : sT3.readU64 (mData + rOff) = rSide0 - rawB := by rw [hT3_rOff, hClsR]
  have hOiFin : (sT3.readU64 (mData + oiOff)).toNat = oiSide0.toNat - oiRedNat := by rw [hT3_oiOff, hClsOiN]
  have hOiLeFin : (sT3.readU64 (mData + oiOff)).toNat ≤ (sT3.readU64 (mData + rOff)).toNat := by
    rw [hT3_oiOff, hT3_rOff]; exact hClsOiLeR
  have hLastZFin : rawB = rSide0 → (sT3.readU64 (mData + oiOff)).toNat = 0 := fun hEq => by
    rw [hT3_oiOff]; exact hClsLastZ hEq
  exact ⟨sfSet, sClk, sSet, sCls, sT3, hClkOk, hClkHi, hClkFind, hClkSide, hClkRawB, hClkWD, hClkD64, hClkM64, hClkF64, hClkPnl0, hClkCM0, hClkCI0,
    hSetOk, hClsOk, hStep4Ok, ⟨hT3SpLo, hT3SpHi⟩,
    hT3Out, hT3FKeep, hT3LpKeep, hT3MKeep, hT3MktSt, hSetMKeep, hT3DKeep, hT3ActNZ, hT3Side, hT3Raw0, hT3Mkt,
    hActFin, hRFin, hOiFin, hOiLeFin, hLastZFin,
    hClsOthOi, hClsOthR, hSetOthOi, hSetOthR, hT3AdlL, hT3AdlS,
    hSet5, hSetMR, hSetMI, hSetMB, hSetRew, hSetTP, hSetCapDeb, hSetDCLe, hSetFCapLe, hSetBMm, hSetBIm, hSetLkLe, hSetCapOv⟩

/-- **Gap §2.3a Theorem (`op13_clearDeadLeg_unsettled_or_bankrupt_succeeds`)**:
    In `STATUS_WINDDOWN`, compiled `Program.handleClearDeadLeg` (and `Program.dispatch` on
    `IxOp.clearDeadLeg`) succeeds for **ANY** open leg — **without `exitWindow` and without
    `entryK = kSide`** (covering settled, unsettled winning, AND unsettled bankrupt legs via
    `settleFirewallLoss` / `writeOffShortfall` with `allowBankrupt = true`), preserving
    `ClearDexW ∨ ClearMktW ∨ ClearPflW` frame, DEX 5-bucket conservation `< 2^64`, all 4
    per-market vs DEX bucket inequalities, exact `totalPosPnl` + `leg.posPnl` delta, exact
    `totalCapital` + `pflTotalCap` delta, and `activeLegs' = activeLegs - 1`! -/
theorem op13_clearDeadLeg_unsettled_or_bankrupt_succeeds {input : Ptr} {s : SvmState}
    {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotIdx : UInt64}
    (hParse   : parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s)
    (hSpLo    : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hPflHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat)
    (hDNW     : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW     : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFNW     : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjMF  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDexWr   : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hMktWr   : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr   : s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn  : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMag  : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMktOwn  : accOwner s mkt = readPubkey s progId) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag  : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hPflOwn  : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMag  : s.readU32 (AccountView.dataPtr pfl + 0) = MAGIC_PORTFOLIO)
    (hMktDex  : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hPflDex  : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hWD      : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hSlot    : slotIdx.toNat < 8)
    (hAct     : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)
    (hMid     : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirst   : ∀ j : Nat, j < slotIdx.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hLegMkt  : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market))
    (hSideNe  : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos  : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat)
    (hAdlLLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hActGe1  : 1 ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs)).toNat)
    (hPnlLeT  : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat)
    (hBGe     : (s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer)).toNat)
    (hIGe     : (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat)
    (hRGe     : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hRewGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat)
    (h5Ov     : (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
                (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
                (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat +
                (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
                (s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer)).toNat < 2 ^ 64)
    (hFCapLeD : (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
                (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hLockLe  : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hSyncB   : LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx
                  (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)) s)
    (hRawLeSide : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                  let rOff := if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort
                  (s.readU64 (lp + LegOff.rawBasis)).toNat ≤ (s.readU64 (AccountView.dataPtr mkt + rOff)).toNat)
    (hOiLeSide  : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                  let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
                  (s.readU64 (AccountView.dataPtr mkt + if isL then MktOff.oiLong else MktOff.oiShort)).toNat ≤
                    (s.readU64 (AccountView.dataPtr mkt + if isL then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat) :
    let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
    let lp := Program.legPtrAt fData slotIdx
    let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
    let oiOff := if isL then MktOff.oiLong else MktOff.oiShort
    let rOff := if isL then MktOff.rawBasisLong else MktOff.rawBasisShort
    let otherOiOff := if isL then MktOff.oiShort else MktOff.oiLong
    let otherROff := if isL then MktOff.rawBasisShort else MktOff.rawBasisLong
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide0 := s.readU64 (mData + oiOff)
    let rSide0 := s.readU64 (mData + rOff)
    let act0 := s.readU64 (mData + MktOff.activeLegs)
    let posPnl0 := s.readU64 (lp + LegOff.posPnl)
    let oiRedNat := if oiSide0.toNat = 0 ∨ rSide0.toNat = 0 then 0
                    else if rawB.toNat = rSide0.toNat then oiSide0.toNat
                    else mulDivNat rawB.toNat oiSide0.toNat rSide0.toNat
    ∃ s', Program.handleClearDeadLeg input s = .ok () s' ∧
      (∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
        ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.clearDeadLeg → Program.dispatch input s = .ok () s') ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → s'.mem x = s.mem x) ∧
      (s'.readU8 (lp + LegOff.active) = 0 ∨ (s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ s'.readU64 (lp + LegOff.rawBasis) = 0)) ∧
      (s'.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 ∧
      (s'.readU64 (mData + MktOff.activeLegs)).toNat < act0.toNat ∧
      s'.readU64 (mData + rOff) = rSide0 - rawB ∧
      (s'.readU64 (mData + rOff)).toNat = rSide0.toNat - rawB.toNat ∧
      (s'.readU64 (mData + rOff)).toNat < rSide0.toNat ∧
      (s'.readU64 (mData + oiOff)).toNat = oiSide0.toNat - oiRedNat ∧
      (s'.readU64 (mData + oiOff)).toNat ≤ (s'.readU64 (mData + rOff)).toNat ∧
      (rawB = rSide0 → (s'.readU64 (mData + oiOff)).toNat = 0 ∧ (s'.readU64 (mData + rOff)).toNat = 0) ∧
      s'.readU64 (mData + otherOiOff) = s.readU64 (mData + otherOiOff) ∧
      s'.readU64 (mData + otherROff) = s.readU64 (mData + otherROff) ∧
      (s'.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
      (s'.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat +
        (s'.readU64 (dData + DexOff.totalBuffer)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat +
        (s.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (s'.readU64 (mData + MktOff.buffer)).toNat ≤ (s'.readU64 (dData + DexOff.totalBuffer)).toNat ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s'.readU64 (dData + DexOff.totalRewards)).toNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl0.toNat =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (if s'.readU8 (lp + LegOff.active) = 0 then 0 else (s'.readU64 (lp + LegOff.posPnl)).toNat) ∧
      ((s.readU64 (dData + DexOff.totalCapital)).toNat - (s'.readU64 (dData + DexOff.totalCapital)).toNat =
        ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat) -
        ((s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat)) ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market)) := by
  intro dData mData fData lp isL oiOff rOff otherOiOff otherROff rawB oiSide0 rSide0 act0 posPnl0 oiRedNat
  have hd : DexPtrValid dData := ⟨hDexHi, hDNW⟩
  have hm : MktPtrValid mData := ⟨hMktHi, hMNW⟩
  have hf : PflPtrValid fData := ⟨hPflHi, hFNW⟩
  have hLpV := legPtrAt_spanValid hf hSlot
  have hMktKeyHi' : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64 := hMktKeyHi
  obtain ⟨sfSet, sClk, sSet, sCls, sT3, hClkOk, hClkHi, hClkFind, hClkSide, hClkRawB, hClkWD, hClkD64, hClkM64, hClkF64, hClkPnl0, hClkCM0, hClkCI0,
    hSetOk, hClsOk, hStep4Ok, hSpT3, hT3Out, hT3FKeep, hT3LpKeep, hT3MKeep, hT3MktSt, hSetMKeep, hT3DKeep, hT3ActNZ, hT3Side, hT3Raw0, hT3Mkt,
    hT3ActEq, hT3R, hT3OiN, hT3OiLeR, hT3LastZ, hClsOthOi, hClsOthR, hSetOthOi, hSetOthR, hT3AdlL, hT3AdlS,
    hSet5, hSetMR, hSetMI, hSetMB, hSetRew, hSetTP, hSetCapDeb, hSetDCLe, hSetFCapLe, hSetBMm, hSetBIm, hSetLkLe, hSetCapLk⟩ :=
    op13_settle_close_to_t3 hSpLo hSpHi hDexHi hDNW hMktHi hMNW hPflHi hFNW hDisjDM hDisjDF hDisjMF hWD hSlot hAct hMid hFirst
      hSideNe hRawPos hAdlLLe hAdlSLe hActGe1 hPnlLeT hBGe hIGe hRGe hRewGe h5Ov hFCapLeD hLockLe hSyncB hRawLeSide hOiLeSide
  -- Step 5: syncLegMargins
  obtain ⟨sSy2, hSy2Ok, _, _, _, hSy2Side, hSy2RawB, hSy2Pnl, _, _, _, _, hSy2CapLk, hSy2Mkt⟩ :=
    syncLegMargins_succeeds_c (mData := mData) (fData := fData) (slotIdx := slotIdx) (curSlot := s.slot) (rawMax := rawB) (s := sT3)
      hSpT3.1 hSpT3.2 hMktHi hMNW hPflHi hFNW hSlot
      (by rw [hT3Raw0]; exact Nat.zero_le _)
      (by rw [hT3Side]; simp only [show (SIDE_FLAT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hT3AdlS)
      (by rw [hT3MktSt MktOff.markPrice (by decide) (by decide) (by decide), hSetMKeep MktOff.markPrice (by decide) (by decide)]; exact hSyncB.1)
      (by rw [hT3MktSt MktOff.markPrice (by decide) (by decide) (by decide), hT3MktSt MktOff.mmBps (by decide) (by decide) (by decide),
              hSetMKeep MktOff.markPrice (by decide) (by decide), hSetMKeep MktOff.mmBps (by decide) (by decide)]; exact hSyncB.2.1)
      (by rw [hT3MktSt MktOff.markPrice (by decide) (by decide) (by decide), hT3MktSt MktOff.imBps (by decide) (by decide) (by decide),
              hSetMKeep MktOff.markPrice (by decide) (by decide), hSetMKeep MktOff.imBps (by decide) (by decide)]; exact hSyncB.2.2.1)
      (by dsimp only [rawB, lp]; rw [hT3FKeep PflOff.totalMm (by decide) (Or.inl (by decide)), hT3LpKeep LegOff.cachedMm (by decide) (Or.inr (Or.inr (by decide))), hSetBMm,
              hClkF64 PflOff.totalMm (by decide), hClkCM0,
              hT3MktSt MktOff.markPrice (by decide) (by decide) (by decide), hT3MktSt MktOff.mmBps (by decide) (by decide) (by decide), hT3MktSt MktOff.minMm (by decide) (by decide) (by decide),
              hSetMKeep MktOff.markPrice (by decide) (by decide), hSetMKeep MktOff.mmBps (by decide) (by decide), hSetMKeep MktOff.minMm (by decide) (by decide)]; exact hSyncB.2.2.2.1)
      (by dsimp only [rawB, lp]; rw [hT3FKeep PflOff.totalIm (by decide) (Or.inl (by decide)), hT3LpKeep LegOff.cachedIm (by decide) (Or.inr (Or.inr (by decide))), hSetBIm,
              hClkF64 PflOff.totalIm (by decide), hClkCI0,
              hT3MktSt MktOff.markPrice (by decide) (by decide) (by decide), hT3MktSt MktOff.imBps (by decide) (by decide) (by decide), hT3MktSt MktOff.minMm (by decide) (by decide) (by decide),
              hSetMKeep MktOff.markPrice (by decide) (by decide), hSetMKeep MktOff.imBps (by decide) (by decide), hSetMKeep MktOff.minMm (by decide) (by decide)]; exact hSyncB.2.2.2.2.1)
      (by rw [hT3LpKeep LegOff.lockedMm (by decide) (Or.inr (Or.inr (by decide))), hT3FKeep PflOff.totalLockedMm (by decide) (Or.inl (by decide))]; exact hSetLkLe)
      (by rw [hT3FKeep PflOff.capital (by decide) (Or.inl (by decide)), hT3FKeep PflOff.totalLockedMm (by decide) (Or.inl (by decide))]; exact hSetCapLk)
  obtain ⟨hSy2KOut, _, _⟩ := kernel_syncLegMargins_spec mData fData slotIdx s.slot sT3 sSy2 hf hSlot hSpT3 hSy2Ok
  have hSy2Id := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx s.slot sT3 sSy2 hf hSlot hSpT3 hSy2Ok
  -- Step 6: freeLegIfEmpty
  obtain ⟨sFin, hFrOk⟩ := freeLegIfEmpty_total_c (fData := fData) (slotIdx := slotIdx) (s := sSy2) hFNW hSlot
  obtain ⟨hFrKOut, _⟩ := kernel_freeLegIfEmpty_spec fData slotIdx sSy2 sFin hf hSlot hFrOk
  have hFrSt := kernel_freeLegIfEmpty_state fData slotIdx sSy2 sFin hf hSlot hFrOk
  have hSy2OutF : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sSy2.mem x = s.mem x := fun x hx hnd hnm hnp =>
    (hSy2KOut x (fun h => h.elim (fun hlt => by omega) (fun (h2 : SyncLegFootprint fData slotIdx x) => hnp ((syncOrFree_sub_clearPflW hf).1 h2)))).trans (hT3Out x hx hnd hnm hnp)
  have hFinOut : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW dData x → ¬ ClearMktW mData x → ¬ ClearPflW fData slotIdx x → sFin.mem x = s.mem x := fun x hx hnd hnm hnp =>
    (hFrKOut x (fun h => hnp ((syncOrFree_sub_clearPflW hf).2 h))).trans (hSy2OutF x hx hnd hnm hnp)
  have hFinD : ∀ o : UInt64, o.toNat + 8 ≤ 136 → sFin.readU64 (dData + o) = sT3.readU64 (dData + o) := fun o ho =>
    (readU64_eq_of_memEqRange (hd.off_noWrap ho (by decide)).2.1 fun x hx =>
      hFrKOut x fun hs => not_inSpan_of_spansDisjoint hDisjDF (clearPflW_sub hf hSlot ((syncOrFree_sub_clearPflW hf).2 hs)) (hd.inSpan_sub ho hx)).trans
    (readU64_eq_of_memEqRange (hd.off_noWrap ho (by decide)).2.1 fun x hx =>
      hSy2KOut x fun h => h.elim (fun hlt => by have := (hd.inSpan_sub ho hx).1; have := hd.1; omega)
        (fun (hs : SyncLegFootprint fData slotIdx x) => not_inSpan_of_spansDisjoint hDisjDF (clearPflW_sub hf hSlot ((syncOrFree_sub_clearPflW hf).1 hs)) (hd.inSpan_sub ho hx)))
  have hFinM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sFin.readU64 (mData + o) = sT3.readU64 (mData + o) := fun o ho =>
    (readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
      hFrKOut x fun hs => not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hf hSlot ((syncOrFree_sub_clearPflW hf).2 hs)) (hm.inSpan_sub ho hx)).trans
    (readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
      hSy2KOut x fun h => h.elim (fun hlt => by have := (hm.inSpan_sub ho hx).1; have := hm.1; omega)
        (fun (hs : SyncLegFootprint fData slotIdx x) => not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hf hSlot ((syncOrFree_sub_clearPflW hf).1 hs)) (hm.inSpan_sub ho hx)))
  have hFinP : ∀ o : UInt64, o.toNat + 8 ≤ 144 → sFin.readU64 (fData + o) = sSy2.readU64 (fData + o) := fun o ho => by
    have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
    exact readU64_eq_of_memEqRange (hHdrV.off_noWrap ho (by decide)).2.1 fun x hx =>
      hFrKOut x fun hs => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hSlot) hs (hHdrV.inSpan_sub ho hx)
  have hHandleOk : Program.handleClearDeadLeg input s = .ok () sFin := by
    unfold Program.handleClearDeadLeg
    refine step_ok hParse <| step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) <|
      step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hMktWr, rfl⟩) <|
      step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hDexOwn, hDexLen, hDexMag, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hMktOwn, hMktLen, hMktMag, rfl⟩) <|
      step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hPflOwn, hPflLen, hPflMag, rfl⟩) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hMktDex, rfl⟩) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) <|
      step_ld8 <| step_req (by rw [hWD]; rfl) <| step_ok hClkOk <| step_ld64 <| step_ok hClkFind <|
      step_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [show MAX_LEGS.toNat = 8 from rfl]; exact hSlot))) <|
      step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨by
        rw [readPubkey_eq_of_memEqRange hMktKeyHi'.2 (fun x hx => hClkHi x (Nat.le_trans hMktKeyHi'.1 hx.1)),
            readPubkey_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1
              (fun x hx => hClkHi x (Nat.le_trans hPflHi (legPtrAt_inSpan_pfl hf hSlot (hLpV.inSpan_sub (by decide) hx)).1))]
        exact hLegMkt, rfl⟩) <|
      step_ld8 <| step_ld64 <|
      step_req (by rw [hClkSide, hClkRawB]; exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hSideNe, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hRawPos)⟩) <|
      step_ok hSetOk ?_
    have hTailS : (do
        storeU8 lp LegOff.side SIDE_FLAT
        storeU64 lp LegOff.rawBasis 0
        Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx s.slot
        Program.freeLegIfEmpty fData slotIdx) sCls = .ok () sFin := by
      rcases (bind_ok_iff ..).mp hStep4Ok with ⟨_, s1, hS1, hS23⟩
      rcases (bind_ok_iff ..).mp hS23 with ⟨_, s2, hS2, hS3⟩
      exact step_ok hS1 (step_ok hS2 (step_ok hS3 (step_ok hSy2Ok hFrOk)))
    by_cases hIsL : (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true
    · have hIteL : ∀ {α : Type} (a b : α),
          (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then a else b) = a :=
        fun a b => by simp [hIsL]
      rw [hWD, hClkSide, hClkRawB, hIteL]
      have hClsOk' : Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawB true sSet = .ok () sCls := by
        change Program.closeSingleLegSide mData
          (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort)
          (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
          (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.adlLong else MktOff.adlShort)
          rawB true sSet = .ok () sCls at hClsOk
        rw [hIteL, hIteL, hIteL] at hClsOk
        exact hClsOk
      exact step_ok hClsOk' hTailS
    · have hIteR : ∀ {α : Type} (a b : α),
          (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then a else b) = b :=
        fun a b => by simp [hIsL]
      rw [hWD, hClkSide, hClkRawB, hIteR]
      have hClsOk' : Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawB true sSet = .ok () sCls := by
        change Program.closeSingleLegSide mData
          (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort)
          (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
          (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.adlLong else MktOff.adlShort)
          rawB true sSet = .ok () sCls at hClsOk
        rw [hIteR, hIteR, hIteR] at hClsOk
        exact hClsOk
      exact step_ok hClsOk' hTailS
  have hDispFn : ∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.clearDeadLeg → Program.dispatch input s = .ok () sFin := fun n acc0 hPI hLen hOp => by
    unfold Program.dispatch
    exact step_ok hPI (step_req (decide_eq_true hLen) (step_ld8 (by rw [u64_add_0, hOp]; exact hHandleOk)))
  have hFinAct : (sFin.readU64 (mData + MktOff.activeLegs)).toNat = act0.toNat - 1 := by
    rw [hFinM MktOff.activeLegs (by decide)]; exact hT3ActEq
  have hFinR : sFin.readU64 (mData + rOff) = rSide0 - rawB := by
    rw [hFinM rOff (by dsimp only [rOff]; split <;> decide)]; exact hT3R
  have hFinRNat : (sFin.readU64 (mData + rOff)).toNat = rSide0.toNat - rawB.toNat := by
    rw [hFinR, u64_sub_toNat_noWrap hRawLeSide]
  have hFinRLt : (sFin.readU64 (mData + rOff)).toNat < rSide0.toNat := by
    have h1 : 0 < rawB.toNat := hRawPos
    have h2 : rawB.toNat ≤ rSide0.toNat := hRawLeSide
    rw [hFinRNat]; exact Nat.sub_lt (Nat.lt_of_lt_of_le h1 h2) h1
  have hActNZ : sSy2.readU8 (lp + LegOff.active) ≠ 0 := by rw [hSy2Id.1]; exact hT3ActNZ
  have hFinPnlEq : (if sFin.readU8 (lp + LegOff.active) = 0 then 0 else (sFin.readU64 (lp + LegOff.posPnl)).toNat) =
      (sSet.readU64 (lp + LegOff.posPnl)).toNat := by
    rw [op13_freeLeg_finPnl hf hSlot hActNZ hFrOk, hSy2Pnl, hT3LpKeep LegOff.posPnl (by decide) (by decide)]
  refine ⟨sFin, hHandleOk, hDispFn, hFinOut, ?_, hFinAct,
    by rw [hFinAct]; exact Nat.sub_lt (by dsimp only [act0, mData]; exact hActGe1) (by decide),
    hFinR, hFinRNat, hFinRLt,
    by rw [hFinM oiOff (by dsimp only [oiOff]; split <;> decide)]; exact hT3OiN,
    by rw [hFinM oiOff (by dsimp only [oiOff]; split <;> decide), hFinM rOff (by dsimp only [rOff]; split <;> decide)]; exact hT3OiLeR,
    fun hEq => ⟨by rw [hFinM oiOff (by dsimp only [oiOff]; split <;> decide)]; exact hT3LastZ hEq,
                 by rw [hFinR, hEq, UInt64.sub_self]; rfl⟩,
    by rw [hFinM otherOiOff (by dsimp only [otherOiOff]; split <;> decide), hT3MKeep otherOiOff (by dsimp only [otherOiOff]; split <;> decide) (by dsimp only [otherOiOff]; split <;> decide), hClsOthOi, hSetOthOi],
    by rw [hFinM otherROff (by dsimp only [otherROff]; split <;> decide), hT3MKeep otherROff (by dsimp only [otherROff]; split <;> decide) (by dsimp only [otherROff]; split <;> decide), hClsOthR, hSetOthR],
    by rw [hFinM MktOff.adlLong (by decide)]; exact hT3AdlL,
    by rw [hFinM MktOff.adlShort (by decide)]; exact hT3AdlS,
    by rw [hFinD DexOff.totalCapital (by decide), hFinD DexOff.totalInsurance (by decide), hFinD DexOff.totalResidual (by decide), hFinD DexOff.totalRewards (by decide), hFinD DexOff.totalBuffer (by decide),
           hT3DKeep DexOff.totalCapital (by decide), hT3DKeep DexOff.totalInsurance (by decide), hT3DKeep DexOff.totalResidual (by decide), hT3DKeep DexOff.totalRewards (by decide), hT3DKeep DexOff.totalBuffer (by decide),
           hSet5, hClkD64 DexOff.totalCapital (by decide), hClkD64 DexOff.totalInsurance (by decide), hClkD64 DexOff.totalResidual (by decide), hClkD64 DexOff.totalRewards (by decide), hClkD64 DexOff.totalBuffer (by decide)],
    by rw [hFinM MktOff.realizedPool (by decide), hT3MktSt MktOff.realizedPool (by decide) (by decide) (by decide), hFinD DexOff.totalResidual (by decide), hT3DKeep DexOff.totalResidual (by decide)]; exact hSetMR,
    by rw [hFinM MktOff.insurance (by decide), hT3MktSt MktOff.insurance (by decide) (by decide) (by decide), hFinD DexOff.totalInsurance (by decide), hT3DKeep DexOff.totalInsurance (by decide)]; exact hSetMI,
    by rw [hFinM MktOff.buffer (by decide), hT3MktSt MktOff.buffer (by decide) (by decide) (by decide), hFinD DexOff.totalBuffer (by decide), hT3DKeep DexOff.totalBuffer (by decide)]; exact hSetMB,
    by rw [hFinM MktOff.rewardAccrued (by decide), hT3MktSt MktOff.rewardAccrued (by decide) (by decide) (by decide), hFinD DexOff.totalRewards (by decide), hT3DKeep DexOff.totalRewards (by decide)]; exact hSetRew,
    by dsimp only [posPnl0, mData, lp]
       rw [hFinM MktOff.totalPosPnl (by decide), hT3MktSt MktOff.totalPosPnl (by decide) (by decide) (by decide), hFinPnlEq,
           ← hClkM64 MktOff.totalPosPnl (by decide), ← hClkPnl0]; exact hSetTP,
    by dsimp only [dData, fData]
       rw [hFinD DexOff.totalCapital (by decide), hT3DKeep DexOff.totalCapital (by decide),
           hFinP PflOff.capital (by decide), hFinP PflOff.totalLockedMm (by decide), hSy2CapLk,
           hT3FKeep PflOff.capital (by decide) (Or.inl (by decide)), hT3FKeep PflOff.totalLockedMm (by decide) (Or.inl (by decide)),
           ← hClkD64 DexOff.totalCapital (by decide), ← hClkF64 PflOff.capital (by decide), ← hClkF64 PflOff.totalLockedMm (by decide)]; exact hSetCapDeb,
    by dsimp only [dData]; rw [hFinD DexOff.totalCapital (by decide), hT3DKeep DexOff.totalCapital (by decide)]
       exact Nat.le_trans hSetDCLe (by rw [hClkD64 DexOff.totalCapital (by decide)]; exact Nat.le_refl _),
    by dsimp only [fData]; rw [hFinP PflOff.capital (by decide), hFinP PflOff.totalLockedMm (by decide), hSy2CapLk,
           hT3FKeep PflOff.capital (by decide) (Or.inl (by decide)), hT3FKeep PflOff.totalLockedMm (by decide) (Or.inl (by decide))]
       exact Nat.le_trans hSetFCapLe (by rw [hClkF64 PflOff.capital (by decide), hClkF64 PflOff.totalLockedMm (by decide)]; exact Nat.le_refl _),
    fun hActNZFin => by
      rcases hFrSt with rfl | ⟨_, _, h0⟩
      · exact hSy2Mkt.trans hT3Mkt
      · exact absurd h0 hActNZFin⟩
  · rcases hFrSt with rfl | ⟨_, _, hA0⟩
    · exact Or.inr ⟨hSy2Side.trans hT3Side, hSy2RawB.trans hT3Raw0⟩
    · exact Or.inl hA0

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

/-- Sub-lemma executing permissionless `Op 13 ClearDeadLeg` at the `Chain` level (for ANY settled, unsettled
    winning, or unsettled bankrupt leg — NO `exitWindow`, NO `entryK = kSide`) and extracting all
    post-state account fields and DEX/market conservation deltas. -/
private theorem clearDeadLeg_chain_exec {df : DeploymentFacts} {mktKey pKey : Pubkey} {c : Chain} {d m p : ChainAcct} {slotIdx : Nat}
    (hDataB : ChainDataBounded c) (hD : c.accts df.dexKey = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hM : c.accts mktKey = some m) (hLiveM : isLiveMktAcct df.percProgId m) (hDexM : acctMktDex m = df.dexKey)
    (hP : c.accts pKey = some p) (hLiveP : isLivePflAcct df.percProgId p) (hDexP : acctPflDex p = df.dexKey)
    (hWD : acctMktStatus m = STATUS_WINDDOWN)
    (hAdlL : (acctMktAdlLong m).toNat ≤ ADL_ONE.toNat) (hAdlS : (acctMktAdlShort m).toNat ≤ ADL_ONE.toNat)
    (hPnlLeT : (acctLegPosPnl p slotIdx).toNat ≤ (acctMktTotalPosPnl m).toNat)
    (hBGe : (acctMktBuffer m).toNat ≤ (acctDexTotalBuffer d).toNat)
    (hIGe : (acctMktInsurance m).toNat ≤ (acctDexTotalInsurance d).toNat)
    (hRGe : (acctMktRealizedPool m).toNat ≤ (acctDexTotalResidual d).toNat)
    (hRewGe : (acctMktRewardAccrued m).toNat ≤ (acctDexTotalRewards d).toNat)
    (h5Ov : (acctDexTotalCapital d).toNat + (acctDexTotalInsurance d).toNat + (acctDexTotalResidual d).toNat +
              (acctDexTotalRewards d).toNat + (acctDexTotalBuffer d).toNat < 2 ^ 64)
    (hFCapLeD : (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat ≤ (acctDexTotalCapital d).toNat)
    (hSlot : slotIdx < MAX_LEGS.toNat) (hAct : acctLegActive p slotIdx ≠ 0) (hLegMkt : acctLegMarket p slotIdx = mktKey)
    (hSide : acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) (hRawPos : 0 < (acctLegRawBasis p slotIdx).toNat)
    (hActGe1 : 1 ≤ (acctMktActiveLegs m).toNat)
    (hRawLeSide : (acctLegRawBasis p slotIdx).toNat ≤ (if acctLegSide p slotIdx == SIDE_LONG then acctMktRawBasisLong m else acctMktRawBasisShort m).toNat)
    (hOiL : (acctMktOiLong m).toNat ≤ (acctMktRawBasisLong m).toNat) (hOiS : (acctMktOiShort m).toNat ≤ (acctMktRawBasisShort m).toNat)
    (hLegRdy : ChainLegWindDownReady m p slotIdx) :
    let metas := clearDeadLegMetas df.dexKey mktKey pKey
    let c' := executeChainTxn c df.percProgId Program.dispatch metas [] clearDeadLegIx
    WindDownClearStep df mktKey c c' ∧ c'.slot = c.slot ∧
    (∀ k, k ≠ df.dexKey → k ≠ mktKey → k ≠ pKey → c'.accts k = c.accts k) ∧
    ∃ d' m' p', c'.accts df.dexKey = some d' ∧ c'.accts mktKey = some m' ∧ c'.accts pKey = some p' ∧
      isLiveDexAcct df.percProgId d' ∧
      isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧ acctMktStatus m' = STATUS_WINDDOWN ∧
      isLivePflAcct df.percProgId p' ∧ acctPflDex p' = df.dexKey ∧ otherLegsBytesEq p p' slotIdx ∧
      (acctLegActive p' slotIdx = 0 ∨ (acctLegSide p' slotIdx = SIDE_FLAT ∧ acctLegRawBasis p' slotIdx = 0)) ∧
      (acctLegActive p' slotIdx ≠ 0 → acctLegMarket p' slotIdx = mktKey) ∧
      (acctMktActiveLegs m').toNat = (acctMktActiveLegs m).toNat - 1 ∧
      (acctMktRawBasisLong m').toNat = (acctMktRawBasisLong m).toNat - legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx ∧
      (acctMktRawBasisShort m').toNat = (acctMktRawBasisShort m).toNat - legSideRawBasis df c mktKey SIDE_SHORT pKey slotIdx ∧
      (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧ (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
      (acctMktAdlLong m').toNat ≤ ADL_ONE.toNat ∧ (acctMktAdlShort m').toNat ≤ ADL_ONE.toNat ∧
      (acctDexTotalCapital d').toNat + (acctDexTotalInsurance d').toNat + (acctDexTotalResidual d').toNat +
        (acctDexTotalRewards d').toNat + (acctDexTotalBuffer d').toNat =
        (acctDexTotalCapital d).toNat + (acctDexTotalInsurance d).toNat + (acctDexTotalResidual d).toNat +
        (acctDexTotalRewards d).toNat + (acctDexTotalBuffer d).toNat ∧
      (acctMktRealizedPool m').toNat ≤ (acctDexTotalResidual d').toNat ∧
      (acctMktInsurance m').toNat ≤ (acctDexTotalInsurance d').toNat ∧
      (acctMktBuffer m').toNat ≤ (acctDexTotalBuffer d').toNat ∧
      (acctMktRewardAccrued m').toNat ≤ (acctDexTotalRewards d').toNat ∧
      (acctMktTotalPosPnl m').toNat + (acctLegPosPnl p slotIdx).toNat =
        (acctMktTotalPosPnl m).toNat + (if acctLegActive p' slotIdx = 0 then 0 else (acctLegPosPnl p' slotIdx).toNat) ∧
      ((acctDexTotalCapital d).toNat - (acctDexTotalCapital d').toNat =
        ((acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat) -
        ((acctPflCapital p').toNat + (acctPflTotalLockedMm p').toNat)) ∧
      (acctDexTotalCapital d').toNat ≤ (acctDexTotalCapital d).toNat ∧
      (acctPflCapital p').toNat + (acctPflTotalLockedMm p').toNat ≤
        (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 464 →
        (o.toNat + 8 ≤ 176 ∨ (256 ≤ o.toNat ∧ o.toNat + 8 ≤ 288) ∨ (296 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) →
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
  have hdV : DexPtrValid (AccountView.dataPtr pDex) := ⟨by omega, by omega⟩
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
    exact ⟨hLegRdy.2.2.2.1, hLegRdy.2.2.2.2.1, hLegRdy.2.2.2.2.2.1, hLegRdy.2.2.2.2.2.2.1, hLegRdy.2.2.2.2.2.2.2, hLegRdy.2.2.1,
           by have := (acctDexTotalCapital d).toNat_lt; unfold acctPflCapital acctPflTotalLockedMm at hFCapLeD; omega⟩
  have hRawLePre : (sPre.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis)).toNat ≤
      (sPre.readU64 (AccountView.dataPtr pMkt + if sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat := by
    rw [hSidePre, hRawPre]; rcases hSide with hL | hS
    · simp only [hL, beq_self_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.rawBasisLong (by decide)]; have hR := hRawLeSide; simp only [hL, beq_self_eq_true, ↓reduceIte] at hR; exact hR
    · simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.rawBasisShort (by decide)]; have hR := hRawLeSide; simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hR; exact hR
  obtain ⟨sPost, hHandleOk, hDispFn, hPostOut, hLegClosedS, hActEq, _, hRSub, _, _, _, hOiLe, _, hOtherOi, hOtherR,
          hPostAdlL, hPostAdlS, hPost5, hPostMR, hPostMI, hPostMB, hPostRew, hPostTP, hPostCapDeb, hPostDCLe, hPostFCapLe, hPostMkt⟩ :=
    op13_clearDeadLeg_unsettled_or_bankrupt_succeeds (input := ACC_MEM_LO) (s := sPre) (dex := pDex) (mkt := pMkt) (pfl := pPfl)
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
      ((hRdM8 MktOff.status (by decide)).trans hWD) (by rw [hsIdxN]; exact hSlot) (by rw [hRdL8 slotIdx hSlot LegOff.active (by decide)]; exact hAct)
      (by rw [hRdL64 slotIdx hSlot LegOff.marketId (by decide), hRdM64 MktOff.marketId (by decide)]; exact hLegRdy.1)
      (fun j hj => by rw [hsIdxN] at hj; rw [hRdL8 j (by omega) LegOff.active (by decide), hRdL64 j (by omega) LegOff.marketId (by decide), hRdM64 MktOff.marketId (by decide)]; exact hLegRdy.2.1 j hj)
      ⟨by unfold AccountView.keyPtr; have h8 : ABI.accKeyOffset.toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega, by unfold AccountView.keyPtr; have h8 : ABI.accKeyOffset.toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega⟩
      (by rw [serializeTx_slot_accKey c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1), hRdLPk]; exact hLegMkt.symm)
      (by rw [hSidePre]; rcases hSide with h | h <;> (rw [h]; decide)) (by rw [hRawPre]; exact hRawPos)
      (by rw [hRdM64 MktOff.adlLong (by decide)]; exact hAdlL) (by rw [hRdM64 MktOff.adlShort (by decide)]; exact hAdlS) (by rw [hRdM64 MktOff.activeLegs (by decide)]; exact hActGe1)
      (by rw [hRdL64 slotIdx hSlot LegOff.posPnl (by decide), hRdM64 MktOff.totalPosPnl (by decide)]; exact hPnlLeT)
      (by rw [hRdM64 MktOff.buffer (by decide), hRdD64 DexOff.totalBuffer (by decide)]; exact hBGe)
      (by rw [hRdM64 MktOff.insurance (by decide), hRdD64 DexOff.totalInsurance (by decide)]; exact hIGe)
      (by rw [hRdM64 MktOff.realizedPool (by decide), hRdD64 DexOff.totalResidual (by decide)]; exact hRGe)
      (by rw [hRdM64 MktOff.rewardAccrued (by decide), hRdD64 DexOff.totalRewards (by decide)]; exact hRewGe)
      (by rw [hRdD64 DexOff.totalCapital (by decide), hRdD64 DexOff.totalInsurance (by decide), hRdD64 DexOff.totalResidual (by decide), hRdD64 DexOff.totalRewards (by decide), hRdD64 DexOff.totalBuffer (by decide)]; exact h5Ov)
      (by rw [hRdP64 PflOff.capital (by decide), hRdP64 PflOff.totalLockedMm (by decide), hRdD64 DexOff.totalCapital (by decide)]; exact hFCapLeD)
      (by rw [hRdL64 slotIdx hSlot LegOff.lockedMm (by decide), hRdP64 PflOff.totalLockedMm (by decide)]; exact hLegRdy.2.2.1) hSyncPre hRawLePre
      (by dsimp only; rw [hSidePre]; rcases hSide with hL | hS
          · simp only [hL, beq_self_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.oiLong (by decide), hRdM64 MktOff.rawBasisLong (by decide)]; exact hOiL
          · simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hRdM64 MktOff.oiShort (by decide), hRdM64 MktOff.rawBasisShort (by decide)]; exact hOiS)
  have hDispOk := hDispFn _ _ hv.parseIxOnly_valid (by change UInt64.ofNat clearDeadLegIx.size ≥ 1; decide) hIx0
  have hC'Eq : c' = commitTx c metas [] sPost := executeChainTxn_of_ok c df.percProgId Program.dispatch metas [] clearDeadLegIx hDispOk
  change ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ ClearDexW (AccountView.dataPtr pDex) x → ¬ ClearMktW (AccountView.dataPtr pMkt) x → ¬ ClearPflW (AccountView.dataPtr pPfl) sIdxU x → sPost.mem x = sPre.mem x at hPostOut
  have hNotWrite : ∀ {j : Nat} (hj : j < metas.length) {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun {j} hj {x} hx => by
    have hD0 := inSlotOwnerDataLen_disj_data_span c metas [] clearDeadLegIx hB hLt0 hj (hAllND 0 hLt0) (hAllND j hj) 0 DexOff.size (by change _ ≤ (c.acctOrEmpty df.dexKey).data.size; rw [hOrD, hLiveD.2.1]; decide) hx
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
    exact hPostOut x (by omega) (fun hd0 => hD0 (by rw [u64_add_0]; exact clearDexW_sub hdV hd0)) (fun hm => hD1 (by rw [u64_add_0]; exact clearMktW_sub hmV hm)) (fun hp => hD2 (by rw [u64_add_0]; exact clearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp))
  obtain ⟨d', hD', hDOwn', hDSz', _, _, _, hDU32', hDU64', _⟩ := commitTx_writable_slot_read c metas [] clearDeadLegIx df.percProgId sPost df.dexKey d hB hD 0 hLt0 rfl (hAllND 0 hLt0) (metaIsWritable_of_getElem metas hLt0 rfl) (fun x hx => hNotWrite hLt0 (Or.inl hx)) (fun x hx => hNotWrite hLt0 (Or.inr hx))
  obtain ⟨m', hM', hMOwn', hMSz', _, hMByte', _, hMU32', hMU64', hMPk'⟩ := commitTx_writable_slot_read c metas [] clearDeadLegIx df.percProgId sPost mktKey m hB hM 1 hLt1 rfl (hAllND 1 hLt1) (metaIsWritable_of_getElem metas hLt1 rfl) (fun x hx => hNotWrite hLt1 (Or.inl hx)) (fun x hx => hNotWrite hLt1 (Or.inr hx))
  obtain ⟨p', hP', hPOwn', hPSz', _, hPByte', _, hPU32', hPU64', hPPk'⟩ := commitTx_writable_slot_read c metas [] clearDeadLegIx df.percProgId sPost pKey p hB hP 2 hLt2 rfl (hAllND 2 hLt2) (metaIsWritable_of_getElem metas hLt2 rfl) (fun x hx => hNotWrite hLt2 (Or.inl hx)) (fun x hx => hNotWrite hLt2 (Or.inr hx))
  rw [← hC'Eq] at hD' hM' hP'
  have hDKeep0 : ∀ x, inSpan (AccountView.dataPtr pDex + 0) 4 x → sPost.mem x = sPre.mem x := fun x hx => by
    have h4 : (4 : UInt64).toNat = 4 := rfl; have h96 : (96 : UInt64).toNat = 96 := rfl; have h40 : (40 : UInt64).toNat = 40 := rfl
    have h1 := hx.1; have h2 := hx.2; rw [u64_add_0] at h1 h2
    have hxd : inSpan (AccountView.dataPtr pDex) DexOff.size x := by unfold inSpan; rw [hSzD]; exact ⟨h1, by omega⟩
    exact hPostOut x (by omega)
      (fun hd0 => by have a := hd0.1; have b := hd0.2; rw [u64_add_toNat_noWrap (by omega)] at a b; omega)
      (fun hm0 => not_inSpan_of_spansDisjoint hDisjDM (clearMktW_sub hmV hm0) hxd)
      (fun hp0 => not_inSpan_of_spansDisjoint hDisjDF (clearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp0) hxd)
  have hMKeep : ∀ off len : Nat, off + len ≤ 464 → (off + len ≤ 176 ∨ (256 ≤ off ∧ off + len ≤ 288) ∨ (296 ≤ off ∧ off + len ≤ 360)) →
      ∀ x, inSpan (AccountView.dataPtr pMkt + UInt64.ofNat off) (UInt64.ofNat len) x → sPost.mem x = sPre.mem x := fun off len hfit hsep x hx => by
    have h176 : (176 : UInt64).toNat = 176 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
    have h208 : (208 : UInt64).toNat = 208 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl; have h288 : (288 : UInt64).toNat = 288 := rfl
    have h360 : (360 : UInt64).toNat = 360 := rfl; have h400 : (400 : UInt64).toNat = 400 := rfl; have h440 : (440 : UInt64).toNat = 440 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 := hx.1; have h2 := hx.2; rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1 h2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2
    have hxm : inSpan (AccountView.dataPtr pMkt) MktOff.size x := by unfold inSpan; rw [hSzM]; exact ⟨by omega, by omega⟩
    exact hPostOut x (by omega)
      (fun hd0 => not_inSpan_of_spansDisjoint hDisjDM hxm (clearDexW_sub hdV hd0))
      (fun hm => by rcases hm with h | h | h | h | h | h <;> (have a := h.1; have b := h.2; rw [u64_add_toNat_noWrap (by omega)] at a b; rcases hsep with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
      (fun hp => not_inSpan_of_spansDisjoint hDisjMF (clearPflW_sub hfV (by rw [hsIdxN]; exact hSlot) hp) hxm)
  have hPKeep : ∀ off len : Nat, off + len ≤ 976 → (off + len ≤ 16 ∨ (24 ≤ off ∧ off + len ≤ 88) ∨ (144 ≤ off ∧ (off + len ≤ legOffNat slotIdx ∨ legOffNat slotIdx + 104 ≤ off))) →
      ∀ x, inSpan (AccountView.dataPtr pPfl + UInt64.ofNat off) (UInt64.ofNat len) x → sPost.mem x = sPre.mem x := fun off len hfit hsep x hx => by
    have h16 : (16 : UInt64).toNat = 16 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
    have h1a := hx.1; have h2a := hx.2; rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1a h2a; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2a
    have hLpN : (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU).toNat = (AccountView.dataPtr pPfl).toNat + 144 + slotIdx * 104 := by
      unfold Program.legPtrAt; have hm1 : (sIdxU * PflOff.legStride).toNat = slotIdx * 104 := by rw [UInt64.toNat_mul, hsIdxN, hStrP, Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega), u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
    exact hPostOut x (by omega)
      (fun hd0 => not_inSpan_of_spansDisjoint hDisjDF (by unfold inSpan; rw [hSzP]; exact ⟨by omega, by omega⟩) (clearDexW_sub hdV hd0))
      (fun hm => not_inSpan_of_spansDisjoint hDisjMF (by unfold inSpan; rw [hSzP]; exact ⟨by omega, by omega⟩) (clearMktW_sub hmV hm))
      (fun hp => by rcases hp with h | h | h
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
      exact ⟨by rw [hRL', hRSub, hRawPre, hRdM64 MktOff.rawBasisLong (by decide), legSideRawBasis_of_live hP hLiveP hDexP hAct hLegMkt hL, u64_sub_toNat_noWrap (by have h := hRawLeSide; simp only [hL, beq_self_eq_true, ↓reduceIte] at h; exact h)]; rfl,
             by rw [hRS', hOtherR, hRdM64 MktOff.rawBasisShort (by decide), hVS, Nat.sub_zero]; rfl,
             by rw [hOiL', hRL']; exact hOiLe,
             by rw [hOiS', hRS', hOtherOi, hOtherR, hRdM64 MktOff.oiShort (by decide), hRdM64 MktOff.rawBasisShort (by decide)]; exact hOiS⟩
    · have hSF : (sPre.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) == SIDE_LONG) = false := by rw [hSidePre, hS]; rfl
      simp only [hSF, Bool.false_eq_true, ↓reduceIte] at hRSub hOiLe hOtherOi hOtherR
      have hVL : legSideRawBasis df c mktKey SIDE_LONG pKey slotIdx = 0 := by unfold legSideRawBasis; rw [hP]; simp [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]
      exact ⟨by rw [hRL', hOtherR, hRdM64 MktOff.rawBasisLong (by decide), hVL, Nat.sub_zero]; rfl,
             by rw [hRS', hRSub, hRawPre, hRdM64 MktOff.rawBasisShort (by decide), legSideRawBasis_of_live hP hLiveP hDexP hAct hLegMkt hS, u64_sub_toNat_noWrap (by have h := hRawLeSide; simp only [hS, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h; exact h)]; rfl,
             by rw [hOiL', hRL', hOtherOi, hOtherR, hRdM64 MktOff.oiLong (by decide), hRdM64 MktOff.rawBasisLong (by decide)]; exact hOiL,
             by rw [hOiS', hRS']; exact hOiLe⟩
  have hD'Cap : acctDexTotalCapital d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalCapital) := by unfold acctDexTotalCapital; rw [hDU64' DexOff.totalCapital.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hD'Ins : acctDexTotalInsurance d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalInsurance) := by unfold acctDexTotalInsurance; rw [hDU64' DexOff.totalInsurance.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hD'Res : acctDexTotalResidual d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalResidual) := by unfold acctDexTotalResidual; rw [hDU64' DexOff.totalResidual.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hD'Rew : acctDexTotalRewards d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalRewards) := by unfold acctDexTotalRewards; rw [hDU64' DexOff.totalRewards.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hD'Buf : acctDexTotalBuffer d' = sPost.readU64 (AccountView.dataPtr pDex + DexOff.totalBuffer) := by unfold acctDexTotalBuffer; rw [hDU64' DexOff.totalBuffer.toNat (by rw [hLiveD.2.1]; decide), UInt64.ofNat_toNat]
  have hM'RP : acctMktRealizedPool m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.realizedPool) := by unfold acctMktRealizedPool; rw [hMU64' MktOff.realizedPool.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hM'Ins : acctMktInsurance m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.insurance) := by unfold acctMktInsurance; rw [hMU64' MktOff.insurance.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hM'Buf : acctMktBuffer m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.buffer) := by unfold acctMktBuffer; rw [hMU64' MktOff.buffer.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hM'Rew : acctMktRewardAccrued m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.rewardAccrued) := by unfold acctMktRewardAccrued; rw [hMU64' MktOff.rewardAccrued.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hM'TP : acctMktTotalPosPnl m' = sPost.readU64 (AccountView.dataPtr pMkt + MktOff.totalPosPnl) := by unfold acctMktTotalPosPnl; rw [hMU64' MktOff.totalPosPnl.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]
  have hP'Cap : acctPflCapital p' = sPost.readU64 (AccountView.dataPtr pPfl + PflOff.capital) := by unfold acctPflCapital; rw [hPU64' PflOff.capital.toNat (by rw [hLiveP.2.1]; decide), UInt64.ofNat_toNat]
  have hP'Lk : acctPflTotalLockedMm p' = sPost.readU64 (AccountView.dataPtr pPfl + PflOff.totalLockedMm) := by unfold acctPflTotalLockedMm; rw [hPU64' PflOff.totalLockedMm.toNat (by rw [hLiveP.2.1]; decide), UInt64.ofNat_toNat]
  have hP'A : acctLegActive p' slotIdx = sPost.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.active) := by unfold acctLegActive; rw [hPByte' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 0 < _; omega), ← hLegOff slotIdx hSlot LegOff.active (by decide)]; rfl
  have hP'Pnl : acctLegPosPnl p' slotIdx = sPost.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.posPnl) := by unfold acctLegPosPnl; rw [hPU64' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 64 + 8 ≤ _; omega), ← hLegOff slotIdx hSlot LegOff.posPnl (by decide)]
  refine ⟨⟨pKey, sPost, hB, hDispOk, rfl⟩, by rw [hC'Eq]; rfl,
    fun k h1 h2 h3 => by rw [hC'Eq]; exact commitTx_not_writable_eq c metas [] sPost (by simp [metas, clearDeadLegMetas, metaIsWritable, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm, beq_false_of_ne h3.symm]),
    d', m', p', hD', hM', hP',
    ⟨hDOwn'.trans hLiveD.1, hDSz'.trans hLiveD.2.1, by unfold acctMagic; rw [hDU32' 0 (by rw [hLiveD.2.1]; decide)]; exact (readU32_eq_of_memEqRange (by rw [u64_add_0]; omega) hDKeep0).trans ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt0 (hAllND 0 hLt0) hD 0 (by rw [hLiveD.2.1]; decide)).trans hLiveD.2.2)⟩,
    ⟨hMOwn'.trans hLiveM.1, hMSz'.trans hLiveM.2.1, by unfold acctMagic; rw [hMU32' 0 (by rw [hLiveM.2.1]; decide)]; exact (readU32_eq_of_memEqRange (by change ((AccountView.dataPtr pMkt) + UInt64.ofNat 0).toNat + 4 ≤ 2 ^ 64; rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]; omega) fun x hx => hMKeep 0 4 (by decide) (by decide) x hx).trans ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM 0 (by rw [hLiveM.2.1]; decide)).trans hLiveM.2.2)⟩,
    by unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; have h16 : MktOff.dex.toNat = 16 := rfl; exact (readPubkey_eq_of_memEqRange (by change (AccountView.dataPtr pMkt + MktOff.dex).toNat + 32 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hMKeep MktOff.dex.toNat 32 (by decide) (by decide) x (by rw [UInt64.ofNat_toNat]; exact hx)).trans ((serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt1 (hAllND 1 hLt1) hM MktOff.dex (by rw [hLiveM.2.1]; decide)).trans hDexM),
    by unfold acctMktStatus; rw [hMByte' MktOff.status.toNat (by rw [hLiveM.2.1]; decide)]; have : MktOff.status.toNat = 4 := rfl; exact (hMKeep MktOff.status.toNat 1 (by decide) (by decide) _ ⟨Nat.le_refl _, by rw [UInt64.ofNat_toNat, u64_add_toNat_noWrap (by omega)]; change _ < _ + 1; omega⟩).trans (by rw [UInt64.ofNat_toNat]; exact (hRdM8 MktOff.status (by decide)).trans hWD),
    ⟨hPOwn'.trans hLiveP.1, hPSz'.trans hLiveP.2.1, by unfold acctMagic; rw [hPU32' 0 (by rw [hLiveP.2.1]; decide)]; exact (readU32_eq_of_memEqRange (by change ((AccountView.dataPtr pPfl) + UInt64.ofNat 0).toNat + 4 ≤ 2 ^ 64; rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]; omega) fun x hx => hPKeep 0 4 (by decide) (Or.inl (by decide)) x hx).trans ((serializeTx_slot_readU32_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP 0 (by rw [hLiveP.2.1]; decide)).trans hLiveP.2.2)⟩,
    by unfold acctPflDex; rw [hPPk' PflOff.dex.toNat (by rw [hLiveP.2.1]; decide), UInt64.ofNat_toNat]; have h24 : PflOff.dex.toNat = 24 := rfl; exact (readPubkey_eq_of_memEqRange (by change (AccountView.dataPtr pPfl + PflOff.dex).toNat + 32 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hPKeep PflOff.dex.toNat 32 (by decide) (Or.inr (Or.inl (by decide))) x (by rw [UInt64.ofNat_toNat]; exact hx)).trans ((serializeTx_slot_readPubkey_at c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) hP PflOff.dex (by rw [hLiveP.2.1]; decide)).trans hDexP),
    fun j hj hne b hb => by have hFit : legOffNat j + b < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
                            have hPreB := serializeTx_slot_readU8 c metas [] clearDeadLegIx df.percProgId hB hLt2 (hAllND 2 hLt2) (legOffNat j + b) (by change _ < (c.acctOrEmpty pKey).data.size; rw [hOrP, hLiveP.2.1]; exact hFit)
                            change sPre.mem (AccountView.dataPtr pPfl + UInt64.ofNat (legOffNat j + b)) = byteArrayRead (c.acctOrEmpty pKey).data _ at hPreB; rw [hOrP] at hPreB
                            rw [hPByte' (legOffNat j + b) (by rw [hLiveP.2.1]; exact hFit), hPKeep (legOffNat j + b) 1 (by omega) (Or.inr (Or.inr ⟨by unfold legOffNat; rw [hHdrP, hStrP]; omega, by unfold legOffNat; rw [hHdrP, hStrP]; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt; exact Or.inl (by omega); exact Or.inr (by omega)⟩)) _ ⟨Nat.le_refl _, by rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)]; omega⟩, hPreB],
    by have hS : acctLegSide p' slotIdx = sPost.readU8 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.side) := by unfold acctLegSide; rw [hPByte' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 1 < _; omega), ← hLegOff slotIdx hSlot LegOff.side (by decide)]; rfl
       have hR : acctLegRawBasis p' slotIdx = sPost.readU64 (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.rawBasis) := by unfold acctLegRawBasis; rw [hPU64' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), ← hLegOff slotIdx hSlot LegOff.rawBasis (by decide)]
       rcases hLegClosedS with h0 | ⟨hF, hR0⟩; exact Or.inl (hP'A.trans h0); exact Or.inr ⟨hS.trans hF, hR.trans hR0⟩,
    fun hActP' => by
      have hMO : LegOff.market.toNat = 16 := rfl
      have hPk' : acctLegMarket p' slotIdx = readPubkey sPost (Program.legPtrAt (AccountView.dataPtr pPfl) sIdxU + LegOff.market) := by
        unfold acctLegMarket; rw [hPPk' _ (by rw [hLiveP.2.1]; unfold legOffNat; rw [hHdrP, hStrP]; omega), ← hLegOff slotIdx hSlot LegOff.market (by decide)]
      rw [hPk', hPostMkt (by rw [← hP'A]; exact hActP'), hRdLPk, hLegMkt],
    by unfold acctMktActiveLegs; rw [hMU64' MktOff.activeLegs.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat, hActEq, hRdM64 MktOff.activeLegs (by decide)],
    hM'Side.1, hM'Side.2.1, hM'Side.2.2.1, hM'Side.2.2.2,
    by unfold acctMktAdlLong; rw [hMU64' MktOff.adlLong.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; exact hPostAdlL,
    by unfold acctMktAdlShort; rw [hMU64' MktOff.adlShort.toNat (by rw [hLiveM.2.1]; decide), UInt64.ofNat_toNat]; exact hPostAdlS,
    by rw [hD'Cap, hD'Ins, hD'Res, hD'Rew, hD'Buf, hPost5, hRdD64 DexOff.totalCapital (by decide), hRdD64 DexOff.totalInsurance (by decide), hRdD64 DexOff.totalResidual (by decide), hRdD64 DexOff.totalRewards (by decide), hRdD64 DexOff.totalBuffer (by decide)]; rfl,
    by rw [hM'RP, hD'Res]; exact hPostMR,
    by rw [hM'Ins, hD'Ins]; exact hPostMI,
    by rw [hM'Buf, hD'Buf]; exact hPostMB,
    by rw [hM'Rew, hD'Rew]; exact hPostRew,
    by unfold acctMktTotalPosPnl acctLegPosPnl at *; rw [hM'TP, hP'A, hP'Pnl, ← hRdM64 MktOff.totalPosPnl (by decide), ← hRdL64 slotIdx hSlot LegOff.posPnl (by decide)]; exact hPostTP,
    by unfold acctDexTotalCapital acctPflCapital acctPflTotalLockedMm at *; rw [hD'Cap, hP'Cap, hP'Lk, ← hRdD64 DexOff.totalCapital (by decide), ← hRdP64 PflOff.capital (by decide), ← hRdP64 PflOff.totalLockedMm (by decide)]; exact hPostCapDeb,
    by rw [hD'Cap]; rw [hRdD64 DexOff.totalCapital (by decide)] at hPostDCLe; exact hPostDCLe,
    by rw [hP'Cap, hP'Lk]; rw [hRdP64 PflOff.capital (by decide), hRdP64 PflOff.totalLockedMm (by decide)] at hPostFCapLe; exact hPostFCapLe,
    fun o ho hsep => by rw [hMU64' o.toNat (by rw [hLiveM.2.1]; exact ho), UInt64.ofNat_toNat]; exact (readU64_eq_of_memEqRange (by change (AccountView.dataPtr pMkt + o).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => hMKeep o.toNat 8 ho hsep x (by rw [UInt64.ofNat_toNat]; exact hx)).trans (hRdM64 o ho)⟩

/-- **Gap §2.3a Single-Leg Wind-Down Preservation (`sideRawSumInv_preserved_by_clearDeadLeg`)**:
    Discharges `rawB ≤ rSide` AUTOMATICALLY from `ChainMktSideRawSumInv`, executes permissionless
    compiled `Program.dispatch` `Op 13 ClearDeadLeg` for ANY open leg (settled, unsettled winning, OR
    unsettled bankrupt — NO `exitWindow`, NO `entryK = kSide`!), **PRESERVES `ChainMktSideRawSumInv`** &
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
    (∀ k, k ≠ df.dexKey → k ≠ mktKey → k ≠ pKey → c'.accts k = c.accts k) := by
  intro metas c'
  obtain ⟨hDataB, hSideInv, hCoh, d, m, hD, hLiveD, hM, hWD, hAdlL, hAdlS, h5Ov, hRGe, hIGe, hBGe, hRewGe, hSumPnl, hSumCap, hAllLegs⟩ := hInv
  obtain ⟨hNd, hCover, m0, hM0, hLiveM, hDexM, hSumL, hSumS, hCnt, hOiL, hOiS⟩ := hSideInv; rw [hM] at hM0; cases hM0
  obtain ⟨p, hP, hLiveP, hDexP, hAct, hLegMkt, hSide, hRawPos⟩ := legOpenBool_eq_true_iff.mp hOpen
  have hMem := hCover pKey p hP hLiveP hDexP; have ⟨hLegRdy, hUniqP⟩ := hAllLegs pKey p slotIdx hP hLiveP hDexP hSlot hOpen
  have hRawLeSide := sideRawSumInv_implies_leg_rawB_le_rSide ⟨hNd, hCover, m, hM, hLiveM, hDexM, hSumL, hSumS, hCnt, hOiL, hOiS⟩ hM hP hLiveP hDexP hSlot hAct hLegMkt hSide
  have hActGe1 : 1 ≤ (acctMktActiveLegs m).toNat := by have := countChainLegs_clear_one_nodup (legOpenBool df c mktKey) MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot hOpen; omega
  have hPnlLeSum : (acctLegPosPnl p slotIdx).toNat ≤ sumChainLegs (legMktPosPnl df c mktKey) MAX_LEGS.toNat pflKeys := by
    rw [← legMktPosPnl_of_live hP hLiveP hDexP hAct hLegMkt]; exact sumChainLegs_mem_le _ MAX_LEGS.toNat pflKeys hMem hSlot
  have hFCapLeSum : (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat ≤ sumListMap (pflTotalCapNat df c) pflKeys := by
    rw [← pflTotalCapNat_of_live hP hLiveP hDexP]; exact sumListMap_mem_le _ pflKeys hMem
  obtain ⟨hStep, _, hUnt, d', m', p', hD', hM', hP', hLiveD', hLiveM', hDexM', hWD', hLiveP', hDexP', hOtherLegsP',
          hSlotClosedP', hSlotMktP', hM'Act, hM'RL, hM'RS, hM'OiL, hM'OiS, hPostAdlL, hPostAdlS,
          h5Eq, hR', hI', hB', hRew', hTP', hCapDeb', hDCLe', hFCapLe', hMU64Keep⟩ :=
    clearDeadLeg_chain_exec hDataB hD hLiveD hM hLiveM hDexM hP hLiveP hDexP hWD hAdlL hAdlS
      (Nat.le_trans hPnlLeSum hSumPnl) hBGe hIGe hRGe hRewGe h5Ov (Nat.le_trans hFCapLeSum hSumCap)
      hSlot hAct hLegMkt hSide hRawPos hActGe1 hRawLeSide hOiL hOiS hLegRdy
  have hLegEqOther : ∀ k, ∀ i < MAX_LEGS.toNat, ¬ (k = pKey ∧ i = slotIdx) →
      (∀ sd, legSideRawBasis df c' mktKey sd k i = legSideRawBasis df c mktKey sd k i) ∧
      legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i ∧
      legMktPosPnl df c' mktKey k i = legMktPosPnl df c mktKey k i := fun k i hi hne => by
    by_cases hk : k = pKey
    · subst hk; have hF := legBytesEq_preserves_fields (hOtherLegsP' i hi (fun h => hne ⟨rfl, h⟩))
      have hB1 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP', hDexP'⟩; have hB0 := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP, hDexP⟩
      exact ⟨fun sd => by unfold legSideRawBasis; rw [hP', hP]; dsimp only; rw [hB1, hB0, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1],
             by unfold legOpenBool; rw [hP', hP]; dsimp only; rw [hB1, hB0, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1],
             by unfold legMktPosPnl; rw [hP', hP]; dsimp only; rw [hB1, hB0, hF.1, hF.2.2.2.1, hF.2.2.2.2.2.2.1]⟩
    · by_cases hd : k = df.dexKey
      · subst hd
        have hB1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD' (isLiveDexPflBool_eq_true_iff.mp h).1
        have hB0 : isLiveDexPflBool df d = false := Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLiveD (isLiveDexPflBool_eq_true_iff.mp h).1
        exact ⟨fun sd => by unfold legSideRawBasis; rw [hD', hD]; simp [hB1, hB0],
               by unfold legOpenBool; rw [hD', hD]; simp [hB1, hB0],
               by unfold legMktPosPnl; rw [hD', hD]; simp [hB1, hB0]⟩
      · by_cases hm : k = mktKey
        · subst hm; have hB1 : isLiveDexPflBool df m' = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLiveM' (isLiveDexPflBool_eq_true_iff.mp h).1
          have hB0 : isLiveDexPflBool df m = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLiveM (isLiveDexPflBool_eq_true_iff.mp h).1
          exact ⟨fun sd => by unfold legSideRawBasis; rw [hM', hM]; simp [hB1, hB0],
                 by unfold legOpenBool; rw [hM', hM]; simp [hB1, hB0],
                 by unfold legMktPosPnl; rw [hM', hM]; simp [hB1, hB0]⟩
        · have hEq := hUnt k hd hm hk
          exact ⟨fun sd => by unfold legSideRawBasis; rw [hEq],
                 by unfold legOpenBool; rw [hEq],
                 by unfold legMktPosPnl; rw [hEq]⟩
  have hCl := leg_closed_zeroes_sum_and_open (df := df) (mktKey := mktKey) hP' hSlotClosedP'
  have hSideInv' : ChainMktSideRawSumInv df c' mktKey pflKeys := by
    have hCover' : ∀ k a, c'.accts k = some a → isLivePflAcct df.percProgId a → acctPflDex a = df.dexKey → k ∈ pflKeys := fun k a hk hL hDk => by
      by_cases h1 : k = df.dexKey; · subst h1; rw [hD'] at hk; cases hk; exact absurd hL (isLiveDexAcct_not_pfl hLiveD')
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
                           · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).2.1]
      exact countChainLegs_clear_one_nodup _ MAX_LEGS.toNat pflKeys pKey slotIdx hNd hMem hSlot hOpen
    exact ⟨hNd, hCover', m', hM', hLiveM', hDexM', by rw [hM'RL, hSumL, hSL'], by rw [hM'RS, hSumS, hSS'], by omega, hM'OiL, hM'OiS⟩
  have hCoh' : ChainMktLegCoherent df c' mktKey := fun qKey q i hQ hLQ hDQ hi hActQ hLMQ => by
    by_cases h1 : qKey = df.dexKey; · subst h1; rw [hD'] at hQ; cases hQ; exact absurd hLQ (isLiveDexAcct_not_pfl hLiveD')
    by_cases h2 : qKey = mktKey; · subst h2; rw [hM'] at hQ; cases hQ; exact absurd hLQ (isLiveMktAcct_not_pfl hLiveM')
    by_cases h3 : qKey = pKey
    · subst h3; rw [hP'] at hQ; cases hQ
      by_cases his : i = slotIdx
      · subst his; rcases hSlotClosedP' with h0 | ⟨hF, hR0⟩
        · exact absurd h0 hActQ
        · exact Or.inl ⟨hF, hR0⟩
      · have hF := legBytesEq_preserves_fields (hOtherLegsP' i hi his)
        rw [← hF.2.2.2.2.1, ← hF.2.1]
        exact hCoh qKey p i hP hLiveP hDexP hi (by rwa [hF.1]) (by rwa [hF.2.2.2.1])
    · rw [hUnt qKey h1 h2 h3] at hQ; exact hCoh qKey q i hQ hLQ hDQ hi hActQ hLMQ
  have hNewPnlSlot : legMktPosPnl df c' mktKey pKey slotIdx = if acctLegActive p' slotIdx = 0 then 0 else (acctLegPosPnl p' slotIdx).toNat := by
    by_cases hAZ : acctLegActive p' slotIdx = 0
    · simp only [hAZ, ↓reduceIte]; unfold legMktPosPnl; rw [hP']; simp [hAZ]
    · simp only [hAZ, ↓reduceIte]; exact legMktPosPnl_of_live hP' hLiveP' hDexP' hAZ (hSlotMktP' hAZ)
  have hSumPnl' : sumChainLegs (legMktPosPnl df c' mktKey) MAX_LEGS.toNat pflKeys ≤ (acctMktTotalPosPnl m').toNat := by
    let newP := if acctLegActive p' slotIdx = 0 then 0 else (acctLegPosPnl p' slotIdx).toNat
    have hUpd := sumChainLegs_update_one_nodup (legMktPosPnl df c mktKey) MAX_LEGS.toNat pflKeys pKey slotIdx newP hNd hMem hSlot
    have hEq := sumChainLegs_congr (legMktPosPnl df c' mktKey)
      (fun k i => if k = pKey ∧ i = slotIdx then newP else legMktPosPnl df c mktKey k i) MAX_LEGS.toNat pflKeys
      fun k _ i hi => by by_cases hki : k = pKey ∧ i = slotIdx
                         · rcases hki with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact hNewPnlSlot
                         · simp only [hki, ↓reduceIte]; exact (hLegEqOther k i hi hki).2.2
    rw [hEq]; rw [legMktPosPnl_of_live hP hLiveP hDexP hAct hLegMkt] at hUpd; omega
  have hSumCap' : sumListMap (pflTotalCapNat df c') pflKeys ≤ (acctDexTotalCapital d').toNat := by
    let oldC := (acctPflCapital p).toNat + (acctPflTotalLockedMm p).toNat
    let newC := (acctPflCapital p').toNat + (acctPflTotalLockedMm p').toNat
    have hUpd := sumListMap_update_nodup (pflTotalCapNat df c) pflKeys pKey newC hNd hMem
    have hEq := sumListMap_congr (pflTotalCapNat df c') (fun k => if k = pKey then newC else pflTotalCapNat df c k) pflKeys
      fun k _ => by
        by_cases hk : k = pKey
        · subst hk; simp only [↓reduceIte]; exact pflTotalCapNat_of_live hP' hLiveP' hDexP'
        · simp only [hk, ↓reduceIte]
          by_cases h1 : k = df.dexKey
          · subst h1; unfold pflTotalCapNat; rw [hD', hD]
            simp [Bool.eq_false_iff.mpr (fun h => isLiveDexAcct_not_pfl hLiveD' (isLiveDexPflBool_eq_true_iff.mp h).1),
                  Bool.eq_false_iff.mpr (fun h => isLiveDexAcct_not_pfl hLiveD (isLiveDexPflBool_eq_true_iff.mp h).1)]
          · by_cases h2 : k = mktKey
            · subst h2; unfold pflTotalCapNat; rw [hM', hM]
              simp [Bool.eq_false_iff.mpr (fun h => isLiveMktAcct_not_pfl hLiveM' (isLiveDexPflBool_eq_true_iff.mp h).1),
                    Bool.eq_false_iff.mpr (fun h => isLiveMktAcct_not_pfl hLiveM (isLiveDexPflBool_eq_true_iff.mp h).1)]
            · unfold pflTotalCapNat; rw [hUnt k h1 h2 hk]
    rw [hEq]; rw [pflTotalCapNat_of_live hP hLiveP hDexP] at hUpd; omega
  have hWDInv' : WindDownReadyInv df mktKey pflKeys c' := by
    refine ⟨fun k a hk => by by_cases h1 : k = df.dexKey; subst h1; rw [hD'] at hk; cases hk; rw [hLiveD'.2.1, ← hLiveD.2.1]; exact hDataB _ d hD; by_cases h2 : k = mktKey; subst h2; rw [hM'] at hk; cases hk; rw [hLiveM'.2.1, ← hLiveM.2.1]; exact hDataB _ m hM; by_cases h3 : k = pKey; subst h3; rw [hP'] at hk; cases hk; rw [hLiveP'.2.1, ← hLiveP.2.1]; exact hDataB _ p hP; rw [hUnt k h1 h2 h3] at hk; exact hDataB k a hk,
      hSideInv', hCoh', d', m', hD', hLiveD', hM', hWD', hPostAdlL, hPostAdlS,
      by rw [h5Eq]; exact h5Ov, hR', hI', hB', hRew', hSumPnl', hSumCap', fun qKey q sQ hQ hLQ hDQ hsQ hOpenQ => ?_⟩
    have hQNeD : qKey ≠ df.dexKey := fun h => by subst h; rw [hD'] at hQ; cases hQ; exact isLiveDexAcct_not_pfl hLiveD' hLQ
    have hQNeM : qKey ≠ mktKey := fun h => by subst h; rw [hM'] at hQ; cases hQ; exact isLiveMktAcct_not_pfl hLiveM' hLQ
    have hQNeP : qKey ≠ pKey := fun h => by subst h; by_cases hsEq : sQ = slotIdx; subst hsEq; rw [hCl.2.2] at hOpenQ; cases hOpenQ; rw [(hLegEqOther qKey sQ hsQ (fun ⟨_, b⟩ => hsEq b)).2.1, hUniqP sQ hsQ hsEq] at hOpenQ; cases hOpenQ
    have hQc : c.accts qKey = some q := (hUnt qKey hQNeD hQNeM hQNeP).symm.trans hQ
    have ⟨hRdyQ, hUniqQ⟩ := hAllLegs qKey q sQ hQc hLQ hDQ hsQ (by rwa [(hLegEqOther qKey sQ hsQ (fun ⟨a, _⟩ => hQNeP a)).2.1] at hOpenQ)
    refine ⟨?_, fun j hj hne => by rw [(hLegEqOther qKey j hj (fun ⟨a, _⟩ => hQNeP a)).2.1]; exact hUniqQ j hj hne⟩
    unfold ChainLegWindDownReady acctMktMarketId acctMktMarkPrice acctMktMmBps acctMktImBps acctMktMinMm at hRdyQ ⊢
    rw [hMU64Keep MktOff.marketId (by decide) (by decide), hMU64Keep MktOff.markPrice (by decide) (by decide),
        hMU64Keep MktOff.mmBps (by decide) (by decide), hMU64Keep MktOff.imBps (by decide) (by decide),
        hMU64Keep MktOff.minMm (by decide) (by decide)]; exact hRdyQ
  have hCM : (chainMktActiveLegs c mktKey).toNat = (acctMktActiveLegs m).toNat := by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hM]
  have hChainAct : (chainMktActiveLegs c' mktKey).toNat = (chainMktActiveLegs c mktKey).toNat - 1 := by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hM', hM]; exact hM'Act
  exact ⟨hStep, hWDInv', hSideInv', hChainAct, by omega, hUnt⟩

/-- Alias emphasizing general settled/unsettled/bankrupt `Op 13 ClearDeadLeg` preservation. -/
theorem sideRawSumInv_preserved_by_clearDeadLeg_general
    {df : DeploymentFacts} {mktKey pKey : Pubkey} {pflKeys : List Pubkey} {c : Chain} {slotIdx : Nat}
    (hInv : WindDownReadyInv df mktKey pflKeys c) (hSlot : slotIdx < MAX_LEGS.toNat)
    (hOpen : legOpenBool df c mktKey pKey slotIdx = true) :
    let metas := clearDeadLegMetas df.dexKey mktKey pKey
    let c' := executeChainTxn c df.percProgId Program.dispatch metas [] clearDeadLegIx
    WindDownClearStep df mktKey c c' ∧ WindDownReadyInv df mktKey pflKeys c' ∧ ChainMktSideRawSumInv df c' mktKey pflKeys ∧
    (chainMktActiveLegs c' mktKey).toNat = (chainMktActiveLegs c mktKey).toNat - 1 ∧
    (chainMktActiveLegs c' mktKey).toNat < (chainMktActiveLegs c mktKey).toNat ∧
    (∀ k, k ≠ df.dexKey → k ≠ mktKey → k ≠ pKey → c'.accts k = c.accts k) :=
  sideRawSumInv_preserved_by_clearDeadLeg hInv hSlot hOpen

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
  obtain ⟨hDataB, hSideInv, _, d0, m0, hD0, hLiveD, hM0, hWD, _⟩ := hInv; rw [hD] at hD0; cases hD0; rw [hM] at hM0; cases hM0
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
    rw [bind_ok_iff] at hR; rcases hR with ⟨_, s4, h4, hR⟩; rw [storeU64_ok_iff] at h4; subst s4
    have hSwM := (kernel_sweepResolvedDust_spec _ _ _ _ hdV hmV hDisjDM hR).1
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
    rw [hSwM x hNoSw,
        mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (by decide) (by decide)).2.1 (fun hi => hnm (hmV.inSpan_sub (by decide) hi)),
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
    Closes `/tmp/perc.md` §2.3 & §3: joins `ChainMktSideRawSumInv` (automatic `rawB ≤ rSide`),
    compiled permissionless `Op 13 ClearDeadLeg` (NO `exitWindow`, NO `entryK = kSide` — works from
    ANY settled, unsettled winning, OR unsettled bankrupt wind-down state), `LeanSVM.Verify.liveness_bounded_steps`,
    and permissionless `Op 16 ResolveMarket` (followed by `Op 17 ClaimResolved` via `Liveness.op17_claimResolved_succeeds`). -/
theorem proofC_winddown_joined_progress_and_termination {df : DeploymentFacts} {vb : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vb} {aS aP : Pubkey → Prop}
    {mktKey : Pubkey} {pflKeys : List Pubkey} {c0 : Chain}
    (hInv0 : WindDownReadyInv df mktKey pflKeys c0) :
    ∃ cN cRes,
      ReachWithin (WindDownClearStep df mktKey) (chainMktActiveLegs c0 mktKey).toNat c0 cN ∧
      WindDownAgaveTrace df tcb aS aP c0 cN ∧ WindDownAgaveTrace df tcb aS aP c0 cRes ∧
      ChainMktSideRawSumInv df cN mktKey pflKeys ∧
      chainMktActiveLegs cN mktKey = 0 ∧ chainMktRawBasisLong cN mktKey = 0 ∧
      chainMktRawBasisShort cN mktKey = 0 ∧ chainMktOiLong cN mktKey = 0 ∧ chainMktOiShort cN mktKey = 0 ∧
      cRes = executeChainTxn cN df.percProgId Program.dispatch (resolveMarketMetas df.dexKey mktKey) [] resolveMarketIx ∧
      chainMktStatus cRes mktKey = STATUS_RESOLVED ∧
      chainMktResolvedNum cRes mktKey =
        (if chainMktRealizedPool cN mktKey < chainMktTotalPosPnl cN mktKey
         then chainMktRealizedPool cN mktKey else chainMktTotalPosPnl cN mktKey) ∧
      chainMktResolvedDen cRes mktKey = chainMktTotalPosPnl cN mktKey := by
  have hProg : ∀ c, WindDownReadyInv df mktKey pflKeys c → ¬ ((chainMktActiveLegs c mktKey).toNat = 0) →
      ∃ c', WindDownClearStep df mktKey c c' ∧ WindDownReadyInv df mktKey pflKeys c' ∧
        (chainMktActiveLegs c' mktKey).toNat < (chainMktActiveLegs c mktKey).toNat := by
    intro c hW hNz
    have hW0 := hW
    obtain ⟨_, hSideInv, _, d, m, _, _, hM, _⟩ := hW0
    obtain ⟨pKey, _, p, hP, hLP, hDP, slotIdx, hSlot, hAct, hLM, hSide, hRawPos, _⟩ :=
      sideRawSumInv_activeLegs_pos_exists_open_leg hSideInv hM (by unfold chainMktActiveLegs Chain.acctOrEmpty at hNz; rw [hM] at hNz; exact Nat.pos_of_ne_zero hNz)
    obtain ⟨hStep, hW', _, _, hLt, _⟩ := sideRawSumInv_preserved_by_clearDeadLeg hW hSlot (legOpenBool_eq_true_iff.mpr ⟨p, hP, hLP, hDP, hAct, hLM, hSide, hRawPos⟩)
    exact ⟨_, hStep, hW', hLt⟩
  obtain ⟨cN, hReach, hWN, hAct0⟩ :=
    liveness_bounded_steps (WindDownClearStep df mktKey) (WindDownReadyInv df mktKey pflKeys)
      (fun c => (chainMktActiveLegs c mktKey).toNat = 0) (fun c => (chainMktActiveLegs c mktKey).toNat) hProg c0 hInv0
  have hWN' := hWN
  obtain ⟨_, hSideN, _, dN, mN, hDN, _, hMN, _⟩ := hWN'
  have hBktN := windDownReadyInv_implies_resolveMarketBucketBounds hWN hDN hMN
  have hAll0 := sideRawSumInv_activeLegs_zero_implies_all_zero hSideN hMN (by unfold chainMktActiveLegs Chain.acctOrEmpty at hAct0; rw [hMN] at hAct0; exact hAct0)
  obtain ⟨_, _, hResStep, hStRes, hRNRes, hRDRes, _⟩ := proofC_winddown_op16_resolve_chain_step (tcb := tcb) (aS := aS) (aP := aP) hWN hAct0 hDN hMN hBktN
  have hToAg : ∀ {k a b}, ReachWithin (WindDownClearStep df mktKey) k a b → WindDownAgaveTrace df tcb aS aP a b := fun hR => by
    induction hR with
    | refl c _ => exact ProgramAgaveTrace.refl c
    | step hs _ ih => exact ProgramAgaveTrace.trans (ProgramAgaveTrace.single (windDownClearStep_to_agaveStep hs)) ih
  have hTrN := hToAg hReach
  have hRP_eq : chainMktRealizedPool cN mktKey = acctMktRealizedPool mN := by unfold chainMktRealizedPool Chain.acctOrEmpty; rw [hMN]
  have hTP_eq : chainMktTotalPosPnl cN mktKey = acctMktTotalPosPnl mN := by unfold chainMktTotalPosPnl Chain.acctOrEmpty; rw [hMN]
  exact ⟨cN, _, hReach, hTrN, ProgramAgaveTrace.trans hTrN (ProgramAgaveTrace.single hResStep), hSideN,
    by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hMN]; exact hAll0.1, by unfold chainMktRawBasisLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.1,
    by unfold chainMktRawBasisShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.1, by unfold chainMktOiLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.1,
    by unfold chainMktOiShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.2, rfl, hStRes, by rw [hRNRes, hRP_eq, hTP_eq], by rw [hRDRes, hTP_eq]⟩

/-- **Mainnet + W4 Frozen `LoaderLinkedTrace` Corollary (`mainnet_proofC_winddown_joined_progress_and_termination`)**. -/
theorem mainnet_proofC_winddown_joined_progress_and_termination
    (hUnique : PdaTargetSeedUnique MAINNET_VAULT_PDA (pda3SeedsBytes TAG_DEX_VAULT MAINNET_DEX MAINNET_VAULT_BUMP) (pubkeyToBytes MAINNET_PERCOLATOR_PROG))
    {pdPerc pdOrac pdAmm pdRew : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit} {elfBytes : ByteArray}
    {allowedSigners : Pubkey → Prop} {mktKey : Pubkey} {pflKeys : List Pubkey} {c0 : Chain} {aPd0 : ChainAcct}
    (hPd0 : c0.accts pdPerc = some aPd0) (hAllFrozen : mainnetAllProgramsFrozen c0 pdPerc pdOrac pdAmm pdRew)
    (hHolds0 : programDataHoldsElf elfBytes aPd0) (hExactSize : aPd0.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size)
    (hExecElf : execOfBytes elfBytes = Program.dispatch)
    (hInv0 : WindDownReadyInv mainnetDeploymentFacts mktKey pflKeys c0) :
    ∃ cN cRes,
      ReachWithin (WindDownClearStep mainnetDeploymentFacts mktKey) (chainMktActiveLegs c0 mktKey).toNat c0 cN ∧
      WindDownLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c0 cN ∧
      WindDownLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c0 cRes ∧
      (∃ aPdN, cRes.accts pdPerc = some aPdN ∧ aPdN.isFrozenProgramData ∧ programDataHoldsElf elfBytes aPdN ∧ liveElfBytes cRes pdPerc = elfBytes) ∧
      ChainMktSideRawSumInv mainnetDeploymentFacts cN mktKey pflKeys ∧
      chainMktActiveLegs cN mktKey = 0 ∧ chainMktRawBasisLong cN mktKey = 0 ∧
      chainMktRawBasisShort cN mktKey = 0 ∧ chainMktOiLong cN mktKey = 0 ∧ chainMktOiShort cN mktKey = 0 ∧
      cRes = executeChainTxn cN mainnetDeploymentFacts.percProgId Program.dispatch (resolveMarketMetas mainnetDeploymentFacts.dexKey mktKey) [] resolveMarketIx ∧
      chainMktStatus cRes mktKey = STATUS_RESOLVED ∧
      chainMktResolvedNum cRes mktKey =
        (if chainMktRealizedPool cN mktKey < chainMktTotalPosPnl cN mktKey
         then chainMktRealizedPool cN mktKey else chainMktTotalPosPnl cN mktKey) ∧
      chainMktResolvedDen cRes mktKey = chainMktTotalPosPnl cN mktKey := by
  have hFrz0 : aPd0.isFrozenProgramData := by rcases hAllFrozen.1 with ⟨aF, hF, hFr⟩; rw [hPd0] at hF; cases hF; exact hFr
  have hPdOwnNe : BPF_UPGRADEABLE_LOADER_ID ≠ MAINNET_PERCOLATOR_PROG := by decide
  have hPdLive : ∀ c, c.accts pdPerc = some aPd0 → liveElfBytes c pdPerc = elfBytes := fun c hc => liveElfBytes_eq_of_programDataHoldsElf hc hHolds0 hExactSize
  let Inv : Chain → Prop := fun c => WindDownReadyInv mainnetDeploymentFacts mktKey pflKeys c ∧ c.accts pdPerc = some aPd0
  let StepL : Chain → Chain → Prop := fun c c' => WindDownClearStep mainnetDeploymentFacts mktKey c c' ∧
    WindDownLoaderLinkedStep mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c c'
  have hProg : ∀ c, Inv c → ¬ ((chainMktActiveLegs c mktKey).toNat = 0) → ∃ c', StepL c c' ∧ Inv c' ∧ (chainMktActiveLegs c' mktKey).toNat < (chainMktActiveLegs c mktKey).toNat := by
    intro c ⟨hW, hPdc⟩ hNz
    have hWCopy := hW
    obtain ⟨_, hSideInv, _, d1, m1, hDc, hLD, hMc, _⟩ := hWCopy
    have hSideInv0 := hSideInv
    obtain ⟨_, _, m1', hM1', hLM1, _⟩ := hSideInv0; rw [hMc] at hM1'; cases hM1'
    obtain ⟨pKey, _, p, hP, hLP, hDP, slotIdx, hSlot, hAct, hLM, hSide, hRawPos, _⟩ :=
      sideRawSumInv_activeLegs_pos_exists_open_leg hSideInv hMc (by unfold chainMktActiveLegs Chain.acctOrEmpty at hNz; rw [hMc] at hNz; exact Nat.pos_of_ne_zero hNz)
    obtain ⟨hStep, hW', _, _, hLt, hUnt⟩ := sideRawSumInv_preserved_by_clearDeadLeg hW hSlot (legOpenBool_eq_true_iff.mpr ⟨p, hP, hLP, hDP, hAct, hLM, hSide, hRawPos⟩)
    have hDc' : c.accts MAINNET_DEX = some d1 := hDc
    have hPdNeD : pdPerc ≠ MAINNET_DEX := fun h => by subst h; rw [hDc'] at hPdc; cases hPdc; exact hPdOwnNe (hFrz0.1.1.symm.trans hLD.1)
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
    exact ⟨_, ⟨hStep, hLStep⟩, ⟨hW', (hUnt pdPerc hPdNeD hPdNeM hPdNeP).trans hPdc⟩, hLt⟩
  obtain ⟨cN, hReachBoth, ⟨hWN, hPdN⟩, hAct0⟩ :=
    liveness_bounded_steps StepL Inv (fun c => (chainMktActiveLegs c mktKey).toNat = 0) (fun c => (chainMktActiveLegs c mktKey).toNat) hProg c0 ⟨hInv0, hPd0⟩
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
  have hWNCopy := hWN
  obtain ⟨_, hSideN, _, d1, mN, hDN, hLDN, hMN, _⟩ := hWNCopy
  have hBktN := windDownReadyInv_implies_resolveMarketBucketBounds hWN hDN hMN
  have hAll0 := sideRawSumInv_activeLegs_zero_implies_all_zero hSideN hMN (by unfold chainMktActiveLegs Chain.acctOrEmpty at hAct0; rw [hMN] at hAct0; exact hAct0)
  obtain ⟨hBRes, _, _, hStRes, hRNRes, hRDRes, hResUnt⟩ := proofC_winddown_op16_resolve_chain_step (tcb := mainnetPercolatorTCB hUnique) (aS := allowedSigners) (aP := mainnetAllowedInboundPdas) hWN hAct0 hDN hMN hBktN
  have hSideN0 := hSideN
  obtain ⟨_, _, m1, hM1, hLMN, _⟩ := hSideN0; rw [hMN] at hM1; cases hM1
  have hDN' : cN.accts MAINNET_DEX = some d1 := hDN
  have hPdNeD : pdPerc ≠ MAINNET_DEX := fun h => by subst h; rw [hDN'] at hPdN; cases hPdN; exact hPdOwnNe (hFrz0.1.1.symm.trans hLDN.1)
  have hPdNeM : pdPerc ≠ mktKey := fun h => by subst h; rw [hMN] at hPdN; cases hPdN; exact hPdOwnNe (hFrz0.1.1.symm.trans hLMN.1)
  let cRes := executeChainTxn cN mainnetDeploymentFacts.percProgId Program.dispatch (resolveMarketMetas mainnetDeploymentFacts.dexKey mktKey) [] resolveMarketIx
  have hLResStep : WindDownLoaderLinkedStep mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas cN cRes := by
    have hEq := ProgramLoaderLinkedStep.targetTx (progId := MAINNET_PERCOLATOR_PROG) (progDataKey := pdPerc) (execOfBytes := execOfBytes)
      (isOffCurve := (mainnetPercolatorTCB hUnique).isOffCurve) (isProgPda := fun k => k = MAINNET_VAULT_PDA) (allowedSigners := allowedSigners)
      (allowedInboundPdas := mainnetAllowedInboundPdas) (matcherIxGuard := windDownOp23Guard) cN (resolveMarketMetas MAINNET_DEX mktKey) [] resolveMarketIx hBRes (fun _ h => by cases h)
      (by simp [resolveMarketMetas, metaIsWritable, beq_false_of_ne hPdNeD.symm, beq_false_of_ne hPdNeM.symm])
    rwa [hPdLive cN hPdN, hExecElf, executeChainTxnWithCpi_default] at hEq
  have hPdRes : cRes.accts pdPerc = some aPd0 := (hResUnt pdPerc hPdNeD hPdNeM).trans hPdN
  have hRP_eq : chainMktRealizedPool cN mktKey = acctMktRealizedPool mN := by unfold chainMktRealizedPool Chain.acctOrEmpty; rw [hMN]
  have hTP_eq : chainMktTotalPosPnl cN mktKey = acctMktTotalPosPnl mN := by unfold chainMktTotalPosPnl Chain.acctOrEmpty; rw [hMN]
  exact ⟨cN, cRes, hReach, hLTrN, ProgramLoaderLinkedTrace.step hLTrN hLResStep, ⟨aPd0, hPdRes, hFrz0, hHolds0, hPdLive cRes hPdRes⟩, hSideN,
    by unfold chainMktActiveLegs Chain.acctOrEmpty; rw [hMN]; exact hAll0.1, by unfold chainMktRawBasisLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.1,
    by unfold chainMktRawBasisShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.1, by unfold chainMktOiLong Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.1,
    by unfold chainMktOiShort Chain.acctOrEmpty; rw [hMN]; exact hAll0.2.2.2.2, rfl, hStRes, by dsimp only [cRes]; rw [hRNRes, hRP_eq, hTP_eq], by dsimp only [cRes]; rw [hRDRes, hTP_eq]⟩

/-! ### Section 5: Gap §2.3b — `ChainMktSideRawSumInv` & `ChainMktLegCoherent` Preservation
    Across Frame Steps, Refreshes (`Op 10`), Live Trades (`Op 11` / `Op 23` `k=1..8`, All Modes 0–4),
    Liquidations (`Op 12`, Modes 0–1), and Account Closes (`Op 19`) -/

theorem sumChainLegs_update_one_key {α : Type} [DecidableEq α]
    (f g : α → Nat → Nat) (n : Nat) (ks : List α) (k0 : α) (hnd : ks.Nodup) (hm0 : k0 ∈ ks)
    (hOth : ∀ k ∈ ks, k ≠ k0 → ∀ i < n, g k i = f k i) :
    sumChainLegs g n ks + sumN (f k0) n = sumChainLegs f n ks + sumN (g k0) n := by
  have h1 := sumListMap_update_nodup (fun k => sumN (f k) n) ks k0 (sumN (g k0) n) hnd hm0
  have hEq : sumChainLegs g n ks = sumListMap (fun k => if k = k0 then sumN (g k0) n else sumN (f k) n) ks :=
    sumListMap_congr _ _ ks fun k hk => by
      by_cases hk0 : k = k0
      · subst hk0; simp
      · simp only [hk0, ite_false]; exact sumN_congr _ _ n (hOth k hk hk0)
  rw [hEq]; exact h1

theorem countChainLegs_update_one_key {α : Type} [DecidableEq α]
    (p q : α → Nat → Bool) (n : Nat) (ks : List α) (k0 : α) (hnd : ks.Nodup) (hm0 : k0 ∈ ks)
    (hOth : ∀ k ∈ ks, k ≠ k0 → ∀ i < n, q k i = p k i) :
    countChainLegs q n ks + countN (p k0) n = countChainLegs p n ks + countN (q k0) n := by
  have h1 := sumListMap_update_nodup (fun k => countN (p k) n) ks k0 (countN (q k0) n) hnd hm0
  have hEq : countChainLegs q n ks = sumListMap (fun k => if k = k0 then countN (q k0) n else countN (p k) n) ks :=
    sumListMap_congr _ _ ks fun k hk => by
      by_cases hk0 : k = k0
      · subst hk0; simp
      · simp only [hk0, ite_false]; exact countN_congr _ _ n (hOth k hk hk0)
  rw [hEq]; exact h1

theorem sumChainLegs_update_two_distinct_keys {α : Type} [DecidableEq α]
    (f g : α → Nat → Nat) (n : Nat) (ks : List α) (k1 k2 : α)
    (hnd : ks.Nodup) (hm1 : k1 ∈ ks) (hm2 : k2 ∈ ks) (hne : k1 ≠ k2)
    (hOth : ∀ k ∈ ks, k ≠ k1 → k ≠ k2 → ∀ i < n, g k i = f k i) :
    sumChainLegs g n ks + sumN (f k1) n + sumN (f k2) n =
      sumChainLegs f n ks + sumN (g k1) n + sumN (g k2) n := by
  let h : α → Nat → Nat := fun k i => if k = k1 then f k1 i else g k i
  have hS1 := sumChainLegs_update_one_key h g n ks k1 hnd hm1 fun k hk hne1 i hi => by simp [h, hne1]
  have hS2 := sumChainLegs_update_one_key f h n ks k2 hnd hm2 fun k hk hne2 i hi => by
    by_cases hk1 : k = k1
    · subst hk1; simp [h]
    · simp only [h, hk1, ite_false]; exact hOth k hk hk1 hne2 i hi
  have hH1 : sumN (h k1) n = sumN (f k1) n := sumN_congr _ _ n fun i _ => by simp [h]
  have hH2 : sumN (h k2) n = sumN (g k2) n := sumN_congr _ _ n fun i _ => by simp [h, hne.symm]
  rw [hH1] at hS1; rw [hH2] at hS2; omega

theorem countChainLegs_update_two_distinct_keys {α : Type} [DecidableEq α]
    (p q : α → Nat → Bool) (n : Nat) (ks : List α) (k1 k2 : α)
    (hnd : ks.Nodup) (hm1 : k1 ∈ ks) (hm2 : k2 ∈ ks) (hne : k1 ≠ k2)
    (hOth : ∀ k ∈ ks, k ≠ k1 → k ≠ k2 → ∀ i < n, q k i = p k i) :
    countChainLegs q n ks + countN (p k1) n + countN (p k2) n =
      countChainLegs p n ks + countN (q k1) n + countN (q k2) n := by
  let h : α → Nat → Bool := fun k i => if k = k1 then p k1 i else q k i
  have hS1 := countChainLegs_update_one_key h q n ks k1 hnd hm1 fun k hk hne1 i hi => by simp [h, hne1]
  have hS2 := countChainLegs_update_one_key p h n ks k2 hnd hm2 fun k hk hne2 i hi => by
    by_cases hk1 : k = k1
    · subst hk1; simp [h]
    · simp only [h, hk1, ite_false]; exact hOth k hk hk1 hne2 i hi
  have hH1 : countN (h k1) n = countN (p k1) n := countN_congr _ _ n fun i _ => by simp [h]
  have hH2 : countN (h k2) n = countN (q k2) n := countN_congr _ _ n fun i _ => by simp [h, hne.symm]
  rw [hH1] at hS1; rw [hH2] at hS2; omega

/-- **Gap §2.3b Frame Theorem (`sideRawSumInv_preserved_by_frame`)**:
    ANY chain step preserving `mktKey`'s side-sum/OI/activeLegs fields, portfolio key cover,
    and every live portfolio's per-leg `(side, rawBasis, active, market)` preserves `ChainMktSideRawSumInv`. -/
theorem sideRawSumInv_preserved_by_frame {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMktPres : ∃ m', c'.accts mktKey = some m' ∧ isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
      ∀ m, c.accts mktKey = some m →
        acctMktRawBasisLong m' = acctMktRawBasisLong m ∧
        acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
        acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
        acctMktActiveLegs m' = acctMktActiveLegs m)
    (hLegsEq : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legOpenBool df c' mktKey pKey i = legOpenBool df c mktKey pKey i) :
    ChainMktSideRawSumInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, m, hM, _, _, hSL, hSS, hCnt, hOiL, hOiS⟩ := hInv
  obtain ⟨m', hM', hLM', hDM', hEqM⟩ := hMktPres
  obtain ⟨hRL, hRS, hOL, hOS, hAct⟩ := hEqM m hM
  refine ⟨hNd, hCover', m', hM', hLM', hDM', ?_, ?_, ?_, by rw [hOL, hRL]; exact hOiL, by rw [hOS, hRS]; exact hOiS⟩
  · rw [hRL, hSL]; exact sumChainLegs_congr _ _ _ _ fun k hk i hi => (hLegsEq k hk i hi).1.symm
  · rw [hRS, hSS]; exact sumChainLegs_congr _ _ _ _ fun k hk i hi => (hLegsEq k hk i hi).2.1.symm
  · rw [hAct, hCnt]; exact countChainLegs_congr _ _ _ _ fun k hk i hi => (hLegsEq k hk i hi).2.2.symm

/-- **Gap §2.3b Bilateral-Open Preservation (`sideRawSumInv_preserved_by_bilateral_open`)**:
    Covers Mode 0 of `tradeCore` (`Op 11` & `Op 23`) and net-increase phase of Mode 4 (`tradeNettedCore`):
    simultaneously opens or increases `pLKey`'s Long leg by `addL` and `pSKey`'s Short leg by `addS`. -/
theorem sideRawSumInv_preserved_by_bilateral_open {df : DeploymentFacts} {c c' : Chain}
    {mktKey pLKey pSKey : Pubkey} {pflKeys : List Pubkey} {sL sS addL addS : Nat}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys)
    (hNdCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hmL : pLKey ∈ pflKeys) (hmS : pSKey ∈ pflKeys) (hne : pLKey ≠ pSKey)
    (hsL : sL < MAX_LEGS.toNat) (hsS : sS < MAX_LEGS.toNat)
    (hLZeroS : legSideRawBasis df c mktKey SIDE_SHORT pLKey sL = 0)
    (hSZeroL : legSideRawBasis df c mktKey SIDE_LONG pSKey sS = 0)
    (hMkt' : ∃ m m', c.accts mktKey = some m ∧ c'.accts mktKey = some m' ∧
      isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
      (acctMktRawBasisLong m').toNat = (acctMktRawBasisLong m).toNat + addL ∧
      (acctMktRawBasisShort m').toNat = (acctMktRawBasisShort m).toNat + addS ∧
      (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
      (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
      (acctMktActiveLegs m').toNat = (acctMktActiveLegs m).toNat +
        (if legOpenBool df c mktKey pLKey sL then 0 else 1) +
        (if legOpenBool df c mktKey pSKey sS then 0 else 1))
    (hSlotL' : legSideRawBasis df c' mktKey SIDE_LONG pLKey sL = legSideRawBasis df c mktKey SIDE_LONG pLKey sL + addL ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pLKey sL = 0 ∧ legOpenBool df c' mktKey pLKey sL = true)
    (hSlotS' : legSideRawBasis df c' mktKey SIDE_SHORT pSKey sS = legSideRawBasis df c mktKey SIDE_SHORT pSKey sS + addS ∧
      legSideRawBasis df c' mktKey SIDE_LONG pSKey sS = 0 ∧ legOpenBool df c' mktKey pSKey sS = true)
    (hOther : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, ¬ (k = pLKey ∧ i = sL) → ¬ (k = pSKey ∧ i = sS) →
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i) :
    ChainMktSideRawSumInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, m0, hM0, _, _, hSL, hSS, hCnt, _, _⟩ := hInv
  obtain ⟨m, m', hM, hM', hLM', hDM', hRL', hRS', hOiL', hOiS', hAct'⟩ := hMkt'
  rw [hM0] at hM; cases hM
  have hUpdL := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mktKey SIDE_LONG) (legSideRawBasis df c' mktKey SIDE_LONG)
    MAX_LEGS.toNat pflKeys pLKey pSKey hNd hmL hmS hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).1
  have hUpdS := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mktKey SIDE_SHORT) (legSideRawBasis df c' mktKey SIDE_SHORT)
    MAX_LEGS.toNat pflKeys pLKey pSKey hNd hmL hmS hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).2.1
  have hUpdC := countChainLegs_update_two_distinct_keys (legOpenBool df c mktKey) (legOpenBool df c' mktKey)
    MAX_LEGS.toNat pflKeys pLKey pSKey hNd hmL hmS hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).2.2
  have hNL1 := sumN_update_at (legSideRawBasis df c mktKey SIDE_LONG pLKey) MAX_LEGS.toNat sL (legSideRawBasis df c mktKey SIDE_LONG pLKey sL + addL) hsL
  have hNL1' : sumN (legSideRawBasis df c' mktKey SIDE_LONG pLKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sL then legSideRawBasis df c mktKey SIDE_LONG pLKey sL + addL else legSideRawBasis df c mktKey SIDE_LONG pLKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sL; subst he; simp [hSlotL'.1]; simp [he, (hOther pLKey hmL i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).1]
  have hNL2 := sumN_update_at (legSideRawBasis df c mktKey SIDE_LONG pSKey) MAX_LEGS.toNat sS 0 hsS
  have hNL2' : sumN (legSideRawBasis df c' mktKey SIDE_LONG pSKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sS then 0 else legSideRawBasis df c mktKey SIDE_LONG pSKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sS; subst he; simp [hSlotS'.2.1]; simp [he, (hOther pSKey hmS i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).1]
  have hNS1 := sumN_update_at (legSideRawBasis df c mktKey SIDE_SHORT pLKey) MAX_LEGS.toNat sL 0 hsL
  have hNS1' : sumN (legSideRawBasis df c' mktKey SIDE_SHORT pLKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sL then 0 else legSideRawBasis df c mktKey SIDE_SHORT pLKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sL; subst he; simp [hSlotL'.2.1]; simp [he, (hOther pLKey hmL i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).2.1]
  have hNS2 := sumN_update_at (legSideRawBasis df c mktKey SIDE_SHORT pSKey) MAX_LEGS.toNat sS (legSideRawBasis df c mktKey SIDE_SHORT pSKey sS + addS) hsS
  have hNS2' : sumN (legSideRawBasis df c' mktKey SIDE_SHORT pSKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sS then legSideRawBasis df c mktKey SIDE_SHORT pSKey sS + addS else legSideRawBasis df c mktKey SIDE_SHORT pSKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sS; subst he; simp [hSlotS'.1]; simp [he, (hOther pSKey hmS i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).2.1]
  have hNC_helper : ∀ (k : Pubkey) (hm : k ∈ pflKeys) (idx : Nat) (hidx : idx < MAX_LEGS.toNat)
      (ht' : legOpenBool df c' mktKey k idx = true)
      (hOthK : ∀ i < MAX_LEGS.toNat, i ≠ idx → legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i),
      countN (legOpenBool df c' mktKey k) MAX_LEGS.toNat =
        countN (legOpenBool df c mktKey k) MAX_LEGS.toNat + (if legOpenBool df c mktKey k idx then 0 else 1) := fun k _ idx hidx ht' hOthK => by
    cases hPre : legOpenBool df c mktKey k idx with
    | true =>
      have hc := countN_congr (legOpenBool df c' mktKey k) (legOpenBool df c mktKey k) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = idx; subst he; rw [ht', hPre]; exact hOthK i hi he
      simp [hc]
    | false =>
      have hc := countN_congr (legOpenBool df c' mktKey k) (fun i => if i = idx then true else legOpenBool df c mktKey k i) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = idx; subst he; simp [ht']; simp [he, hOthK i hi he]
      rw [hc, countN_set_at _ _ idx hidx hPre]; simp
  have hNCL := hNC_helper pLKey hmL sL hsL hSlotL'.2.2 fun i hi he => (hOther pLKey hmL i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).2.2
  have hNCS := hNC_helper pSKey hmS sS hsS hSlotS'.2.2 fun i hi he => (hOther pSKey hmS i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).2.2
  exact ⟨hNd, hNdCover', m', hM', hLM', hDM', by omega, by omega, by omega, hOiL', hOiS'⟩

/-- **Gap §2.3b Bilateral-Reduce Preservation (`sideRawSumInv_preserved_by_bilateral_reduce`)**:
    Covers Mode 1 of `tradeCore` (`Op 11` & `Op 23`) and reduce phase of Mode 4 (`tradeNettedCore`):
    simultaneously reduces `pLKey`'s Long leg by `redL` and `pSKey`'s Short leg by `redS`. -/
theorem sideRawSumInv_preserved_by_bilateral_reduce {df : DeploymentFacts} {c c' : Chain}
    {mktKey pLKey pSKey : Pubkey} {pflKeys : List Pubkey} {sL sS redL redS : Nat}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys)
    (hNdCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hmL : pLKey ∈ pflKeys) (hmS : pSKey ∈ pflKeys) (hne : pLKey ≠ pSKey)
    (hsL : sL < MAX_LEGS.toNat) (hsS : sS < MAX_LEGS.toNat)
    (hLOpen : legOpenBool df c mktKey pLKey sL = true)
    (hSOpen : legOpenBool df c mktKey pSKey sS = true)
    (hLZeroS : legSideRawBasis df c mktKey SIDE_SHORT pLKey sL = 0)
    (hSZeroL : legSideRawBasis df c mktKey SIDE_LONG pSKey sS = 0)
    (hRedL : redL ≤ legSideRawBasis df c mktKey SIDE_LONG pLKey sL)
    (hRedS : redS ≤ legSideRawBasis df c mktKey SIDE_SHORT pSKey sS)
    (hMkt' : ∃ m m', c.accts mktKey = some m ∧ c'.accts mktKey = some m' ∧
      isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
      (acctMktRawBasisLong m').toNat = (acctMktRawBasisLong m).toNat - redL ∧
      (acctMktRawBasisShort m').toNat = (acctMktRawBasisShort m).toNat - redS ∧
      (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
      (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
      (acctMktActiveLegs m').toNat +
        (if legSideRawBasis df c mktKey SIDE_LONG pLKey sL = redL then 1 else 0) +
        (if legSideRawBasis df c mktKey SIDE_SHORT pSKey sS = redS then 1 else 0) = (acctMktActiveLegs m).toNat)
    (hSlotL' : legSideRawBasis df c' mktKey SIDE_LONG pLKey sL = legSideRawBasis df c mktKey SIDE_LONG pLKey sL - redL ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pLKey sL = 0 ∧
      legOpenBool df c' mktKey pLKey sL = decide (legSideRawBasis df c mktKey SIDE_LONG pLKey sL ≠ redL))
    (hSlotS' : legSideRawBasis df c' mktKey SIDE_SHORT pSKey sS = legSideRawBasis df c mktKey SIDE_SHORT pSKey sS - redS ∧
      legSideRawBasis df c' mktKey SIDE_LONG pSKey sS = 0 ∧
      legOpenBool df c' mktKey pSKey sS = decide (legSideRawBasis df c mktKey SIDE_SHORT pSKey sS ≠ redS))
    (hOther : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, ¬ (k = pLKey ∧ i = sL) → ¬ (k = pSKey ∧ i = sS) →
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i) :
    ChainMktSideRawSumInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, m0, hM0, _, _, hSL, hSS, hCnt, _, _⟩ := hInv
  obtain ⟨m, m', hM, hM', hLM', hDM', hRL', hRS', hOiL', hOiS', hAct'⟩ := hMkt'
  rw [hM0] at hM; cases hM
  have hLeRL : redL ≤ (acctMktRawBasisLong m0).toNat := by
    rw [hSL]; exact Nat.le_trans hRedL (sumChainLegs_mem_le _ MAX_LEGS.toNat pflKeys hmL hsL)
  have hLeRS : redS ≤ (acctMktRawBasisShort m0).toNat := by
    rw [hSS]; exact Nat.le_trans hRedS (sumChainLegs_mem_le _ MAX_LEGS.toNat pflKeys hmS hsS)
  have hUpdL := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mktKey SIDE_LONG) (legSideRawBasis df c' mktKey SIDE_LONG)
    MAX_LEGS.toNat pflKeys pLKey pSKey hNd hmL hmS hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).1
  have hUpdS := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mktKey SIDE_SHORT) (legSideRawBasis df c' mktKey SIDE_SHORT)
    MAX_LEGS.toNat pflKeys pLKey pSKey hNd hmL hmS hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).2.1
  have hUpdC := countChainLegs_update_two_distinct_keys (legOpenBool df c mktKey) (legOpenBool df c' mktKey)
    MAX_LEGS.toNat pflKeys pLKey pSKey hNd hmL hmS hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).2.2
  have hNL1 := sumN_update_at (legSideRawBasis df c mktKey SIDE_LONG pLKey) MAX_LEGS.toNat sL (legSideRawBasis df c mktKey SIDE_LONG pLKey sL - redL) hsL
  have hNL1' : sumN (legSideRawBasis df c' mktKey SIDE_LONG pLKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sL then legSideRawBasis df c mktKey SIDE_LONG pLKey sL - redL else legSideRawBasis df c mktKey SIDE_LONG pLKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sL; subst he; simp [hSlotL'.1]; simp [he, (hOther pLKey hmL i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).1]
  have hNL2 := sumN_update_at (legSideRawBasis df c mktKey SIDE_LONG pSKey) MAX_LEGS.toNat sS 0 hsS
  have hNL2' : sumN (legSideRawBasis df c' mktKey SIDE_LONG pSKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sS then 0 else legSideRawBasis df c mktKey SIDE_LONG pSKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sS; subst he; simp [hSlotS'.2.1]; simp [he, (hOther pSKey hmS i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).1]
  have hNS1 := sumN_update_at (legSideRawBasis df c mktKey SIDE_SHORT pLKey) MAX_LEGS.toNat sL 0 hsL
  have hNS1' : sumN (legSideRawBasis df c' mktKey SIDE_SHORT pLKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sL then 0 else legSideRawBasis df c mktKey SIDE_SHORT pLKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sL; subst he; simp [hSlotL'.2.1]; simp [he, (hOther pLKey hmL i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).2.1]
  have hNS2 := sumN_update_at (legSideRawBasis df c mktKey SIDE_SHORT pSKey) MAX_LEGS.toNat sS (legSideRawBasis df c mktKey SIDE_SHORT pSKey sS - redS) hsS
  have hNS2' : sumN (legSideRawBasis df c' mktKey SIDE_SHORT pSKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sS then legSideRawBasis df c mktKey SIDE_SHORT pSKey sS - redS else legSideRawBasis df c mktKey SIDE_SHORT pSKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sS; subst he; simp [hSlotS'.1]; simp [he, (hOther pSKey hmS i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).2.1]
  have hNC_red : ∀ (k : Pubkey) (r0 red : Nat) (idx : Nat) (hidx : idx < MAX_LEGS.toNat)
      (hOp : legOpenBool df c mktKey k idx = true)
      (hOp' : legOpenBool df c' mktKey k idx = decide (r0 ≠ red))
      (hOthK : ∀ i < MAX_LEGS.toNat, i ≠ idx → legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i),
      countN (legOpenBool df c' mktKey k) MAX_LEGS.toNat + (if r0 = red then 1 else 0) =
        countN (legOpenBool df c mktKey k) MAX_LEGS.toNat := fun k r0 red idx hidx hOp hOp' hOthK => by
    by_cases hEq : r0 = red
    · have hF : legOpenBool df c' mktKey k idx = false := by rw [hOp']; exact decide_eq_false (fun hn => hn hEq)
      have hc := countN_congr (legOpenBool df c' mktKey k) (fun i => if i = idx then false else legOpenBool df c mktKey k i) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = idx; subst he; simp [hF]; simp [he, hOthK i hi he]
      rw [hc]; simp only [hEq, ↓reduceIte]; exact countN_clear_at _ _ idx hidx hOp
    · have hT : legOpenBool df c' mktKey k idx = true := by rw [hOp']; exact decide_eq_true hEq
      have hc := countN_congr (legOpenBool df c' mktKey k) (legOpenBool df c mktKey k) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = idx; subst he; rw [hT, hOp]; exact hOthK i hi he
      simp only [hc, hEq, ↓reduceIte, Nat.add_zero]
  have hNCL := hNC_red pLKey (legSideRawBasis df c mktKey SIDE_LONG pLKey sL) redL sL hsL hLOpen hSlotL'.2.2 fun i hi he => (hOther pLKey hmL i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).2.2
  have hNCS := hNC_red pSKey (legSideRawBasis df c mktKey SIDE_SHORT pSKey sS) redS sS hsS hSOpen hSlotS'.2.2 fun i hi he => (hOther pSKey hmS i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).2.2
  exact ⟨hNd, hNdCover', m', hM', hLM', hDM', by omega, by omega, by omega, hOiL', hOiS'⟩

/-- **Gap §2.3b Position-Handoff Preservation (`sideRawSumInv_preserved_by_handoff`)**:
    Covers Modes 2/3 of `tradeCore` (`Op 11` & `Op 23`), Mode 4 hand-off phase (`tradeNettedCore`),
    AND `Op 12 Liquidate` Mode 1 takeover (`oiLong/oiShort/rawBasisLong/rawBasisShort` bit-invariant!). -/
theorem sideRawSumInv_preserved_by_handoff {df : DeploymentFacts} {c c' : Chain}
    {mktKey pSellKey pBuyKey : Pubkey} {pflKeys : List Pubkey} {sSell sBuy xfer : Nat} {targetSide : UInt8}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys)
    (hNdCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hmSell : pSellKey ∈ pflKeys) (hmBuy : pBuyKey ∈ pflKeys) (hne : pSellKey ≠ pBuyKey)
    (hsSell : sSell < MAX_LEGS.toNat) (hsBuy : sBuy < MAX_LEGS.toNat)
    (hSide : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hSellOpen : legOpenBool df c mktKey pSellKey sSell = true)
    (hSellZ : legSideRawBasis df c mktKey (if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG) pSellKey sSell = 0)
    (hBuyZ : legSideRawBasis df c mktKey (if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG) pBuyKey sBuy = 0)
    (hXferLe : xfer ≤ legSideRawBasis df c mktKey targetSide pSellKey sSell)
    (hMkt' : ∃ m m', c.accts mktKey = some m ∧ c'.accts mktKey = some m' ∧
      isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
      acctMktRawBasisLong m' = acctMktRawBasisLong m ∧ acctMktRawBasisShort m' = acctMktRawBasisShort m ∧
      acctMktOiLong m' = acctMktOiLong m ∧ acctMktOiShort m' = acctMktOiShort m ∧
      (acctMktActiveLegs m').toNat + (if legSideRawBasis df c mktKey targetSide pSellKey sSell = xfer then 1 else 0) =
        (acctMktActiveLegs m).toNat + (if legOpenBool df c mktKey pBuyKey sBuy then 0 else 1))
    (hSlotSell' : legSideRawBasis df c' mktKey targetSide pSellKey sSell = legSideRawBasis df c mktKey targetSide pSellKey sSell - xfer ∧
      legSideRawBasis df c' mktKey (if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG) pSellKey sSell = 0 ∧
      legOpenBool df c' mktKey pSellKey sSell = decide (legSideRawBasis df c mktKey targetSide pSellKey sSell ≠ xfer))
    (hSlotBuy' : legSideRawBasis df c' mktKey targetSide pBuyKey sBuy = legSideRawBasis df c mktKey targetSide pBuyKey sBuy + xfer ∧
      legSideRawBasis df c' mktKey (if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG) pBuyKey sBuy = 0 ∧
      legOpenBool df c' mktKey pBuyKey sBuy = true)
    (hOther : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, ¬ (k = pSellKey ∧ i = sSell) → ¬ (k = pBuyKey ∧ i = sBuy) →
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i) :
    ChainMktSideRawSumInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, m0, hM0, _, _, hSL, hSS, hCnt, hOiL, hOiS⟩ := hInv
  obtain ⟨m, m', hM, hM', hLM', hDM', hRL', hRS', hOiL', hOiS', hAct'⟩ := hMkt'
  rw [hM0] at hM; cases hM
  have hUpdL := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mktKey SIDE_LONG) (legSideRawBasis df c' mktKey SIDE_LONG)
    MAX_LEGS.toNat pflKeys pSellKey pBuyKey hNd hmSell hmBuy hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).1
  have hUpdS := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mktKey SIDE_SHORT) (legSideRawBasis df c' mktKey SIDE_SHORT)
    MAX_LEGS.toNat pflKeys pSellKey pBuyKey hNd hmSell hmBuy hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).2.1
  have hUpdC := countChainLegs_update_two_distinct_keys (legOpenBool df c mktKey) (legOpenBool df c' mktKey)
    MAX_LEGS.toNat pflKeys pSellKey pBuyKey hNd hmSell hmBuy hne fun k hk h1 h2 i hi => (hOther k hk i hi (fun ⟨a, _⟩ => h1 a) (fun ⟨a, _⟩ => h2 a)).2.2
  have hSL_same : sumChainLegs (legSideRawBasis df c' mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys +
      legSideRawBasis df c mktKey SIDE_LONG pSellKey sSell + legSideRawBasis df c mktKey SIDE_LONG pBuyKey sBuy =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_LONG) MAX_LEGS.toNat pflKeys +
      legSideRawBasis df c' mktKey SIDE_LONG pSellKey sSell + legSideRawBasis df c' mktKey SIDE_LONG pBuyKey sBuy := by
    have ha := sumN_update_at (legSideRawBasis df c mktKey SIDE_LONG pSellKey) MAX_LEGS.toNat sSell (legSideRawBasis df c' mktKey SIDE_LONG pSellKey sSell) hsSell
    have hb := sumN_update_at (legSideRawBasis df c mktKey SIDE_LONG pBuyKey) MAX_LEGS.toNat sBuy (legSideRawBasis df c' mktKey SIDE_LONG pBuyKey sBuy) hsBuy
    have ha' : sumN (legSideRawBasis df c' mktKey SIDE_LONG pSellKey) MAX_LEGS.toNat =
        sumN (fun i => if i = sSell then legSideRawBasis df c' mktKey SIDE_LONG pSellKey sSell else legSideRawBasis df c mktKey SIDE_LONG pSellKey i) MAX_LEGS.toNat :=
      sumN_congr _ _ _ fun i hi => by by_cases he : i = sSell; subst he; simp; simp [he, (hOther pSellKey hmSell i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).1]
    have hb' : sumN (legSideRawBasis df c' mktKey SIDE_LONG pBuyKey) MAX_LEGS.toNat =
        sumN (fun i => if i = sBuy then legSideRawBasis df c' mktKey SIDE_LONG pBuyKey sBuy else legSideRawBasis df c mktKey SIDE_LONG pBuyKey i) MAX_LEGS.toNat :=
      sumN_congr _ _ _ fun i hi => by by_cases he : i = sBuy; subst he; simp; simp [he, (hOther pBuyKey hmBuy i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).1]
    omega
  have hSS_same : sumChainLegs (legSideRawBasis df c' mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys +
      legSideRawBasis df c mktKey SIDE_SHORT pSellKey sSell + legSideRawBasis df c mktKey SIDE_SHORT pBuyKey sBuy =
      sumChainLegs (legSideRawBasis df c mktKey SIDE_SHORT) MAX_LEGS.toNat pflKeys +
      legSideRawBasis df c' mktKey SIDE_SHORT pSellKey sSell + legSideRawBasis df c' mktKey SIDE_SHORT pBuyKey sBuy := by
    have ha := sumN_update_at (legSideRawBasis df c mktKey SIDE_SHORT pSellKey) MAX_LEGS.toNat sSell (legSideRawBasis df c' mktKey SIDE_SHORT pSellKey sSell) hsSell
    have hb := sumN_update_at (legSideRawBasis df c mktKey SIDE_SHORT pBuyKey) MAX_LEGS.toNat sBuy (legSideRawBasis df c' mktKey SIDE_SHORT pBuyKey sBuy) hsBuy
    have ha' : sumN (legSideRawBasis df c' mktKey SIDE_SHORT pSellKey) MAX_LEGS.toNat =
        sumN (fun i => if i = sSell then legSideRawBasis df c' mktKey SIDE_SHORT pSellKey sSell else legSideRawBasis df c mktKey SIDE_SHORT pSellKey i) MAX_LEGS.toNat :=
      sumN_congr _ _ _ fun i hi => by by_cases he : i = sSell; subst he; simp; simp [he, (hOther pSellKey hmSell i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).2.1]
    have hb' : sumN (legSideRawBasis df c' mktKey SIDE_SHORT pBuyKey) MAX_LEGS.toNat =
        sumN (fun i => if i = sBuy then legSideRawBasis df c' mktKey SIDE_SHORT pBuyKey sBuy else legSideRawBasis df c mktKey SIDE_SHORT pBuyKey i) MAX_LEGS.toNat :=
      sumN_congr _ _ _ fun i hi => by by_cases he : i = sBuy; subst he; simp; simp [he, (hOther pBuyKey hmBuy i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).2.1]
    omega
  have hNCSell : countN (legOpenBool df c' mktKey pSellKey) MAX_LEGS.toNat +
      (if legSideRawBasis df c mktKey targetSide pSellKey sSell = xfer then 1 else 0) =
      countN (legOpenBool df c mktKey pSellKey) MAX_LEGS.toNat := by
    by_cases hEq : legSideRawBasis df c mktKey targetSide pSellKey sSell = xfer
    · have hF : legOpenBool df c' mktKey pSellKey sSell = false := by rw [hSlotSell'.2.2]; exact decide_eq_false (fun hn => hn hEq)
      have hc := countN_congr (legOpenBool df c' mktKey pSellKey) (fun i => if i = sSell then false else legOpenBool df c mktKey pSellKey i) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = sSell; subst he; simp [hF]; simp [he, (hOther pSellKey hmSell i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).2.2]
      rw [hc]; simp only [hEq, ↓reduceIte]; exact countN_clear_at _ _ sSell hsSell hSellOpen
    · have hT : legOpenBool df c' mktKey pSellKey sSell = true := by rw [hSlotSell'.2.2]; exact decide_eq_true hEq
      have hc := countN_congr (legOpenBool df c' mktKey pSellKey) (legOpenBool df c mktKey pSellKey) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = sSell; subst he; rw [hT, hSellOpen]; exact (hOther pSellKey hmSell i hi (fun ⟨_, b⟩ => he b) (fun ⟨a, _⟩ => hne a)).2.2
      simp only [hc, hEq, ↓reduceIte, Nat.add_zero]
  have hNCBuy : countN (legOpenBool df c' mktKey pBuyKey) MAX_LEGS.toNat =
      countN (legOpenBool df c mktKey pBuyKey) MAX_LEGS.toNat + (if legOpenBool df c mktKey pBuyKey sBuy then 0 else 1) := by
    cases hPre : legOpenBool df c mktKey pBuyKey sBuy with
    | true =>
      have hc := countN_congr (legOpenBool df c' mktKey pBuyKey) (legOpenBool df c mktKey pBuyKey) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = sBuy; subst he; rw [hSlotBuy'.2.2, hPre]; exact (hOther pBuyKey hmBuy i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).2.2
      simp only [hc, ↓reduceIte, Nat.add_zero]
    | false =>
      have hc := countN_congr (legOpenBool df c' mktKey pBuyKey) (fun i => if i = sBuy then true else legOpenBool df c mktKey pBuyKey i) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = sBuy; subst he; simp only [hSlotBuy'.2.2, ↓reduceIte]; simp only [he, ↓reduceIte, (hOther pBuyKey hmBuy i hi (fun ⟨a, _⟩ => hne a.symm) (fun ⟨_, b⟩ => he b)).2.2]
      rw [hc, countN_set_at _ _ sBuy hsBuy hPre]; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hSide with hL | hS
  · subst hL
    simp only [beq_self_eq_true, ↓reduceIte] at hSellZ hBuyZ hSlotSell' hSlotBuy'
    exact ⟨hNd, hNdCover', m', hM', hLM', hDM', by rw [hRL', hSL]; omega, by rw [hRS', hSS]; omega, by omega, by rw [hOiL', hRL']; exact hOiL, by rw [hOiS', hRS']; exact hOiS⟩
  · subst hS
    simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hSellZ hBuyZ hSlotSell' hSlotBuy'
    exact ⟨hNd, hNdCover', m', hM', hLM', hDM', by rw [hRL', hSL]; omega, by rw [hRS', hSS]; omega, by omega, by rw [hOiL', hRL']; exact hOiL, by rw [hOiS', hRS']; exact hOiS⟩

/-- **Gap §2.3b Single-Leg Reduce Preservation (`sideRawSumInv_preserved_by_single_leg_reduce`)**:
    Covers `Op 12 Liquidate` Mode 0 (ADL / buffer-winddown) AND general single-leg reductions. -/
theorem sideRawSumInv_preserved_by_single_leg_reduce {df : DeploymentFacts} {c c' : Chain}
    {mktKey pKey : Pubkey} {pflKeys : List Pubkey} {sIdx red : Nat} {side : UInt8}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys)
    (hNdCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hm : pKey ∈ pflKeys) (hsIdx : sIdx < MAX_LEGS.toNat)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hOpen : legOpenBool df c mktKey pKey sIdx = true)
    (hOppZ : legSideRawBasis df c mktKey (if side == SIDE_LONG then SIDE_SHORT else SIDE_LONG) pKey sIdx = 0)
    (hRedLe : red ≤ legSideRawBasis df c mktKey side pKey sIdx)
    (hMkt' : ∃ m m', c.accts mktKey = some m ∧ c'.accts mktKey = some m' ∧
      isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
      (acctMktRawBasisLong m').toNat = (acctMktRawBasisLong m).toNat - (if side == SIDE_LONG then red else 0) ∧
      (acctMktRawBasisShort m').toNat = (acctMktRawBasisShort m).toNat - (if side == SIDE_SHORT then red else 0) ∧
      (acctMktOiLong m').toNat ≤ (acctMktRawBasisLong m').toNat ∧
      (acctMktOiShort m').toNat ≤ (acctMktRawBasisShort m').toNat ∧
      (acctMktActiveLegs m').toNat + (if legSideRawBasis df c mktKey side pKey sIdx = red then 1 else 0) = (acctMktActiveLegs m).toNat)
    (hSlot' : legSideRawBasis df c' mktKey side pKey sIdx = legSideRawBasis df c mktKey side pKey sIdx - red ∧
      legSideRawBasis df c' mktKey (if side == SIDE_LONG then SIDE_SHORT else SIDE_LONG) pKey sIdx = 0 ∧
      legOpenBool df c' mktKey pKey sIdx = decide (legSideRawBasis df c mktKey side pKey sIdx ≠ red))
    (hOther : ∀ k ∈ pflKeys, ∀ i < MAX_LEGS.toNat, ¬ (k = pKey ∧ i = sIdx) →
      legSideRawBasis df c' mktKey SIDE_LONG k i = legSideRawBasis df c mktKey SIDE_LONG k i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT k i = legSideRawBasis df c mktKey SIDE_SHORT k i ∧
      legOpenBool df c' mktKey k i = legOpenBool df c mktKey k i) :
    ChainMktSideRawSumInv df c' mktKey pflKeys := by
  obtain ⟨hNd, _, m0, hM0, _, _, hSL, hSS, hCnt, _, _⟩ := hInv
  obtain ⟨m, m', hM, hM', hLM', hDM', hRL', hRS', hOiL', hOiS', hAct'⟩ := hMkt'
  rw [hM0] at hM; cases hM
  have hUpdL := sumChainLegs_update_one_key (legSideRawBasis df c mktKey SIDE_LONG) (legSideRawBasis df c' mktKey SIDE_LONG)
    MAX_LEGS.toNat pflKeys pKey hNd hm fun k hk hne i hi => (hOther k hk i hi (fun ⟨a, _⟩ => hne a)).1
  have hUpdS := sumChainLegs_update_one_key (legSideRawBasis df c mktKey SIDE_SHORT) (legSideRawBasis df c' mktKey SIDE_SHORT)
    MAX_LEGS.toNat pflKeys pKey hNd hm fun k hk hne i hi => (hOther k hk i hi (fun ⟨a, _⟩ => hne a)).2.1
  have hUpdC := countChainLegs_update_one_key (legOpenBool df c mktKey) (legOpenBool df c' mktKey)
    MAX_LEGS.toNat pflKeys pKey hNd hm fun k hk hne i hi => (hOther k hk i hi (fun ⟨a, _⟩ => hne a)).2.2
  have haL := sumN_update_at (legSideRawBasis df c mktKey SIDE_LONG pKey) MAX_LEGS.toNat sIdx (legSideRawBasis df c' mktKey SIDE_LONG pKey sIdx) hsIdx
  have haL' : sumN (legSideRawBasis df c' mktKey SIDE_LONG pKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sIdx then legSideRawBasis df c' mktKey SIDE_LONG pKey sIdx else legSideRawBasis df c mktKey SIDE_LONG pKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sIdx; subst he; simp; simp [he, (hOther pKey hm i hi (fun ⟨_, b⟩ => he b)).1]
  have haS := sumN_update_at (legSideRawBasis df c mktKey SIDE_SHORT pKey) MAX_LEGS.toNat sIdx (legSideRawBasis df c' mktKey SIDE_SHORT pKey sIdx) hsIdx
  have haS' : sumN (legSideRawBasis df c' mktKey SIDE_SHORT pKey) MAX_LEGS.toNat =
      sumN (fun i => if i = sIdx then legSideRawBasis df c' mktKey SIDE_SHORT pKey sIdx else legSideRawBasis df c mktKey SIDE_SHORT pKey i) MAX_LEGS.toNat :=
    sumN_congr _ _ _ fun i hi => by by_cases he : i = sIdx; subst he; simp; simp [he, (hOther pKey hm i hi (fun ⟨_, b⟩ => he b)).2.1]
  have hNC : countN (legOpenBool df c' mktKey pKey) MAX_LEGS.toNat +
      (if legSideRawBasis df c mktKey side pKey sIdx = red then 1 else 0) =
      countN (legOpenBool df c mktKey pKey) MAX_LEGS.toNat := by
    by_cases hEq : legSideRawBasis df c mktKey side pKey sIdx = red
    · have hF : legOpenBool df c' mktKey pKey sIdx = false := by rw [hSlot'.2.2]; exact decide_eq_false (fun hn => hn hEq)
      have hc := countN_congr (legOpenBool df c' mktKey pKey) (fun i => if i = sIdx then false else legOpenBool df c mktKey pKey i) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = sIdx; subst he; simp [hF]; simp [he, (hOther pKey hm i hi (fun ⟨_, b⟩ => he b)).2.2]
      rw [hc]; simp only [hEq, ↓reduceIte]; exact countN_clear_at _ _ sIdx hsIdx hOpen
    · have hT : legOpenBool df c' mktKey pKey sIdx = true := by rw [hSlot'.2.2]; exact decide_eq_true hEq
      have hc := countN_congr (legOpenBool df c' mktKey pKey) (legOpenBool df c mktKey pKey) MAX_LEGS.toNat
        fun i hi => by by_cases he : i = sIdx; subst he; rw [hT, hOpen]; exact (hOther pKey hm i hi (fun ⟨_, b⟩ => he b)).2.2
      simp only [hc, hEq, ↓reduceIte, Nat.add_zero]
  rcases hSide with hL | hS
  · subst hL
    simp only [beq_self_eq_true, show (SIDE_LONG == SIDE_SHORT) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hOppZ hRL' hRS' hSlot'
    have hLeRL : red ≤ (acctMktRawBasisLong m0).toNat := by rw [hSL]; exact Nat.le_trans hRedLe (sumChainLegs_mem_le _ MAX_LEGS.toNat pflKeys hm hsIdx)
    exact ⟨hNd, hNdCover', m', hM', hLM', hDM', by omega, by omega, by omega, hOiL', hOiS'⟩
  · subst hS
    simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hOppZ hRL' hRS' hSlot'
    have hLeRS : red ≤ (acctMktRawBasisShort m0).toNat := by rw [hSS]; exact Nat.le_trans hRedLe (sumChainLegs_mem_le _ MAX_LEGS.toNat pflKeys hm hsIdx)
    exact ⟨hNd, hNdCover', m', hM', hLM', hDM', by omega, by omega, by omega, hOiL', hOiS'⟩

/-! #### Section 5.2: SVM-Level Per-Market Leg-Sum & Coherence Spec (`TradeCoreSideDelta`) -/

def svmLegSideRaw (mktKey : Pubkey) (side : UInt8) (fData : Ptr) (s : SvmState) (j : Nat) : Nat :=
  let lp := Program.legPtrAt fData (UInt64.ofNat j)
  if s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == mktKey &&
     s.readU8 (lp + LegOff.side) == side
  then (s.readU64 (lp + LegOff.rawBasis)).toNat else 0

def svmLegOpen (mktKey : Pubkey) (fData : Ptr) (s : SvmState) (j : Nat) : Bool :=
  let lp := Program.legPtrAt fData (UInt64.ofNat j)
  s.readU8 (lp + LegOff.active) != 0 && readPubkey s (lp + LegOff.market) == mktKey &&
  (s.readU8 (lp + LegOff.side) == SIDE_LONG || s.readU8 (lp + LegOff.side) == SIDE_SHORT) &&
  decide (0 < (s.readU64 (lp + LegOff.rawBasis)).toNat)

def svmPflSum (mktKey : Pubkey) (side : UInt8) (fData : Ptr) (s : SvmState) : Nat :=
  sumN (svmLegSideRaw mktKey side fData s) 8

def svmPflCount (mktKey : Pubkey) (fData : Ptr) (s : SvmState) : Nat :=
  countN (svmLegOpen mktKey fData s) 8

def SvmPflMktCoherent (mktKey : Pubkey) (fData : Ptr) (s : SvmState) : Prop :=
  ∀ j : Nat, j < 8 →
    let lp := Program.legPtrAt fData (UInt64.ofNat j)
    s.readU8 (lp + LegOff.active) ≠ 0 → readPubkey s (lp + LegOff.market) = mktKey →
    (s.readU8 (lp + LegOff.side) = SIDE_FLAT ∧ s.readU64 (lp + LegOff.rawBasis) = 0) ∨
    ((s.readU8 (lp + LegOff.side) = SIDE_LONG ∨ s.readU8 (lp + LegOff.side) = SIDE_SHORT) ∧
     0 < (s.readU64 (lp + LegOff.rawBasis)).toNat)

private theorem svmLeg_eq_of_memEqOutside {fData : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ j : Nat, j < 8 →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      (¬ R (lp + LegOff.active)) ∧ (¬ R (lp + LegOff.side)) ∧
      (∀ x, inSpan (lp + LegOff.market) 32 x → ¬ R x) ∧
      (∀ x, inSpan (lp + LegOff.rawBasis) 8 x → ¬ R x)) :
    (∀ mktKey sd, svmPflSum mktKey sd fData s' = svmPflSum mktKey sd fData s) ∧
    (∀ mktKey, svmPflCount mktKey fData s' = svmPflCount mktKey fData s) ∧
    (∀ mktKey, SvmPflMktCoherent mktKey fData s → SvmPflMktCoherent mktKey fData s') := by
  have hFields : ∀ j : Nat, j < 8 →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := fun j hj => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hLpV := legPtrAt_spanValid hf hjU
    have hNoS : ∀ x, inSpan fData PflOff.size x → STACK_MEM_HI.toNat ≤ x.toNat := fun x hx => Nat.le_trans hf.1 hx.1
    have hD := hDisj j hj
    refine ⟨hLpV.memEqOutside_readU8 (by decide) hMem (fun hr => hD.1 hr),
            hLpV.memEqOutside_readU8 (by decide) hMem (fun hr => hD.2.1 hr),
            readPubkey_eq_of_memEqRange (hLpV.off_noWrap (by decide) (by decide)).2.1
              (fun x hx => hMem x (fun h => h.elim (fun hlt => by have := hNoS x (legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (w := 32) (by decide) hx)); omega) (hD.2.2.1 x hx))),
            hLpV.memEqOutside_readU64 (by decide) hMem (fun x hx hr => hD.2.2.2 x hx hr)⟩
  refine ⟨fun mktKey sd => sumN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
          fun mktKey => countN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4],
          fun mktKey hC j hj hAct hMkt => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3])⟩

private theorem findOrAllocLegSlot_mktKey {fData mktKey mid slot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fData) (hmNW : mktKey.toNat + 32 ≤ 2 ^ 64)
    (hDisjM : spansDisjoint (Program.legPtrAt fData slot) PflOff.legStride mktKey 32)
    (hok : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ readPubkey s' (Program.legPtrAt fData slot + LegOff.market) = readPubkey s mktKey := by
  have hSpec := findOrAllocLegSlot_spec fData mktKey mid slot s s' hf hok
  refine ⟨hSpec.1, ?_⟩
  unfold Program.findOrAllocLegSlot at hok
  rcases bind_pureM_ok (findLegLoop_pure fData mid 0) hok with ⟨ex, _, hRest⟩
  by_cases hEx : ex < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hReq, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    exact ((requireKeyEq_ok_iff ..).mp hReq).1.symm
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (findEmptySlotLoop_pure fData 0) hRest with ⟨emp, _, hRest2⟩
    have ⟨hEmpLtB, hWrites⟩ := bind_require_ok hRest2
    have hEmpLt : emp.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLtB)
    have hLpV := legPtrAt_spanValid hf hEmpLt
    let lp := Program.legPtrAt fData emp
    have hNW : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat → 0 < w.toNat →
        (lp + off).toNat + w.toNat ≤ 2 ^ 64 := fun off w hf' hw => (hLpV.off_noWrap hf' hw).2.1
    have hSub : ∀ off w : UInt64, 48 ≤ off.toNat → off.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ∀ x, inSpan (lp + off) w x → inSpan (lp + 48) 56 x := fun off w h48 hfit x hx => by
      have hStr : PflOff.legStride.toNat = 104 := rfl
      have h48N : (48 : UInt64).toNat = 48 := rfl
      have h56N : (56 : UInt64).toNat = 56 := rfl
      have hLp2 : lp.toNat + 104 < 2 ^ 64 := by dsimp only [lp]; have := hLpV.2; rw [hStr] at this; exact this
      have hAdd := u64_add_toNat_noWrap (a := lp) (b := off) (by omega)
      have hx1 := hx.1; have hx2 := hx.2; rw [hAdd] at hx1 hx2
      have h48Add : (lp + 48).toNat = lp.toNat + 48 := u64_add_toNat_noWrap (a := lp) (b := 48) (by omega)
      unfold inSpan; rw [h48Add, h56N]; exact ⟨by omega, by omega⟩
    have hTailW : WritesWithin (fun x => inSpan (lp + 48) 56 x)
        (do
          storeU64 lp LegOff.rawBasis 0; storeU64 lp LegOff.entryK K_ZERO
          storeU64 lp LegOff.posPnl 0; storeU64 lp LegOff.cachedMm 0
          storeU64 lp LegOff.cachedIm 0; storeU64 lp LegOff.lastRefreshSlot 0
          storeU64 lp LegOff.lockedMm 0
          return emp) :=
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.rawBasis 8 (by decide) (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.entryK 8 (by decide) (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.posPnl 8 (by decide) (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.cachedMm 8 (by decide) (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.cachedIm 8 (by decide) (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.lastRefreshSlot 8 (by decide) (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.lockedMm 8 (by decide) (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.pure _ emp
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, sw1, hW1, hWrites⟩; rw [storeU8_ok_iff] at hW1; subst sw1
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, sw2, hW2, hWrites⟩; rw [storeU8_ok_iff] at hW2; subst sw2
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, sw3, hW3, hWrites⟩; rw [storeU64_ok_iff] at hW3; subst sw3
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s4, hCopy, hTail⟩
    have hSlotEmp : slot = emp := by
      have hT := hTail
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
      rw [bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
      rw [pure_ok_iff] at hT; exact hT.1
    subst slot
    have hS4Out := hTailW s4 emp s' hTail
    have hDisjLM : spansDisjoint (lp + LegOff.market) 32 mktKey 32 := by
      have hLmN : (lp + LegOff.market).toNat = lp.toNat + 16 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1
      have hStr : PflOff.legStride.toNat = 104 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
      have hLpEq : Program.legPtrAt fData emp = lp := rfl
      rw [hLpEq] at hDisjM
      unfold spansDisjoint at hDisjM ⊢; rcases hDisjM with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
    have hCopyEq := (pubkeyCopy_ok_iff (lp + LegOff.market) mktKey _ s4 hDisjLM (hNW LegOff.market 32 (by decide) (by decide)) hmNW).mp hCopy
    subst s4
    have hCopyPk : readPubkey (writePubkey (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid)
        (lp + LegOff.market) (readPubkey (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid) mktKey))
        (lp + LegOff.market) = readPubkey s mktKey := by
      rw [readPubkey_writePubkey_same _ _ _ (hNW LegOff.market 32 (by decide) (by decide))]
      have hLpSub1 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat →
          inSpan (Program.legPtrAt fData emp) PflOff.legStride (lp + o) := fun o ho => by
        have hStr : PflOff.legStride.toNat = 104 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
        have hLp2 : lp.toNat + 104 < 2 ^ 64 := by dsimp only [lp]; have := hLpV.2; rw [hStr] at this; exact this
        exact hLpV.inSpan_sub (w := 1) ho ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1]; omega⟩
      exact readPubkey_eq_of_memEqRange hmNW fun x hx =>
        (mem_writeU64_outside_span _ _ x _ (hNW LegOff.marketId 8 (by decide) (by decide))
          fun hi => not_inSpan_of_spansDisjoint hDisjM hx (hLpV.inSpan_sub (off := LegOff.marketId) (w := 8) (by decide) hi)).trans
        ((mem_writeU8_ne _ _ x _ fun heq => not_inSpan_of_spansDisjoint hDisjM hx (by subst heq; exact hLpSub1 LegOff.side (by decide))).trans
        (mem_writeU8_ne s _ x _ fun heq => not_inSpan_of_spansDisjoint hDisjM hx (by subst heq; exact hLpSub1 LegOff.active (by decide))))
    exact (readPubkey_eq_of_memEqRange (hNW LegOff.market 32 (by decide) (by decide)) fun x hx =>
      hS4Out x fun hin => by
        have hStr : PflOff.legStride.toNat = 104 := rfl
        have h48N : (48 : UInt64).toNat = 48 := rfl; have cLM : LegOff.market.toNat = 16 := rfl
        have c56 : (56 : UInt64).toNat = 56 := rfl; have c32 : (32 : UInt64).toNat = 32 := rfl
        have hLpEq : Program.legPtrAt fData emp = lp := rfl
        have hLp2 : lp.toNat + 104 < 2 ^ 64 := by rw [← hLpEq, ← hStr]; exact hLpV.2
        have h1 := inSpan_add_bounds (by omega) hin
        have h2 := inSpan_add_bounds (by omega) hx
        omega).trans hCopyPk

private theorem syncLegMargins_preserves_leg_fields {mData fData slotIdx curSlot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
    s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  let W : UInt64 → Prop := fun x =>
    x.toNat < STACK_MEM_HI.toNat ∨ inSpan fData PflOff.headerSize x ∨
    inSpan (lp + LegOff.bankruptMark) 1 x ∨ inSpan (lp + LegOff.postOracle) 1 x ∨
    inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨
    inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x
  have hOutW : memEqOutside s'.mem s.mem W := by
    unfold Program.syncLegMargins at hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
    have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
    have hSp1 := hSt1.room_after (need := 32) hSp
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
    have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec _ _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
    have hSp2 := hSt2.room_after (need := 16) hSp1
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
    have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec _ _ _ _ newIm0 s2 s3 hSp2 hIm
    have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
    let newMm : UInt64 :=
      if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
          decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
          decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true
      then s1.readU64 (mData + MktOff.minMm) else newMm0
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3a, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3d, hW4, hok⟩; rw [storeU64_ok_iff] at hW4
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3e, hW5, hok⟩; rw [storeU64_ok_iff] at hW5
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3f, hW6, hok⟩; rw [storeU8_ok_iff] at hW6
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hW7, hok⟩; rw [storeU8_ok_iff] at hW7
    have hM04 : memEqOutside s4.mem s.mem W := fun x hx => by
      rw [hW7, mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          hW6, mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          hW5, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
          hW4, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          hW3, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          hW2, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
          hW1, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
          hAcc03 x (fun h => hx (Or.inl h))]
    have hok := bind_loadU64_ok hok
    have hM4' : memEqOutside s'.mem s4.mem W := by
      by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
      · have hGt' := hGt; dsimp only [newMm] at hGt'; simp only [hGt', ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst sa
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSubL, hAddC⟩
        have ⟨hML, _, _⟩ := subU64At_step hf (by decide) hSubL; have ⟨hMC, _, _⟩ := addU64At_step hf (by decide) hAddC
        intro x hx
        rw [hMC x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
            hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))]
      · have hGt' := hGt; dsimp only [newMm] at hGt'; simp only [hGt', ↓reduceIte] at hok
        by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
        · have hLt' := hLt; dsimp only [newMm] at hLt'; simp only [hLt', ↓reduceIte] at hok
          have hok := bind_loadU64_ok hok
          by_cases hPos : (if newMm - s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) < s4.readU64 (fData + PflOff.capital)
              then newMm - s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) else s4.readU64 (fData + PflOff.capital)) > 0
          · have hPos' := hPos; dsimp only [newMm] at hPos'; simp only [hPos', ↓reduceIte] at hok
            rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst sa
            rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; subst s'
            have ⟨hML, _, _⟩ := addU64At_step hf (by decide) hAddL
            intro x hx
            rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
                hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
                mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))]
          · have hPos' := hPos; dsimp only [newMm] at hPos'; simp only [hPos', ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact memEqOutside_refl _ _
        · have hLt' := hLt; dsimp only [newMm] at hLt'; simp only [hLt', ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact memEqOutside_refl _ _
    exact memEqOutside_trans hM4' hM04
  have hNotW : ∀ (o w : UInt64), o.toNat + w.toNat ≤ PflOff.legStride.toNat → 0 < w.toNat →
      (o.toNat + w.toNat ≤ 2 ∨ (4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 72)) →
      ∀ x, inSpan (lp + o) w x → ¬ W x := fun o w ho hw hsep x hx hW => by
    have hLpEq : Program.legPtrAt fData slotIdx = lp := rfl
    have cBM : LegOff.bankruptMark.toNat = 2 := rfl; have cPO : LegOff.postOracle.toNat = 3 := rfl
    have cCM : LegOff.cachedMm.toNat = 72 := rfl; have cCI : LegOff.cachedIm.toNat = 80 := rfl
    have cRS : LegOff.lastRefreshSlot.toNat = 88 := rfl; have cLM2 : LegOff.lockedMm.toNat = 96 := rfl
    have c1 : (1 : UInt64).toNat = 1 := rfl; have c8 : (8 : UInt64).toNat = 8 := rfl
    rcases hW with hSt | hH | h1 | h2 | h3 | h4 | h5 | h6
    · have := (hLpV.off_noWrap ho hw).2.2; rw [hLpEq] at this; unfold inSpan at hx; omega
    · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub ho hx) hH
    · exact spanValid_field_disj hLpV (w1 := w) ho (by decide) (by
        unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; rcases hsep with _ | ⟨_, _⟩ <;> omega) hx h1
    · exact spanValid_field_disj hLpV (w1 := w) ho (by decide) (by
        unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; rcases hsep with _ | ⟨_, _⟩ <;> omega) hx h2
    · exact spanValid_field_disj hLpV (w1 := w) ho (by decide) (by
        unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; rcases hsep with _ | ⟨_, _⟩ <;> omega) hx h3
    · exact spanValid_field_disj hLpV (w1 := w) ho (by decide) (by
        unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; rcases hsep with _ | ⟨_, _⟩ <;> omega) hx h4
    · exact spanValid_field_disj hLpV (w1 := w) ho (by decide) (by
        unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; rcases hsep with _ | ⟨_, _⟩ <;> omega) hx h5
    · exact spanValid_field_disj hLpV (w1 := w) ho (by decide) (by
        unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; rcases hsep with _ | ⟨_, _⟩ <;> omega) hx h6
  have h1N : (1 : UInt64).toNat = 1 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
  have hLp2 : lp.toNat + 104 < 2 ^ 64 := by dsimp only [lp]; have := hLpV.2; rw [hStr] at this; exact this
  have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 2 → inSpan (lp + o) 1 (lp + o) := fun o ho =>
    ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  exact ⟨hOutW _ (hNotW LegOff.active 1 (by decide) (by decide) (Or.inl (by decide)) _ (hIn1 _ (by decide))),
         hOutW _ (hNotW LegOff.side 1 (by decide) (by decide) (Or.inl (by decide)) _ (hIn1 _ (by decide))),
         readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
           (fun x hx => hOutW x (hNotW LegOff.market 32 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) x hx)),
         readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide))
           (fun x hx => hOutW x (hNotW LegOff.rawBasis 8 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) x hx))⟩

private theorem syncLegMargins_preserves_leg_market {mData fData slotIdx curSlot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) =
      readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) :=
  (syncLegMargins_preserves_leg_fields hf hIdx hSp hok).2.2.1

theorem settleAndRefreshLeg_preserves_slot_fields
    {dData mData fData slotIdx curSlot sf : UInt64} {allowBankrupt : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
    s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNotLpCore : ∀ (o w : UInt64) (ho : o.toNat + w.toNat ≤ PflOff.legStride.toNat) (hw : 0 < w.toNat)
      (hsep : o.toNat + w.toNat ≤ 56) (st1 st2 : SvmState),
      memEqOutside st2.mem st1.mem (SettleFirewallFootprint dData mData fData lp allowBankrupt) →
      ∀ x, inSpan (lp + o) w x → st2.mem x = st1.mem x := fun o w ho hw hsep _ _ hOut x hx =>
    hOut x fun hSF => by
      have cLM2 : LegOff.lockedMm.toNat = 96 := rfl
      rcases hSF with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
      · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (off := PflOff.totalLockedMm) (w := 8) (by decide) h)
      · exact spanValid_field_disj hLpV (w1 := w) (w2 := 8) ho (by decide) (by
          unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact Or.inl (by omega)) hx h
      · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h)
      · rcases h with h | h | h
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (by decide) h)
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hTail : ∀ (posPnl0 retSf : UInt64) (sMid : SvmState),
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → (∃ o w : UInt64, o.toNat + w.toNat ≤ 56 ∧ 0 < w.toNat ∧ inSpan (lp + o) w x) → sMid.mem x = s.mem x) →
      StackRoom sMid 48 →
      (do
        let posPnl ← Program.realizeWinnerPnl dData mData fData posPnl0
        storeU64 lp LegOff.posPnl posPnl
        Program.syncLegMargins mData fData slotIdx curSlot
        return retSf) sMid = .ok sf s' →
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := by
    intro pp0 retSf sMid hEqMid hSpMid hDo
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨pp1, sR, hReal, hDo⟩
    obtain ⟨hRealOut, hStReal, _⟩ := kernel_realizeWinnerPnl_spec dData mData fData pp0 pp1 sMid sR hd hm hf hDM hDF hMF (hSpMid.mono (by omega)) hReal
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sP, hStP, hDo⟩; rw [storeU64_ok_iff] at hStP; subst sP
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sSy, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
    have hSpR40 : StackRoom (sR.writeU64 (lp + LegOff.posPnl) pp1) 40 := by
      have hRoomR := hStReal.room_after (need := 40) hSpMid
      exact ⟨hRoomR.1, hRoomR.2⟩
    have hSyF := syncLegMargins_preserves_leg_fields hf hIdx hSpR40 hSync
    have hCoreEq : ∀ (o w : UInt64) (ho : o.toNat + w.toNat ≤ PflOff.legStride.toNat) (hw : 0 < w.toNat)
        (_hsep : o.toNat + w.toNat ≤ 56) x, inSpan (lp + o) w x → sR.mem x = s.mem x := fun o w ho hw hsep x hx => by
      have hLpEq : Program.legPtrAt fData slotIdx = lp := rfl
      have hHi : STACK_MEM_HI.toNat ≤ x.toNat := by have := (hLpV.off_noWrap ho hw).2.2; rw [hLpEq] at this; unfold inSpan at hx; omega
      have hRNo : ¬ MemStackOr (RealizeWinnerFootprint dData mData fData) x := fun hm2 => hm2.elim
        (fun hst => by omega)
        (fun hRF => by
          rcases hRF with h | h | h | h | h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hd.inSpan_sub (off := DexOff.totalInsurance) (w := 8) (by decide) h)
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (off := MktOff.insurance) (w := 8) (by decide) h)
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (off := MktOff.insFronted) (w := 8) (by decide) h)
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (off := MktOff.cumFronted) (w := 8) (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hd.inSpan_sub (off := DexOff.totalCapital) (w := 8) (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hd.inSpan_sub (off := DexOff.totalResidual) (w := 8) (by decide) h)
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (off := MktOff.realizedPool) (w := 8) (by decide) h)
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub ho hx)) (hm.inSpan_sub (off := MktOff.totalPosPnl) (w := 8) (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub ho hx) (hHdrV.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h))
      exact (hRealOut x hRNo).trans (hEqMid x hHi ⟨o, w, hsep, hw, hx⟩)
    have hPNo : ∀ (o w : UInt64) (ho : o.toNat + w.toNat ≤ PflOff.legStride.toNat) (hw : 0 < w.toNat)
        (hsep : o.toNat + w.toNat ≤ 56) x, inSpan (lp + o) w x →
        ((sR.writeU64 (lp + LegOff.posPnl) pp1).mem x = s.mem x) := fun o w ho hw hsep x hx =>
      (mem_writeU64_outside_span sR _ x _ (hLpV.off_noWrap (off := LegOff.posPnl) (w := 8) (by decide) (by decide)).2.1
        (spanValid_field_disj hLpV ho (by decide) (by
          unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact Or.inl (by have : LegOff.posPnl.toNat = 64 := rfl; omega)) hx)).trans
      (hCoreEq o w ho hw hsep x hx)
    have h1N : (1 : UInt64).toNat = 1 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
    have hLp2 : lp.toNat + 104 < 2 ^ 64 := by dsimp only [lp]; have := hLpV.2; rw [hStr] at this; exact this
    have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 56 → inSpan (lp + o) 1 (lp + o) := fun o ho =>
      ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
    exact ⟨hSyF.1.trans (hPNo LegOff.active 1 (by decide) (by decide) (by decide) _ (hIn1 _ (by decide))),
           hSyF.2.1.trans (hPNo LegOff.side 1 (by decide) (by decide) (by decide) _ (hIn1 _ (by decide))),
           hSyF.2.2.1.trans (readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
             (fun x hx => hPNo LegOff.market 32 (by decide) (by decide) (by decide) x hx)),
           hSyF.2.2.2.trans (readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
             (fun x hx => hPNo LegOff.rawBasis 8 (by decide) (by decide) (by decide) x hx))⟩
  have hDisjEK : ∀ (o w : UInt64),
      o.toNat + w.toNat ≤ 56 → ∀ x, inSpan (lp + o) w x → ¬ inSpan (lp + LegOff.entryK) 8 x := fun o w hsep x hx =>
    spanValid_field_disj hLpV (by have : PflOff.legStride.toNat = 104 := rfl; omega) (by decide) (by
      unfold FieldSpan.disjoint; dsimp only; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact Or.inl (by have : LegOff.entryK.toNat = 56 := rfl; omega)) hx
  by_cases hOpen : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true
  · simp only [show (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT && decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true from hOpen, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    let kSide := s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)
    let entryK := s.readU64 (lp + LegOff.entryK)
    by_cases hGt : kSide > entryK
    · have hGt' := hGt; dsimp only [kSide, entryK, lp] at hGt'; simp only [hGt', ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨rawGain, s1, hMul, hok⟩
      have ⟨_, hAcc1, hSt1⟩ := mulDiv64Sat_spec _ _ (POS_SCALE * K_SCALE) rawGain s s1 (hSp.mono (by omega)) (by decide) hMul
      have hSp1 := hSt1.room_after (need := 48) hSp
      rw [bind_ok_iff] at hok; rcases hok with ⟨newP, s2, hCr, hok⟩
      unfold Program.creditSatGain at hCr
      have hCr := bind_loadU64_ok hCr
      rw [bind_ok_iff] at hCr; rcases hCr with ⟨_, s2a, hStPnl, hRetP⟩
      rw [storeU64_ok_iff] at hStPnl; subst s2a
      rw [pure_ok_iff] at hRetP; rcases hRetP with ⟨_, hs2⟩
      have hM2 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → (∃ o w : UInt64, o.toNat + w.toNat ≤ 56 ∧ 0 < w.toNat ∧ inSpan (lp + o) w x) →
          s2.mem x = s.mem x := fun x hx ⟨o, w, hsep, _, hxi⟩ => by
        have hf1 : inSpan fData PflOff.size x := legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by have : PflOff.legStride.toNat = 104 := rfl; omega) hxi)
        rw [hs2]
        exact (mem_writeU64_outside_span s1 _ x _ (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
          fun hin => not_inSpan_of_spansDisjoint hMF hf1 (hm.inSpan_sub (by decide) hin)).trans (hAcc1 x (fun h => by omega))
      have hSp2 : StackRoom s2 48 := by unfold StackRoom at hSp1 ⊢; rw [hs2]; exact hSp1
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStK, hDo⟩; rw [storeU64_ok_iff] at hStK; subst s3
      refine hTail _ 0 (s2.writeU64 (lp + LegOff.entryK) _) (fun x hx ⟨o, w, hsep, hw, hxi⟩ => ?_)
        (by unfold StackRoom at hSp2 ⊢; rw [writeU64_stackSp]; exact hSp2) hDo
      exact (mem_writeU64_outside_span s2 _ x _ (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
        (hDisjEK o w hsep x hxi)).trans (hM2 x hx ⟨o, w, hsep, hw, hxi⟩)
    · have hGtF := hGt; dsimp only [kSide, entryK, lp] at hGtF; simp only [hGtF, ↓reduceIte] at hok
      by_cases hLt : entryK > kSide
      · have hLt' := hLt; dsimp only [kSide, entryK, lp] at hLt'; simp only [hLt', ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨loss, s1, hMul, hok⟩
        have ⟨_, hAcc1, hSt1⟩ := mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) loss s s1 (hSp.mono (by omega)) (by decide) hMul
        have hSp1 := hSt1.room_after (need := 48) hSp
        rw [bind_ok_iff] at hok; rcases hok with ⟨⟨pp', sf'⟩, s2, hSF, hok⟩
        have ⟨hSFOut, hSpEq2, _⟩ := kernel_settleFirewallLoss_spec dData mData fData lp _ loss pp' sf' allowBankrupt s1 s2 hd hm hf slotIdx hIdx rfl hDM hDF hMF hSF
        have hSp2 : StackRoom s2 48 := by unfold StackRoom at hSp1 ⊢; rw [hSpEq2]; exact hSp1
        have hAfterSt : ∀ s3 : SvmState, (∀ x, inSpan fData PflOff.size x → s3.mem x = s2.mem x) → StackRoom s3 48 →
            (do
              storeU64 lp LegOff.entryK kSide
              let __x ← Program.realizeWinnerPnl dData mData fData pp'
              storeU64 lp LegOff.posPnl __x
              Program.syncLegMargins mData fData slotIdx curSlot
              return sf') s3 = .ok sf s' →
            s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
            s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
            readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
            s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := fun s3 hS3M hSp3 hRest => by
          rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s4, hStK, hDo⟩; rw [storeU64_ok_iff] at hStK; subst s4
          refine hTail pp' sf' (s3.writeU64 (lp + LegOff.entryK) kSide) (fun x hx ⟨o, w, hsep, hw, hxi⟩ => ?_) hSp3 hDo
          have hxf := legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by have : PflOff.legStride.toNat = 104 := rfl; omega) hxi)
          exact (mem_writeU64_outside_span s3 _ x _ (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
            (hDisjEK o w hsep x hxi)).trans ((hS3M x hxf).trans ((hNotLpCore o w (by have : PflOff.legStride.toNat = 104 := rfl; omega) hw hsep s1 s2 hSFOut x hxi).trans (hAcc1 x (fun h => by omega))))
        dsimp only at hok
        by_cases hSfPos : sf' > 0
        · simp only [hSfPos, ↓reduceIte] at hok
          have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
          by_cases hC : (s2.readU8 (mData + MktOff.status) == STATUS_ACTIVE && s2.readU64 (mData + MktOff.buffer) == 0) = true
          · simp only [hC, ↓reduceIte] at hok
            rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStWd, hRest⟩; rw [storeU8_ok_iff] at hStWd; subst s3
            refine hAfterSt _ (fun x hxf => mem_writeU8_ne s2 _ x _ fun heq => not_inSpan_of_spansDisjoint hMF hxf ?_) hSp2 hRest
            subst heq; exact hm.inSpan_sub (off := MktOff.status) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 464 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega⟩
          · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte] at hok
            exact hAfterSt s2 (fun _ _ => rfl) hSp2 hok
        · simp only [hSfPos, ↓reduceIte] at hok
          exact hAfterSt s2 (fun _ _ => rfl) hSp2 hok
      · have hLtF := hLt; dsimp only [kSide, entryK, lp] at hLtF; simp only [hLtF, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hStK, hDo⟩; rw [storeU64_ok_iff] at hStK; subst s1
        refine hTail _ 0 _ (fun x _ ⟨o, w, hsep, _, hxi⟩ =>
          mem_writeU64_outside_span s _ x _ (hLpV.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
            (hDisjEK o w hsep x hxi)) (hSp.mono (by omega)) hDo
  · have hOpenF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT && decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = false :=
      Bool.eq_false_iff.mpr hOpen
    simp only [hOpenF, Bool.false_eq_true, ↓reduceIte] at hok
    exact hTail _ 0 s (fun _ _ _ => rfl) (hSp.mono (by omega)) hok

theorem settleAndRefreshLeg_preserves_svm_side
    {dData mData fData slotIdx curSlot sf : UInt64} {allowBankrupt : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
    s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
    s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧
    s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧
    s'.readU64 (mData + MktOff.activeLegs) = s.readU64 (mData + MktOff.activeLegs) ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    (∀ fOth : Ptr, PflPtrValid fOth → spansDisjoint fData PflOff.size fOth PflOff.size →
      spansDisjoint dData DexOff.size fOth PflOff.size → spansDisjoint mData MktOff.size fOth PflOff.size →
      ∀ x, inSpan fOth PflOff.size x → s'.mem x = s.mem x) ∧
    (∀ mktKey sd, svmPflSum mktKey sd fData s' = svmPflSum mktKey sd fData s) ∧
    (∀ mktKey, svmPflCount mktKey fData s' = svmPflCount mktKey fData s) ∧
    (∀ mktKey, SvmPflMktCoherent mktKey fData s → SvmPflMktCoherent mktKey fData s') := by
  have hMem := (kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf allowBankrupt s s' hd hm hf hIdx hDM hDF hMF hSp hok).1
  have hMSz : MktOff.size.toNat = 464 := rfl; have hDSz : DexOff.size.toNat = 136 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl; have c1 : (1 : UInt64).toNat = 1 := rfl
  have cSt : MktOff.status.toNat = 4 := rfl; have cRP : MktOff.realizedPool.toNat = 176 := rfl
  have cMI : MktOff.insurance.toNat = 184 := rfl; have cTP : MktOff.totalPosPnl.toNat = 192 := rfl
  have cIF : MktOff.insFronted.toNat = 360 := rfl; have cMB : MktOff.buffer.toNat = 400 := rfl
  have cCF : MktOff.cumFronted.toNat = 440 := rfl; have cCR : MktOff.cumRepaid.toNat = 448 := rfl
  have cCBD : MktOff.cumBadDebtPaid.toNat = 456 := rfl
  have cStr : PflOff.legStride.toNat = 104 := rfl; have cHdr : PflOff.headerSize.toNat = 144 := rfl
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; omega⟩
  have hNoF : ∀ o : UInt64, o.toNat + 8 ≤ 464 → ((8 ≤ o.toNat ∧ o.toNat + 8 ≤ 176) ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) →
      ∀ x, inSpan (mData + o) 8 x → ¬ SettleRefreshFootprint dData mData fData slotIdx allowBankrupt x := fun o ho hsep x hx hSF => by
    have hxb := inSpan_add_bounds (by have := hm.2; omega) hx
    have hxm := hm.inSpan_sub ho hx
    rcases hSF with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
    · exact not_inSpan_of_spansDisjoint hDM hxm (hd.inSpan_sub (by decide) h)
    · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · exact not_inSpan_of_spansDisjoint hDM hxm (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDM hxm (hd.inSpan_sub (by decide) h)
    · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases h with h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDM hxm (hd.inSpan_sub (by decide) h)
      · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have := inSpan_add_bounds (by have := hm.2; omega) h; rcases hsep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases h with h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) hxm
      · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) hxm
      · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) hxm
      · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) hxm
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) hxm
  have hM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → ((8 ≤ o.toNat ∧ o.toNat + 8 ≤ 176) ∨ (200 ≤ o.toNat ∧ o.toNat + 8 ≤ 360)) → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep =>
    hm.memEqOutside_readU64 ho hMem (hNoF o ho hsep)
  have hOth : ∀ fOth : Ptr, PflPtrValid fOth → spansDisjoint fData PflOff.size fOth PflOff.size →
      spansDisjoint dData DexOff.size fOth PflOff.size → spansDisjoint mData MktOff.size fOth PflOff.size →
      ∀ x, inSpan fOth PflOff.size x → s'.mem x = s.mem x := fun fOth hfO hFF hDO hMO x hx =>
    hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfO.1 hx.1; omega) fun hSF => by
      rcases hSF with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
      · exact not_inSpan_of_spansDisjoint hDO hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDO hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDO hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
      · rcases h with h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDO hx (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMO hx (hm.inSpan_sub (by decide) h)
      · rcases h with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hFF hx (hf.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hFF hx (hf.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hFF hx (hf.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hFF hx (hf.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hFF hx (legPtrAt_inSpan_pfl hf hIdx h)
  have hSlotF := settleAndRefreshLeg_preserves_slot_fields hd hm hf hIdx hDM hDF hMF hSp hok
  have hLegAll : ∀ j : Nat, j < 8 →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := fun j hj => by
    by_cases hjs : j = slotIdx.toNat
    · subst hjs; rw [UInt64.ofNat_toNat]; exact hSlotF
    · have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hNeU : UInt64.ofNat j ≠ slotIdx := fun e => hjs (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hLpV := legPtrAt_spanValid hf hjU
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      have hLp2 : lp.toNat + 104 < 2 ^ 64 := by dsimp only [lp]; have := hLpV.2; rw [cStr] at this; exact this
      have hNotSF : ∀ o w : UInt64, o.toNat + w.toNat ≤ 56 → ∀ x, inSpan (lp + o) w x → ¬ SettleRefreshFootprint dData mData fData slotIdx allowBankrupt x := fun o w h56 x hx hSF => by
        have hxf := legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (by omega) hx)
        rcases hSF with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
        · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · rcases h with h | h | h | h
          · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
        · rcases h with h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) (hLpV.inSpan_sub (by omega) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) (hLpV.inSpan_sub (by omega) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) (hLpV.inSpan_sub (by omega) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hjU) (hLpV.inSpan_sub (by omega) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hjU hIdx hNeU) h (hLpV.inSpan_sub (by omega) hx)
      have hLpEqJ : Program.legPtrAt fData (UInt64.ofNat j) = lp := rfl
      have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 56 → inSpan (lp + o) 1 (lp + o) := fun _ _ =>
        ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), c1]; omega⟩
      exact ⟨hMem _ (fun hm2 => hm2.elim (fun hst => by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).2.2; omega) (fun hSF => hNotSF LegOff.active 1 (by decide) _ (hIn1 _ (by decide)) (hLpEqJ ▸ hSF))),
             hMem _ (fun hm2 => hm2.elim (fun hst => by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.2; omega) (fun hSF => hNotSF LegOff.side 1 (by decide) _ (hIn1 _ (by decide)) (hLpEqJ ▸ hSF))),
             readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
               (fun x hx => hMem x fun hm2 => hm2.elim (fun hst => by have := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (fun hSF => hNotSF LegOff.market 32 (by decide) x (hLpEqJ ▸ hx) hSF)),
             readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
               (fun x hx => hMem x fun hm2 => hm2.elim (fun hst => by have := (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (fun hSF => hNotSF LegOff.rawBasis 8 (by decide) x (hLpEqJ ▸ hx) hSF))⟩
  refine ⟨hM MktOff.rawBasisLong (by decide) (Or.inr ⟨by decide, by decide⟩),
         hM MktOff.rawBasisShort (by decide) (Or.inr ⟨by decide, by decide⟩),
         hM MktOff.oiLong (by decide) (Or.inr ⟨by decide, by decide⟩),
         hM MktOff.oiShort (by decide) (Or.inr ⟨by decide, by decide⟩),
         hM MktOff.activeLegs (by decide) (Or.inr ⟨by decide, by decide⟩),
         hM MktOff.marketId (by decide) (Or.inl ⟨by decide, by decide⟩),
         hOth,
         fun mktKey sd => sumN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hLegAll j hj; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
         fun mktKey => countN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hLegAll j hj; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4],
         fun mktKey hC j hj hAct hMkt => by obtain ⟨h1, h2, h3, h4⟩ := hLegAll j hj; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3])⟩

theorem freeLegIfEmpty_preserves_svm_side {fData slotIdx : Ptr} {s s' : SvmState}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    (∀ mktKey sd, svmPflSum mktKey sd fData s' = svmPflSum mktKey sd fData s) ∧
    (∀ mktKey, svmPflCount mktKey fData s' = svmPflCount mktKey fData s) ∧
    (∀ mktKey, SvmPflMktCoherent mktKey fData s → SvmPflMktCoherent mktKey fData s') := by
  have hSpec := kernel_freeLegIfEmpty_spec fData slotIdx s s' hf hIdx hok
  have hSt := kernel_freeLegIfEmpty_state fData slotIdx s s' hf hIdx hok
  rcases hSt with rfl | ⟨hSideF, hRaw0, hAct0⟩
  · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
  · have hOth : ∀ j : Nat, j < 8 → j ≠ slotIdx.toNat →
        let lp := Program.legPtrAt fData (UInt64.ofNat j)
        s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
        s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
        readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
        s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := fun j hj hne => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hNeU : UInt64.ofNat j ≠ slotIdx := fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hDisj := legPtrAt_disj_slots hf hjU hIdx hNeU
      have hLpV := legPtrAt_spanValid hf hjU
      have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
      have hLp2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpV.2; rw [cStr] at this; exact this
      have hSub1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 →
          inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun o ho =>
        hLpV.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
      have hOut8 := hSpec.1
      exact ⟨hOut8 _ (fun hin => not_inSpan_of_spansDisjoint hDisj hin (hSub1 LegOff.active (by decide))),
             hOut8 _ (fun hin => not_inSpan_of_spansDisjoint hDisj hin (hSub1 LegOff.side (by decide))),
             readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
               (fun x hx => hOut8 x fun hin => not_inSpan_of_spansDisjoint hDisj hin (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx)),
             readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
               (fun x hx => hOut8 x fun hin => not_inSpan_of_spansDisjoint hDisj hin (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hx))⟩
    have hSlotEq : ∀ mktKey,
        (∀ sd, svmLegSideRaw mktKey sd fData s' slotIdx.toNat = svmLegSideRaw mktKey sd fData s slotIdx.toNat) ∧
        svmLegOpen mktKey fData s' slotIdx.toNat = svmLegOpen mktKey fData s slotIdx.toNat := fun mktKey => by
      have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
      refine ⟨fun sd => ?_, ?_⟩
      · unfold svmLegSideRaw; dsimp only; rw [hU, hAct0, hSideF, hRaw0]; simp
      · unfold svmLegOpen; dsimp only; rw [hU, hAct0, hSideF, hRaw0]; simp
    refine ⟨fun mktKey sd => sumN_congr _ _ 8 fun j hj => by by_cases hjs : j = slotIdx.toNat; subst hjs; exact (hSlotEq mktKey).1 sd; obtain ⟨h1, h2, h3, h4⟩ := hOth j hj hjs; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
            fun mktKey => countN_congr _ _ 8 fun j hj => by by_cases hjs : j = slotIdx.toNat; subst hjs; exact (hSlotEq mktKey).2; obtain ⟨h1, h2, h3, h4⟩ := hOth j hj hjs; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4],
            fun mktKey hC j hj hAct hMkt => by
              by_cases hjs : j = slotIdx.toNat
              · subst hjs; rw [UInt64.ofNat_toNat] at hAct; exact absurd hAct0 hAct
              · obtain ⟨h1, h2, h3, h4⟩ := hOth j hj hjs; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3])⟩

theorem findOrAllocLegSlot_preserves_svm_side {fData mktKey mid slot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fData) (hmNW : mktKey.toNat + 32 ≤ 2 ^ 64)
    (hDisjM : spansDisjoint fData PflOff.size mktKey 32)
    (hok : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧
    readPubkey s' (Program.legPtrAt fData slot + LegOff.market) = readPubkey s mktKey ∧
    s'.readU8 (Program.legPtrAt fData slot + LegOff.active) ≠ 0 ∧
    s'.readU64 (Program.legPtrAt fData slot + LegOff.marketId) = mid ∧
    (∀ mktK sd, svmPflSum mktK sd fData s' = svmPflSum mktK sd fData s) ∧
    (∀ mktK, svmPflCount mktK fData s' = svmPflCount mktK fData s) ∧
    (∀ mktK, SvmPflMktCoherent mktK fData s → SvmPflMktCoherent mktK fData s') := by
  have hSpec := findOrAllocLegSlot_spec fData mktKey mid slot s s' hf hok
  have hProps := findOrAllocLegSlot_leg_props fData mktKey mid slot s s' hf hok
  have hDisjSlot : spansDisjoint (Program.legPtrAt fData slot) PflOff.legStride mktKey 32 := by
    have hLpN := legPtrAt_toNat hf hSpec.1; have hStr : PflOff.legStride.toNat = 104 := rfl; have hSz : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hDisjM ⊢; rcases hDisjM with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have hMkt := findOrAllocLegSlot_mktKey hf hmNW hDisjSlot hok
  refine ⟨hSpec.1, hMkt.2, hProps.2.1, hProps.2.2.1, ?_⟩
  rcases hProps.2.2.2 with rfl | ⟨hActPre0, hSidePost, hRawPost⟩
  · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
  · have hOth : ∀ j : Nat, j < 8 → j ≠ slot.toNat →
        let lp := Program.legPtrAt fData (UInt64.ofNat j)
        s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
        s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
        readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
        s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := fun j hj hne => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hNeU : UInt64.ofNat j ≠ slot := fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hDisj := legPtrAt_disj_slots hf hjU hSpec.1 hNeU
      have hLpV := legPtrAt_spanValid hf hjU
      have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
      have hLp2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpV.2; rw [cStr] at this; exact this
      have hSub1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 →
          inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun o ho =>
        hLpV.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
      have hOut8 := hSpec.2.2
      exact ⟨hOut8 _ (fun hin => not_inSpan_of_spansDisjoint hDisj hin (hSub1 LegOff.active (by decide))),
             hOut8 _ (fun hin => not_inSpan_of_spansDisjoint hDisj hin (hSub1 LegOff.side (by decide))),
             readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
               (fun x hx => hOut8 x fun hin => not_inSpan_of_spansDisjoint hDisj hin (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx)),
             readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
               (fun x hx => hOut8 x fun hin => not_inSpan_of_spansDisjoint hDisj hin (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hx))⟩
    have hSlotEq : ∀ mktK,
        (∀ sd, svmLegSideRaw mktK sd fData s' slot.toNat = svmLegSideRaw mktK sd fData s slot.toNat) ∧
        svmLegOpen mktK fData s' slot.toNat = svmLegOpen mktK fData s slot.toNat := fun mktK => by
      have hU : UInt64.ofNat slot.toNat = slot := UInt64.ofNat_toNat
      refine ⟨fun sd => ?_, ?_⟩
      · unfold svmLegSideRaw; dsimp only; rw [hU, hActPre0, hSidePost, hRawPost]; simp
      · unfold svmLegOpen; dsimp only; rw [hU, hActPre0, hSidePost, hRawPost]; simp
    refine ⟨fun mktK sd => sumN_congr _ _ 8 fun j hj => by by_cases hjs : j = slot.toNat; subst hjs; exact (hSlotEq mktK).1 sd; obtain ⟨h1, h2, h3, h4⟩ := hOth j hj hjs; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
            fun mktK => countN_congr _ _ 8 fun j hj => by by_cases hjs : j = slot.toNat; subst hjs; exact (hSlotEq mktK).2; obtain ⟨h1, h2, h3, h4⟩ := hOth j hj hjs; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4],
            fun mktK hC j hj hAct hM => by
              by_cases hjs : j = slot.toNat
              · subst hjs; rw [UInt64.ofNat_toNat]; exact Or.inl ⟨hSidePost, hRawPost⟩
              · obtain ⟨h1, h2, h3, h4⟩ := hOth j hj hjs; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3])⟩

private theorem creditLegRaw_preserves_leg_market {mData fData slotIdx : UInt64} {targetSide : UInt8}
    {rawAdd curSlot : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hok : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) =
      readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hMktNW := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
  unfold Program.creditLegRaw at hok
  have hok := bind_loadU8_ok hok
  have hS1 : ∃ s1 : SvmState, readPubkey s1 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s1.stackSp = s.stackSp ∧
      (do Program.addU64At lp LegOff.rawBasis rawAdd; Program.syncLegMargins mData fData slotIdx curSlot) s1 = .ok () s' := by
    by_cases hFl : (s.readU8 (lp + LegOff.side) == SIDE_FLAT) = true
    · simp only [show (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT) = true from hFl, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStS, hok⟩; rw [storeU8_ok_iff] at hStS; subst sa
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hStK, hok⟩; rw [storeU64_ok_iff] at hStK; subst sc
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hAddA, hRest⟩
      have ⟨hMA, hSpA, _⟩ := addU64At_step hm (by decide) hAddA
      refine ⟨s1, readPubkey_eq_of_memEqRange hMktNW fun x hx => ?_, hSpA, hRest⟩
      rw [hMA x (fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (w := 32) (by decide) hx)) (hm.inSpan_sub (by decide) hin)),
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hLpV (w1 := 32) (by decide) (by decide) (by decide) hx),
          mem_writeU8_outside s _ x _ (spanValid_field_disj hLpV (w1 := 32) (by decide) (by decide) (by decide) hx)]
    · have hFlF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT) = false := Bool.eq_false_iff.mpr hFl
      simp only [hFlF, Bool.false_eq_true, ↓reduceIte] at hok; exact ⟨s, rfl, rfl, hok⟩
  rcases hS1 with ⟨s1, hM1, hSp1, hRest⟩
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s2, hAddRaw, hSync⟩
  have ⟨hMRaw, hSp2, _⟩ := addU64At_step hLpV (by decide) hAddRaw
  have hM2 : readPubkey s2 (lp + LegOff.market) = readPubkey s1 (lp + LegOff.market) :=
    readPubkey_eq_of_memEqRange hMktNW fun x hx => hMRaw x (spanValid_field_disj hLpV (w1 := 32) (by decide) (by decide) (by decide) hx)
  exact (syncLegMargins_preserves_leg_market hf hIdx (by unfold StackRoom at hSp ⊢; rw [hSp2, hSp1]; exact hSp) hSync).trans (hM2.trans hM1)

private theorem debitLegRaw_preserves_leg_market {mData fData slotIdx rawSub curSlot : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) =
      readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hMktNW := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
  unfold Program.debitLegRaw at hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hStR, hok⟩; rw [storeU64_ok_iff] at hStR; subst s1
  rcases do_if2_jp_ok hok with ⟨s2, hFlat, hSync⟩
  have hM1 : readPubkey (s.writeU64 (lp + LegOff.rawBasis) (s.readU64 (lp + LegOff.rawBasis) - rawSub)) (lp + LegOff.market) =
      readPubkey s (lp + LegOff.market) :=
    readPubkey_eq_of_memEqRange hMktNW fun x hx =>
      mem_writeU64_outside_span s _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
        (spanValid_field_disj hLpV (w1 := 32) (by decide) (by decide) (by decide) hx)
  have hM2 : readPubkey s2 (lp + LegOff.market) = readPubkey s (lp + LegOff.market) := by
    by_cases hz : (s.readU64 (lp + LegOff.rawBasis) - rawSub == 0) = true
    · simp only [show (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub == 0) = true from hz, ↓reduceIte] at hFlat
      rw [bind_ok_iff] at hFlat; rcases hFlat with ⟨_, sa, hStS, hSubA⟩; rw [storeU8_ok_iff] at hStS; subst sa
      have ⟨hMA, _, _⟩ := subU64At_step hm (by decide) hSubA
      refine (readPubkey_eq_of_memEqRange hMktNW fun x hx => ?_).trans hM1
      rw [hMA x (fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (w := 32) (by decide) hx)) (hm.inSpan_sub (by decide) hin)),
          mem_writeU8_outside _ _ x _ (spanValid_field_disj hLpV (w1 := 32) (by decide) (by decide) (by decide) hx)]
    · have hzF : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub == 0) = false := Bool.eq_false_iff.mpr hz
      simp only [hzF, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hFlat; rcases hFlat with ⟨_, hs2⟩; subst s2; exact hM1
  have hSp2 : StackRoom s2 40 := by
    by_cases hz : (s.readU64 (lp + LegOff.rawBasis) - rawSub == 0) = true
    · simp only [show (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub == 0) = true from hz, ↓reduceIte] at hFlat
      rw [bind_ok_iff] at hFlat; rcases hFlat with ⟨_, sa, hStS, hSubA⟩; rw [storeU8_ok_iff] at hStS; subst sa
      have ⟨_, hSpA, _⟩ := subU64At_step hm (by decide) hSubA; unfold StackRoom at hSp ⊢; rw [hSpA]; exact hSp
    · have hzF : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub == 0) = false := Bool.eq_false_iff.mpr hz
      simp only [hzF, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hFlat; rcases hFlat with ⟨_, hs2⟩; subst s2; exact hSp
  exact (syncLegMargins_preserves_leg_market hf hIdx hSp2 hSync).trans hM2

/-! #### Section 5.2b: Leg Credit/Debit Deltas, `TradeCoreSideDelta`, & `tradeCore`/`tradeNettedCore` -/

theorem creditLegRaw_svm_side_delta {mData fData slotIdx : UInt64} {targetSide : UInt8}
    {rawAdd curSlot : UInt64} {mktK : Pubkey} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hLMkt : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK)
    (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hPreSide : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨
                s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = targetSide)
    (hAddPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat + rawAdd.toNat)
    (hCoh : ∀ m, SvmPflMktCoherent m fData s)
    (hok : Program.creditLegRaw mData fData slotIdx targetSide rawAdd curSlot s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx)) ∧
    StackStep s s' 40 ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    svmPflSum mktK targetSide fData s' = svmPflSum mktK targetSide fData s + rawAdd.toNat ∧
    svmPflSum mktK (if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG) fData s' =
      svmPflSum mktK (if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG) fData s ∧
    (s'.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData s =
      (s.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData s' ∧
    (∀ m' : Pubkey, m' ≠ mktK →
      (∀ sd, svmPflSum m' sd fData s' = svmPflSum m' sd fData s) ∧
      svmPflCount m' fData s' = svmPflCount m' fData s) ∧
    (∀ m, SvmPflMktCoherent m fData s') := by
  let lp := Program.legPtrAt fData slotIdx
  have hSpec := kernel_creditLegRaw_spec mData fData slotIdx targetSide rawAdd curSlot s s' hm hf hIdx hMF hSp hok
  obtain ⟨hMem, hSt, hRaw', hSide', _, hActLegs', hAct', _, _, _⟩ := hSpec
  have hMkt' := creditLegRaw_preserves_leg_market hm hf hIdx hMF hSp hok
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hOthJ : ∀ j : Nat, j < 8 → j ≠ slotIdx.toNat →
      let lpj := Program.legPtrAt fData (UInt64.ofNat j)
      s'.readU8 (lpj + LegOff.active) = s.readU8 (lpj + LegOff.active) ∧
      s'.readU8 (lpj + LegOff.side) = s.readU8 (lpj + LegOff.side) ∧
      readPubkey s' (lpj + LegOff.market) = readPubkey s (lpj + LegOff.market) ∧
      s'.readU64 (lpj + LegOff.rawBasis) = s.readU64 (lpj + LegOff.rawBasis) := fun j hj hne => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hNeU : UInt64.ofNat j ≠ slotIdx := fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
    have hDisj := legPtrAt_disj_slots hf hjU hIdx hNeU
    have hDisjH := legPtrAt_disj_hdr hf hjU
    have hLpJ := legPtrAt_spanValid hf hjU
    have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
    have hLp2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpJ.2; rw [cStr] at this; exact this
    have hNoR : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → ¬ LegRawFootprint mData fData slotIdx x := fun x hx hLR => by
      rcases hLR with hm1 | hSy
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hjU hx) (hm.inSpan_sub (by decide) hm1)
      · rcases hSy with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDisjH hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjH hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjH hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjH hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisj h hx
    have hNoS : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → STACK_MEM_HI.toNat ≤ x.toNat := fun x hx =>
      Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf hjU hx).1
    have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun o ho =>
      hLpJ.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
    exact ⟨hMem _ (fun h => h.elim (fun hlt => by have := hNoS _ (hIn1 LegOff.active (by decide)); omega) (hNoR _ (hIn1 LegOff.active (by decide)))),
           hMem _ (fun h => h.elim (fun hlt => by have := hNoS _ (hIn1 LegOff.side (by decide)); omega) (hNoR _ (hIn1 LegOff.side (by decide)))),
           readPubkey_eq_of_memEqRange (hLpJ.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
             (fun x hx => hMem x (fun h => h.elim (fun hlt => by have := hNoS x (hLpJ.inSpan_sub (w := 32) (by decide) hx); omega) (hNoR x (hLpJ.inSpan_sub (w := 32) (by decide) hx)))),
           readU64_eq_of_memEqRange (hLpJ.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
             (fun x hx => hMem x (fun h => h.elim (fun hlt => by have := hNoS x (hLpJ.inSpan_sub (w := 8) (by decide) hx); omega) (hNoR x (hLpJ.inSpan_sub (w := 8) (by decide) hx))))⟩
  have hMktU64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hdj =>
    hm.memEqOutside_readU64 ho hMem fun x hx hLR => by
      rcases hLR with hActM | hSy
      · exact spanValid_field_disj hm ho (by decide) hdj hx hActM
      · rcases hSy with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
        · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
        · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
        · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub ho hx)
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hAct'N : s'.readU8 (lp + LegOff.active) ≠ 0 := by rw [hAct']; exact hAct
  have hMkt'Eq : readPubkey s' (lp + LegOff.market) = mktK := hMkt'.trans hLMkt
  have hTgtNeF : targetSide ≠ SIDE_FLAT := by rcases hTarget with h | h <;> (rw [h]; decide)
  have hOppNeTgt : (if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG) ≠ targetSide := by
    rcases hTarget with h | h <;> (rw [h]; decide)
  have hSide'Eq : s'.readU8 (lp + LegOff.side) = targetSide := by
    rw [hSide']; rcases hPreSide with h | h <;> simp [h]
  have hRaw'Pos : 0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat := by rw [hRaw']; exact hAddPos
  have hSumTgt : svmPflSum mktK targetSide fData s' = svmPflSum mktK targetSide fData s + rawAdd.toNat := by
    have hSlotTerm : svmLegSideRaw mktK targetSide fData s' slotIdx.toNat = svmLegSideRaw mktK targetSide fData s slotIdx.toNat + rawAdd.toNat := by
      unfold svmLegSideRaw; dsimp only; rw [hU]
      have hPostT : (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
          readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
          s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == targetSide) = true := by
        dsimp only [lp] at hAct'N hMkt'Eq hSide'Eq
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hAct'N, hMkt'Eq⟩, hSide'Eq⟩
      simp only [hPostT, ↓reduceIte]
      rcases hPreSide with hFl | hTs
      · have hC := hCoh mktK slotIdx.toNat hIdx (by rwa [hU]) (by rwa [hU])
        have hPreRaw0 : (s.readU64 (lp + LegOff.rawBasis)).toNat = 0 := by
          rcases hC with ⟨_, h0⟩ | ⟨hS, _⟩
          · rw [hU] at h0; rw [h0]; rfl
          · rw [hU, hFl] at hS; rcases hS with h1 | h1 <;> cases h1
        have hPreF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
            readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
            s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == targetSide) = false := by
          rw [hFl, beq_false_of_ne hTgtNeF.symm, Bool.and_false]
        simp only [hPreF, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        dsimp only [lp] at hRaw' hPreRaw0; omega
      · have hPreT : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
            readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
            s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == targetSide) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hAct, hLMkt⟩, hTs⟩
        simp only [hPreT, ↓reduceIte]; exact hRaw'
    have hC1 := sumN_congr (svmLegSideRaw mktK targetSide fData s')
      (fun j => if j = slotIdx.toNat then svmLegSideRaw mktK targetSide fData s slotIdx.toNat + rawAdd.toNat else svmLegSideRaw mktK targetSide fData s j) 8
      fun j hj => by by_cases hjs : j = slotIdx.toNat; subst hjs; simp [hSlotTerm]; obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegSideRaw; simp [hjs, h1, h2, h3, h4]
    have hU1 := sumN_update_at (svmLegSideRaw mktK targetSide fData s) 8 slotIdx.toNat (svmLegSideRaw mktK targetSide fData s slotIdx.toNat + rawAdd.toNat) hIdx
    unfold svmPflSum; rw [hC1]; omega
  let oppSide := if targetSide == SIDE_LONG then SIDE_SHORT else SIDE_LONG
  have hSumOpp : svmPflSum mktK oppSide fData s' = svmPflSum mktK oppSide fData s := by
    apply sumN_congr _ _ 8; intro j hj
    by_cases hjs : j = slotIdx.toNat
    · subst hjs; unfold svmLegSideRaw; dsimp only; rw [hU]
      have hPostF : (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
          readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
          s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == oppSide) = false := by
        dsimp only [lp] at hSide'Eq; rw [hSide'Eq, beq_false_of_ne hOppNeTgt.symm, Bool.and_false]
      have hPreF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
          readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
          s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == oppSide) = false := by
        rcases hPreSide with hFl | hTs
        · rw [hFl, show (SIDE_FLAT == oppSide) = false from by rcases hTarget with h | h <;> (dsimp only [oppSide]; rw [h]; decide), Bool.and_false]
        · rw [hTs, beq_false_of_ne hOppNeTgt.symm, Bool.and_false]
      simp only [hPostF, hPreF, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]
  have hCountDelta : (s'.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData s =
      (s.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData s' := by
    have hOpenPost : svmLegOpen mktK fData s' slotIdx.toNat = true := by
      unfold svmLegOpen; dsimp only; rw [hU]
      have hB : (targetSide == SIDE_LONG || targetSide == SIDE_SHORT) = true := by rcases hTarget with h | h <;> simp [h]
      dsimp only [lp] at hAct'N hMkt'Eq hSide'Eq hRaw'Pos
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨hAct'N, hMkt'Eq⟩, by rw [hSide'Eq]; exact hB⟩, hRaw'Pos⟩
    by_cases hFl : (s.readU8 (lp + LegOff.side) == SIDE_FLAT) = true
    · have hFlEq : s.readU8 (lp + LegOff.side) = SIDE_FLAT := beq_iff_eq.mp hFl
      have hOpenPre : svmLegOpen mktK fData s slotIdx.toNat = false := by
        unfold svmLegOpen; dsimp only; rw [hU]
        dsimp only [lp] at hFlEq
        rw [hFlEq, show (SIDE_FLAT == SIDE_LONG) = false from rfl, show (SIDE_FLAT == SIDE_SHORT) = false from rfl, Bool.or_self, Bool.and_false, Bool.false_and]
      have hC1 := countN_congr (svmLegOpen mktK fData s') (fun j => if j = slotIdx.toNat then true else svmLegOpen mktK fData s j) 8
        fun j hj => by by_cases hjs : j = slotIdx.toNat; subst hjs; simp [hOpenPost]; obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegOpen; simp [hjs, h1, h2, h3, h4]
      have hSet := countN_set_at (svmLegOpen mktK fData s) 8 slotIdx.toNat hIdx hOpenPre
      have hAct1 : (s'.readU64 (mData + MktOff.activeLegs)).toNat = (s.readU64 (mData + MktOff.activeLegs)).toNat + 1 := by
        dsimp only [lp] at hFl; simp only [hFl, ↓reduceIte] at hActLegs'; exact hActLegs'
      unfold svmPflCount; rw [hC1, hSet, hAct1]; omega
    · have hFlF : (s.readU8 (lp + LegOff.side) == SIDE_FLAT) = false := Bool.eq_false_iff.mpr hFl
      have hTs : s.readU8 (lp + LegOff.side) = targetSide := by
        rcases hPreSide with h | h
        · dsimp only [lp] at hFlF; rw [h, beq_self_eq_true] at hFlF; cases hFlF
        · exact h
      have hPreRawPos : 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := by
        rcases hCoh mktK slotIdx.toNat hIdx (by rwa [hU]) (by rwa [hU]) with ⟨hBad, _⟩ | ⟨_, hPos⟩
        · rw [hU] at hBad; dsimp only [lp] at hTs; rw [hTs] at hBad; exact absurd hBad hTgtNeF
        · rw [hU] at hPos; exact hPos
      have hOpenPre : svmLegOpen mktK fData s slotIdx.toNat = true := by
        unfold svmLegOpen; dsimp only; rw [hU]
        have hB : (targetSide == SIDE_LONG || targetSide == SIDE_SHORT) = true := by rcases hTarget with h | h <;> simp [h]
        dsimp only [lp] at hTs hPreRawPos
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨hAct, hLMkt⟩, by rw [hTs]; exact hB⟩, hPreRawPos⟩
      have hC1 : svmPflCount mktK fData s' = svmPflCount mktK fData s := countN_congr _ _ 8 fun j hj => by
        by_cases hjs : j = slotIdx.toNat
        · subst hjs; rw [hOpenPost, hOpenPre]
        · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4]
      have hAct0 : (s'.readU64 (mData + MktOff.activeLegs)).toNat = (s.readU64 (mData + MktOff.activeLegs)).toNat := by
        dsimp only [lp] at hFlF; simp only [hFlF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hActLegs'; exact hActLegs'
      rw [hC1, hAct0]
  have hOthMkt : ∀ m' : Pubkey, m' ≠ mktK →
      (∀ sd, svmPflSum m' sd fData s' = svmPflSum m' sd fData s) ∧ svmPflCount m' fData s' = svmPflCount m' fData s := fun m' hne => by
    refine ⟨fun sd => sumN_congr _ _ 8 fun j hj => ?_, countN_congr _ _ 8 fun j hj => ?_⟩
    · by_cases hjs : j = slotIdx.toNat
      · subst hjs; unfold svmLegSideRaw; dsimp only; rw [hU, hMkt'Eq, hLMkt]; simp [beq_false_of_ne hne.symm]
      · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]
    · by_cases hjs : j = slotIdx.toNat
      · subst hjs; unfold svmLegOpen; dsimp only; rw [hU, hMkt'Eq, hLMkt]; simp [beq_false_of_ne hne.symm]
      · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4]
  have hCoh' : ∀ m, SvmPflMktCoherent m fData s' := fun m j hj hAj hMj => by
    by_cases hjs : j = slotIdx.toNat
    · subst hjs; rw [hU]; exact Or.inr ⟨by rw [hSide'Eq]; exact hTarget, hRaw'Pos⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; rw [h2, h4]; exact hCoh m j hj (by rwa [← h1]) (by rwa [← h3])
  exact ⟨hMem, hSt, hMktU64, hSumTgt, hSumOpp, hCountDelta, hOthMkt, hCoh'⟩

theorem debitLegRaw_svm_side_delta {mData fData slotIdx rawSub curSlot : UInt64} {side : UInt8}
    {mktK : Pubkey} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size) (hSp : StackRoom s 40)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hLMkt : readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) = mktK)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hPreSide : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side)
    (hSubLe : rawSub.toNat ≤ (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hCoh : ∀ m, SvmPflMktCoherent m fData s)
    (hok : Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (LegRawFootprint mData fData slotIdx)) ∧
    StackStep s s' 40 ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    svmPflSum mktK side fData s' + rawSub.toNat = svmPflSum mktK side fData s ∧
    svmPflSum mktK (if side == SIDE_LONG then SIDE_SHORT else SIDE_LONG) fData s' =
      svmPflSum mktK (if side == SIDE_LONG then SIDE_SHORT else SIDE_LONG) fData s ∧
    (s'.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData s =
      (s.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData s' ∧
    (∀ m' : Pubkey, m' ≠ mktK →
      (∀ sd, svmPflSum m' sd fData s' = svmPflSum m' sd fData s) ∧
      svmPflCount m' fData s' = svmPflCount m' fData s) ∧
    (∀ m, SvmPflMktCoherent m fData s') := by
  let lp := Program.legPtrAt fData slotIdx
  have hSpec := kernel_debitLegRaw_spec mData fData slotIdx rawSub curSlot s s' hm hf hIdx hMF hSp hok
  obtain ⟨hMem, hSt, hRaw', hSide', _, hActLegs', hAct', _, _, _⟩ := hSpec
  have hMkt' := debitLegRaw_preserves_leg_market hm hf hIdx hMF hSp hok
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hOthJ : ∀ j : Nat, j < 8 → j ≠ slotIdx.toNat →
      let lpj := Program.legPtrAt fData (UInt64.ofNat j)
      s'.readU8 (lpj + LegOff.active) = s.readU8 (lpj + LegOff.active) ∧
      s'.readU8 (lpj + LegOff.side) = s.readU8 (lpj + LegOff.side) ∧
      readPubkey s' (lpj + LegOff.market) = readPubkey s (lpj + LegOff.market) ∧
      s'.readU64 (lpj + LegOff.rawBasis) = s.readU64 (lpj + LegOff.rawBasis) := fun j hj hne => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hNeU : UInt64.ofNat j ≠ slotIdx := fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
    have hDisj := legPtrAt_disj_slots hf hjU hIdx hNeU
    have hDisjH := legPtrAt_disj_hdr hf hjU
    have hLpJ := legPtrAt_spanValid hf hjU
    have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
    have hLp2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpJ.2; rw [cStr] at this; exact this
    have hNoR : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → ¬ LegRawFootprint mData fData slotIdx x := fun x hx hLR => by
      rcases hLR with hm1 | hSy
      · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hjU hx) (hm.inSpan_sub (by decide) hm1)
      · rcases hSy with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDisjH hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjH hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjH hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjH hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisj h hx
    have hNoS : ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → STACK_MEM_HI.toNat ≤ x.toNat := fun x hx =>
      Nat.le_trans hf.1 (legPtrAt_inSpan_pfl hf hjU hx).1
    have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun o ho =>
      hLpJ.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
    exact ⟨hMem _ (fun h => h.elim (fun hlt => by have := hNoS _ (hIn1 LegOff.active (by decide)); omega) (hNoR _ (hIn1 LegOff.active (by decide)))),
           hMem _ (fun h => h.elim (fun hlt => by have := hNoS _ (hIn1 LegOff.side (by decide)); omega) (hNoR _ (hIn1 LegOff.side (by decide)))),
           readPubkey_eq_of_memEqRange (hLpJ.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
             (fun x hx => hMem x (fun h => h.elim (fun hlt => by have := hNoS x (hLpJ.inSpan_sub (w := 32) (by decide) hx); omega) (hNoR x (hLpJ.inSpan_sub (w := 32) (by decide) hx)))),
           readU64_eq_of_memEqRange (hLpJ.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
             (fun x hx => hMem x (fun h => h.elim (fun hlt => by have := hNoS x (hLpJ.inSpan_sub (w := 8) (by decide) hx); omega) (hNoR x (hLpJ.inSpan_sub (w := 8) (by decide) hx))))⟩
  have hMktU64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hdj =>
    hm.memEqOutside_readU64 ho hMem fun x hx hLR => by
      rcases hLR with hActM | hSy
      · exact spanValid_field_disj hm ho (by decide) hdj hx hActM
      · rcases hSy with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
        · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
        · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
        · exact not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub ho hx)
  have hU : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hAct'N : s'.readU8 (lp + LegOff.active) ≠ 0 := by rw [hAct']; exact hAct
  have hMkt'Eq : readPubkey s' (lp + LegOff.market) = mktK := hMkt'.trans hLMkt
  have hSideNeF : side ≠ SIDE_FLAT := by rcases hSide with h | h <;> (rw [h]; decide)
  have hOppNeSide : (if side == SIDE_LONG then SIDE_SHORT else SIDE_LONG) ≠ side := by
    rcases hSide with h | h <;> (rw [h]; decide)
  have hPreRawPos : 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := by
    rcases hCoh mktK slotIdx.toNat hIdx (by rwa [hU]) (by rwa [hU]) with ⟨hBad, _⟩ | ⟨_, hPos⟩
    · rw [hU, hPreSide] at hBad; exact absurd hBad hSideNeF
    · rw [hU] at hPos; exact hPos
  have hRemNat : (s.readU64 (lp + LegOff.rawBasis) - rawSub).toNat = (s.readU64 (lp + LegOff.rawBasis)).toNat - rawSub.toNat :=
    u64_sub_toNat_noWrap hSubLe
  have hSumSide : svmPflSum mktK side fData s' + rawSub.toNat = svmPflSum mktK side fData s := by
    have hPreT : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
        readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
        s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == side) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hAct, hLMkt⟩, hPreSide⟩
    have hSlotTerm : svmLegSideRaw mktK side fData s' slotIdx.toNat + rawSub.toNat = svmLegSideRaw mktK side fData s slotIdx.toNat := by
      unfold svmLegSideRaw; dsimp only; rw [hU]; simp only [hPreT, ↓reduceIte]
      by_cases hz : (s.readU64 (lp + LegOff.rawBasis) - rawSub == 0) = true
      · have hRem0 : (s.readU64 (lp + LegOff.rawBasis) - rawSub).toNat = 0 := by rw [beq_iff_eq.mp hz]; rfl
        have hPostF : (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
            readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
            s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == side) = false := by
          dsimp only [lp] at hz; rw [hSide', hz]; simp only [↓reduceIte, beq_false_of_ne hSideNeF.symm, Bool.and_false]
        simp only [hPostF, Bool.false_eq_true, ↓reduceIte]
        dsimp only [lp] at hRem0 hRemNat hSubLe; omega
      · have hzF : (s.readU64 (lp + LegOff.rawBasis) - rawSub == 0) = false := Bool.eq_false_iff.mpr hz
        have hPostT : (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
            readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
            s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == side) = true := by
          dsimp only [lp] at hzF; rw [hSide', hzF]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
          dsimp only [lp] at hAct'N hMkt'Eq; exact ⟨⟨hAct'N, hMkt'Eq⟩, hPreSide⟩
        simp only [hPostT, ↓reduceIte]
        dsimp only [lp] at hRaw' hRemNat; rw [hRaw', hRemNat]; omega
    have hC1 := sumN_congr (svmLegSideRaw mktK side fData s')
      (fun j => if j = slotIdx.toNat then svmLegSideRaw mktK side fData s' slotIdx.toNat else svmLegSideRaw mktK side fData s j) 8
      fun j hj => by by_cases hjs : j = slotIdx.toNat; subst hjs; simp; obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegSideRaw; simp [hjs, h1, h2, h3, h4]
    have hU1 := sumN_update_at (svmLegSideRaw mktK side fData s) 8 slotIdx.toNat (svmLegSideRaw mktK side fData s' slotIdx.toNat) hIdx
    unfold svmPflSum; rw [hC1]; omega
  let oppSide := if side == SIDE_LONG then SIDE_SHORT else SIDE_LONG
  have hSumOpp : svmPflSum mktK oppSide fData s' = svmPflSum mktK oppSide fData s := by
    apply sumN_congr _ _ 8; intro j hj
    by_cases hjs : j = slotIdx.toNat
    · subst hjs; unfold svmLegSideRaw; dsimp only; rw [hU]
      have hPreF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
          readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
          s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == oppSide) = false := by
        rw [hPreSide, beq_false_of_ne hOppNeSide.symm, Bool.and_false]
      have hPostF : (s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
          readPubkey s' (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
          s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == oppSide) = false := by
        rw [hSide']; by_cases hz : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) - rawSub == 0) = true
        · rw [hz]; simp only [↓reduceIte, show (SIDE_FLAT == oppSide) = false from by rcases hSide with h | h <;> (dsimp only [oppSide]; rw [h]; decide), Bool.and_false]
        · have hzF := Bool.eq_false_iff.mpr hz
          rw [hzF]; simp only [Bool.false_eq_true, ↓reduceIte, hPreSide]
          rw [beq_false_of_ne hOppNeSide.symm, Bool.and_false]
      simp only [hPostF, hPreF, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]
  have hCountDelta : (s'.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData s =
      (s.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData s' := by
    have hOpenPre : svmLegOpen mktK fData s slotIdx.toNat = true := by
      unfold svmLegOpen; dsimp only; rw [hU]
      have hB : (side == SIDE_LONG || side == SIDE_SHORT) = true := by rcases hSide with h | h <;> simp [h]
      dsimp only [lp] at hPreRawPos
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨hAct, hLMkt⟩, by rw [hPreSide]; exact hB⟩, hPreRawPos⟩
    by_cases hz : (s.readU64 (lp + LegOff.rawBasis) - rawSub == 0) = true
    · have hSideF : s'.readU8 (lp + LegOff.side) = SIDE_FLAT := by dsimp only [lp] at hz ⊢; rw [hSide', hz]; simp only [↓reduceIte]
      have hOpenPost : svmLegOpen mktK fData s' slotIdx.toNat = false := by
        unfold svmLegOpen; dsimp only; rw [hU]
        dsimp only [lp] at hSideF
        rw [hSideF, show (SIDE_FLAT == SIDE_LONG) = false from rfl, show (SIDE_FLAT == SIDE_SHORT) = false from rfl, Bool.or_self, Bool.and_false, Bool.false_and]
      have hC1 := countN_congr (svmLegOpen mktK fData s') (fun j => if j = slotIdx.toNat then false else svmLegOpen mktK fData s j) 8
        fun j hj => by by_cases hjs : j = slotIdx.toNat; subst hjs; simp [hOpenPost]; obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegOpen; simp [hjs, h1, h2, h3, h4]
      have hClr := countN_clear_at (svmLegOpen mktK fData s) 8 slotIdx.toNat hIdx hOpenPre
      have hAct1 : (s'.readU64 (mData + MktOff.activeLegs)).toNat + 1 = (s.readU64 (mData + MktOff.activeLegs)).toNat := by
        dsimp only [lp] at hz; simp only [hz, ↓reduceIte] at hActLegs'; exact hActLegs'
      unfold svmPflCount; rw [hC1]; omega
    · have hzF : (s.readU64 (lp + LegOff.rawBasis) - rawSub == 0) = false := Bool.eq_false_iff.mpr hz
      have hRemPos : 0 < (s.readU64 (lp + LegOff.rawBasis) - rawSub).toNat :=
        Nat.pos_of_ne_zero fun h0 => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp h0))
      have hSideK : s'.readU8 (lp + LegOff.side) = side := by dsimp only [lp] at hzF ⊢; rw [hSide', hzF]; simp only [Bool.false_eq_true, ↓reduceIte, hPreSide]
      have hOpenPost : svmLegOpen mktK fData s' slotIdx.toNat = true := by
        unfold svmLegOpen; dsimp only; rw [hU]
        have hB : (side == SIDE_LONG || side == SIDE_SHORT) = true := by rcases hSide with h | h <;> simp [h]
        have hRawPostPos : 0 < (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat := by rw [hRaw']; exact hRemPos
        dsimp only [lp] at hAct'N hMkt'Eq hSideK
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨hAct'N, hMkt'Eq⟩, by rw [hSideK]; exact hB⟩, hRawPostPos⟩
      have hC1 : svmPflCount mktK fData s' = svmPflCount mktK fData s := countN_congr _ _ 8 fun j hj => by
        by_cases hjs : j = slotIdx.toNat
        · subst hjs; rw [hOpenPost, hOpenPre]
        · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4]
      have hAct0 : (s'.readU64 (mData + MktOff.activeLegs)).toNat = (s.readU64 (mData + MktOff.activeLegs)).toNat := by
        dsimp only [lp] at hzF; simp only [hzF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hActLegs'; exact hActLegs'
      rw [hC1, hAct0]
  have hOthMkt : ∀ m' : Pubkey, m' ≠ mktK →
      (∀ sd, svmPflSum m' sd fData s' = svmPflSum m' sd fData s) ∧ svmPflCount m' fData s' = svmPflCount m' fData s := fun m' hne => by
    refine ⟨fun sd => sumN_congr _ _ 8 fun j hj => ?_, countN_congr _ _ 8 fun j hj => ?_⟩
    · by_cases hjs : j = slotIdx.toNat
      · subst hjs; unfold svmLegSideRaw; dsimp only; rw [hU, hMkt'Eq, hLMkt]; simp [beq_false_of_ne hne.symm]
      · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]
    · by_cases hjs : j = slotIdx.toNat
      · subst hjs; unfold svmLegOpen; dsimp only; rw [hU, hMkt'Eq, hLMkt]; simp [beq_false_of_ne hne.symm]
      · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4]
  have hCoh' : ∀ m, SvmPflMktCoherent m fData s' := fun m j hj hAj hMj => by
    by_cases hjs : j = slotIdx.toNat
    · subst hjs; rw [hU]; by_cases hz : (s.readU64 (lp + LegOff.rawBasis) - rawSub == 0) = true
      · exact Or.inl ⟨by dsimp only [lp] at hz; rw [hSide', hz]; simp only [↓reduceIte], by rw [hRaw']; exact beq_iff_eq.mp hz⟩
      · have hzF := Bool.eq_false_iff.mpr hz
        have hRemPos : 0 < (s'.readU64 (lp + LegOff.rawBasis)).toNat := by
          rw [hRaw']; exact Nat.pos_of_ne_zero fun h0 => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp h0))
        exact Or.inr ⟨by dsimp only [lp] at hzF; rw [hSide', hzF]; simp only [Bool.false_eq_true, ↓reduceIte, hPreSide]; exact hSide, hRemPos⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hOthJ j hj hjs; rw [h2, h4]; exact hCoh m j hj (by rwa [← h1]) (by rwa [← h3])
  exact ⟨hMem, hSt, hMktU64, hSumSide, hSumOpp, hCountDelta, hOthMkt, hCoh'⟩

/-- Composable SVM-level rawBasis + activeLegs delta for any `tradeCore` / `tradeNettedCore` step
    over `(dData, mData, fLData, fSData)`. Symmetric in `(fLData, fSData)` and transitive! -/
private structure TradeCoreSideDelta (mktK : Pubkey) (dData mData fLData fSData : Ptr)
    (nStack : Nat) (s s' : SvmState) : Prop where
  memOut   : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData))
  st       : StackStep s s' nStack
  sumL     : (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fLData s + svmPflSum mktK SIDE_LONG fSData s =
               (s.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fLData s' + svmPflSum mktK SIDE_LONG fSData s'
  sumS     : (s'.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fLData s + svmPflSum mktK SIDE_SHORT fSData s =
               (s.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fLData s' + svmPflSum mktK SIDE_SHORT fSData s'
  cnt      : (s'.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fLData s + svmPflCount mktK fSData s =
               (s.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fLData s' + svmPflCount mktK fSData s'
  oiLLeR'  : (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat
  oiSLeR'  : (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat
  othMkt   : ∀ m' : Pubkey, m' ≠ mktK →
               (∀ sd, svmPflSum m' sd fLData s' = svmPflSum m' sd fLData s ∧ svmPflSum m' sd fSData s' = svmPflSum m' sd fSData s) ∧
               svmPflCount m' fLData s' = svmPflCount m' fLData s ∧ svmPflCount m' fSData s' = svmPflCount m' fSData s
  cohL     : (∀ m, SvmPflMktCoherent m fLData s) → ∀ m, SvmPflMktCoherent m fLData s'
  cohS     : (∀ m, SvmPflMktCoherent m fSData s) → ∀ m, SvmPflMktCoherent m fSData s'
  midEq    : s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId)

private theorem TradeCoreSideDelta.mono {mktK : Pubkey} {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s' : SvmState}
    (h : TradeCoreSideDelta mktK dData mData fLData fSData n1 s s') (hle : n1 ≤ n2) :
    TradeCoreSideDelta mktK dData mData fLData fSData n2 s s' :=
  { h with st := stackStep_mono h.st hle }

private theorem TradeCoreSideDelta.refl (mktK : Pubkey) (dData mData fLData fSData : Ptr) (n : Nat) (s : SvmState)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) :
    TradeCoreSideDelta mktK dData mData fLData fSData n s s :=
  ⟨memEqOutside_refl _ _, StackStep.refl s n, rfl, rfl, rfl, hOi.1, hOi.2,
   fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩, id, id, rfl⟩

private theorem TradeCoreSideDelta.symm_pfl {mktK : Pubkey} {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (h : TradeCoreSideDelta mktK dData mData fSData fLData n s s') :
    TradeCoreSideDelta mktK dData mData fLData fSData n s s' :=
  ⟨memEqOutside_weaken h.memOut (fun _ hx => hx.elim Or.inl (fun hf => Or.inr hf.symm_pfl)),
   h.st, by have := h.sumL; omega, by have := h.sumS; omega, by have := h.cnt; omega, h.oiLLeR', h.oiSLeR',
   fun m' hm' => ⟨fun sd => ⟨(h.othMkt m' hm').1 sd |>.2, (h.othMkt m' hm').1 sd |>.1⟩,
                  (h.othMkt m' hm').2.2, (h.othMkt m' hm').2.1⟩,
   h.cohS, h.cohL, h.midEq⟩

private theorem TradeCoreSideDelta.trans {mktK : Pubkey} {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : TradeCoreSideDelta mktK dData mData fLData fSData n1 s s1)
    (h2 : TradeCoreSideDelta mktK dData mData fLData fSData n2 s1 s2) :
    TradeCoreSideDelta mktK dData mData fLData fSData (n1 + n2) s s2 :=
  ⟨fun x hx => (h2.memOut x hx).trans (h1.memOut x hx),
   h1.st.trans h2.st,
   by have a := h1.sumL; have b := h2.sumL; omega,
   by have a := h1.sumS; have b := h2.sumS; omega,
   by have a := h1.cnt; have b := h2.cnt; omega,
   h2.oiLLeR', h2.oiSLeR',
   fun m' hm' => ⟨fun sd => ⟨((h2.othMkt m' hm').1 sd).1.trans ((h1.othMkt m' hm').1 sd).1,
                             ((h2.othMkt m' hm').1 sd).2.trans ((h1.othMkt m' hm').1 sd).2⟩,
                  (h2.othMkt m' hm').2.1.trans (h1.othMkt m' hm').2.1,
                  (h2.othMkt m' hm').2.2.trans (h1.othMkt m' hm').2.2⟩,
   fun hc => h2.cohL (h1.cohL hc),
   fun hc => h2.cohS (h1.cohS hc),
   h2.midEq.trans h1.midEq⟩

private theorem TradeCoreSideDelta.of_unchanged (mktK : Pubkey) {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)))
    (hSt : StackStep s s' n)
    (hMktEq : s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
              s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
              s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧
              s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧
              s'.readU64 (mData + MktOff.activeLegs) = s.readU64 (mData + MktOff.activeLegs) ∧
              s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hLegsL : (∀ m sd, svmPflSum m sd fLData s' = svmPflSum m sd fLData s) ∧
              (∀ m, svmPflCount m fLData s' = svmPflCount m fLData s) ∧
              (∀ m, SvmPflMktCoherent m fLData s → SvmPflMktCoherent m fLData s'))
    (hLegsS : (∀ m sd, svmPflSum m sd fSData s' = svmPflSum m sd fSData s) ∧
              (∀ m, svmPflCount m fSData s' = svmPflCount m fSData s) ∧
              (∀ m, SvmPflMktCoherent m fSData s → SvmPflMktCoherent m fSData s')) :
    TradeCoreSideDelta mktK dData mData fLData fSData n s s' :=
  ⟨hMem, hSt,
   by rw [hMktEq.1, hLegsL.1, hLegsS.1],
   by rw [hMktEq.2.1, hLegsL.1, hLegsS.1],
   by rw [hMktEq.2.2.2.2.1, hLegsL.2.1, hLegsS.2.1],
   by rw [hMktEq.2.2.1, hMktEq.1]; exact hOi.1,
   by rw [hMktEq.2.2.2.1, hMktEq.2.1]; exact hOi.2,
   fun m' _ => ⟨fun sd => ⟨hLegsL.1 m' sd, hLegsS.1 m' sd⟩, hLegsL.2.1 m', hLegsS.2.1 m'⟩,
   fun hc m => hLegsL.2.2 m (hc m),
   fun hc m => hLegsS.2.2 m (hc m),
   hMktEq.2.2.2.2.2⟩

private theorem mktRead64_eq_of_memEqOutside {mData : Ptr} {R : UInt64 → Prop} {s s' : SvmState}
    (hm : MktPtrValid mData) (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hNoRL : ∀ x, inSpan (mData + MktOff.rawBasisLong) 8 x → ¬ R x)
    (hNoRS : ∀ x, inSpan (mData + MktOff.rawBasisShort) 8 x → ¬ R x)
    (hNoOiL : ∀ x, inSpan (mData + MktOff.oiLong) 8 x → ¬ R x)
    (hNoOiS : ∀ x, inSpan (mData + MktOff.oiShort) 8 x → ¬ R x)
    (hNoAct : ∀ x, inSpan (mData + MktOff.activeLegs) 8 x → ¬ R x)
    (hNoMid : ∀ x, inSpan (mData + MktOff.marketId) 8 x → ¬ R x) :
    s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
    s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
    s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧
    s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧
    s'.readU64 (mData + MktOff.activeLegs) = s.readU64 (mData + MktOff.activeLegs) ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) :=
  ⟨hm.memEqOutside_readU64 (by decide) hMem hNoRL,
   hm.memEqOutside_readU64 (by decide) hMem hNoRS,
   hm.memEqOutside_readU64 (by decide) hMem hNoOiL,
   hm.memEqOutside_readU64 (by decide) hMem hNoOiS,
   hm.memEqOutside_readU64 (by decide) hMem hNoAct,
   hm.memEqOutside_readU64 (by decide) hMem hNoMid⟩

private theorem TradeCoreSideDelta.of_accMem (mktK : Pubkey) {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hAcc : AccMemUnchanged s s') (hSt : StackStep s s' n)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) :
    TradeCoreSideDelta mktK dData mData fLData fSData n s s' :=
  TradeCoreSideDelta.of_unchanged mktK (memEqOutside_weaken hAcc.to_memStackOr (fun _ h => h.elim Or.inl (fun f => False.elim f))) hSt
    (mktRead64_eq_of_memEqOutside hm hAcc.to_memStackOr (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
    hOi
    (svmLeg_eq_of_memEqOutside (R := fun _ => False) hfL hAcc.to_memStackOr (fun _ _ => ⟨id, id, fun _ _ h => h, fun _ _ h => h⟩))
    (svmLeg_eq_of_memEqOutside (R := fun _ => False) hfS hAcc.to_memStackOr (fun _ _ => ⟨id, id, fun _ _ h => h, fun _ _ h => h⟩))

private theorem svmLeg_eq_of_memEqInSpan {fData : Ptr} {s s' : SvmState}
    (hf : PflPtrValid fData) (hEq : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x) :
    (∀ m sd, svmPflSum m sd fData s' = svmPflSum m sd fData s) ∧
    (∀ m, svmPflCount m fData s' = svmPflCount m fData s) ∧
    (∀ m, SvmPflMktCoherent m fData s → SvmPflMktCoherent m fData s') := by
  have hFields : ∀ j : Nat, j < 8 →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := fun j hj => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hLpV := legPtrAt_spanValid hf hjU
    have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
    have hLp2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpV.2; rw [cStr] at this; exact this
    have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan fData PflOff.size (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun o ho =>
      legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (off := o) (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩)
    refine ⟨hEq _ (hIn1 LegOff.active (by decide)), hEq _ (hIn1 LegOff.side (by decide)),
            readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
              (fun x hx => hEq x (legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx))),
            readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
              (fun x hx => hEq x (legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hx)))⟩
  refine ⟨fun m sd => sumN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
          fun m => countN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4],
          fun m hC j hj hAct hM => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3])⟩

theorem ite_sol_cases {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α}
    (h : (if c then a else b) s = .ok r s') :
    a s = .ok r s' ∨ b s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private theorem in_TradeCore_of_oiAdl {dData mData fLData fSData x : Ptr}
    (h : inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
         inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
         inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) :
    TradeCoreFootprint dData mData fLData fSData x := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))

private theorem TradeCoreFootprint.of_activeLegs {dData mData fLData fSData x : Ptr}
    (h : inSpan (mData + MktOff.activeLegs) 8 x) : TradeCoreFootprint dData mData fLData fSData x :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))

private theorem TradeCoreFootprint.of_pflMutL {dData mData fLData fSData x : Ptr}
    (h : PflMutableFootprint fLData x) : TradeCoreFootprint dData mData fLData fSData x :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))

private theorem TradeCoreFootprint.of_pflMutS {dData mData fLData fSData x : Ptr}
    (h : PflMutableFootprint fSData x) : TradeCoreFootprint dData mData fLData fSData x :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))))

private theorem in_TradeCore_of_settle {dData mData fLData fSData slotL x : Ptr}
    (hfL : PflPtrValid fLData) (hIdxL : slotL.toNat < 8)
    (h : SettleRefreshFootprint dData mData fLData slotL false x) :
    TradeCoreFootprint dData mData fLData fSData x := by
  rcases h with h | h | h | h | h | h | h | h | h | ⟨hAb, _⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Bool.noConfusion hAb
  · exact TradeCoreFootprint.of_pflMutL (syncLegFootprint_sub_pflMut hfL hIdxL h)

private theorem svmLeg_eq_of_other_pfl {fData fOth : Ptr} {s s' : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fData) (hDisj : spansDisjoint fData PflOff.size fOth PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr R))
    (hRSub : ∀ x, R x → inSpan fOth PflOff.size x) :
    (∀ m sd, svmPflSum m sd fData s' = svmPflSum m sd fData s) ∧
    (∀ m, svmPflCount m fData s' = svmPflCount m fData s) ∧
    (∀ m, SvmPflMktCoherent m fData s → SvmPflMktCoherent m fData s') :=
  svmLeg_eq_of_memEqInSpan hf fun x hx =>
    hMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 hx.1; omega)
      fun hr => not_inSpan_of_spansDisjoint hDisj (hRSub x hr) hx

private theorem legRawFootprint_not_other_pfl {mData fX slotX fOth x : Ptr}
    (hm : MktPtrValid mData) (hfX : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fOth PflOff.size)
    (hFF : spansDisjoint fX PflOff.size fOth PflOff.size)
    (hLR : LegRawFootprint mData fX slotX x) (hx : inSpan fOth PflOff.size x) : False := by
  rcases hLR with hm1 | hSy
  · exact not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub (off := MktOff.activeLegs) (w := 8) (by decide) hm1)
  · exact not_inSpan_of_spansDisjoint hFF hx ((syncLegFootprint_sub_pflMut hfX hIdx hSy).subset_pfl hfX)

private theorem legRawFootprint_sub_tradeCoreFootprint {dData mData fLData fSData fX slotX x : Ptr}
    (hfX : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hSub : ∀ y, PflMutableFootprint fX y → PflMutableFootprint fLData y ∨ PflMutableFootprint fSData y)
    (h : LegRawFootprint mData fX slotX x) :
    TradeCoreFootprint dData mData fLData fSData x := by
  rcases h with hAct | hSy
  · exact TradeCoreFootprint.of_activeLegs hAct
  · rcases hSub x (syncLegFootprint_sub_pflMut hfX hIdx hSy) with hL | hS
    · exact TradeCoreFootprint.of_pflMutL hL
    · exact TradeCoreFootprint.of_pflMutS hS

private theorem tradeCoreSideDelta_of_findOrAllocL (mktK : Pubkey)
    {dData mData fLData fSData mktKeyPtr slotL : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hmNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hDisjMK : spansDisjoint fLData PflOff.size mktKeyPtr 32)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hok : Program.findOrAllocLegSlot fLData mktKeyPtr (s.readU64 (mData + MktOff.marketId)) s = .ok slotL s') :
    slotL.toNat < 8 ∧
    readPubkey s' (Program.legPtrAt fLData slotL + LegOff.market) = readPubkey s mktKeyPtr ∧
    s'.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 ∧
    TradeCoreSideDelta mktK dData mData fLData fSData 0 s s' := by
  have hSpec := findOrAllocLegSlot_spec fLData mktKeyPtr _ slotL s s' hfL hok
  have hProps := findOrAllocLegSlot_leg_props fLData mktKeyPtr _ slotL s s' hfL hok
  have hPr := findOrAllocLegSlot_preserves_svm_side hfL hmNW hDisjMK hok
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx =>
    hSpec.2.2 x fun hIn => hx (Or.inr (TradeCoreFootprint.of_pflMutL (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hSpec.1 hIn)))))))
  have hMktEq : s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
      s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
      s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧
      s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧
      s'.readU64 (mData + MktOff.activeLegs) = s.readU64 (mData + MktOff.activeLegs) ∧
      s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) :=
    mktRead64_eq_of_memEqOutside hm (memEqOutside_weaken hSpec.2.2 (fun _ h => Or.inr h))
      (fun x hx hl => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hSpec.1 hl) (hm.inSpan_sub (off := MktOff.rawBasisLong) (w := 8) (by decide) hx))
      (fun x hx hl => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hSpec.1 hl) (hm.inSpan_sub (off := MktOff.rawBasisShort) (w := 8) (by decide) hx))
      (fun x hx hl => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hSpec.1 hl) (hm.inSpan_sub (off := MktOff.oiLong) (w := 8) (by decide) hx))
      (fun x hx hl => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hSpec.1 hl) (hm.inSpan_sub (off := MktOff.oiShort) (w := 8) (by decide) hx))
      (fun x hx hl => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hSpec.1 hl) (hm.inSpan_sub (off := MktOff.activeLegs) (w := 8) (by decide) hx))
      (fun x hx hl => not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hSpec.1 hl) (hm.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) hx))
  have hLegsS := svmLeg_eq_of_other_pfl hfS (spansDisjoint_symm hLS) (memEqOutside_weaken hSpec.2.2 (fun _ h => Or.inr h)) (fun _ h => legPtrAt_inSpan_pfl hfL hSpec.1 h)
  exact ⟨hSpec.1, hPr.2.1, hProps.2.1,
    TradeCoreSideDelta.of_unchanged mktK hMem (by unfold StackStep; rw [hSpec.2.1]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hMktEq hOi ⟨hPr.2.2.2.2.1, hPr.2.2.2.2.2.1, hPr.2.2.2.2.2.2⟩ hLegsS⟩

private theorem tradeCoreSideDelta_of_settleL (mktK : Pubkey)
    {dData mData fLData fSData slotL curSlot sfL : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 56)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hok : Program.settleAndRefreshLeg dData mData fLData slotL curSlot false s = .ok sfL s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 56 s s' := by
  have hK := kernel_settleAndRefreshLeg_spec dData mData fLData slotL curSlot sfL false s s' hd hm hfL hIdxL hDM hDFL hMFL hSp hok
  have hP := settleAndRefreshLeg_preserves_svm_side hd hm hfL hIdxL hDM hDFL hMFL hSp hok
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx =>
    hK.1 x fun hm2 => hm2.elim (fun h => hx (Or.inl h)) (fun hSF => hx (Or.inr (in_TradeCore_of_settle hfL hIdxL hSF)))
  exact TradeCoreSideDelta.of_unchanged mktK hMem hK.2.1
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩ hOi
    ⟨hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2⟩
    (svmLeg_eq_of_memEqInSpan hfS (hP.2.2.2.2.2.2.1 fSData hfS hLS hDFS hMFS))

private theorem tradeCoreSideDelta_of_spread (mktK : Pubkey)
    {dData mData fLData fSData qty execPrice : Ptr} {clampSpread : Bool} {s s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 16)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hok : Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 16 s s' := by
  have ⟨hM, hSt, _⟩ := kernel_applyExecSpread_spec mData fLData fSData qty execPrice clampSpread s s' hfL hfS hLS hSp hok
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) :=
    memEqOutside_weaken hM fun _ hx => hx.elim Or.inl fun ha => Or.inr (by
      rcases ha with h | h
      · exact TradeCoreFootprint.of_pflMutL (Or.inr (Or.inl h))
      · exact TradeCoreFootprint.of_pflMutS (Or.inr (Or.inl h)))
  have hSprInPfl : ∀ {fX} (hfX : PflPtrValid fX) {x}, inSpan (fX + PflOff.capital) 8 x → inSpan fX PflOff.size x := fun hfX x hx =>
    hfX.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hx
  have hNotM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ∀ x, inSpan (mData + o) 8 x → ¬ ApplySpreadFootprint fLData fSData x := fun o ho x hx ha =>
    ha.elim (fun hl => not_inSpan_of_spansDisjoint hMFL (hSprInPfl hfL hl) (hm.inSpan_sub (off := o) (w := 8) ho hx))
            (fun hs => not_inSpan_of_spansDisjoint hMFS (hSprInPfl hfS hs) (hm.inSpan_sub (off := o) (w := 8) ho hx))
  have hNoLeg : ∀ {fX} (hfX : PflPtrValid fX) (hRel : (fX = fLData ∧ fLData = fLData) ∨ fX = fSData),
      (∀ m sd, svmPflSum m sd fX s' = svmPflSum m sd fX s) ∧ (∀ m, svmPflCount m fX s' = svmPflCount m fX s) ∧
      (∀ m, SvmPflMktCoherent m fX s → SvmPflMktCoherent m fX s') := fun {fX} hfX hRel =>
    svmLeg_eq_of_memEqOutside hfX hM fun j hj => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hLpJ := legPtrAt_spanValid hfX hjU
      have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
      have hLp2 : (Program.legPtrAt fX (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpJ.2; rw [cStr] at this; exact this
      have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fX (UInt64.ofNat j)) PflOff.legStride (Program.legPtrAt fX (UInt64.ofNat j) + o) := fun o ho =>
        hLpJ.inSpan_sub (off := o) (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
      have hHdrX : SpanValid fX PflOff.headerSize := ⟨hfX.1, by have := hfX.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
      have hNo : ∀ x, inSpan (Program.legPtrAt fX (UInt64.ofNat j)) PflOff.legStride x → ¬ ApplySpreadFootprint fLData fSData x := fun x hx ha => by
        rcases hRel with ⟨rfl, _⟩ | rfl <;> rcases ha with hl | hs
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfX hjU) hx (hHdrX.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hl)
        · exact not_inSpan_of_spansDisjoint hLS (hSprInPfl hfS hs) (legPtrAt_inSpan_pfl hfX hjU hx)
        · exact not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfX hjU hx) (hSprInPfl hfL hl)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfX hjU) hx (hHdrX.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hs)
      exact ⟨hNo _ (hIn1 LegOff.active (by decide)), hNo _ (hIn1 LegOff.side (by decide)),
             fun x hx => hNo x (hLpJ.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx),
             fun x hx => hNo x (hLpJ.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hx)⟩
  exact TradeCoreSideDelta.of_unchanged mktK hMem hSt
    (mktRead64_eq_of_memEqOutside hm hM (hNotM _ (by decide)) (hNotM _ (by decide)) (hNotM _ (by decide)) (hNotM _ (by decide)) (hNotM _ (by decide)) (hNotM _ (by decide)))
    hOi (hNoLeg hfL (Or.inl ⟨rfl, rfl⟩)) (hNoLeg hfS (Or.inr rfl))

private theorem tradeCoreSideDelta_of_freeL (mktK : Pubkey)
    {dData mData fLData fSData slotL : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hok : Program.freeLegIfEmpty fLData slotL s = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 0 s s' := by
  have ⟨hM, hSpF, _⟩ := kernel_freeLegIfEmpty_spec fLData slotL s s' hfL hIdxL hok
  have hP := freeLegIfEmpty_preserves_svm_side hfL hIdxL hok
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx =>
    hM x fun hf => hx (Or.inr (TradeCoreFootprint.of_pflMutL (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL hf)))))))
  have hNotM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ∀ x, inSpan (mData + o) 8 x → ¬ FreeLegFootprint fLData slotL x := fun o ho x hx hf =>
    not_inSpan_of_spansDisjoint hMFL (legPtrAt_inSpan_pfl hfL hIdxL hf) (hm.inSpan_sub (off := o) (w := 8) ho hx)
  have hMktEq := mktRead64_eq_of_memEqOutside hm (memEqOutside_weaken hM (fun _ h => Or.inr h))
    (hNotM _ (by decide)) (hNotM _ (by decide)) (hNotM _ (by decide)) (hNotM _ (by decide)) (hNotM _ (by decide)) (hNotM _ (by decide))
  have hLegsS := svmLeg_eq_of_other_pfl hfS (spansDisjoint_symm hLS) (memEqOutside_weaken hM (fun _ h => Or.inr h)) (fun _ h => legPtrAt_inSpan_pfl hfL hIdxL h)
  exact TradeCoreSideDelta.of_unchanged mktK hMem (by unfold StackStep; rw [hSpF]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hMktEq hOi hP hLegsS

private theorem tradeCoreSideDelta_of_creditTradeFee (mktK : Pubkey)
    {dData mData fLData fSData totalFee : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hok : Program.creditTradeFee dData mData totalFee s = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 0 s s' := by
  have ⟨hM, hSpEq, _⟩ := kernel_creditTradeFee_spec dData mData totalFee s s' hd hm hDM hok
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx =>
    hM x fun hf => hx (Or.inr (by
      rcases hf with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
  have hM' : memEqOutside s'.mem s.mem (MemStackOr (CreditTradeFeeFootprint dData mData)) :=
    memEqOutside_weaken hM (fun _ h => Or.inr h)
  have hNotM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      ∀ x, inSpan (mData + o) 8 x → ¬ CreditTradeFeeFootprint dData mData x := fun o ho hdj x hx hr => by
    rcases hr with h | h | h
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (off := o) (w := 8) ho hx) (hd.inSpan_sub (off := DexOff.totalCapital) (w := 8) (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (off := o) (w := 8) ho hx) (hd.inSpan_sub (off := DexOff.totalRewards) (w := 8) (by decide) h)
    · exact spanValid_field_disj hm ho (by decide) hdj hx h
  have hMktEq := mktRead64_eq_of_memEqOutside hm hM'
    (hNotM _ (by decide) (by decide)) (hNotM _ (by decide) (by decide)) (hNotM _ (by decide) (by decide))
    (hNotM _ (by decide) (by decide)) (hNotM _ (by decide) (by decide)) (hNotM _ (by decide) (by decide))
  have hNotP : ∀ {fData} (hf : PflPtrValid fData), spansDisjoint dData DexOff.size fData PflOff.size → spansDisjoint mData MktOff.size fData PflOff.size →
      ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x := fun hf hDF hMF x hx =>
    hM x fun hr => by
      rcases hr with h | h | h
      · exact not_inSpan_of_spansDisjoint hDF hx (hd.inSpan_sub (off := DexOff.totalCapital) (w := 8) (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDF hx (hd.inSpan_sub (off := DexOff.totalRewards) (w := 8) (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub (off := MktOff.rewardAccrued) (w := 8) (by decide) h)
  exact TradeCoreSideDelta.of_unchanged mktK hMem (by unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
    hMktEq hOi (svmLeg_eq_of_memEqInSpan hfL (hNotP hfL hDFL hMFL)) (svmLeg_eq_of_memEqInSpan hfS (hNotP hfS hDFS hMFS))

private theorem tradeCoreSideDelta_of_pflCapWrite (mktK : Pubkey)
    {dData mData fLData fSData fTarget : Ptr} {newCap : UInt64} {s : SvmState}
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hm : MktPtrValid mData) (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size) (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hTarget : fTarget = fLData ∨ fTarget = fSData)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat) :
    let s' := s.writeU64 (fTarget + PflOff.capital) newCap
    TradeCoreSideDelta mktK dData mData fLData fSData 0 s s' := by
  intro s'
  have hfT : PflPtrValid fTarget := by rcases hTarget with rfl | rfl; exact hfL; exact hfS
  have hNW := (hfT.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have hOut : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx =>
    mem_writeU64_outside_span s _ x newCap hNW fun hin => hx (Or.inr (by
      rcases hTarget with rfl | rfl
      · exact TradeCoreFootprint.of_pflMutL (Or.inr (Or.inl hin))
      · exact TradeCoreFootprint.of_pflMutS (Or.inr (Or.inl hin))))
  have hMFT : spansDisjoint mData MktOff.size fTarget PflOff.size := by rcases hTarget with rfl | rfl; exact hMFL; exact hMFS
  have hMktEq : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
      mem_writeU64_outside_span s _ x newCap hNW fun hin =>
        not_inSpan_of_spansDisjoint hMFT (hfT.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hin) (hm.inSpan_sub (off := o) (w := 8) ho hx)
  have hLegs : ∀ {fX} (hfX : PflPtrValid fX),
      (fX = fTarget ∨ spansDisjoint fX PflOff.size fTarget PflOff.size) →
      (∀ m sd, svmPflSum m sd fX s' = svmPflSum m sd fX s) ∧ (∀ m, svmPflCount m fX s' = svmPflCount m fX s) ∧
      (∀ m, SvmPflMktCoherent m fX s → SvmPflMktCoherent m fX s') := fun {fX} hfX hRel =>
    svmLeg_eq_of_memEqOutside hfX (fun x hx => mem_writeU64_outside_span s _ x newCap hNW (fun hin => hx (Or.inr hin))) fun j hj => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hLpJ := legPtrAt_spanValid hfX hjU
      have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
      have hLp2 : (Program.legPtrAt fX (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpJ.2; rw [cStr] at this; exact this
      have hNo : ∀ x, inSpan (Program.legPtrAt fX (UInt64.ofNat j)) PflOff.legStride x → ¬ inSpan (fTarget + PflOff.capital) 8 x := fun x hx hin => by
        rcases hRel with rfl | hDisj
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfX hjU) hx
            (SpanValid.inSpan_sub ⟨hfX.1, by have := hfX.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩ (off := PflOff.capital) (w := 8) (by decide) hin)
        · exact not_inSpan_of_spansDisjoint hDisj (hfT.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hin) (legPtrAt_inSpan_pfl hfX hjU hx)
      have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fX (UInt64.ofNat j)) PflOff.legStride (Program.legPtrAt fX (UInt64.ofNat j) + o) := fun o ho =>
        hLpJ.inSpan_sub (off := o) (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
      exact ⟨hNo _ (hIn1 LegOff.active (by decide)), hNo _ (hIn1 LegOff.side (by decide)),
             fun x hx => hNo x (hLpJ.inSpan_sub (off := LegOff.market) (w := 32) (by decide) hx),
             fun x hx => hNo x (hLpJ.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) hx)⟩
  have hRelL : fLData = fTarget ∨ spansDisjoint fLData PflOff.size fTarget PflOff.size := by
    rcases hTarget with rfl | rfl; exact Or.inl rfl; exact Or.inr hLS
  have hRelS : fSData = fTarget ∨ spansDisjoint fSData PflOff.size fTarget PflOff.size := by
    rcases hTarget with rfl | rfl; exact Or.inr (spansDisjoint_symm hLS); exact Or.inl rfl
  exact TradeCoreSideDelta.of_unchanged mktK hOut (StackStep.refl s 0)
    ⟨hMktEq _ (by decide), hMktEq _ (by decide), hMktEq _ (by decide), hMktEq _ (by decide), hMktEq _ (by decide), hMktEq _ (by decide)⟩
    hOi (hLegs hfL hRelL) (hLegs hfS hRelS)

private theorem mktOiAdlStores_side_delta
    {dData mData fLData fSData oiL' oiS' rL' rS' adlL' adlS' : Ptr} {s s' : SvmState}
    (hm : MktPtrValid mData)
    (hStores : s' = (((((s.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64
        (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS').writeU64
        (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS')
    (hOiLLeR : oiL'.toNat ≤ rL'.toNat) (hOiSLeR : oiS'.toNat ≤ rS'.toNat) :
    memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧
    s'.stackSp = s.stackSp ∧
    s'.readU64 (mData + MktOff.oiLong) = oiL' ∧ s'.readU64 (mData + MktOff.oiShort) = oiS' ∧
    s'.readU64 (mData + MktOff.rawBasisLong) = rL' ∧ s'.readU64 (mData + MktOff.rawBasisShort) = rS' ∧
    (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
    (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    s'.readU64 (mData + MktOff.activeLegs) = s.readU64 (mData + MktOff.activeLegs) ∧
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    (∀ fX : Ptr, PflPtrValid fX → spansDisjoint mData MktOff.size fX PflOff.size →
      (∀ m sd, svmPflSum m sd fX s' = svmPflSum m sd fX s) ∧
      (∀ m, svmPflCount m fX s' = svmPflCount m fX s) ∧
      (∀ m, SvmPflMktCoherent m fX s → SvmPflMktCoherent m fX s')) := by
  have hNW := fun o ho => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hM0 : memEqOutside s'.mem s.mem (fun x => inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) := fun x hx => by
    rw [hStores, mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))),
        mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        mem_writeU64_outside_span _ _ x _ (hNW MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        mem_writeU64_outside_span _ _ x _ (hNW MktOff.oiLong (by decide)) (fun h => hx (Or.inl h))]
  have hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx =>
    hM0 x fun hr => hx (Or.inr (in_TradeCore_of_oiAdl hr))
  have hD := fun {st : SvmState} {o1 o2 v2 : UInt64} (hf1 : o1.toNat + 8 ≤ MktOff.size.toNat)
      (hf2 : o2.toNat + 8 ≤ MktOff.size.toNat) (hdj : ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true) =>
    readU64_eq_of_memEqRange (hNW o1 hf1) fun x hx => mem_writeU64_outside_span st _ x v2 (hNW o2 hf2) (spanValid_field_disj hm hf1 hf2 hdj hx)
  have hOiL' : s'.readU64 (mData + MktOff.oiLong) = oiL' := by
    rw [hStores, hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
        hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  have hOiS' : s'.readU64 (mData + MktOff.oiShort) = oiS' := by
    rw [hStores, hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
        hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  have hRL' : s'.readU64 (mData + MktOff.rawBasisLong) = rL' := by
    rw [hStores, hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide),
        SvmState.readU64_writeU64_same]
  have hRS' : s'.readU64 (mData + MktOff.rawBasisShort) = rS' := by
    rw [hStores, hD (by decide) (by decide) (by decide), hD (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  have hMKeep : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho d1 d2 d3 d4 d5 d6 =>
    hm.memEqOutside_readU64 ho (memEqOutside_weaken hM0 (fun _ h => Or.inr h)) fun x hx hr => by
      rcases hr with h | h | h | h | h | h
      · exact spanValid_field_disj hm ho (by decide) d1 hx h
      · exact spanValid_field_disj hm ho (by decide) d2 hx h
      · exact spanValid_field_disj hm ho (by decide) d3 hx h
      · exact spanValid_field_disj hm ho (by decide) d4 hx h
      · exact spanValid_field_disj hm ho (by decide) d5 hx h
      · exact spanValid_field_disj hm ho (by decide) d6 hx h
  refine ⟨hMem, by rw [hStores]; rfl, hOiL', hOiS', hRL', hRS',
    by rw [hOiL', hRL']; exact hOiLLeR, by rw [hOiS', hRS']; exact hOiSLeR,
    hMKeep MktOff.activeLegs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMKeep MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    fun fX hfX hMFX => svmLeg_eq_of_memEqInSpan hfX fun x hx => hM0 x fun hr => by
      rcases hr with h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (off := MktOff.oiLong) (w := 8) (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (off := MktOff.oiShort) (w := 8) (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (off := MktOff.rawBasisLong) (w := 8) (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (off := MktOff.rawBasisShort) (w := 8) (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (off := MktOff.adlLong) (w := 8) (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (off := MktOff.adlShort) (w := 8) (by decide) h)⟩

private theorem bilateralReduceCore_side_delta (mktK : Pubkey)
    {dData mData fLData fSData slotL slotS qty redL redS curSlot : Ptr} {reqPos : Bool} {s s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 112)
    (hActL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0)
    (hActS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0)
    (hMktL : readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktK)
    (hMktS : readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) = mktK)
    (hSideL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG)
    (hSideS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData s) (hCohS : ∀ m, SvmPflMktCoherent m fSData s)
    (hok : Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot reqPos s = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 112 s s' := by
  have hPost := kernel_bilateralReduceCore_spec mData fLData fSData slotL slotS qty redL redS curSlot reqPos s s'
    hm hfL hfS hIdxL hIdxS hMFL hMFS hLS hSp hok
  unfold Program.bilateralReduceCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hR1, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hR2, hok⟩ := bind_require_ok hok; have ⟨hReqOiLe, hok⟩ := bind_require_ok hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hReqOiLe
  rw [bind_ok_iff] at hok; rcases hok with ⟨adlL', sa, hDerL, hok⟩
  have ⟨_, hAa, hSta⟩ := deriveAdlU64_spec _ _ adlL' s sa (hSp.mono (by omega)) hDerL
  rw [bind_ok_iff] at hok; rcases hok with ⟨adlS', sb, hDerS, hok⟩
  have hSpa : StackRoom sa 104 := hSta.room_after (need := 104) hSp
  have ⟨_, hAb, hStb⟩ := deriveAdlU64_spec _ _ adlS' sa sb (hSpa.mono (by omega)) hDerS
  have hSpb : StackRoom sb 96 := hStb.room_after (need := 96) hSpa
  have hAcc0b : AccMemUnchanged s sb := hAa.trans hAb
  have hOpt : ∃ sc, AccMemUnchanged sb sc ∧ StackStep sb sc 16 ∧
      (do storeU64 mData MktOff.oiLong (s.readU64 (mData + MktOff.oiLong) - qty)
          storeU64 mData MktOff.oiShort (s.readU64 (mData + MktOff.oiShort) - qty)
          storeU64 mData MktOff.rawBasisLong (s.readU64 (mData + MktOff.rawBasisLong) - redL)
          storeU64 mData MktOff.rawBasisShort (s.readU64 (mData + MktOff.rawBasisShort) - redS)
          storeU64 mData MktOff.adlLong adlL'
          storeU64 mData MktOff.adlShort adlS'
          Program.debitLegRaw mData fLData slotL redL curSlot
          Program.debitLegRaw mData fSData slotS redS curSlot) sc = .ok () s' := by
    cases reqPos
    · exact ⟨sb, AccMemUnchanged.refl sb, StackStep.refl sb 16, hok⟩
    · simp only [↓reduceIte] at hok
      have hOneChk : ∀ (rem adlVal : UInt64) (st : SvmState) (rest : SolanaM Unit),
          StackRoom st 8 →
          (do let z ← Math.mulDiv64 rem adlVal ADL_ONE
              SolanaM.require (z > 0) PErr.invalidParams
              rest) st = .ok () s' →
          ∃ st', AccMemUnchanged st st' ∧ StackStep st st' 8 ∧ rest st' = .ok () s' := fun rem adlVal st rest hSt ht => by
        rw [bind_ok_iff] at ht; rcases ht with ⟨z, s1, hm1, ht⟩
        have ⟨_, _, _, _, hSt1, hA1, _, _⟩ := MathSpecs.mulDiv64_full_spec rem adlVal ADL_ONE z st s1 (hSt.mono (by omega)) hm1
        have ⟨_, hr⟩ := bind_require_ok ht
        exact ⟨s1, hA1, hSt1, hr⟩
      by_cases hRL : (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL > 0)
      · simp only [hRL, ↓reduceIte] at hok
        obtain ⟨sc1, hA1, hS1, hok⟩ := hOneChk _ adlL' sb _ (hSpb.mono (by omega)) hok
        by_cases hRS : (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS > 0)
        · simp only [hRS, ↓reduceIte] at hok
          obtain ⟨sc2, hA2, hS2, hok⟩ := hOneChk _ adlS' sc1 _ ((hS1.room_after (need := 88) hSpb).mono (by omega)) hok
          exact ⟨sc2, hA1.trans hA2, hS1.trans hS2, hok⟩
        · simp only [hRS, ↓reduceIte] at hok
          exact ⟨sc1, hA1, stackStep_mono hS1 (by omega), hok⟩
      · simp only [hRL, ↓reduceIte] at hok
        by_cases hRS : (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS > 0)
        · simp only [hRS, ↓reduceIte] at hok
          obtain ⟨sc2, hA2, hS2, hok⟩ := hOneChk _ adlS' sb _ (hSpb.mono (by omega)) hok
          exact ⟨sc2, hA2, stackStep_mono hS2 (by omega), hok⟩
        · simp only [hRS, ↓reduceIte] at hok
          exact ⟨sb, AccMemUnchanged.refl sb, StackStep.refl sb 16, hok⟩
  rcases hOpt with ⟨sc, hAbc, hStbc, hRest⟩
  have hAcc0c : AccMemUnchanged s sc := hAcc0b.trans hAbc
  have hEq0c_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sc.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 ho hAcc0c.to_memStackOr (fun _ _ h => h)
  have hEq0c_L := svmLeg_eq_of_memEqInSpan hfL fun x hx => hAcc0c x (fun hlt => by have := Nat.le_trans hfL.1 hx.1; omega)
  have hEq0c_S := svmLeg_eq_of_memEqInSpan hfS fun x hx => hAcc0c x (fun hlt => by have := Nat.le_trans hfS.1 hx.1; omega)
  have hSt0c : StackStep s sc 32 := (hSta.trans hStb).trans hStbc
  have hSpc : StackRoom sc 80 := hSt0c.room_after (need := 80) hSp
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s1, hW1, hRest⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s2, hW2, hRest⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s3, hW3, hRest⟩; rw [storeU64_ok_iff] at hW3
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s4, hW4, hRest⟩; rw [storeU64_ok_iff] at hW4
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s5, hW5, hRest⟩; rw [storeU64_ok_iff] at hW5
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sM, hW6, hRest⟩; rw [storeU64_ok_iff] at hW6
  have hStores : sM = (((((sc.writeU64 (mData + MktOff.oiLong) (s.readU64 (mData + MktOff.oiLong) - qty)).writeU64
      (mData + MktOff.oiShort) (s.readU64 (mData + MktOff.oiShort) - qty)).writeU64
      (mData + MktOff.rawBasisLong) (s.readU64 (mData + MktOff.rawBasisLong) - redL)).writeU64
      (mData + MktOff.rawBasisShort) (s.readU64 (mData + MktOff.rawBasisShort) - redS)).writeU64
      (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS' := by
    rw [hW6, hW5, hW4, hW3, hW2, hW1]
  have ⟨hM_m, hSpM, _, _, hRL_M, hRS_M, hOiL_M, hOiS_M, hAct_M, hMid_M, hLeg_M⟩ :=
    mktOiAdlStores_side_delta (dData := dData) (fLData := fLData) (fSData := fSData) hm hStores hReqOiLe.1 hReqOiLe.2
  have hM_Pfl : ∀ (fX : Ptr) (hfX : PflPtrValid fX) (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
      (x : UInt64), inSpan fX PflOff.size x → sM.mem x = s.mem x := fun fX hfX hMFX x hx => by
    have hNW := fun o ho => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
    have hD : ∀ (st : SvmState) (o v : UInt64), o.toNat + 8 ≤ 464 → (st.writeU64 (mData + o) v).mem x = st.mem x :=
      fun st o v ho => mem_writeU64_outside_span st (mData + o) x v (hNW o ho)
        (fun hin => not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (off := o) (w := 8) ho hin))
    rw [hStores]
    exact (hD _ MktOff.adlShort _ (by decide)).trans ((hD _ MktOff.adlLong _ (by decide)).trans
      ((hD _ MktOff.rawBasisShort _ (by decide)).trans ((hD _ MktOff.rawBasisLong _ (by decide)).trans
      ((hD _ MktOff.oiShort _ (by decide)).trans ((hD _ MktOff.oiLong _ (by decide)).trans
      (hAcc0c x (fun hlt => by have := Nat.le_trans hfX.1 hx.1; omega)))))))
  have hLegL_M := hLeg_M fLData hfL hMFL
  have hLegS_M := hLeg_M fSData hfS hMFS
  have hSpM' : StackRoom sM 80 := by unfold StackRoom at hSpc ⊢; rw [hSpM]; exact hSpc
  have hLpL_M : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → 0 < w.toNat →
      ∀ x, inSpan (Program.legPtrAt fLData slotL + o) w x → sM.mem x = s.mem x := fun {o w} ho _ x hx =>
    hM_Pfl fLData hfL hMFL x (legPtrAt_inSpan_pfl hfL hIdxL ((legPtrAt_spanValid hfL hIdxL).inSpan_sub ho hx))
  have hLpS_M : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → 0 < w.toNat →
      ∀ x, inSpan (Program.legPtrAt fSData slotS + o) w x → sM.mem x = s.mem x := fun {o w} ho _ x hx =>
    hM_Pfl fSData hfS hMFS x (legPtrAt_inSpan_pfl hfS hIdxS ((legPtrAt_spanValid hfS hIdxS).inSpan_sub ho hx))
  have hIn1L : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fLData slotL + o) 1 (Program.legPtrAt fLData slotL + o) := fun o ho =>
    ⟨Nat.le_refl _, by have hV := legPtrAt_spanValid hfL hIdxL; have := hV.2; have hStr : PflOff.legStride.toNat = 104 := rfl; have h1N : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hIn1S : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fSData slotS + o) 1 (Program.legPtrAt fSData slotS + o) := fun o ho =>
    ⟨Nat.le_refl _, by have hV := legPtrAt_spanValid hfS hIdxS; have := hV.2; have hStr : PflOff.legStride.toNat = 104 := rfl; have h1N : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sL, hDebL, hDebS⟩
  have hDebL_delta := debitLegRaw_svm_side_delta (mktK := mktK) hm hfL hIdxL hMFL (hSpM'.mono (by omega))
    (by change sM.mem _ ≠ 0; rw [hLpL_M (by decide) (by decide) _ (hIn1L LegOff.active (by decide))]; exact hActL)
    ((readPubkey_eq_of_memEqRange ((legPtrAt_spanValid hfL hIdxL).off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      (hLpL_M (by decide) (by decide))).trans hMktL)
    (Or.inl rfl)
    (by change sM.mem _ = _; rw [hLpL_M (by decide) (by decide) _ (hIn1L LegOff.side (by decide))]; exact hSideL)
    (by rw [readU64_eq_of_memEqRange ((legPtrAt_spanValid hfL hIdxL).off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
              (hLpL_M (by decide) (by decide))]; exact hPost.redLLeLeg)
    (fun m => hLegL_M.2.2 m (hEq0c_L.2.2 m (hCohL m))) hDebL
  obtain ⟨hML_mem, hStML, hML_mkt64, hSumLL, hSumLS, hCntML, hOthML, hCohL_L⟩ := hDebL_delta
  have hSpL : StackRoom sL 40 := hStML.room_after (need := 40) hSpM'
  have hS_pres_by_L : ∀ x, inSpan fSData PflOff.size x → sL.mem x = sM.mem x := fun x hx =>
    hML_mem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfS.1 hx.1; omega)
      fun hlr => legRawFootprint_not_other_pfl hm hfL hIdxL hMFS hLS hlr hx
  have hLegsS_L := svmLeg_eq_of_memEqInSpan hfS hS_pres_by_L
  have hLpS_L : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → 0 < w.toNat →
      ∀ x, inSpan (Program.legPtrAt fSData slotS + o) w x → sL.mem x = s.mem x := fun {o w} ho hw x hx =>
    (hS_pres_by_L x (legPtrAt_inSpan_pfl hfS hIdxS ((legPtrAt_spanValid hfS hIdxS).inSpan_sub ho hx))).trans (hLpS_M ho hw x hx)
  have hDebS_delta := debitLegRaw_svm_side_delta (mktK := mktK) hm hfS hIdxS hMFS hSpL
    (by change sL.mem _ ≠ 0; rw [hLpS_L (by decide) (by decide) _ (hIn1S LegOff.active (by decide))]; exact hActS)
    ((readPubkey_eq_of_memEqRange ((legPtrAt_spanValid hfS hIdxS).off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      (hLpS_L (by decide) (by decide))).trans hMktS)
    (Or.inr rfl)
    (by change sL.mem _ = _; rw [hLpS_L (by decide) (by decide) _ (hIn1S LegOff.side (by decide))]; exact hSideS)
    (by rw [readU64_eq_of_memEqRange ((legPtrAt_spanValid hfS hIdxS).off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
              (hLpS_L (by decide) (by decide))]; exact hPost.redSLeLeg)
    (fun m => hLegsS_L.2.2 m (hLegS_M.2.2 m (hEq0c_S.2.2 m (hCohS m)))) hDebS
  obtain ⟨hMS_mem, hStLS, hMS_mkt64, hSumSS, hSumSL, hCntLS, hOthLS, hCohS_S⟩ := hDebS_delta
  have hL_pres_by_S : ∀ x, inSpan fLData PflOff.size x → s'.mem x = sL.mem x := fun x hx =>
    hMS_mem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfL.1 hx.1; omega)
      fun hlr => legRawFootprint_not_other_pfl hm hfS hIdxS hMFL (spansDisjoint_symm hLS) hlr hx
  have hLegsL_S := svmLeg_eq_of_memEqInSpan hfL hL_pres_by_S
  have hMemOut : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx => by
    have hs1 : s'.mem x = sL.mem x := hMS_mem x fun hm2 => hm2.elim (fun hlt => hx (Or.inl hlt))
      (fun hr => hx (Or.inr (legRawFootprint_sub_tradeCoreFootprint hfS hIdxS (fun _ h => Or.inr h) hr)))
    have hs2 : sL.mem x = sM.mem x := hML_mem x fun hm2 => hm2.elim (fun hlt => hx (Or.inl hlt))
      (fun hr => hx (Or.inr (legRawFootprint_sub_tradeCoreFootprint hfL hIdxL (fun _ h => Or.inl h) hr)))
    exact hs1.trans (hs2.trans ((hM_m x hx).trans (hAcc0c x fun hlt => hx (Or.inl hlt))))
  have hSubRL : (s.readU64 (mData + MktOff.rawBasisLong) - redL).toNat = (s.readU64 (mData + MktOff.rawBasisLong)).toNat - redL.toNat :=
    u64_sub_toNat_noWrap hPost.redLLeMkt
  have hSubRS : (s.readU64 (mData + MktOff.rawBasisShort) - redS).toNat = (s.readU64 (mData + MktOff.rawBasisShort)).toNat - redS.toNat :=
    u64_sub_toNat_noWrap hPost.redSLeMkt
  have hRL_fin : (s'.readU64 (mData + MktOff.rawBasisLong)).toNat = (s.readU64 (mData + MktOff.rawBasisLong)).toNat - redL.toNat := by
    rw [hMS_mkt64 _ (by decide) (by decide), hML_mkt64 _ (by decide) (by decide), hRL_M, hSubRL]
  have hRS_fin : (s'.readU64 (mData + MktOff.rawBasisShort)).toNat = (s.readU64 (mData + MktOff.rawBasisShort)).toNat - redS.toNat := by
    rw [hMS_mkt64 _ (by decide) (by decide), hML_mkt64 _ (by decide) (by decide), hRS_M, hSubRS]
  refine ⟨hMemOut, hPost.st, ?_, ?_, ?_, hPost.oiLLeR', hPost.oiSLeR', ?_, fun _ m => hLegsL_S.2.2 m (hCohL_L m), fun _ m => hCohS_S m,
    by rw [hMS_mkt64 _ (by decide) (by decide), hML_mkt64 _ (by decide) (by decide), hMid_M, hEq0c_M _ (by decide)]⟩
  · have ha := hPost.redLLeMkt
    simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hSumSL
    have hL1 : svmPflSum mktK SIDE_LONG fLData s' = svmPflSum mktK SIDE_LONG fLData sL := hLegsL_S.1 mktK SIDE_LONG
    have hS1 : svmPflSum mktK SIDE_LONG fSData s' = svmPflSum mktK SIDE_LONG fSData sL := hSumSL
    have hS2 : svmPflSum mktK SIDE_LONG fSData sL = svmPflSum mktK SIDE_LONG fSData sM := hLegsS_L.1 mktK SIDE_LONG
    have hL3 := hLegL_M.1 mktK SIDE_LONG; have hS3 := hLegS_M.1 mktK SIDE_LONG
    have hL4 := hEq0c_L.1 mktK SIDE_LONG; have hS4 := hEq0c_S.1 mktK SIDE_LONG
    have hLEq := hL3.trans hL4
    rw [hLEq] at hSumLL
    rw [hRL_fin, hL1, hS1, hS2, hS3, hS4]; omega
  · have ha := hPost.redSLeMkt
    simp only [beq_self_eq_true, ↓reduceIte] at hSumLS
    have hL1 : svmPflSum mktK SIDE_SHORT fLData s' = svmPflSum mktK SIDE_SHORT fLData sL := hLegsL_S.1 mktK SIDE_SHORT
    have hL2 := hSumLS
    have hS2 : svmPflSum mktK SIDE_SHORT fSData sL = svmPflSum mktK SIDE_SHORT fSData sM := hLegsS_L.1 mktK SIDE_SHORT
    have hL3 := hLegL_M.1 mktK SIDE_SHORT; have hS3 := hLegS_M.1 mktK SIDE_SHORT
    have hL4 := hEq0c_L.1 mktK SIDE_SHORT; have hS4 := hEq0c_S.1 mktK SIDE_SHORT
    have hSEq := hS2.trans (hS3.trans hS4)
    rw [hSEq] at hSumSS
    rw [hRS_fin, hL1, hL2, hL3, hL4]; omega
  · have hAct0 : (sM.readU64 (mData + MktOff.activeLegs)).toNat = (s.readU64 (mData + MktOff.activeLegs)).toNat := by
      rw [hAct_M, hEq0c_M _ (by decide)]
    have hCL1 := hLegsL_S.2.1 mktK; have hCS2 := hLegsS_L.2.1 mktK
    have hCL3 := hLegL_M.2.1 mktK; have hCS3 := hLegS_M.2.1 mktK
    have hCL4 := hEq0c_L.2.1 mktK; have hCS4 := hEq0c_S.2.1 mktK
    omega
  · intro m' hm'
    refine ⟨fun sd => ⟨((hLegsL_S.1 m' sd).trans ((hOthML m' hm').1 sd)).trans ((hLegL_M.1 m' sd).trans (hEq0c_L.1 m' sd)),
                       (((hOthLS m' hm').1 sd).trans (hLegsS_L.1 m' sd)).trans ((hLegS_M.1 m' sd).trans (hEq0c_S.1 m' sd))⟩,
            ((hLegsL_S.2.1 m').trans (hOthML m' hm').2).trans ((hLegL_M.2.1 m').trans (hEq0c_L.2.1 m')),
            (((hOthLS m' hm').2).trans (hLegsS_L.2.1 m')).trans ((hLegS_M.2.1 m').trans (hEq0c_S.2.1 m'))⟩

private theorem mkt6PlusCredits_side_delta (mktK : Pubkey)
    {dData mData fLData fSData slotL slotS oiL' oiS' rL' rS' adlL' adlS' rawAddL rawAddS curSlot : Ptr}
    {s sM s12 s13 : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpM : StackRoom sM 80)
    (hStores : sM = (((((s.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64
        (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS').writeU64
        (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS')
    (hRL_eq : rL'.toNat = (s.readU64 (mData + MktOff.rawBasisLong)).toNat + rawAddL.toNat)
    (hRS_eq : rS'.toNat = (s.readU64 (mData + MktOff.rawBasisShort)).toNat + rawAddS.toNat)
    (hOiLLeR : oiL'.toNat ≤ rL'.toNat) (hOiSLeR : oiS'.toNat ≤ rS'.toNat)
    (hActL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0)
    (hActS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0)
    (hMktL : readPubkey s (Program.legPtrAt fLData slotL + LegOff.market) = mktK)
    (hMktS : readPubkey s (Program.legPtrAt fSData slotS + LegOff.market) = mktK)
    (hPreSideL : s.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT ∨
                 s.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG)
    (hPreSideS : s.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT ∨
                 s.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT)
    (hAddLPos : 0 < (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat + rawAddL.toNat)
    (hAddSPos : 0 < (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat + rawAddS.toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData s) (hCohS : ∀ m, SvmPflMktCoherent m fSData s)
    (hCrL : Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot sM = .ok () s12)
    (hCrS : Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot s12 = .ok () s13) :
    TradeCoreSideDelta mktK dData mData fLData fSData 80 s s13 := by
  have ⟨hM_m, hSpEqM, _, _, hRL_M, hRS_M, hOiL_M, hOiS_M, hAct_M, hMid_M, hLeg_M⟩ :=
    mktOiAdlStores_side_delta (dData := dData) (fLData := fLData) (fSData := fSData) hm hStores hOiLLeR hOiSLeR
  have hM_Pfl : ∀ (fX : Ptr) (hfX : PflPtrValid fX) (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
      (x : UInt64), inSpan fX PflOff.size x → sM.mem x = s.mem x := fun fX hfX hMFX x hx => by
    have hNW := fun o ho => (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
    have hD := fun (st : SvmState) (o v : UInt64) (ho : o.toNat + 8 ≤ 464) =>
      mem_writeU64_outside_span st _ x v (hNW o ho) (fun hin => not_inSpan_of_spansDisjoint hMFX hx (hm.inSpan_sub (off := o) (w := 8) ho hin))
    rw [hStores]; exact (hD _ MktOff.adlShort _ (by decide)).trans ((hD _ MktOff.adlLong _ (by decide)).trans
      ((hD _ MktOff.rawBasisShort _ (by decide)).trans ((hD _ MktOff.rawBasisLong _ (by decide)).trans
      ((hD _ MktOff.oiShort _ (by decide)).trans (hD _ MktOff.oiLong _ (by decide))))))
  have hLpL_M : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → 0 < w.toNat →
      ∀ x, inSpan (Program.legPtrAt fLData slotL + o) w x → sM.mem x = s.mem x := fun {o w} ho _ x hx =>
    hM_Pfl fLData hfL hMFL x (legPtrAt_inSpan_pfl hfL hIdxL ((legPtrAt_spanValid hfL hIdxL).inSpan_sub ho hx))
  have hLpS_M : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → 0 < w.toNat →
      ∀ x, inSpan (Program.legPtrAt fSData slotS + o) w x → sM.mem x = s.mem x := fun {o w} ho _ x hx =>
    hM_Pfl fSData hfS hMFS x (legPtrAt_inSpan_pfl hfS hIdxS ((legPtrAt_spanValid hfS hIdxS).inSpan_sub ho hx))
  have hIn1L : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fLData slotL + o) 1 (Program.legPtrAt fLData slotL + o) := fun o ho =>
    ⟨Nat.le_refl _, by have hV := legPtrAt_spanValid hfL hIdxL; have := hV.2; have hStr : PflOff.legStride.toNat = 104 := rfl; have h1N : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hIn1S : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fSData slotS + o) 1 (Program.legPtrAt fSData slotS + o) := fun o ho =>
    ⟨Nat.le_refl _, by have hV := legPtrAt_spanValid hfS hIdxS; have := hV.2; have hStr : PflOff.legStride.toNat = 104 := rfl; have h1N : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hLegL_M := hLeg_M fLData hfL hMFL
  have hLegS_M := hLeg_M fSData hfS hMFS
  have hCrL_delta := creditLegRaw_svm_side_delta (mktK := mktK) hm hfL hIdxL hMFL (hSpM.mono (by omega))
    (by change sM.mem _ ≠ 0; rw [hLpL_M (by decide) (by decide) _ (hIn1L LegOff.active (by decide))]; exact hActL)
    ((readPubkey_eq_of_memEqRange ((legPtrAt_spanValid hfL hIdxL).off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      (hLpL_M (by decide) (by decide))).trans hMktL)
    (Or.inl rfl)
    (by change sM.mem _ = _ ∨ sM.mem _ = _; rw [hLpL_M (by decide) (by decide) _ (hIn1L LegOff.side (by decide))]; exact hPreSideL)
    (by rw [readU64_eq_of_memEqRange ((legPtrAt_spanValid hfL hIdxL).off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
              (hLpL_M (by decide) (by decide))]; exact hAddLPos)
    (fun m => hLegL_M.2.2 m (hCohL m)) hCrL
  obtain ⟨hMem12, hSt12, hMkt64_12, hSumLL_12, hSumLS_12, hCnt12, hOth12, hCohL_12⟩ := hCrL_delta
  have hSp12 : StackRoom s12 40 := hSt12.room_after (need := 40) hSpM
  have hS_pres_12 : ∀ x, inSpan fSData PflOff.size x → s12.mem x = sM.mem x := fun x hx =>
    hMem12 x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfS.1 hx.1; omega)
      fun hlr => legRawFootprint_not_other_pfl hm hfL hIdxL hMFS hLS hlr hx
  have hLegsS_12 := svmLeg_eq_of_memEqInSpan hfS hS_pres_12
  have hLpS_12 : ∀ {o w : UInt64}, o.toNat + w.toNat ≤ 104 → 0 < w.toNat →
      ∀ x, inSpan (Program.legPtrAt fSData slotS + o) w x → s12.mem x = s.mem x := fun {o w} ho hw x hx =>
    (hS_pres_12 x (legPtrAt_inSpan_pfl hfS hIdxS ((legPtrAt_spanValid hfS hIdxS).inSpan_sub ho hx))).trans (hLpS_M ho hw x hx)
  have hCrS_delta := creditLegRaw_svm_side_delta (mktK := mktK) hm hfS hIdxS hMFS hSp12
    (by change s12.mem _ ≠ 0; rw [hLpS_12 (by decide) (by decide) _ (hIn1S LegOff.active (by decide))]; exact hActS)
    ((readPubkey_eq_of_memEqRange ((legPtrAt_spanValid hfS hIdxS).off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      (hLpS_12 (by decide) (by decide))).trans hMktS)
    (Or.inr rfl)
    (by change s12.mem _ = _ ∨ s12.mem _ = _; rw [hLpS_12 (by decide) (by decide) _ (hIn1S LegOff.side (by decide))]; exact hPreSideS)
    (by rw [readU64_eq_of_memEqRange ((legPtrAt_spanValid hfS hIdxS).off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
              (hLpS_12 (by decide) (by decide))]; exact hAddSPos)
    (fun m => hLegsS_12.2.2 m (hLegS_M.2.2 m (hCohS m))) hCrS
  obtain ⟨hMem13, hSt13, hMkt64_13, hSumSS_13, hSumSL_13, hCnt13, hOth13, hCohS_13⟩ := hCrS_delta
  have hL_pres_13 : ∀ x, inSpan fLData PflOff.size x → s13.mem x = s12.mem x := fun x hx =>
    hMem13 x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfL.1 hx.1; omega)
      fun hlr => legRawFootprint_not_other_pfl hm hfS hIdxS hMFL (spansDisjoint_symm hLS) hlr hx
  have hLegsL_13 := svmLeg_eq_of_memEqInSpan hfL hL_pres_13
  have hMemOut : memEqOutside s13.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx => by
    have h1 := hMem13 x fun hm2 => hm2.elim (fun hlt => hx (Or.inl hlt))
      (fun hr => hx (Or.inr (legRawFootprint_sub_tradeCoreFootprint hfS hIdxS (fun _ h => Or.inr h) hr)))
    have h2 := hMem12 x fun hm2 => hm2.elim (fun hlt => hx (Or.inl hlt))
      (fun hr => hx (Or.inr (legRawFootprint_sub_tradeCoreFootprint hfL hIdxL (fun _ h => Or.inl h) hr)))
    exact h1.trans (h2.trans (hM_m x hx))
  have hStFinal : StackStep s s13 80 := by
    have hSt013 := hSt12.trans hSt13
    unfold StackStep at hSt013 ⊢; rw [hSpEqM] at hSt013; exact hSt013
  have hRL_fin : (s13.readU64 (mData + MktOff.rawBasisLong)).toNat = (s.readU64 (mData + MktOff.rawBasisLong)).toNat + rawAddL.toNat := by
    rw [hMkt64_13 _ (by decide) (by decide), hMkt64_12 _ (by decide) (by decide), hRL_M, hRL_eq]
  have hRS_fin : (s13.readU64 (mData + MktOff.rawBasisShort)).toNat = (s.readU64 (mData + MktOff.rawBasisShort)).toNat + rawAddS.toNat := by
    rw [hMkt64_13 _ (by decide) (by decide), hMkt64_12 _ (by decide) (by decide), hRS_M, hRS_eq]
  have hOiLLe' : (s13.readU64 (mData + MktOff.oiLong)).toNat ≤ (s13.readU64 (mData + MktOff.rawBasisLong)).toNat := by
    rw [hMkt64_13 _ (by decide) (by decide), hMkt64_12 _ (by decide) (by decide), hMkt64_13 _ (by decide) (by decide), hMkt64_12 _ (by decide) (by decide)]; exact hOiL_M
  have hOiSLe' : (s13.readU64 (mData + MktOff.oiShort)).toNat ≤ (s13.readU64 (mData + MktOff.rawBasisShort)).toNat := by
    rw [hMkt64_13 _ (by decide) (by decide), hMkt64_12 _ (by decide) (by decide), hMkt64_13 _ (by decide) (by decide), hMkt64_12 _ (by decide) (by decide)]; exact hOiS_M
  refine ⟨hMemOut, hStFinal, ?_, ?_, ?_, hOiLLe', hOiSLe', ?_, fun _ m => hLegsL_13.2.2 m (hCohL_12 m), fun _ m => hCohS_13 m,
    by rw [hMkt64_13 _ (by decide) (by decide), hMkt64_12 _ (by decide) (by decide), hMid_M]⟩
  · have hL1 := hLegsL_13.1 mktK SIDE_LONG; have hS2 := hLegsS_12.1 mktK SIDE_LONG
    have hL3 := hLegL_M.1 mktK SIDE_LONG; have hS3 := hLegS_M.1 mktK SIDE_LONG
    simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hSumSL_13
    simp only [beq_self_eq_true, ↓reduceIte] at hSumLS_12
    rw [hRL_fin, hL1, hSumSL_13, hSumLL_12, hS2, hL3, hS3]; omega
  · have hL1 := hLegsL_13.1 mktK SIDE_SHORT; have hS2 := hLegsS_12.1 mktK SIDE_SHORT
    have hL3 := hLegL_M.1 mktK SIDE_SHORT; have hS3 := hLegS_M.1 mktK SIDE_SHORT
    simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hSumSL_13
    simp only [beq_self_eq_true, ↓reduceIte] at hSumLS_12
    rw [hRS_fin, hL1, hSumSS_13, hSumLS_12, hS2, hL3, hS3]; omega
  · have hCL1 := hLegsL_13.2.1 mktK; have hCS2 := hLegsS_12.2.1 mktK
    have hCL3 := hLegL_M.2.1 mktK; have hCS3 := hLegS_M.2.1 mktK
    rw [hAct_M] at hCnt12; omega
  · intro m' hm'
    refine ⟨fun sd => ⟨((hLegsL_13.1 m' sd).trans ((hOth12 m' hm').1 sd)).trans (hLegL_M.1 m' sd),
                       (((hOth13 m' hm').1 sd).trans (hLegsS_12.1 m' sd)).trans (hLegS_M.1 m' sd)⟩,
            ((hLegsL_13.2.1 m').trans (hOth12 m' hm').2).trans (hLegL_M.2.1 m'),
            (((hOth13 m' hm').2).trans (hLegsS_12.2.1 m')).trans (hLegS_M.2.1 m')⟩

private theorem spread_preserves_legs_and_mkt
    {mData fLData fSData fA fB qty execPrice : Ptr} {clampSpread : Bool} {s s' : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSwap : (fA = fLData ∧ fB = fSData) ∨ (fA = fSData ∧ fB = fLData))
    (hSp : StackRoom s 16)
    (hok : Program.applyExecSpread mData fA fB qty execPrice clampSpread s = .ok () s') :
    (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧
    (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) := by
  have hfA : PflPtrValid fA := by rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hfL; exact hfS
  have hfB : PflPtrValid fB := by rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hfS; exact hfL
  have hAB : spansDisjoint fA PflOff.size fB PflOff.size := by
    rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hLS; exact spansDisjoint_symm hLS
  have ⟨hM, _, _⟩ := kernel_applyExecSpread_spec mData fA fB qty execPrice clampSpread s s' hfA hfB hAB hSp hok
  have hSubF : ∀ {fX} (hfX : PflPtrValid fX) (_hRel : fX = fLData ∨ fX = fSData) {x},
      inSpan (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ ApplySpreadFootprint fA fB x := fun {fX} hfX hRel {x} hx ha => by
    have hLegSub : inSpan fX PflOff.size x := hfX.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx
    have hDisjH : spansDisjoint (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) fX PflOff.headerSize := by
      have hL := hfX.off_noWrap (off := PflOff.headerSize) (w := 832) (by decide) (by decide)
      have hSz : (PflOff.size - PflOff.headerSize).toNat = 832 := rfl
      have hHdrN : PflOff.headerSize.toNat = 144 := rfl
      unfold spansDisjoint; rw [hL.1]; right; omega
    have hHdrSub : ∀ {fY} (hfY : PflPtrValid fY) {y}, inSpan (fY + PflOff.capital) 8 y → inSpan fY PflOff.size y := fun {fY} hfY {y} hy =>
      hfY.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hy
    have hCapHdr : ∀ {fY} (hfY : PflPtrValid fY) {y}, inSpan (fY + PflOff.capital) 8 y → inSpan fY PflOff.headerSize y := fun {fY} hfY {y} hy =>
      SpanValid.inSpan_sub ⟨hfY.1, by have := hfY.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩ (off := PflOff.capital) (w := 8) (by decide) hy
    rcases hRel with rfl | rfl <;> rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with h1 | h2
    · exact not_inSpan_of_spansDisjoint hDisjH (hCapHdr hfL h1) hx
    · exact not_inSpan_of_spansDisjoint hLS (hHdrSub hfS h2) hLegSub
    · exact not_inSpan_of_spansDisjoint hLS (hHdrSub hfS h1) hLegSub
    · exact not_inSpan_of_spansDisjoint hDisjH (hCapHdr hfL h2) hx
    · exact not_inSpan_of_spansDisjoint hLS hLegSub (hHdrSub hfL h1)
    · exact not_inSpan_of_spansDisjoint hDisjH (hCapHdr hfS h2) hx
    · exact not_inSpan_of_spansDisjoint hDisjH (hCapHdr hfS h1) hx
    · exact not_inSpan_of_spansDisjoint hLS hLegSub (hHdrSub hfL h2)
  refine ⟨fun x hx => hM x (fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfL.1 (hfL.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx).1; omega)
    (hSubF hfL (Or.inl rfl) hx)),
    fun x hx => hM x (fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfS.1 (hfS.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx).1; omega)
    (hSubF hfS (Or.inr rfl) hx)),
    fun o ho => hm.memEqOutside_readU64 ho hM fun x hx ha => by
      rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with h | h
      · exact not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h) (hm.inSpan_sub (off := o) (w := 8) ho hx)
      · exact not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h) (hm.inSpan_sub (off := o) (w := 8) ho hx)
      · exact not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h) (hm.inSpan_sub (off := o) (w := 8) ho hx)
      · exact not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) h) (hm.inSpan_sub (off := o) (w := 8) ho hx)⟩

private theorem feeBlock_side_delta_and_pres (mktK : Pubkey)
    {dData mData fLData fSData fee : Ptr} {applyToBoth : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
           (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hok : (if fee > 0 then
              if applyToBoth then do
                let cL ← loadU64 fLData PflOff.capital
                let cS ← loadU64 fSData PflOff.capital
                SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
                storeU64 fLData PflOff.capital (cL - fee)
                storeU64 fSData PflOff.capital (cS - fee)
                let __do_lift ← checkedAdd64 fee fee
                Program.creditTradeFee dData mData __do_lift
              else do
                let cBuy ← loadU64 fSData PflOff.capital
                SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cBuy - fee)
                Program.creditTradeFee dData mData fee
            else pure ()) s = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 0 s s' ∧
    (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧
    (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s'.mem x = s.mem x) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o)) := by
  have hCapDisjLegs : ∀ {fX} (hfX : PflPtrValid fX) {x},
      inSpan (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → ¬ inSpan (fX + PflOff.capital) 8 x := fun {fX} hfX {x} hx hc => by
    have hL := hfX.off_noWrap (off := PflOff.headerSize) (w := 832) (by decide) (by decide)
    have hSz : (PflOff.size - PflOff.headerSize).toNat = 832 := rfl
    have hHdrN : PflOff.headerSize.toNat = 144 := rfl
    have hD : spansDisjoint (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) fX PflOff.headerSize := by
      unfold spansDisjoint; rw [hL.1]; right; omega
    have hCapH : inSpan fX PflOff.headerSize x :=
      SpanValid.inSpan_sub ⟨hfX.1, by have := hfX.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩ (off := PflOff.capital) (w := 8) (by decide) hc
    exact not_inSpan_of_spansDisjoint hD hCapH hx
  have hCredPres : ∀ {totalFee : Ptr} {sa sb : SvmState},
      Program.creditTradeFee dData mData totalFee sa = .ok () sb →
      (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → sb.mem x = sa.mem x) ∧
      (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → sb.mem x = sa.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
        sb.readU64 (mData + o) = sa.readU64 (mData + o)) := fun {totalFee sa sb} hC => by
    have ⟨hMC, _, _⟩ := kernel_creditTradeFee_spec dData mData totalFee sa sb hd hm hDM hC
    have hP : ∀ {fX} (hfX : PflPtrValid fX), spansDisjoint dData DexOff.size fX PflOff.size →
        spansDisjoint mData MktOff.size fX PflOff.size →
        ∀ x, inSpan (fX + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → sb.mem x = sa.mem x := fun hfX hDF hMF x hx =>
      hMC x fun hc => by
        have hxF := hfX.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx
        rcases hc with h | h | h
        · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (off := DexOff.totalCapital) (w := 8) (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (off := DexOff.totalRewards) (w := 8) (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (off := MktOff.rewardAccrued) (w := 8) (by decide) h)
    refine ⟨hP hfL hDFL hMFL, hP hfS hDFS hMFS, fun o ho hdj => hm.memEqOutside_readU64 ho (memEqOutside_weaken hMC fun _ h => Or.inr h)
      fun x hx hc => by
        rcases hc with h | h | h
        · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (off := o) (w := 8) ho hx) (hd.inSpan_sub (off := DexOff.totalCapital) (w := 8) (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (off := o) (w := 8) ho hx) (hd.inSpan_sub (off := DexOff.totalRewards) (w := 8) (by decide) h)
        · exact spanValid_field_disj hm ho (by decide) hdj hx h⟩
  rcases ite_sol_cases hok with hFeePos | hFeeZero
  · cases applyToBoth
    · simp only [Bool.false_eq_true, ↓reduceIte] at hFeePos
      have hFeePos := bind_loadU64_ok hFeePos; have ⟨_, hFeePos⟩ := bind_require_ok hFeePos
      rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, s1, hW, hCred⟩; rw [storeU64_ok_iff] at hW; subst s1
      have hD1 := tradeCoreSideDelta_of_pflCapWrite (dData := dData) mktK hfL hfS hm hMFL hMFS hLS
        (newCap := s.readU64 (fSData + PflOff.capital) - fee) (Or.inr rfl) hOi
      have hD2 := tradeCoreSideDelta_of_creditTradeFee mktK hd hm hfL hfS hDM hDFL hDFS hMFL hMFS ⟨hD1.oiLLeR', hD1.oiSLeR'⟩ hCred
      have ⟨hPL, hPS, hPM⟩ := hCredPres hCred
      have hNW := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
      have hCapM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          (s.writeU64 (fSData + PflOff.capital) (s.readU64 (fSData + PflOff.capital) - fee)).readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
        readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
          mem_writeU64_outside_span s _ x _ hNW fun hin => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hin) (hm.inSpan_sub (off := o) (w := 8) ho hx)
      refine ⟨(hD1.trans hD2).mono (by omega),
        fun x hx => (hPL x hx).trans (mem_writeU64_outside_span s _ x _ hNW fun hin =>
          not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hin) (hfL.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx)),
        fun x hx => (hPS x hx).trans (mem_writeU64_outside_span s _ x _ hNW (hCapDisjLegs hfS hx)),
        fun o ho hdj => (hPM o ho hdj).trans (hCapM o ho)⟩
    · simp only [↓reduceIte] at hFeePos
      have hFeePos := bind_loadU64_ok hFeePos; have hFeePos := bind_loadU64_ok hFeePos
      have ⟨_, hFeePos⟩ := bind_require_ok hFeePos
      rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, s1, hW1, hFeePos⟩; rw [storeU64_ok_iff] at hW1; subst s1
      rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, s2, hW2, hFeePos⟩; rw [storeU64_ok_iff] at hW2; subst s2
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFeePos with ⟨totFee, _, hCred⟩
      have hD1 := tradeCoreSideDelta_of_pflCapWrite (dData := dData) (newCap := s.readU64 (fLData + PflOff.capital) - fee) mktK hfL hfS hm hMFL hMFS hLS (Or.inl rfl) hOi
      have hD2 := tradeCoreSideDelta_of_pflCapWrite (dData := dData) (newCap := s.readU64 (fSData + PflOff.capital) - fee) mktK hfL hfS hm hMFL hMFS hLS (Or.inr rfl) ⟨hD1.oiLLeR', hD1.oiSLeR'⟩
      have hD3 := tradeCoreSideDelta_of_creditTradeFee mktK hd hm hfL hfS hDM hDFL hDFS hMFL hMFS ⟨hD2.oiLLeR', hD2.oiSLeR'⟩ hCred
      have ⟨hPL, hPS, hPM⟩ := hCredPres hCred
      have hNWL := (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
      have hNWS := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
      have hCapM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ((s.writeU64 (fLData + PflOff.capital) (s.readU64 (fLData + PflOff.capital) - fee)).writeU64
            (fSData + PflOff.capital) (s.readU64 (fSData + PflOff.capital) - fee)).readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
        readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
          (mem_writeU64_outside_span _ _ x _ hNWS fun hin => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hin) (hm.inSpan_sub (off := o) (w := 8) ho hx)).trans
          (mem_writeU64_outside_span s _ x _ hNWL fun hin => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hin) (hm.inSpan_sub (off := o) (w := 8) ho hx))
      refine ⟨((hD1.trans hD2).trans hD3).mono (by omega),
        fun x hx => (hPL x hx).trans ((mem_writeU64_outside_span _ _ x _ hNWS fun hin =>
          not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hin) (hfL.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx)).trans
          (mem_writeU64_outside_span s _ x _ hNWL (hCapDisjLegs hfL hx))),
        fun x hx => (hPS x hx).trans ((mem_writeU64_outside_span _ _ x _ hNWS (hCapDisjLegs hfS hx)).trans
          (mem_writeU64_outside_span s _ x _ hNWL fun hin =>
            not_inSpan_of_spansDisjoint hLS (hfS.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hx) (hfL.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hin))),
        fun o ho hdj => (hPM o ho hdj).trans (hCapM o ho)⟩
  · rw [pure_ok_iff] at hFeeZero; rcases hFeeZero with ⟨_, hs'⟩; subst s'
    exact ⟨TradeCoreSideDelta.refl mktK dData mData fLData fSData 0 s hOi, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem debit_mid_credit_side_delta (mktK : Pubkey)
    {dData mData fLData fSData slotSell slotBuy rawXfer curSlot : Ptr} {targetSide : UInt8}
    {nMid : Nat} {s5 s6 s9 s10 : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxSell : slotSell.toNat < 8) (hIdxBuy : slotBuy.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp5 : StackRoom s5 528) (hSp9 : StackRoom s9 456)
    (hTgt : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hActSell : s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0)
    (hMktSell : readPubkey s5 (Program.legPtrAt fLData slotSell + LegOff.market) = mktK)
    (hSideSell : s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide)
    (hRawSell : rawXfer.toNat ≤ (s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat)
    (hActBuy : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0)
    (hMktBuy : readPubkey s5 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK)
    (hPreSideBuy : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨
        s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide)
    (hRawXferPos : 0 < rawXfer.toNat)
    (_hOi5 : (s5.readU64 (mData + MktOff.oiLong)).toNat ≤ (s5.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
             (s5.readU64 (mData + MktOff.oiShort)).toNat ≤ (s5.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL5 : ∀ m, SvmPflMktCoherent m fLData s5) (hCohS5 : ∀ m, SvmPflMktCoherent m fSData s5)
    (hDeb : Program.debitLegRaw mData fLData slotSell rawXfer curSlot s5 = .ok () s6)
    (hMid : TradeCoreSideDelta mktK dData mData fLData fSData nMid s6 s9)
    (hMidRL : s9.readU64 (mData + MktOff.rawBasisLong) = s6.readU64 (mData + MktOff.rawBasisLong))
    (hMidRS : s9.readU64 (mData + MktOff.rawBasisShort) = s6.readU64 (mData + MktOff.rawBasisShort))
    (hMidS : ∀ x, inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride x → s9.mem x = s6.mem x)
    (hCr : Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot s9 = .ok () s10) :
    TradeCoreSideDelta mktK dData mData fLData fSData (40 + nMid + 40) s5 s10 := by
  have hDebDelta := debitLegRaw_svm_side_delta (mktK := mktK) hm hfL hIdxSell hMFL (hSp5.mono (by omega))
    hActSell hMktSell hTgt hSideSell hRawSell hCohL5 hDeb
  obtain ⟨hDebMem, hSt56, hDebMkt, hDebSumTgt, hDebSumOpp, hDebCnt, hDebOth, hDebCohL⟩ := hDebDelta
  have hS6_S : ∀ x, inSpan fSData PflOff.size x → s6.mem x = s5.mem x := fun x hx =>
    hDebMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfS.1 hx.1; omega)
      fun hlr => legRawFootprint_not_other_pfl hm hfL hIdxSell hMFS hLS hlr hx
  have hLegsS_56 := svmLeg_eq_of_memEqInSpan hfS hS6_S
  have hLpS_95 : ∀ x, inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride x → s9.mem x = s5.mem x := fun x hx =>
    (hMidS x hx).trans (hS6_S x (legPtrAt_inSpan_pfl hfS hIdxBuy hx))
  have hLpS := legPtrAt_spanValid hfS hIdxBuy
  have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
  have hLp2 : (Program.legPtrAt fSData slotBuy).toNat + 104 < 2 ^ 64 := by have := hLpS.2; rw [cStr] at this; exact this
  have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride (Program.legPtrAt fSData slotBuy + o) := fun o ho =>
    hLpS.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hCrDelta := creditLegRaw_svm_side_delta (mktK := mktK) hm hfS hIdxBuy hMFS (hSp9.mono (by omega))
    (by change s9.mem _ ≠ 0; rw [hLpS_95 _ (hIn1 LegOff.active (by decide))]; exact hActBuy)
    ((readPubkey_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hLpS_95 x (hLpS.inSpan_sub (w := 32) (by decide) hx)).trans hMktBuy)
    hTgt
    (by change s9.mem _ = _ ∨ s9.mem _ = _; rw [hLpS_95 _ (hIn1 LegOff.side (by decide))]; exact hPreSideBuy)
    (by omega) (hMid.cohS (fun m => hLegsS_56.2.2 m (hCohS5 m))) hCr
  obtain ⟨hCrMem, hSt910, hCrMkt, hCrSumTgt, hCrSumOpp, hCrCnt, hCrOth, hCrCohS⟩ := hCrDelta
  have hS10_L : ∀ x, inSpan fLData PflOff.size x → s10.mem x = s9.mem x := fun x hx =>
    hCrMem x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hfL.1 hx.1; omega)
      fun hlr => legRawFootprint_not_other_pfl hm hfS hIdxBuy hMFL (spansDisjoint_symm hLS) hlr hx
  have hLegsL_910 := svmLeg_eq_of_memEqInSpan hfL hS10_L
  have hMemOut : memEqOutside s10.mem s5.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx => by
    have h1 := hCrMem x fun hm2 => hm2.elim (fun hlt => hx (Or.inl hlt))
      (fun hr => hx (Or.inr (legRawFootprint_sub_tradeCoreFootprint hfS hIdxBuy (fun _ h => Or.inr h) hr)))
    have h2 := hMid.memOut x hx
    have h3 := hDebMem x fun hm2 => hm2.elim (fun hlt => hx (Or.inl hlt))
      (fun hr => hx (Or.inr (legRawFootprint_sub_tradeCoreFootprint hfL hIdxSell (fun _ h => Or.inl h) hr)))
    exact h1.trans (h2.trans h3)
  have hRL910 := hCrMkt MktOff.rawBasisLong (by decide) (by decide)
  have hRS910 := hCrMkt MktOff.rawBasisShort (by decide) (by decide)
  have hRL56 := hDebMkt MktOff.rawBasisLong (by decide) (by decide)
  have hRS56 := hDebMkt MktOff.rawBasisShort (by decide) (by decide)
  have hMidSumL := hMid.sumL; have hMidSumS := hMid.sumS; have hMidCnt := hMid.cnt
  have hSumL : (s10.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fLData s5 + svmPflSum mktK SIDE_LONG fSData s5 =
      (s5.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fLData s10 + svmPflSum mktK SIDE_LONG fSData s10 := by
    have hSL1 := hLegsL_910.1 mktK SIDE_LONG; have hSS2 := hLegsS_56.1 mktK SIDE_LONG
    rcases hTgt with rfl | rfl
    · rw [hRL910, hMidRL, ← hRL56]; rw [hMidRL] at hMidSumL; omega
    · simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hDebSumOpp hCrSumOpp
      rw [hRL910, hMidRL, ← hRL56]; rw [hMidRL] at hMidSumL; omega
  have hSumS : (s10.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fLData s5 + svmPflSum mktK SIDE_SHORT fSData s5 =
      (s5.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fLData s10 + svmPflSum mktK SIDE_SHORT fSData s10 := by
    have hSL1 := hLegsL_910.1 mktK SIDE_SHORT; have hSS2 := hLegsS_56.1 mktK SIDE_SHORT
    rcases hTgt with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hDebSumOpp hCrSumOpp
      rw [hRS910, hMidRS, ← hRS56]; rw [hMidRS] at hMidSumS; omega
    · rw [hRS910, hMidRS, ← hRS56]; rw [hMidRS] at hMidSumS; omega
  refine ⟨hMemOut, (hSt56.trans hMid.st).trans hSt910, hSumL, hSumS,
    by have hCL1 := hLegsL_910.2.1 mktK; have hCS2 := hLegsS_56.2.1 mktK; omega,
    by rw [hCrMkt _ (by decide) (by decide), hCrMkt _ (by decide) (by decide)]; exact hMid.oiLLeR',
    by rw [hCrMkt _ (by decide) (by decide), hCrMkt _ (by decide) (by decide)]; exact hMid.oiSLeR',
    fun m' hm' => ⟨fun sd => ⟨((hLegsL_910.1 m' sd).trans ((hMid.othMkt m' hm').1 sd).1).trans ((hDebOth m' hm').1 sd),
                               ((hCrOth m' hm').1 sd).trans (((hMid.othMkt m' hm').1 sd).2.trans (hLegsS_56.1 m' sd))⟩,
                   ((hLegsL_910.2.1 m').trans (hMid.othMkt m' hm').2.1).trans (hDebOth m' hm').2,
                   ((hCrOth m' hm').2).trans ((hMid.othMkt m' hm').2.2.trans (hLegsS_56.2.1 m'))⟩,
    fun _ m => hLegsL_910.2.2 m (hMid.cohL hDebCohL m),
    fun _ m => hCrCohS m,
    (hCrMkt _ (by decide) (by decide)).trans (hMid.midEq.trans (hDebMkt _ (by decide) (by decide)))⟩

private theorem tradeCore_mode23_side_delta (mktK : Pubkey)
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : Ptr} {mode : UInt8} {sClk s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hmNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (_hDisjMKL : spansDisjoint fLData PflOff.size mktKeyPtr 32)
    (hDisjMKS : spansDisjoint fSData PflOff.size mktKeyPtr 32)
    (hMktK : readPubkey sClk mktKeyPtr = mktK)
    (hPreOi : (sClk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
              (sClk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData sClk) (hCohS : ∀ m, SvmPflMktCoherent m fSData sClk)
    (hSpClk : StackRoom sClk 664)
    (hMode : mode = 2 ∨ mode = 3)
    (hMode23 : (do
        let oiSide ← loadU64 mData (if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)
        let rMktSide ← loadU64 mData (if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
        SolanaM.require (decide (oiSide > 0) && decide (qty ≤ oiSide)) PErr.invalidParams
        let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
        SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
        Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
        let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
        SolanaM.require (__do_lift == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
        let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
        let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
        SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
        let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
        let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
        let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
        let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell qty
        let rSell' := rSell - rawXfer
        if rSell' > 0 then do
          let adlSide ← loadU64 mData (if (mode == 2) = true then MktOff.adlLong else MktOff.adlShort)
          let __do_lift ← Math.mulDiv64 rSell' adlSide ADL_ONE
          SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
        else pure ()
        Program.debitLegRaw mData fLData slotSell rawXfer curSlot
        if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
        else Program.applyExecSpread mData fLData fSData qty execPrice
        let markP ← loadU64 mData MktOff.markPrice
        let __do_lift ← loadU64 mData MktOff.tradeFeeBps
        let fee ← Program.computeMarginReq qty markP __do_lift
        if fee > 0 then do
          let cBuy ← loadU64 fSData PflOff.capital
          SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
          storeU64 fSData PflOff.capital (cBuy - fee)
          Program.creditTradeFee dData mData fee
        else pure ()
        Program.creditLegRaw mData fSData slotBuy (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if (execPrice != 0 && execPrice != markP) = true then
          if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
            Program.requirePortfolioIm fLData freshCtx curSlot
          else pure ()
        else pure ()
        Program.freeLegIfEmpty fLData slotSell) sClk = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 664 sClk s' := by
  let targetSide := if (mode == 2) = true then SIDE_LONG else SIDE_SHORT
  have hTgt : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT := by
    dsimp only [targetSide]; rcases hMode with rfl | rfl <;> simp
  let mid := sClk.readU64 (mData + MktOff.marketId)
  have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
  have ⟨_, hMode23⟩ := bind_require_ok hMode23
  rcases bind_pureM_ok (findLegLoop_pure fLData mid 0) hMode23 with ⟨slotSell, hFindSell, hMode23⟩
  have ⟨hSlLt, hMode23⟩ := bind_require_ok hMode23
  have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlLt)
  have hFindProps := findLegLoop_found fLData mid 0 slotSell sClk sClk hFindSell (of_decide_eq_true hSlLt)
  have hActSell0 : sClk.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := hFindProps.2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode23 with ⟨_, hReqMktSell, hMode23⟩
  have hMktSell0 : readPubkey sClk (Program.legPtrAt fLData slotSell + LegOff.market) = mktK :=
    ((requireKeyEq_ok_iff ..).mp hReqMktSell).1.symm.trans hMktK
  have hMode23 := bind_loadU8_ok hMode23; have ⟨hReqSideSell, hMode23⟩ := bind_require_ok hMode23
  have hSideSell0 : sClk.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := beq_iff_eq.mp hReqSideSell
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨slotBuy, s1, hAlloc, hMode23⟩
  have ⟨hIdxBuy, hMktBuy1, hActBuy1, hD01⟩ := (tradeCoreSideDelta_of_findOrAllocL (dData := dData) mktK hm hfS hfL hmNW
    hDisjMKS hMFS (spansDisjoint_symm hLS) hPreOi hAlloc)
  have hD01' := hD01.symm_pfl
  have hPresSell : ∀ {n} {sa sb : SvmState}, TradeCoreSideDelta mktK dData mData fLData fSData n sa sb →
      (∀ x, inSpan (Program.legPtrAt fLData slotSell) PflOff.legStride x → sb.mem x = sa.mem x) →
      sa.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 →
      readPubkey sa (Program.legPtrAt fLData slotSell + LegOff.market) = mktK →
      sa.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide →
      sb.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 ∧
      readPubkey sb (Program.legPtrAt fLData slotSell + LegOff.market) = mktK ∧
      sb.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := fun {_ sa sb} _ hEq hA hM hS => by
    have hLp := legPtrAt_spanValid hfL hIdxSell
    have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
    have hLp2 : (Program.legPtrAt fLData slotSell).toNat + 104 < 2 ^ 64 := by have := hLp.2; rw [cStr] at this; exact this
    have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fLData slotSell) PflOff.legStride (Program.legPtrAt fLData slotSell + o) := fun o ho =>
      hLp.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
    exact ⟨by change sb.mem _ ≠ 0; rw [hEq _ (hIn1 LegOff.active (by decide))]; exact hA,
           (readPubkey_eq_of_memEqRange (hLp.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
             fun x hx => hEq x (hLp.inSpan_sub (w := 32) (by decide) hx)).trans hM,
           by change sb.mem _ = _; rw [hEq _ (hIn1 LegOff.side (by decide))]; exact hS⟩
  have hS1_fL : ∀ x, inSpan fLData PflOff.size x → s1.mem x = sClk.mem x := fun x hx =>
    (findOrAllocLegSlot_spec fSData mktKeyPtr _ slotBuy sClk s1 hfS hAlloc).2.2 x fun hin =>
      not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxBuy hin) hx
  have hMktBuy1' : readPubkey s1 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK :=
    hMktBuy1.trans hMktK
  have ⟨hActSell1, hMktSell1, hSideSell1⟩ := hPresSell hD01' (fun x hx => hS1_fL x (legPtrAt_inSpan_pfl hfL hIdxSell hx))
    hActSell0 hMktSell0 hSideSell0
  have hMode23 := bind_loadU8_ok hMode23; have ⟨hReqSideBuy, hMode23⟩ := bind_require_ok hMode23
  have hPreSideBuy1 : s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨
      s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := by
    rcases hMode with rfl | rfl <;>
      (dsimp only [targetSide] at *; simp only [Bool.or_eq_true, beq_iff_eq] at hReqSideBuy; exact hReqSideBuy)
  have hSp1 : StackRoom s1 664 := hD01'.st.room_after (need := 664) hSpClk
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sfL, s2, hSetL, hMode23⟩
  have hD12 := tradeCoreSideDelta_of_settleL (fSData := fSData) mktK hd hm hfL hfS hIdxSell
    hDM hDFL hDFS hMFL hMFS hLS (hSp1.mono (by omega)) ⟨hD01'.oiLLeR', hD01'.oiSLeR'⟩ hSetL
  have hS2_fL_slot := settleAndRefreshLeg_preserves_slot_fields hd hm hfL hIdxSell hDM hDFL hMFL (hSp1.mono (by omega)) hSetL
  have hActSell2 : s2.readU8 (Program.legPtrAt fLData slotSell + LegOff.active) ≠ 0 := by rw [hS2_fL_slot.1]; exact hActSell1
  have hSideSell2 : s2.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := by rw [hS2_fL_slot.2.1]; exact hSideSell1
  have hMktSell2 : readPubkey s2 (Program.legPtrAt fLData slotSell + LegOff.market) = mktK := hS2_fL_slot.2.2.1.trans hMktSell1
  have hS2_fS := (settleAndRefreshLeg_preserves_svm_side hd hm hfL hIdxSell hDM hDFL hMFL (hSp1.mono (by omega)) hSetL).2.2.2.2.2.2.1
    fSData hfS hLS hDFS hMFS
  have hS2_fS_slot : ∀ x, inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride x → s2.mem x = s1.mem x := fun x hx =>
    hS2_fS x (legPtrAt_inSpan_pfl hfS hIdxBuy hx)
  have ⟨hActBuy2, hMktBuy2, hPreSideBuy2⟩ :
      s2.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 ∧
      readPubkey s2 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK ∧
      (s2.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨
       s2.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide) := by
    have hLp := legPtrAt_spanValid hfS hIdxBuy
    have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
    have hLp2 : (Program.legPtrAt fSData slotBuy).toNat + 104 < 2 ^ 64 := by have := hLp.2; rw [cStr] at this; exact this
    have hIn1 : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride (Program.legPtrAt fSData slotBuy + o) := fun o ho =>
      hLp.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
    exact ⟨by change s2.mem _ ≠ 0; rw [hS2_fS_slot _ (hIn1 LegOff.active (by decide))]; exact hActBuy1,
           (readPubkey_eq_of_memEqRange (hLp.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
             fun x hx => hS2_fS_slot x (hLp.inSpan_sub (w := 32) (by decide) hx)).trans hMktBuy1',
           by have hEqS : s2.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) :=
                hS2_fS_slot _ (hIn1 LegOff.side (by decide))
              rw [hEqS]; exact hPreSideBuy1⟩
  have hSp2 : StackRoom s2 608 := hD12.st.room_after (need := 608) hSp1
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sfS, s3, hSetS, hMode23⟩
  have hD23 := (tradeCoreSideDelta_of_settleL (fSData := fLData) mktK hd hm hfS hfL hIdxBuy
    hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp2.mono (by omega)) ⟨hD12.oiLLeR', hD12.oiSLeR'⟩ hSetS).symm_pfl
  have hS3_fS_slot := settleAndRefreshLeg_preserves_slot_fields hd hm hfS hIdxBuy hDM hDFS hMFS (hSp2.mono (by omega)) hSetS
  have hActBuy3 : s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by rw [hS3_fS_slot.1]; exact hActBuy2
  have hPreSideBuy3 : s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨
      s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := by
    rw [hS3_fS_slot.2.1]; exact hPreSideBuy2
  have hMktBuy3 : readPubkey s3 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK := hS3_fS_slot.2.2.1.trans hMktBuy2
  have hS3_fL := (settleAndRefreshLeg_preserves_svm_side hd hm hfS hIdxBuy hDM hDFS hMFS (hSp2.mono (by omega)) hSetS).2.2.2.2.2.2.1
    fLData hfL (spansDisjoint_symm hLS) hDFL hMFL
  have ⟨hActSell3, hMktSell3, hSideSell3⟩ := hPresSell hD23 (fun x hx => hS3_fL x (legPtrAt_inSpan_pfl hfL hIdxSell hx))
    hActSell2 hMktSell2 hSideSell2
  have hSp3 : StackRoom s3 552 := hD23.st.room_after (need := 552) hSp2
  have hMode23 := bind_loadU64_ok hMode23
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s4, hSC, hMode23⟩
  have ⟨hA34, hSt34, _, _, _, hRawXferPos, hRawXferLe, _, _, _⟩ :=
    kernel_sideCapAndRedU64_spec _ _ _ qty rawXfer s3 s4 (hSp3.mono (by omega)) hSC
  have hSp4 : StackRoom s4 536 := hSt34.room_after (need := 536) hSp3
  have hOptRem : ∃ s5, AccMemUnchanged s4 s5 ∧ StackStep s4 s5 8 ∧
      (do Program.debitLegRaw mData fLData slotSell rawXfer curSlot
          if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
          else Program.applyExecSpread mData fLData fSData qty execPrice
          let markP ← loadU64 mData MktOff.markPrice
          let __do_lift ← loadU64 mData MktOff.tradeFeeBps
          let fee ← Program.computeMarginReq qty markP __do_lift
          if fee > 0 then do
            let cBuy ← loadU64 fSData PflOff.capital
            SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee)
            Program.creditTradeFee dData mData fee
          else pure ()
          Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          if (execPrice != 0 && execPrice != markP) = true then
            if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
              Program.requirePortfolioIm fLData freshCtx curSlot
            else pure ()
          else pure ()
          Program.freeLegIfEmpty fLData slotSell) s5 = .ok () s' := by
    rcases ite_sol_cases hMode23 with hp | hz
    · have hp := bind_loadU64_ok hp; rw [bind_ok_iff] at hp; rcases hp with ⟨v, s5, hm5, hp⟩
      have ⟨_, _, _, _, hSt5, hA5, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE v s4 s5 (hSp4.mono (by omega)) hm5
      have ⟨_, hr⟩ := bind_require_ok hp; exact ⟨s5, hA5, hSt5, hr⟩
    · exact ⟨s4, AccMemUnchanged.refl s4, StackStep.refl s4 8, hz⟩
  rcases hOptRem with ⟨s5, hA45, hSt45, hMode23⟩
  have hA35 : AccMemUnchanged s3 s5 := hA34.trans hA45
  have hD35 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hA35 (hSt34.trans hSt45) ⟨hD23.oiLLeR', hD23.oiSLeR'⟩
  have hSp5 : StackRoom s5 528 := hSt45.room_after (need := 528) hSp4
  have hS5_L : ∀ x, inSpan (Program.legPtrAt fLData slotSell) PflOff.legStride x → s5.mem x = s3.mem x := fun x hx =>
    hA35 x (by have := Nat.le_trans hfL.1 (legPtrAt_inSpan_pfl hfL hIdxSell hx).1; omega)
  have hS5_S : ∀ x, inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride x → s5.mem x = s3.mem x := fun x hx =>
    hA35 x (by have := Nat.le_trans hfS.1 (legPtrAt_inSpan_pfl hfS hIdxBuy hx).1; omega)
  have ⟨hActSell5, hMktSell5, hSideSell5⟩ := hPresSell hD35 hS5_L hActSell3 hMktSell3 hSideSell3
  have hLpS := legPtrAt_spanValid hfS hIdxBuy
  have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
  have hLpS2 : (Program.legPtrAt fSData slotBuy).toNat + 104 < 2 ^ 64 := by have := hLpS.2; rw [cStr] at this; exact this
  have hIn1S : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride (Program.legPtrAt fSData slotBuy + o) := fun o ho =>
    hLpS.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hActBuy5 : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.active) ≠ 0 := by
    change s5.mem _ ≠ 0; rw [hS5_S _ (hIn1S LegOff.active (by decide))]; exact hActBuy3
  have hMktBuy5 : readPubkey s5 (Program.legPtrAt fSData slotBuy + LegOff.market) = mktK :=
    (readPubkey_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS5_S x (hLpS.inSpan_sub (w := 32) (by decide) hx)).trans hMktBuy3
  have hPreSideBuy5 : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = SIDE_FLAT ∨
      s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide := by
    have hEq : s5.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = s3.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) :=
      hS5_S _ (hIn1S LegOff.side (by decide))
    rw [hEq]; exact hPreSideBuy3
  have hRawSell5 : rawXfer.toNat ≤ (s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat := by
    have hEq := readU64_eq_of_memEqRange ((legPtrAt_spanValid hfL hIdxSell).off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hS5_L x ((legPtrAt_spanValid hfL hIdxSell).inSpan_sub (by decide) hx)
    rw [hEq]; exact hRawXferLe
  have hD05 : TradeCoreSideDelta mktK dData mData fLData fSData 136 sClk s5 :=
    (((hD01'.trans hD12).trans hD23).trans hD35).mono (by omega)
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s6, hDeb, hMode23⟩
  have hMkt56 := (debitLegRaw_svm_side_delta (mktK := mktK) hm hfL hIdxSell hMFL (hSp5.mono (by omega))
    hActSell5 hMktSell5 hTgt hSideSell5 hRawSell5 (hD05.cohL hCohL) hDeb).2.2.1
  have hOi6 : (s6.readU64 (mData + MktOff.oiLong)).toNat ≤ (s6.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
      (s6.readU64 (mData + MktOff.oiShort)).toNat ≤ (s6.readU64 (mData + MktOff.rawBasisShort)).toNat :=
    ⟨by rw [hMkt56 _ (by decide) (by decide), hMkt56 _ (by decide) (by decide)]; exact hD05.oiLLeR',
     by rw [hMkt56 _ (by decide) (by decide), hMkt56 _ (by decide) (by decide)]; exact hD05.oiSLeR'⟩
  have hSp6 : StackRoom s6 488 := by
    have ⟨_, hSt, _⟩ := kernel_debitLegRaw_spec mData fLData slotSell rawXfer curSlot s5 s6 hm hfL hIdxSell hMFL (hSp5.mono (by omega)) hDeb
    exact hSt.room_after (need := 488) hSp5
  obtain ⟨s7, hSpr, hMode23⟩ : ∃ s7,
      (if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
       else Program.applyExecSpread mData fLData fSData qty execPrice) s6 = .ok () s7 ∧
      (do let markP ← loadU64 mData MktOff.markPrice
          let __do_lift ← loadU64 mData MktOff.tradeFeeBps
          let fee ← Program.computeMarginReq qty markP __do_lift
          if fee > 0 then do
            let cBuy ← loadU64 fSData PflOff.capital
            SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee)
            Program.creditTradeFee dData mData fee
          else pure ()
          Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          if (execPrice != 0 && execPrice != markP) = true then
            if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
              Program.requirePortfolioIm fLData freshCtx curSlot
            else pure ()
          else pure ()
          Program.freeLegIfEmpty fLData slotSell) s7 = .ok () s' := by
    by_cases hM2 : (mode == 2) = true
    · simp only [hM2, ↓reduceIte, bind_ok_iff] at hMode23 ⊢; rcases hMode23 with ⟨⟨⟩, s7, h1, h2⟩; exact ⟨s7, h1, h2⟩
    · simp only [hM2, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at hMode23 ⊢; rcases hMode23 with ⟨⟨⟩, s7, h1, h2⟩; exact ⟨s7, h1, h2⟩
  have ⟨hD67, hSpr7S, hSprM⟩ :
      TradeCoreSideDelta mktK dData mData fLData fSData 16 s6 s7 ∧
      (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s7.mem x = s6.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s7.readU64 (mData + o) = s6.readU64 (mData + o)) := by
    by_cases hM2 : (mode == 2) = true
    · simp only [hM2, ↓reduceIte] at hSpr
      have hD := (tradeCoreSideDelta_of_spread (dData := dData) mktK hm hfS hfL hMFS hMFL (spansDisjoint_symm hLS) (hSp6.mono (by omega)) hOi6 hSpr).symm_pfl
      have ⟨_, hS, hM⟩ := spread_preserves_legs_and_mkt hm hfL hfS hMFL hMFS hLS (Or.inr ⟨rfl, rfl⟩) (hSp6.mono (by omega)) hSpr
      exact ⟨hD, hS, hM⟩
    · simp only [hM2, Bool.false_eq_true, ↓reduceIte] at hSpr
      have hD := tradeCoreSideDelta_of_spread (dData := dData) mktK hm hfL hfS hMFL hMFS hLS (hSp6.mono (by omega)) hOi6 hSpr
      have ⟨_, hS, hM⟩ := spread_preserves_legs_and_mkt hm hfL hfS hMFL hMFS hLS (Or.inl ⟨rfl, rfl⟩) (hSp6.mono (by omega)) hSpr
      exact ⟨hD, hS, hM⟩
  have hSp7 : StackRoom s7 472 := hD67.st.room_after (need := 472) hSp6
  have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨fee, s8, hFee, hMode23⟩
  have ⟨_, hA78, hSt78⟩ := computeMarginReq_spec qty _ _ fee s7 s8 (hSp7.mono (by omega)) hFee
  have hD78 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hA78 hSt78 ⟨hD67.oiLLeR', hD67.oiSLeR'⟩
  have hSp8 : StackRoom s8 456 := hSt78.room_after (need := 456) hSp7
  -- Fee block (`s8 -> s9`)
  have ⟨s9, hD89, hSp9, hS9_S, hM9_8, hRest⟩ :
      ∃ s9, TradeCoreSideDelta mktK dData mData fLData fSData 0 s8 s9 ∧ StackRoom s9 456 ∧
      (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s9.mem x = s8.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
        s9.readU64 (mData + o) = s8.readU64 (mData + o)) ∧
      (do Program.creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          if (execPrice != 0 && execPrice != s7.readU64 (mData + MktOff.markPrice)) = true then
            if ((mode == 2 && decide (execPrice < s7.readU64 (mData + MktOff.markPrice))) ||
                (mode == 3 && decide (execPrice > s7.readU64 (mData + MktOff.markPrice)))) = true then
              Program.requirePortfolioIm fLData freshCtx curSlot
            else pure ()
          else pure ()
          Program.freeLegIfEmpty fLData slotSell) s9 = .ok () s' := by
    by_cases hF : fee > 0
    · simp only [hF, ↓reduceIte] at hMode23
      have hMode23 := bind_loadU64_ok hMode23; have ⟨hReqF, hMode23⟩ := bind_require_ok hMode23
      rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s8a, hW, hMode23⟩; rw [storeU64_ok_iff] at hW; subst s8a
      rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s9, hCred, hTail⟩
      have hBlk : (if fee > 0 then
            if false then do
              let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
              storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
              Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
            else do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
          else pure ()) s8 = .ok () s9 := by
        simp only [hF, ↓reduceIte, Bool.false_eq_true, bind_ok_iff, loadU64_ok_iff, require_ok_iff, storeU64_ok_iff]
        exact ⟨_, s8, ⟨rfl, rfl⟩, (), s8, ⟨hReqF, rfl⟩, (), _, rfl, hCred⟩
      have ⟨hD89, _, hS9, hM9⟩ := feeBlock_side_delta_and_pres mktK hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS ⟨hD78.oiLLeR', hD78.oiSLeR'⟩ hBlk
      have hSp9 : StackRoom s9 456 := by
        unfold StackRoom at hSp8 ⊢
        have := hD89.st; unfold StackStep at this; exact ⟨by omega, by omega⟩
      exact ⟨s9, hD89, hSp9, hS9, hM9, hTail⟩
    · simp only [hF, ↓reduceIte] at hMode23
      exact ⟨s8, TradeCoreSideDelta.refl mktK dData mData fLData fSData 0 s8 ⟨hD78.oiLLeR', hD78.oiSLeR'⟩,
        hSp8, fun _ _ => rfl, fun _ _ _ => rfl, hMode23⟩
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s10, hCr, hRest⟩
  have hD69 := (hD67.trans hD78).trans hD89
  have hD5_10 := debit_mid_credit_side_delta mktK hm hfL hfS hIdxSell hIdxBuy hMFL hMFS hLS hSp5 (hSp9.mono (by omega))
    hTgt hActSell5 hMktSell5 hSideSell5 hRawSell5 hActBuy5 hMktBuy5 hPreSideBuy5 hRawXferPos
    ⟨hD05.oiLLeR', hD05.oiSLeR'⟩ (hD05.cohL hCohL) (hD05.cohS hCohS) hDeb hD69
    (by rw [hM9_8 _ (by decide) (by decide), hm.memEqOutside_readU64 (by decide) hA78.to_memStackOr (fun _ _ h => h), hSprM MktOff.rawBasisLong (by decide)])
    (by rw [hM9_8 _ (by decide) (by decide), hm.memEqOutside_readU64 (by decide) hA78.to_memStackOr (fun _ _ h => h), hSprM MktOff.rawBasisShort (by decide)])
    (fun x hx => by
      have hxIn : inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x := legPtrAt_inSpan_legs hfS hIdxBuy hx
      exact (hS9_S x hxIn).trans ((hA78 x (by have := Nat.le_trans hfS.1 (hfS.inSpan_sub (by decide) hxIn).1; omega)).trans (hSpr7S x hxIn)))
    hCr
  have hSp10 : StackRoom s10 416 := by
    have ⟨_, hStCr, _⟩ := kernel_creditLegRaw_spec mData fSData slotBuy targetSide rawXfer curSlot s9 s10 hm hfS hIdxBuy hMFS (hSp9.mono (by omega)) hCr
    exact hStCr.room_after (need := 416) hSp9
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s11, hImS, hRest⟩
  have ⟨hA10_11, hSt10_11, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s10 s11 hfS (hSp10.mono (by omega)) hImS
  have hD10_11 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hA10_11 hSt10_11 ⟨hD5_10.oiLLeR', hD5_10.oiSLeR'⟩
  have hSp11 : StackRoom s11 224 := hSt10_11.room_after (need := 224) hSp10
  have ⟨s12, hD11_12, hFrL⟩ : ∃ s12, TradeCoreSideDelta mktK dData mData fLData fSData 192 s11 s12 ∧
      Program.freeLegIfEmpty fLData slotSell s12 = .ok () s' := by
    by_cases h1 : (execPrice != 0 && execPrice != s7.readU64 (mData + MktOff.markPrice)) = true
    · simp only [h1, ↓reduceIte] at hRest
      by_cases h2 : ((mode == 2 && decide (execPrice < s7.readU64 (mData + MktOff.markPrice))) ||
          (mode == 3 && decide (execPrice > s7.readU64 (mData + MktOff.markPrice)))) = true
      · simp only [h2, ↓reduceIte] at hRest
        rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s12, hImL, hT⟩
        have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s11 s12 hfL (hSp11.mono (by omega)) hImL
        exact ⟨s12, (TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hA hSt ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩).mono (by omega), hT⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hRest
        exact ⟨s11, TradeCoreSideDelta.refl mktK dData mData fLData fSData 192 s11 ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩, hRest⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hRest
      exact ⟨s11, TradeCoreSideDelta.refl mktK dData mData fLData fSData 192 s11 ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩, hRest⟩
  have hD12_13 := tradeCoreSideDelta_of_freeL (dData := dData) mktK hm hfL hfS hIdxSell hMFL hLS ⟨hD11_12.oiLLeR', hD11_12.oiSLeR'⟩ hFrL
  exact (((((hD05.trans hD5_10).trans hD10_11).trans hD11_12).trans hD12_13).mono (by omega))

private theorem tradeCore_mode0_side_delta (mktK : Pubkey)
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : Ptr} {sClk s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hmNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (_hMkHi : STACK_MEM_HI.toNat ≤ mktKeyPtr.toNat)
    (_hDisjMKD : spansDisjoint dData DexOff.size mktKeyPtr 32)
    (_hDisjMKM : spansDisjoint mData MktOff.size mktKeyPtr 32)
    (hDisjMKL : spansDisjoint fLData PflOff.size mktKeyPtr 32)
    (hDisjMKS : spansDisjoint fSData PflOff.size mktKeyPtr 32)
    (hMktK : readPubkey sClk mktKeyPtr = mktK)
    (hPreOi : (sClk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
              (sClk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData sClk) (hCohS : ∀ m, SvmPflMktCoherent m fSData sClk)
    (hSpClk : StackRoom sClk 696)
    (hMode0 : (do
        Program.checkOracleFresh mData curSlot
        let slotL ← Program.findOrAllocLegSlot fLData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
        let slotS ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
        let sL ← loadU8 (Program.legPtrAt fLData slotL) LegOff.side
        let sS ← loadU8 (Program.legPtrAt fSData slotS) LegOff.side
        SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
        SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
        let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false
        let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
        Program.applyExecSpread mData fLData fSData qty execPrice
        let oiL ← loadU64 mData MktOff.oiLong
        let oiS ← loadU64 mData MktOff.oiShort
        let rL ← loadU64 mData MktOff.rawBasisLong
        let rS ← loadU64 mData MktOff.rawBasisShort
        let maxOi ← loadU64 mData MktOff.maxOi
        let oiL' ← checkedAdd64 oiL qty
        let oiS' ← checkedAdd64 oiS qty
        SolanaM.require (decide (oiL' ≤ maxOi) && decide (oiS' ≤ maxOi)) PErr.oiLimitExceeded
        let markP ← loadU64 mData MktOff.markPrice
        let maxOi' := if oiL' > oiS' then oiL' else oiS'
        let openNot ← Math.mulDiv64Ceil maxOi' markP POS_SCALE
        SolanaM.require (decide (openNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
        let rawAddL ← Program.postAdlRawAddU64 qty oiL rL
        let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
        let rL' ← checkedAdd64 rL rawAddL
        let rS' ← checkedAdd64 rS rawAddS
        SolanaM.require (decide (rL' ≤ MAX_RAW) && decide (rS' ≤ MAX_RAW) && decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.oiLimitExceeded
        let adlL' ← Program.deriveAdlU64 oiL' rL'
        let adlS' ← Program.deriveAdlU64 oiS' rS'
        let lpL := Program.legPtrAt fLData slotL
        let lpS := Program.legPtrAt fSData slotS
        let newRawL ← checkedAdd64 (← loadU64 lpL LegOff.rawBasis) rawAddL
        let newRawS ← checkedAdd64 (← loadU64 lpS LegOff.rawBasis) rawAddS
        let effL' ← Math.mulDiv64 newRawL adlL' ADL_ONE
        let effS' ← Math.mulDiv64 newRawS adlS' ADL_ONE
        SolanaM.require (decide (effL' > 0) && decide (effS' > 0)) PErr.invalidParams
        let feeBps ← loadU64 mData MktOff.tradeFeeBps
        let fee ← Program.computeMarginReq qty markP feeBps
        if fee > 0 then do
          let cL ← loadU64 fLData PflOff.capital
          let cS ← loadU64 fSData PflOff.capital
          SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
          storeU64 fLData PflOff.capital (cL - fee)
          storeU64 fSData PflOff.capital (cS - fee)
          let totFee ← checkedAdd64 fee fee
          Program.creditTradeFee dData mData totFee
        else pure ()
        storeU64 mData MktOff.oiLong oiL'
        storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'
        storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong adlL'
        storeU64 mData MktOff.adlShort adlS'
        Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
        Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot) sClk = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 696 sClk s' := by
  rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hMode0 with ⟨_, _, hMode0⟩
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotL, s1, hAllocL, hMode0⟩
  have ⟨hIdxL, hMktL1, hActL1, hD01⟩ := tradeCoreSideDelta_of_findOrAllocL (dData := dData) mktK hm hfL hfS hmNW hDisjMKL hMFL hLS hPreOi hAllocL
  have hMktK1 : readPubkey s1 mktKeyPtr = mktK :=
    (readPubkey_eq_of_memEqRange hmNW fun x hx =>
      (findOrAllocLegSlot_spec fLData mktKeyPtr _ slotL sClk s1 hfL hAllocL).2.2 x
        fun hin => not_inSpan_of_spansDisjoint hDisjMKL hx (legPtrAt_inSpan_pfl hfL hIdxL hin)).trans hMktK
  have hMktL1' : readPubkey s1 (Program.legPtrAt fLData slotL + LegOff.market) = mktK := hMktL1.trans hMktK
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotS, s2, hAllocS, hMode0⟩
  have hAllocS' : Program.findOrAllocLegSlot fSData mktKeyPtr (s1.readU64 (mData + MktOff.marketId)) s1 = .ok slotS s2 := by
    rw [hD01.midEq]; exact hAllocS
  have ⟨hIdxS, hMktS2, hActS2, hD12⟩ := tradeCoreSideDelta_of_findOrAllocL (dData := dData) (slotL := slotS) mktK hm hfS hfL hmNW hDisjMKS hMFS (spansDisjoint_symm hLS) ⟨hD01.oiLLeR', hD01.oiSLeR'⟩ hAllocS'
  have hD12' := hD12.symm_pfl
  have hMktS2' : readPubkey s2 (Program.legPtrAt fSData slotS + LegOff.market) = mktK := hMktS2.trans hMktK1
  have hS2_L : ∀ x, inSpan fLData PflOff.size x → s2.mem x = s1.mem x := fun x hx =>
    (findOrAllocLegSlot_spec fSData mktKeyPtr _ slotS s1 s2 hfS hAllocS').2.2 x fun hin =>
      not_inSpan_of_spansDisjoint hLS (legPtrAt_inSpan_pfl hfS hIdxS hin) hx
  have hLpL := legPtrAt_spanValid hfL hIdxL; have hLpS := legPtrAt_spanValid hfS hIdxS
  have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
  have hLpL2 : (Program.legPtrAt fLData slotL).toNat + 104 < 2 ^ 64 := by have := hLpL.2; rw [cStr] at this; exact this
  have hLpS2 : (Program.legPtrAt fSData slotS).toNat + 104 < 2 ^ 64 := by have := hLpS.2; rw [cStr] at this; exact this
  have hIn1L : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fLData slotL) PflOff.legStride (Program.legPtrAt fLData slotL + o) := fun o ho =>
    hLpL.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hIn1S : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fSData slotS) PflOff.legStride (Program.legPtrAt fSData slotS + o) := fun o ho =>
    hLpS.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hActL2 : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
    change s2.mem _ ≠ 0; rw [hS2_L _ (legPtrAt_inSpan_pfl hfL hIdxL (hIn1L LegOff.active (by decide)))]; exact hActL1
  have hMktL2 : readPubkey s2 (Program.legPtrAt fLData slotL + LegOff.market) = mktK :=
    (readPubkey_eq_of_memEqRange (hLpL.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS2_L x (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (w := 32) (by decide) hx))).trans hMktL1'
  have hMode0 := bind_loadU8_ok hMode0; have hMode0 := bind_loadU8_ok hMode0
  have ⟨hReqSL, hMode0⟩ := bind_require_ok hMode0; have ⟨hReqSS, hMode0⟩ := bind_require_ok hMode0
  have hSideL2 : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT ∨
      s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hReqSL; exact hReqSL
  have hSideS2 : s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT ∨
      s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hReqSS; exact hReqSS
  have hD02 := hD01.trans hD12'
  have hSp2 : StackRoom s2 696 := hD02.st.room_after (need := 696) hSpClk
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfL, s3, hSetL, hMode0⟩
  have hD23 := tradeCoreSideDelta_of_settleL (fSData := fSData) mktK hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS (hSp2.mono (by omega)) ⟨hD02.oiLLeR', hD02.oiSLeR'⟩ hSetL
  have hS3L_slot := settleAndRefreshLeg_preserves_slot_fields hd hm hfL hIdxL hDM hDFL hMFL (hSp2.mono (by omega)) hSetL
  have hActL3 : s3.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by rw [hS3L_slot.1]; exact hActL2
  have hSideL3 : s3.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT ∨ s3.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
    rw [hS3L_slot.2.1]; exact hSideL2
  have hMktL3 : readPubkey s3 (Program.legPtrAt fLData slotL + LegOff.market) = mktK := hS3L_slot.2.2.1.trans hMktL2
  have hS3_S := (settleAndRefreshLeg_preserves_svm_side hd hm hfL hIdxL hDM hDFL hMFL (hSp2.mono (by omega)) hSetL).2.2.2.2.2.2.1 fSData hfS hLS hDFS hMFS
  have hActS3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
    change s3.mem _ ≠ 0; rw [hS3_S _ (legPtrAt_inSpan_pfl hfS hIdxS (hIn1S LegOff.active (by decide)))]; exact hActS2
  have hMktS3 : readPubkey s3 (Program.legPtrAt fSData slotS + LegOff.market) = mktK :=
    (readPubkey_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS3_S x (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (w := 32) (by decide) hx))).trans hMktS2'
  have hSideS3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT ∨ s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
    have hEq : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) :=
      hS3_S _ (legPtrAt_inSpan_pfl hfS hIdxS (hIn1S LegOff.side (by decide)))
    rw [hEq]; exact hSideS2
  have hSp3 : StackRoom s3 640 := hD23.st.room_after (need := 640) hSp2
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfS, s4, hSetS, hMode0⟩
  have hD34 := (tradeCoreSideDelta_of_settleL (fSData := fLData) mktK hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp3.mono (by omega)) ⟨hD23.oiLLeR', hD23.oiSLeR'⟩ hSetS).symm_pfl
  have hS4S_slot := settleAndRefreshLeg_preserves_slot_fields hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSetS
  have hActS4 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by rw [hS4S_slot.1]; exact hActS3
  have hSideS4 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT ∨ s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
    rw [hS4S_slot.2.1]; exact hSideS3
  have hMktS4 : readPubkey s4 (Program.legPtrAt fSData slotS + LegOff.market) = mktK := hS4S_slot.2.2.1.trans hMktS3
  have hS4_L := (settleAndRefreshLeg_preserves_svm_side hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSetS).2.2.2.2.2.2.1 fLData hfL (spansDisjoint_symm hLS) hDFL hMFL
  have hActL4 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 := by
    change s4.mem _ ≠ 0; rw [hS4_L _ (legPtrAt_inSpan_pfl hfL hIdxL (hIn1L LegOff.active (by decide)))]; exact hActL3
  have hMktL4 : readPubkey s4 (Program.legPtrAt fLData slotL + LegOff.market) = mktK :=
    (readPubkey_eq_of_memEqRange (hLpL.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS4_L x (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (w := 32) (by decide) hx))).trans hMktL3
  have hSideL4 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT ∨ s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
    have hEq : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s3.readU8 (Program.legPtrAt fLData slotL + LegOff.side) :=
      hS4_L _ (legPtrAt_inSpan_pfl hfL hIdxL (hIn1L LegOff.side (by decide)))
    rw [hEq]; exact hSideL3
  have hSp4 : StackRoom s4 584 := hD34.st.room_after (need := 584) hSp3
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s5, hSpr, hMode0⟩
  have hD45 := tradeCoreSideDelta_of_spread (dData := dData) mktK hm hfL hfS hMFL hMFS hLS (hSp4.mono (by omega)) ⟨hD34.oiLLeR', hD34.oiSLeR'⟩ hSpr
  have ⟨hSprL, hSprS, hSprM⟩ := spread_preserves_legs_and_mkt hm hfL hfS hMFL hMFS hLS (Or.inl ⟨rfl, rfl⟩) (hSp4.mono (by omega)) hSpr
  have hSp5 : StackRoom s5 568 := hD45.st.room_after (need := 568) hSp4
  have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
  have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiL', _, hMode0⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiS', _, hMode0⟩
  have ⟨_, hMode0⟩ := bind_require_ok hMode0
  have hMode0 := bind_loadU64_ok hMode0
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨openNot, s6, hON, hMode0⟩
  have ⟨_, _, hSp6', _⟩ := Math.mulDiv64Ceil_ok_spec _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hON
  have hA56 : AccMemUnchanged s5 s6 := WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hSp5.2 hON
  have hSt56 := StackStep.of_mulDiv (hSp5.mono (by omega)) hSp6'
  have ⟨_, hMode0⟩ := bind_require_ok hMode0
  have hSp6 : StackRoom s6 560 := hSt56.room_after (need := 560) hSp5
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddL, s7, hRAL, hMode0⟩
  have ⟨hA67, hSt67, _, _, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddL s6 s7 (hSp6.mono (by omega)) hRAL
  have hSp7 : StackRoom s7 552 := hSt67.room_after (need := 552) hSp6
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddS, s8, hRAS, hMode0⟩
  have ⟨hA78, hSt78, _, _, _⟩ := postAdlRawAddU64_exact_spec qty _ _ rawAddS s7 s8 (hSp7.mono (by omega)) hRAS
  have hSp8 : StackRoom s8 544 := hSt78.room_after (need := 544) hSp7
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rL', hAddRL, hMode0⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rS', hAddRS, hMode0⟩
  have ⟨hRawReq, hMode0⟩ := bind_require_ok hMode0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRawReq
  have hOiLeRL : oiL'.toNat ≤ rL'.toNat := UInt64.le_iff_toNat_le.mp hRawReq.1.2
  have hOiLeRS : oiS'.toNat ≤ rS'.toNat := UInt64.le_iff_toNat_le.mp hRawReq.2
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlL', s8a, hDerL, hMode0⟩
  have ⟨_, hA8a, hSt8a⟩ := deriveAdlU64_spec oiL' rL' adlL' s8 s8a (hSp8.mono (by omega)) hDerL
  have hSp8a : StackRoom s8a 536 := hSt8a.room_after (need := 536) hSp8
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlS', s8b, hDerS, hMode0⟩
  have ⟨_, hA8b, hSt8b⟩ := deriveAdlU64_spec oiS' rS' adlS' s8a s8b (hSp8a.mono (by omega)) hDerS
  have hSp8b : StackRoom s8b 528 := hSt8b.room_after (need := 528) hSp8a
  have hMode0 := bind_loadU64_ok hMode0
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨newRawL, hAddNewL, hMode0⟩
  have hMode0 := bind_loadU64_ok hMode0
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨newRawS, hAddNewS, hMode0⟩
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨effL', s8c, hEffL, hMode0⟩
  have ⟨_, hEffLNat, _, _, hSt8c, hA8c, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawL adlL' ADL_ONE effL' s8b s8c (hSp8b.mono (by omega)) hEffL
  have hSp8c : StackRoom s8c 520 := hSt8c.room_after (need := 520) hSp8b
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨effS', s8d, hEffS, hMode0⟩
  have ⟨_, hEffSNat, _, _, hSt8d, hA8d, _, _⟩ := MathSpecs.mulDiv64_full_spec newRawS adlS' ADL_ONE effS' s8c s8d (hSp8c.mono (by omega)) hEffS
  have hSp8d : StackRoom s8d 512 := hSt8d.room_after (need := 512) hSp8c
  have ⟨hEffReq, hMode0⟩ := bind_require_ok hMode0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEffReq
  have hNewRawLPos : 0 < newRawL.toNat := Nat.pos_of_ne_zero fun h0 => by
    have hp := UInt64.lt_iff_toNat_lt.mp hEffReq.1
    rw [hEffLNat, MathSpecs.floorMulDiv_eq_mulDivNat, h0] at hp
    change _ < mulDivNat 0 adlL'.toNat ADL_ONE.toNat at hp
    unfold mulDivNat at hp; rw [Nat.zero_mul, Nat.zero_div] at hp; omega
  have hNewRawSPos : 0 < newRawS.toNat := Nat.pos_of_ne_zero fun h0 => by
    have hp := UInt64.lt_iff_toNat_lt.mp hEffReq.2
    rw [hEffSNat, MathSpecs.floorMulDiv_eq_mulDivNat, h0] at hp
    change _ < mulDivNat 0 adlS'.toNat ADL_ONE.toNat at hp
    unfold mulDivNat at hp; rw [Nat.zero_mul, Nat.zero_div] at hp; omega
  have hMode0 := bind_loadU64_ok hMode0
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨fee, s9, hFee, hMode0⟩
  have ⟨_, hA89, hSt89⟩ := computeMarginReq_spec qty _ _ fee s8d s9 (hSp8d.mono (by omega)) hFee
  have hA59 : AccMemUnchanged s5 s9 := (((((((hA56.trans hA67).trans hA78).trans hA8a).trans hA8b).trans hA8c).trans hA8d).trans hA89)
  have hSt59 : StackStep s5 s9 72 := stackStep_mono (((((((hSt56.trans hSt67).trans hSt78).trans hSt8a).trans hSt8b).trans hSt8c).trans hSt8d).trans hSt89) (by omega)
  have hD59 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hA59 hSt59 ⟨hD45.oiLLeR', hD45.oiSLeR'⟩
  have hSp9 : StackRoom s9 496 := hSt59.room_after (need := 496) hSp5
  -- Optional fee block (`s9 -> s10`)
  have ⟨s10, hD910, hSp10, hFeeL, hFeeS, hFeeM, hMode0⟩ :
      ∃ s10, TradeCoreSideDelta mktK dData mData fLData fSData 0 s9 s10 ∧ StackRoom s10 496 ∧
      (∀ x, inSpan (fLData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s10.mem x = s9.mem x) ∧
      (∀ x, inSpan (fSData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x → s10.mem x = s9.mem x) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
        s10.readU64 (mData + o) = s9.readU64 (mData + o)) ∧
      (do storeU64 mData MktOff.oiLong oiL'
          storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'
          storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong adlL'
          storeU64 mData MktOff.adlShort adlS'
          Program.creditLegRaw mData fLData slotL SIDE_LONG rawAddL curSlot
          Program.creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
          Program.requirePortfolioIm fLData freshCtx curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot) s10 = .ok () s' := by
    by_cases hF : fee > 0
    · simp only [hF, ↓reduceIte] at hMode0
      have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
      have ⟨hReqF, hMode0⟩ := bind_require_ok hMode0
      rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s9a, hW1, hMode0⟩; rw [storeU64_ok_iff] at hW1; subst s9a
      rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s9b, hW2, hMode0⟩; rw [storeU64_ok_iff] at hW2; subst s9b
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨totFee, hAddF, hMode0⟩
      rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s10, hCred, hTail⟩
      have hBlk : (if fee > 0 then
            if true then do
              let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
              storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
              let __do_lift ← checkedAdd64 fee fee
              Program.creditTradeFee dData mData __do_lift
            else do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
          else pure ()) s9 = .ok () s10 := by
        simp only [hF, ↓reduceIte, bind_ok_iff, loadU64_ok_iff, require_ok_iff, storeU64_ok_iff]
        exact ⟨_, s9, ⟨rfl, rfl⟩, _, s9, ⟨rfl, rfl⟩, (), s9, ⟨hReqF, rfl⟩, (), _, rfl, (), _, rfl, totFee, _, hAddF, hCred⟩
      have ⟨hD, hL, hS, hM⟩ := feeBlock_side_delta_and_pres mktK hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS ⟨hD59.oiLLeR', hD59.oiSLeR'⟩ hBlk
      have hSp10 : StackRoom s10 496 := by
        unfold StackRoom at hSp9 ⊢
        have := hD.st; unfold StackStep at this; exact ⟨by omega, by omega⟩
      exact ⟨s10, hD, hSp10, hL, hS, hM, hTail⟩
    · simp only [hF, ↓reduceIte] at hMode0
      exact ⟨s9, TradeCoreSideDelta.refl mktK dData mData fLData fSData 0 s9 ⟨hD59.oiLLeR', hD59.oiSLeR'⟩,
        hSp9, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, hMode0⟩
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st1, hW1, hMode0⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st2, hW2, hMode0⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st3, hW3, hMode0⟩; rw [storeU64_ok_iff] at hW3
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st4, hW4, hMode0⟩; rw [storeU64_ok_iff] at hW4
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, st5, hW5, hMode0⟩; rw [storeU64_ok_iff] at hW5
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, sM, hW6, hMode0⟩; rw [storeU64_ok_iff] at hW6
  have hStores : sM = (((((s10.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64
      (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS').writeU64
      (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS' := by rw [hW6, hW5, hW4, hW3, hW2, hW1]
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s12, hCrL, hMode0⟩
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s13, hCrS, hMode0⟩
  rw [checkedAdd64_ok_iff] at hAddRL hAddRS hAddNewL hAddNewS
  have hS10_4_L : ∀ x, inSpan (Program.legPtrAt fLData slotL) PflOff.legStride x → s10.mem x = s4.mem x := fun x hx =>
    have hxIn := legPtrAt_inSpan_legs hfL hIdxL hx
    (hFeeL x hxIn).trans ((hA59 x (fun hlt => by have := Nat.le_trans hfL.1 (hfL.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hxIn).1; omega)).trans (hSprL x hxIn))
  have hS10_4_S : ∀ x, inSpan (Program.legPtrAt fSData slotS) PflOff.legStride x → s10.mem x = s4.mem x := fun x hx =>
    have hxIn := legPtrAt_inSpan_legs hfS hIdxS hx
    (hFeeS x hxIn).trans ((hA59 x (fun hlt => by have := Nat.le_trans hfS.1 (hfS.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hxIn).1; omega)).trans (hSprS x hxIn))
  have hD0_10 := (((((hD02.trans hD23).trans hD34).trans hD45).trans hD59).trans hD910).mono (by omega : _ ≤ 200)
  have hM10_5 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      s10.readU64 (mData + o) = s5.readU64 (mData + o) := fun o ho hdj =>
    (hFeeM o ho hdj).trans (hm.memEqOutside_readU64 ho hA59.to_memStackOr (fun _ _ h => h))
  have hRL10 : rL'.toNat = (s10.readU64 (mData + MktOff.rawBasisLong)).toNat + rawAddL.toNat := by
    rw [hM10_5 _ (by decide) (by decide)]; exact hAddRL.2.2.1
  have hRS10 : rS'.toNat = (s10.readU64 (mData + MktOff.rawBasisShort)).toNat + rawAddS.toNat := by
    rw [hM10_5 _ (by decide) (by decide)]; exact hAddRS.2.2.1
  have hS8b_4_L : ∀ x, inSpan (Program.legPtrAt fLData slotL) PflOff.legStride x → s8b.mem x = s4.mem x := fun x hx =>
    have hA58b : AccMemUnchanged s5 s8b := (((hA56.trans hA67).trans hA78).trans hA8a).trans hA8b
    have hxIn := legPtrAt_inSpan_legs hfL hIdxL hx
    (hA58b x (fun hlt => by have := Nat.le_trans hfL.1 (hfL.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hxIn).1; omega)).trans (hSprL x hxIn)
  have hS8b_4_S : ∀ x, inSpan (Program.legPtrAt fSData slotS) PflOff.legStride x → s8b.mem x = s4.mem x := fun x hx =>
    have hA58b : AccMemUnchanged s5 s8b := (((hA56.trans hA67).trans hA78).trans hA8a).trans hA8b
    have hxIn := legPtrAt_inSpan_legs hfS hIdxS hx
    (hA58b x (fun hlt => by have := Nat.le_trans hfS.1 (hfS.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide) hxIn).1; omega)).trans (hSprS x hxIn)
  have hRawL10_8b : s10.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = s8b.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) :=
    readU64_eq_of_memEqRange (hLpL.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      (hS10_4_L x (hLpL.inSpan_sub (by decide) hx)).trans (hS8b_4_L x (hLpL.inSpan_sub (by decide) hx)).symm
  have hRawS10_8b : s10.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) = s8b.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) :=
    readU64_eq_of_memEqRange (hLpS.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      (hS10_4_S x (hLpS.inSpan_sub (by decide) hx)).trans (hS8b_4_S x (hLpS.inSpan_sub (by decide) hx)).symm
  have hSpM : StackRoom sM 80 := by
    unfold StackRoom; rw [hStores]; exact (hSp10.mono (by omega))
  have hD10_13 := mkt6PlusCredits_side_delta (dData := dData) mktK hm hfL hfS hIdxL hIdxS hMFL hMFS hLS
    hSpM hStores hRL10 hRS10 hOiLeRL hOiLeRS
    (by change s10.mem _ ≠ 0; rw [hS10_4_L _ (hIn1L LegOff.active (by decide))]; exact hActL4)
    (by change s10.mem _ ≠ 0; rw [hS10_4_S _ (hIn1S LegOff.active (by decide))]; exact hActS4)
    ((readPubkey_eq_of_memEqRange (hLpL.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS10_4_L x (hLpL.inSpan_sub (w := 32) (by decide) hx)).trans hMktL4)
    ((readPubkey_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS10_4_S x (hLpS.inSpan_sub (w := 32) (by decide) hx)).trans hMktS4)
    (by change s10.mem _ = _ ∨ s10.mem _ = _; rw [hS10_4_L _ (hIn1L LegOff.side (by decide))]; exact hSideL4)
    (by change s10.mem _ = _ ∨ s10.mem _ = _; rw [hS10_4_S _ (hIn1S LegOff.side (by decide))]; exact hSideS4)
    (by rw [hRawL10_8b, ← hAddNewL.2.2.1]; exact hNewRawLPos)
    (by rw [hRawS10_8b, ← hAddNewS.2.2.1]; exact hNewRawSPos)
    (hD0_10.cohL hCohL) (hD0_10.cohS hCohS) hCrL hCrS
  have hSp13 : StackRoom s13 384 := by
    have h1 := hD10_13.st
    have hSp10_full : StackRoom s10 464 := by
      have := hD0_10.st.room_after (need := 496) hSpClk; exact this.mono (by omega)
    exact h1.room_after (need := 384) hSp10_full
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s14, hImL, hImS⟩
  have ⟨hA13_14, hSt13_14, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13.mono (by omega)) hImL
  have hD13_14 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hA13_14 hSt13_14 ⟨hD10_13.oiLLeR', hD10_13.oiSLeR'⟩
  have hSp14 : StackRoom s14 192 := hSt13_14.room_after (need := 192) hSp13
  have ⟨hA14_15, hSt14_15, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s14 s' hfS hSp14 hImS
  have hD14_15 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hA14_15 hSt14_15 ⟨hD13_14.oiLLeR', hD13_14.oiSLeR'⟩
  exact (((((hD0_10.trans hD10_13).trans hD13_14).trans hD14_15).mono (by omega)))

private theorem tradeCore_mode1_side_delta (mktK : Pubkey)
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : Ptr} {allowWideClose : UInt8} {sClk s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hMktK : readPubkey sClk mktKeyPtr = mktK)
    (hPreOi : (sClk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
              (sClk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData sClk) (hCohS : ∀ m, SvmPflMktCoherent m fSData sClk)
    (hSpClk : StackRoom sClk 664)
    (hMode1 : (do
        let slotL ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
        let slotS ← Program.findLegLoop fSData (sClk.readU64 (mData + MktOff.marketId)) 0
        SolanaM.require (decide (slotL < MAX_LEGS) && decide (slotS < MAX_LEGS)) PErr.legNotFound
        Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotL + LegOff.market) PErr.marketMismatch
        Program.requireKeyEq mktKeyPtr (Program.legPtrAt fSData slotS + LegOff.market) PErr.marketMismatch
        let sL ← loadU8 (Program.legPtrAt fLData slotL) LegOff.side
        let sS ← loadU8 (Program.legPtrAt fSData slotS) LegOff.side
        SolanaM.require (sL == SIDE_LONG && sS == SIDE_SHORT) PErr.invalidSide
        let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false
        let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false
        let oiL ← loadU64 mData MktOff.oiLong
        let oiS ← loadU64 mData MktOff.oiShort
        let rLegL ← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis
        let rLegS ← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis
        let rMktL ← loadU64 mData MktOff.rawBasisLong
        let rMktS ← loadU64 mData MktOff.rawBasisShort
        let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL qty
        let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS qty
        Program.bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot true
        Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
        let markP ← loadU64 mData MktOff.markPrice
        if execPrice != 0 && execPrice != markP then
          if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot
          else Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotL
        Program.freeLegIfEmpty fSData slotS) sClk = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData 664 sClk s' := by
  let mid := sClk.readU64 (mData + MktOff.marketId)
  rcases bind_pureM_ok (findLegLoop_pure fLData mid 0) hMode1 with ⟨slotL, hFindL, hMode1⟩
  rcases bind_pureM_ok (findLegLoop_pure fSData mid 0) hMode1 with ⟨slotS, hFindS, hMode1⟩
  have ⟨hSlots, hMode1⟩ := bind_require_ok hMode1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlots
  have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.1
  have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.2
  have hActL0 := (findLegLoop_found fLData mid 0 slotL sClk sClk hFindL hSlots.1).2.1
  have hActS0 := (findLegLoop_found fSData mid 0 slotS sClk sClk hFindS hSlots.2).2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, hReqML, hMode1⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, hReqMS, hMode1⟩
  have hMktL0 : readPubkey sClk (Program.legPtrAt fLData slotL + LegOff.market) = mktK := ((requireKeyEq_ok_iff ..).mp hReqML).1.symm.trans hMktK
  have hMktS0 : readPubkey sClk (Program.legPtrAt fSData slotS + LegOff.market) = mktK := ((requireKeyEq_ok_iff ..).mp hReqMS).1.symm.trans hMktK
  have hMode1 := bind_loadU8_ok hMode1; have hMode1 := bind_loadU8_ok hMode1
  have ⟨hSides, hMode1⟩ := bind_require_ok hMode1
  simp only [Bool.and_eq_true, beq_iff_eq] at hSides
  have hSideL0 : sClk.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := hSides.1
  have hSideS0 : sClk.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := hSides.2
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfL, s1, hSetL, hMode1⟩
  have hD01 := tradeCoreSideDelta_of_settleL (fSData := fSData) mktK hd hm hfL hfS hIdxL hDM hDFL hDFS hMFL hMFS hLS (hSpClk.mono (by omega)) hPreOi hSetL
  have hS1L_slot := settleAndRefreshLeg_preserves_slot_fields hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hSetL
  have hS1_S := (settleAndRefreshLeg_preserves_svm_side hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hSetL).2.2.2.2.2.2.1 fSData hfS hLS hDFS hMFS
  have hLpS := legPtrAt_spanValid hfS hIdxS; have hLpL := legPtrAt_spanValid hfL hIdxL
  have h1N : (1 : UInt64).toNat = 1 := rfl; have cStr : PflOff.legStride.toNat = 104 := rfl
  have hLpS2 : (Program.legPtrAt fSData slotS).toNat + 104 < 2 ^ 64 := by have := hLpS.2; rw [cStr] at this; exact this
  have hLpL2 : (Program.legPtrAt fLData slotL).toNat + 104 < 2 ^ 64 := by have := hLpL.2; rw [cStr] at this; exact this
  have hIn1S : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fSData slotS) PflOff.legStride (Program.legPtrAt fSData slotS + o) := fun o ho =>
    hLpS.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hIn1L : ∀ o : UInt64, o.toNat + 1 ≤ 104 → inSpan (Program.legPtrAt fLData slotL) PflOff.legStride (Program.legPtrAt fLData slotL + o) := fun o ho =>
    hLpL.inSpan_sub (w := 1) (by omega) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1N]; omega⟩
  have hActS1 : s1.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 := by
    change s1.mem _ ≠ 0; rw [hS1_S _ (legPtrAt_inSpan_pfl hfS hIdxS (hIn1S LegOff.active (by decide)))]; exact hActS0
  have hSideS1 : s1.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
    change s1.mem _ = _; rw [hS1_S _ (legPtrAt_inSpan_pfl hfS hIdxS (hIn1S LegOff.side (by decide)))]; exact hSideS0
  have hMktS1 : readPubkey s1 (Program.legPtrAt fSData slotS + LegOff.market) = mktK :=
    (readPubkey_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS1_S x (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (w := 32) (by decide) hx))).trans hMktS0
  have hSp1 : StackRoom s1 608 := hD01.st.room_after (need := 608) hSpClk
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfS, s2, hSetS, hMode1⟩
  have hD12 := (tradeCoreSideDelta_of_settleL (fSData := fLData) mktK hd hm hfS hfL hIdxS hDM hDFS hDFL hMFS hMFL (spansDisjoint_symm hLS) (hSp1.mono (by omega)) ⟨hD01.oiLLeR', hD01.oiSLeR'⟩ hSetS).symm_pfl
  have hS2S_slot := settleAndRefreshLeg_preserves_slot_fields hd hm hfS hIdxS hDM hDFS hMFS (hSp1.mono (by omega)) hSetS
  have hS2_L := (settleAndRefreshLeg_preserves_svm_side hd hm hfS hIdxS hDM hDFS hMFS (hSp1.mono (by omega)) hSetS).2.2.2.2.2.2.1 fLData hfL (spansDisjoint_symm hLS) hDFL hMFL
  have hD02 := hD01.trans hD12
  have hSp2 : StackRoom s2 552 := hD12.st.room_after (need := 552) hSp1
  have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
  have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s3, hSCL, hMode1⟩
  have ⟨hA23, hSt23, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redL s2 s3 (hSp2.mono (by omega)) hSCL
  have hSp3 : StackRoom s3 536 := hSt23.room_after (need := 536) hSp2
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s4, hSCS, hMode1⟩
  have ⟨hA34, hSt34, _⟩ := kernel_sideCapAndRedU64_spec _ _ _ qty redS s3 s4 (hSp3.mono (by omega)) hSCS
  have hA24 := hA23.trans hA34
  have hD24 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hA24 (hSt23.trans hSt34) ⟨hD12.oiLLeR', hD12.oiSLeR'⟩
  have hSp4 : StackRoom s4 520 := hSt34.room_after (need := 520) hSp3
  have hD04 := hD02.trans hD24
  have hS4_2_L : ∀ x, inSpan fLData PflOff.size x → s4.mem x = s1.mem x := fun x hx =>
    (hA24 x (by have := Nat.le_trans hfL.1 hx.1; omega)).trans (hS2_L x hx)
  have hS4_2_S : ∀ x, inSpan fSData PflOff.size x → s4.mem x = s2.mem x := fun x hx =>
    hA24 x (by have := Nat.le_trans hfS.1 hx.1; omega)
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s10, hBR, hMode1⟩
  have hD4_10 := bilateralReduceCore_side_delta (dData := dData) mktK hm hfL hfS hIdxL hIdxS hMFL hMFS hLS (hSp4.mono (by omega))
    (by have h1 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.active) = s1.readU8 (Program.legPtrAt fLData slotL + LegOff.active) :=
          hS4_2_L _ (legPtrAt_inSpan_pfl hfL hIdxL (hIn1L LegOff.active (by decide)))
        rw [h1, hS1L_slot.1]; exact hActL0)
    (by have h1 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.active) = s2.readU8 (Program.legPtrAt fSData slotS + LegOff.active) :=
          hS4_2_S _ (legPtrAt_inSpan_pfl hfS hIdxS (hIn1S LegOff.active (by decide)))
        rw [h1, hS2S_slot.1]; exact hActS1)
    ((readPubkey_eq_of_memEqRange (hLpL.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS4_2_L x (legPtrAt_inSpan_pfl hfL hIdxL (hLpL.inSpan_sub (w := 32) (by decide) hx))).trans (hS1L_slot.2.2.1.trans hMktL0))
    ((readPubkey_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS4_2_S x (legPtrAt_inSpan_pfl hfS hIdxS (hLpS.inSpan_sub (w := 32) (by decide) hx))).trans (hS2S_slot.2.2.1.trans hMktS1))
    (by have h1 : s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s1.readU8 (Program.legPtrAt fLData slotL + LegOff.side) :=
          hS4_2_L _ (legPtrAt_inSpan_pfl hfL hIdxL (hIn1L LegOff.side (by decide)))
        rw [h1, hS1L_slot.2.1]; exact hSideL0)
    (by have h1 : s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) :=
          hS4_2_S _ (legPtrAt_inSpan_pfl hfS hIdxS (hIn1S LegOff.side (by decide)))
        rw [h1, hS2S_slot.2.1]; exact hSideS1)
    (hD04.cohL hCohL) (hD04.cohS hCohS) hBR
  have hSp10 : StackRoom s10 408 := hD4_10.st.room_after (need := 408) hSp4
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s11, hSpr, hMode1⟩
  have hD10_11 := (tradeCoreSideDelta_of_spread (dData := dData) mktK hm hfS hfL hMFS hMFL (spansDisjoint_symm hLS) (hSp10.mono (by omega)) ⟨hD4_10.oiLLeR', hD4_10.oiSLeR'⟩ hSpr).symm_pfl
  have hSp11 : StackRoom s11 392 := hD10_11.st.room_after (need := 392) hSp10
  have hMode1 := bind_loadU64_ok hMode1
  have ⟨s12, hD11_12, hFrL_ok⟩ : ∃ s12, TradeCoreSideDelta mktK dData mData fLData fSData 192 s11 s12 ∧
      (do Program.freeLegIfEmpty fLData slotL
          Program.freeLegIfEmpty fSData slotS) s12 = .ok () s' := by
    by_cases h1 : (execPrice != 0 && execPrice != s11.readU64 (mData + MktOff.markPrice)) = true
    · simp only [h1, ↓reduceIte] at hMode1
      by_cases h2 : execPrice > s11.readU64 (mData + MktOff.markPrice)
      · simp only [h2, ↓reduceIte] at hMode1
        rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s12, hImS, hRest⟩
        have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s11 s12 hfS (hSp11.mono (by omega)) hImS
        exact ⟨s12, TradeCoreSideDelta.of_accMem mktK hm hfL hfS hA hSt ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩, hRest⟩
      · simp only [h2, ↓reduceIte] at hMode1
        rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s12, hImL, hRest⟩
        have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s11 s12 hfL (hSp11.mono (by omega)) hImL
        exact ⟨s12, TradeCoreSideDelta.of_accMem mktK hm hfL hfS hA hSt ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩, hRest⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hMode1
      exact ⟨s11, TradeCoreSideDelta.refl mktK dData mData fLData fSData 192 s11 ⟨hD10_11.oiLLeR', hD10_11.oiSLeR'⟩, hMode1⟩
  rw [bind_ok_iff] at hFrL_ok; rcases hFrL_ok with ⟨_, s13, hFrL, hFrS⟩
  have hD12_13 := tradeCoreSideDelta_of_freeL (dData := dData) mktK hm hfL hfS hIdxL hMFL hLS ⟨hD11_12.oiLLeR', hD11_12.oiSLeR'⟩ hFrL
  have hD13_14 := (tradeCoreSideDelta_of_freeL (dData := dData) mktK hm hfS hfL hIdxS hMFS (spansDisjoint_symm hLS) ⟨hD12_13.oiLLeR', hD12_13.oiSLeR'⟩ hFrS).symm_pfl
  exact ((((((hD04.trans hD4_10).trans hD10_11).trans hD11_12).trans hD12_13).trans hD13_14).mono (by omega))

private theorem tradeCore_preserves_svm_side_sums (mktK : Pubkey)
    {dData mData fLData fSData argsPtr : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64)
    (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat)
    (hDisjMKD : spansDisjoint dData DexOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKM : spansDisjoint mData MktOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKL : spansDisjoint fLData PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKS : spansDisjoint fSData PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hMktK : readPubkey s (s.readU64 (argsPtr + 0)) = mktK)
    (hPreOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
              (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohL : ∀ m, SvmPflMktCoherent m fLData s) (hCohS : ∀ m, SvmPflMktCoherent m fSData s)
    (hSp : StackRoom s (tradeCoreStackNeed (s.readU8 (argsPtr + 8))))
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCoreSideDelta mktK dData mData fLData fSData (tradeCoreStackNeed (s.readU8 (argsPtr + 8))) s s' := by
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have hNeedGe41 : 41 ≤ tradeCoreStackNeed (s.readU8 (argsPtr + 8)) := by unfold tradeCoreStackNeed; split <;> omega
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp.mono hNeedGe41) hClk
  have hDClk := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfL hfS hAccClk hStClk hPreOi
  have hSpClkRaw : StackRoom sClk (tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) :=
    hStClk.room_after (need := tradeCoreStackNeed (s.readU8 (argsPtr + 8)) - 40) (hSp.mono (by omega))
  have hok := bind_loadU64_ok hok
  have hMktK' : readPubkey sClk (s.readU64 (argsPtr + 0)) = mktK :=
    (readPubkey_eq_of_memEqRange hmNW fun x hx => hAccClk x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMktK
  have hOiClk : (sClk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
      (sClk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat := ⟨hDClk.oiLLeR', hDClk.oiSLeR'⟩
  by_cases hM0 : (s.readU8 (argsPtr + 8) == 0) = true
  · have hMode0Eq : s.readU8 (argsPtr + 8) = 0 := beq_iff_eq.mp hM0
    have hNeedEq : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 736 := by unfold tradeCoreStackNeed; rw [hMode0Eq]; rfl
    have hSpClk : StackRoom sClk 696 := by rw [hNeedEq] at hSpClkRaw; exact hSpClkRaw
    simp only [hM0, ↓reduceIte] at hok
    have ⟨_, hMode0⟩ := bind_require_ok hok
    have hD := tradeCore_mode0_side_delta mktK hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hmNW hMkHi
      hDisjMKD hDisjMKM hDisjMKL hDisjMKS hMktK' hOiClk (hDClk.cohL hCohL) (hDClk.cohS hCohS) hSpClk hMode0
    exact (hDClk.trans hD).mono (by rw [hNeedEq]; omega)
  · have hModeNe0 : s.readU8 (argsPtr + 8) ≠ 0 := fun h => hM0 (beq_iff_eq.mpr h)
    have hNeedEq : tradeCoreStackNeed (s.readU8 (argsPtr + 8)) = 704 := by unfold tradeCoreStackNeed; simp [hModeNe0]
    have hSpClk : StackRoom sClk 664 := by rw [hNeedEq] at hSpClkRaw; exact hSpClkRaw
    simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hok
    rcases ite_sol_cases hok with hMode1 | hNot01
    · have ⟨_, hMode1'⟩ := bind_require_ok hMode1
      have hD := tradeCore_mode1_side_delta mktK hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS
        hMktK' hOiClk (hDClk.cohL hCohL) (hDClk.cohS hCohS) hSpClk hMode1'
      exact (hDClk.trans hD).mono (by rw [hNeedEq]; omega)
    · by_cases hM23 : (s.readU8 (argsPtr + 8) == 2 || s.readU8 (argsPtr + 8) == 3) = true
      · simp only [hM23, ↓reduceIte] at hNot01
        have ⟨_, hM23Body⟩ := bind_require_ok hNot01
        have hMode23Eq : s.readU8 (argsPtr + 8) = 2 ∨ s.readU8 (argsPtr + 8) = 3 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hM23; exact hM23
        have hM23Clean : (do
            let oiSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)
            let rMktSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
            SolanaM.require (decide (oiSide > 0) && decide (s.readU64 (argsPtr + 16) ≤ oiSide)) PErr.invalidParams
            let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
            SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
            Program.requireKeyEq (s.readU64 (argsPtr + 0)) (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
            let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
            SolanaM.require (__do_lift == if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let slotBuy ← Program.findOrAllocLegSlot fSData (s.readU64 (argsPtr + 0)) (sClk.readU64 (mData + MktOff.marketId))
            let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
            SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false
            let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false
            let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
            let rawXfer ← Program.sideCapAndRedU64 oiSide rMktSide rSell (s.readU64 (argsPtr + 16))
            let rSell' := rSell - rawXfer
            if rSell' > 0 then do
              let adlSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.adlLong else MktOff.adlShort)
              let __do_lift ← Math.mulDiv64 rSell' adlSide ADL_ONE
              SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
            else pure ()
            Program.debitLegRaw mData fLData slotSell rawXfer curSlot
            if (s.readU8 (argsPtr + 8) == 2) = true then Program.applyExecSpread mData fSData fLData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
            else Program.applyExecSpread mData fLData fSData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
            let markP ← loadU64 mData MktOff.markPrice
            let __do_lift ← loadU64 mData MktOff.tradeFeeBps
            let fee ← Program.computeMarginReq (s.readU64 (argsPtr + 16)) markP __do_lift
            if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
            else pure ()
            Program.creditLegRaw mData fSData slotBuy (if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) rawXfer curSlot
            Program.requirePortfolioIm fSData (s.readU64 (argsPtr + 32)) curSlot
            if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != markP) = true then
              if ((s.readU8 (argsPtr + 8) == 2 && decide (s.readU64 (argsPtr + 24) < markP)) ||
                  (s.readU8 (argsPtr + 8) == 3 && decide (s.readU64 (argsPtr + 24) > markP))) = true then
                Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot
              else pure ()
            else pure ()
            Program.freeLegIfEmpty fLData slotSell) sClk = .ok () s' := by
          rcases ite_sol_cases hM23Body with hAct | hWd
          · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hAct with ⟨_, _, hT⟩; exact hT
          · exact hWd
        have hD := tradeCore_mode23_side_delta mktK hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS
          hmNW hDisjMKL hDisjMKS hMktK' hOiClk (hDClk.cohL hCohL) (hDClk.cohS hCohS) hSpClk hMode23Eq hM23Clean
        exact (hDClk.trans hD).mono (by rw [hNeedEq]; omega)
      · simp only [hM23, Bool.false_eq_true, ↓reduceIte] at hNot01; unfold SolanaM.fail at hNot01; cases hNot01

private theorem readU8_writeU64_same_p (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by rw [UInt64.add_assoc]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by rw [UInt64.add_assoc, UInt64.add_assoc]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm,
    beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  change ((v.toNat % 2 ^ 32) % 2 ^ 16) % 2 ^ 8 = v.toNat % 2 ^ 8
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]

private theorem cf_legCloseCapU64_c {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.legCloseCapU64 mD fD mid side s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.legCloseCapU64 at h
  rcases bind_pureM_ok (findLegLoop_pure fD mid 0) h with ⟨slot, _, h⟩
  rcases ite_sol_cases h with h1 | h1
  · rw [pure_ok_iff] at h1; rcases h1 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with h2 | h2
    · rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · have h2 := bind_loadU64_ok h2
      rcases ite_sol_cases h2 with h3 | h3
      · rw [pure_ok_iff] at h3; rcases h3 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
      · have h3 := bind_loadU64_ok h3; have h3 := bind_loadU64_ok h3
        rcases ite_sol_cases h3 with h4 | h4
        · rw [pure_ok_iff] at h4; rcases h4 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
        · rcases ite_sol_cases h4 with h5 | h5
          · rw [pure_ok_iff] at h5; rcases h5 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
          · rw [bind_ok_iff] at h5; rcases h5 with ⟨_, s1, hMd, hRet⟩
            rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
            have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64_ok_spec _ _ _ _ s s1 hSp.1 hMd
            exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩

private theorem tradeNettedCore_preserves_svm_side_sums (mktK : Pubkey)
    {dData mData fBuyer fSeller argsPtr : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hmNW : (s.readU64 (argsPtr + 0)).toNat + 32 ≤ 2 ^ 64)
    (hMkHi : STACK_MEM_HI.toNat ≤ (s.readU64 (argsPtr + 0)).toNat)
    (hDisjMKD : spansDisjoint dData DexOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKM : spansDisjoint mData MktOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKB : spansDisjoint fBuyer PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hDisjMKS : spansDisjoint fSeller PflOff.size (s.readU64 (argsPtr + 0)) 32)
    (hMktK : readPubkey s (s.readU64 (argsPtr + 0)) = mktK)
    (hPreOi : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
              (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohB : ∀ m, SvmPflMktCoherent m fBuyer s) (hCohS : ∀ m, SvmPflMktCoherent m fSeller s)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCoreSideDelta mktK dData mData fBuyer fSeller 2232 s s' := by
  let mktKeyPtr := s.readU64 (argsPtr + 0)
  have hMkNotFoot : ∀ x, inSpan mktKeyPtr 32 x → ¬ TradeCoreFootprint dData mData fBuyer fSeller x := fun x hx hf => by
    rcases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact not_inSpan_of_spansDisjoint hDisjMKD hx (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKD hx (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKD hx (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKD hx (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKM hx (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDisjMKB hx (h.subset_pfl hfB)
    · exact not_inSpan_of_spansDisjoint hDisjMKS hx (h.subset_pfl hfS)
  have hMkPres : ∀ {n} {sa sb : SvmState}, TradeCoreSideDelta mktK dData mData fBuyer fSeller n sa sb →
      readPubkey sb mktKeyPtr = readPubkey sa mktKeyPtr := fun hD =>
    readPubkey_eq_of_memEqRange hmNW fun x hx =>
      hD.memOut x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega) (hMkNotFoot x hx)
  have hStackWrite : ∀ (subArgs off : UInt64) (w : UInt64),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ 40 → 0 < w.toNat →
      ∀ x : UInt64, inSpan (subArgs + off) w x → x.toNat < STACK_MEM_HI.toNat := fun subArgs off w hSub hFit _ x hx => by
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hAdd : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (subArgs off v : UInt64) (st : SvmState),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ 40 →
      AccMemUnchanged st (st.writeU64 (subArgs + off) v) := fun subArgs off v st hSub hFit x hx => by
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hNW : (subArgs + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (subArgs + off) x v hNW fun hin => hx (hStackWrite subArgs off 8 hSub hFit (by decide) x hin)
  have hStackStore8 : ∀ (subArgs off : UInt64) (v : UInt8) (st : SvmState),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 1 ≤ 40 →
      AccMemUnchanged st (st.writeU8 (subArgs + off) v) := fun subArgs off v st hSub hFit x hx =>
    mem_writeU8_outside st (subArgs + off) x v fun hin => hx (hStackWrite subArgs off 1 hSub hFit (by decide) x hin)
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hD01 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfB hfS hA1 hSt1 hPreOi
  have hSp1 : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1.mono (by omega)) hCS
  have hD12 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfB hfS hA2 hSt2 ⟨hD01.oiLLeR', hD01.oiSLeR'⟩
  have hD02 := hD01.trans hD12
  have hSp2 : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubNat : (s2.stackSp - 40).toNat = s2.stackSp.toNat - 40 := by rw [u64_sub_toNat_noWrap (by have := hSp2.1; omega), h40]
  have hSubBound : (s2.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2.1; have := hSp2.2; omega
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA23 : AccMemUnchanged s2 s3 := by
    have h1 : AccMemUnchanged s2 s3b := by rw [hW1]; exact hStackStore64 (s2.stackSp - 40) 0 _ _ hSubBound (by decide)
    have h2 : AccMemUnchanged s3b s3c := by rw [hW2]; exact hStackStore64 (s2.stackSp - 40) 24 _ s3b hSubBound (by decide)
    have h3 : AccMemUnchanged s3c s3 := by rw [hW3]; exact hStackStore64 (s2.stackSp - 40) 32 _ s3c hSubBound (by decide)
    exact (h1.trans h2).trans h3
  have hS3SpEq : s3.stackSp = s2.stackSp - 40 := by rw [hW3, hW2, hW1]; rfl
  have hSt23 : StackStep s2 s3 40 := by
    unfold StackStep; rw [hS3SpEq, hSubNat]; have := hSp2.1; omega
  have hD23 := TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfB hfS hA23 hSt23 ⟨hD02.oiLLeR', hD02.oiSLeR'⟩
  have hD03 := hD02.trans hD23
  have hSp3 : StackRoom s3 2176 := hSt23.room_after (need := 2176) hSp2
  -- Track `subArgs + 0` stays `mktKeyPtr`
  have hSubArg0_2 : ∀ (st : SvmState) (v q : UInt64),
      st.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr →
      ((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU64 ((s2.stackSp - 40) + 16) q).readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by
    intro st v q hSt0
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
    have hNW16 : ((s2.stackSp - 40) + 16).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW8 : ((s2.stackSp - 40) + 8).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW0 : ((s2.stackSp - 40) + 0).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hN16 : ∀ x, inSpan ((s2.stackSp - 40) + 0) 8 x → ¬ inSpan ((s2.stackSp - 40) + 16) 8 x := fun x hx h => by
      unfold inSpan at hx h; rw [u64_add_toNat_noWrap (by omega)] at hx; rw [u64_add_toNat_noWrap (by omega)] at h; omega
    have hN8 : ∀ x, inSpan ((s2.stackSp - 40) + 0) 8 x → ¬ inSpan ((s2.stackSp - 40) + 8) 8 x := fun x hx h => by
      unfold inSpan at hx h; rw [u64_add_toNat_noWrap (by omega)] at hx; rw [u64_add_toNat_noWrap (by omega)] at h; omega
    rw [readU64_eq_of_memEqRange hNW0 (fun x hx => (mem_writeU64_outside_span _ _ x q hNW16 (hN16 x hx)).trans
      (mem_writeU64_outside_span st _ x v hNW8 (hN8 x hx))), hSt0]
  have hSubArg0_3 : ∀ (st : SvmState) (v q : UInt64) (aw : UInt8),
      st.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr →
      (((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU8 ((s2.stackSp - 40) + 9) aw).writeU64 ((s2.stackSp - 40) + 16) q).readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by
    intro st v q aw hSt0
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
    have hNW16 : ((s2.stackSp - 40) + 16).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW8 : ((s2.stackSp - 40) + 8).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW0 : ((s2.stackSp - 40) + 0).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hN16 : ∀ x, inSpan ((s2.stackSp - 40) + 0) 8 x → ¬ inSpan ((s2.stackSp - 40) + 16) 8 x := fun x hx h => by
      unfold inSpan at hx h; rw [u64_add_toNat_noWrap (by omega)] at hx; rw [u64_add_toNat_noWrap (by omega)] at h; omega
    have hN9 : ∀ x, inSpan ((s2.stackSp - 40) + 0) 8 x → x ≠ (s2.stackSp - 40) + 9 := fun x hx h => by
      unfold inSpan at hx; rw [h, u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hx; omega
    have hN8 : ∀ x, inSpan ((s2.stackSp - 40) + 0) 8 x → ¬ inSpan ((s2.stackSp - 40) + 8) 8 x := fun x hx h => by
      unfold inSpan at hx h; rw [u64_add_toNat_noWrap (by omega)] at hx; rw [u64_add_toNat_noWrap (by omega)] at h; omega
    rw [readU64_eq_of_memEqRange hNW0 (fun x hx => (mem_writeU64_outside_span _ _ x q hNW16 (hN16 x hx)).trans
      ((mem_writeU8_ne _ _ x aw (hN9 x hx)).trans (mem_writeU64_outside_span st _ x v hNW8 (hN8 x hx)))), hSt0]
  have hS3Arg0 : s3.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h0n : ((s2.stackSp - 40) + 0).toNat = (s2.stackSp - 40).toNat := by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [u64_add_toNat_noWrap (by rw [h0]; omega), h0]; omega
    have h24n : ((s2.stackSp - 40) + 24).toNat = (s2.stackSp - 40).toNat + 24 := by
      have h24 : (24 : UInt64).toNat = 24 := rfl; rw [u64_add_toNat_noWrap (by rw [h24]; omega), h24]
    have h32n : ((s2.stackSp - 40) + 32).toNat = (s2.stackSp - 40).toNat + 32 := by
      have h32 : (32 : UInt64).toNat = 32 := rfl; rw [u64_add_toNat_noWrap (by rw [h32]; omega), h32]
    have hNW32 : ((s2.stackSp - 40) + 32).toNat + 8 ≤ 2 ^ 64 := by rw [h32n]; omega
    have hNW24 : ((s2.stackSp - 40) + 24).toNat + 8 ≤ 2 ^ 64 := by rw [h24n]; omega
    have hNW0 : ((s2.stackSp - 40) + 0).toNat + 8 ≤ 2 ^ 64 := by rw [h0n]; omega
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hDisj32 : ∀ x, inSpan ((s2.stackSp - 40) + 0) 8 x → ¬ inSpan ((s2.stackSp - 40) + 32) 8 x := fun x hx h => by
      unfold inSpan at hx h; rw [h0n, h8n] at hx; rw [h32n, h8n] at h; omega
    have hDisj24 : ∀ x, inSpan ((s2.stackSp - 40) + 0) 8 x → ¬ inSpan ((s2.stackSp - 40) + 24) 8 x := fun x hx h => by
      unfold inSpan at hx h; rw [h0n, h8n] at hx; rw [h24n, h8n] at h; omega
    rw [hW3, hW2, hW1]
    rw [readU64_eq_of_memEqRange hNW0 (fun x hx =>
      (mem_writeU64_outside_span _ _ x _ hNW32 (hDisj32 x hx)).trans (mem_writeU64_outside_span _ _ x _ hNW24 (hDisj24 x hx)))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hModeAt8_2 : ∀ (st : SvmState) (v q : UInt64),
      ((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU64 ((s2.stackSp - 40) + 16) q).readU8 ((s2.stackSp - 40) + 8) = v.toUInt8 := by
    intro st v q
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h16 : (16 : UInt64).toNat = 16 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNW16 : ((s2.stackSp - 40) + 16).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW8 : ((s2.stackSp - 40) + 8).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNotIn16 : ¬ inSpan ((s2.stackSp - 40) + 16) 8 ((s2.stackSp - 40) + 8) := by
      unfold inSpan; rw [u64_add_toNat_noWrap (by omega)]
      have : ((s2.stackSp - 40) + 8).toNat = (s2.stackSp - 40).toNat + 8 := u64_add_toNat_noWrap (by omega)
      omega
    change ((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU64 ((s2.stackSp - 40) + 16) q).mem ((s2.stackSp - 40) + 8) = _
    rw [mem_writeU64_outside_span _ _ _ q hNW16 hNotIn16]
    exact readU8_writeU64_same_p st ((s2.stackSp - 40) + 8) v hNW8
  have hModeAt8_3 : ∀ (st : SvmState) (v q : UInt64) (aw : UInt8),
      (((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU8 ((s2.stackSp - 40) + 9) aw).writeU64 ((s2.stackSp - 40) + 16) q).readU8 ((s2.stackSp - 40) + 8) = v.toUInt8 := by
    intro st v q aw
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h16 : (16 : UInt64).toNat = 16 := rfl; have h9 : (9 : UInt64).toNat = 9 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNW16 : ((s2.stackSp - 40) + 16).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNW8 : ((s2.stackSp - 40) + 8).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    have hNotIn16 : ¬ inSpan ((s2.stackSp - 40) + 16) 8 ((s2.stackSp - 40) + 8) := by
      unfold inSpan; rw [u64_add_toNat_noWrap (by omega)]
      have : ((s2.stackSp - 40) + 8).toNat = (s2.stackSp - 40).toNat + 8 := u64_add_toNat_noWrap (by omega)
      omega
    have hNe9 : (s2.stackSp - 40) + 8 ≠ (s2.stackSp - 40) + 9 := fun heq => by
      have hNat := congrArg UInt64.toNat heq; rw [u64_add_toNat_noWrap (by omega)] at hNat
      have : ((s2.stackSp - 40) + 9).toNat = (s2.stackSp - 40).toNat + 9 := u64_add_toNat_noWrap (by omega)
      omega
    change (((st.writeU64 ((s2.stackSp - 40) + 8) v).writeU8 ((s2.stackSp - 40) + 9) aw).writeU64 ((s2.stackSp - 40) + 16) q).mem ((s2.stackSp - 40) + 8) = _
    rw [mem_writeU64_outside_span _ _ _ q hNW16 hNotIn16, mem_writeU8_ne _ _ _ aw hNe9]
    exact readU8_writeU64_same_p st ((s2.stackSp - 40) + 8) v hNW8
  have hCfArg0 : ∀ {sa sb : SvmState} {n},
      CallerFramePres n sa sb →
      sa.stackSp.toNat ≤ (s2.stackSp - 40).toNat →
      sa.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr →
      sb.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := fun {sa sb n} hCf hSpLe hA0 => by
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have hP0 : ((s2.stackSp - 40) + 0).toNat = (s2.stackSp - 40).toNat := by
      rw [u64_add_toNat_noWrap (by rw [h0n]; omega), h0n, Nat.add_zero]
    exact (hCf.readU64_eq (by rw [hP0]; exact hSpLe) (by rw [hP0]; omega)).trans hA0
  have hTradeCoreStep : ∀ (v : UInt64) (q : UInt64) (st se : SvmState) (nBefore : Nat),
      TradeCoreSideDelta mktK dData mData fBuyer fSeller nBefore s st →
      st.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr →
      readPubkey st mktKeyPtr = mktK →
      StackRoom st 736 →
      st.stackSp.toNat ≤ (s2.stackSp - 40).toNat →
      (v = 0 ∨ v = 3) →
      (do storeU64 (s2.stackSp - 40) 8 v
          storeU64 (s2.stackSp - 40) 16 q
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)) st = .ok () se →
      TradeCoreSideDelta mktK dData mData fBuyer fSeller (nBefore + tradeCoreStackNeed (v.toUInt8)) s se ∧
      se.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr ∧
      readPubkey se mktKeyPtr = mktK ∧
      se.stackSp.toNat ≤ (s2.stackSp - 40).toNat ∧
      StackStep st se (tradeCoreStackNeed (v.toUInt8)) := fun v q st se nBefore hDSt hArg0 hMkSt hSpSt hSpLe hv hvRun => by
    rw [bind_ok_iff] at hvRun; rcases hvRun with ⟨_, sa, hW1, hvRun⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hvRun; rcases hvRun with ⟨_, sb, hW2, hTC⟩; rw [storeU64_ok_iff] at hW2
    have hAw : AccMemUnchanged st sb := by
      have h1 : AccMemUnchanged st sa := by rw [hW1]; exact hStackStore64 _ 8 v st hSubBound (by decide)
      have h2 : AccMemUnchanged sa sb := by rw [hW2]; exact hStackStore64 _ 16 q sa hSubBound (by decide)
      exact h1.trans h2
    have hSbSpEq : sb.stackSp = st.stackSp := by rw [hW2, hW1]; rfl
    have hStW : StackStep st sb 0 := by unfold StackStep; rw [hSbSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hDb := hDSt.trans (TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfB hfS hAw hStW ⟨hDSt.oiLLeR', hDSt.oiSLeR'⟩)
    have hSbArg0 : sb.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by rw [hW2, hW1]; exact hSubArg0_2 st v q hArg0
    have hSbMode : sb.readU8 ((s2.stackSp - 40) + 8) = v.toUInt8 := by rw [hW2, hW1]; exact hModeAt8_2 st v q
    have hSbMk : readPubkey sb mktKeyPtr = mktK :=
      (readPubkey_eq_of_memEqRange hmNW fun x hx => hAw x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMkSt
    have hNeedLt : tradeCoreStackNeed (sb.readU8 ((s2.stackSp - 40) + 8)) ≤ 736 := by
      rw [hSbMode]; rcases hv with rfl | rfl <;> decide
    have hSpSb : StackRoom sb 736 := by unfold StackRoom at hSpSt ⊢; rw [hSbSpEq]; exact hSpSt
    have hCfTC := cf_tradeCore hd hm hfB hfS (hSpSb.mono hNeedLt) hTC
    have hDTC := tradeCore_preserves_svm_side_sums mktK hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS
      (by rw [hSbArg0]; exact hmNW) (by rw [hSbArg0]; exact hMkHi)
      (by rw [hSbArg0]; exact hDisjMKD) (by rw [hSbArg0]; exact hDisjMKM)
      (by rw [hSbArg0]; exact hDisjMKB) (by rw [hSbArg0]; exact hDisjMKS)
      (by rw [hSbArg0]; exact hSbMk) ⟨hDb.oiLLeR', hDb.oiSLeR'⟩ (hDb.cohL hCohB) (hDb.cohS hCohS)
      (hSpSb.mono (by omega)) hTC
    rw [hSbMode] at hDTC
    refine ⟨(hDb.trans hDTC).mono (by omega),
            hCfArg0 hCfTC (by rw [hSbSpEq]; exact hSpLe) hSbArg0,
            (hMkPres hDTC).trans hSbMk,
            Nat.le_trans (by have := hDTC.st.2; rw [hSbSpEq] at this; exact this) hSpLe,
            by have := hDTC.st; unfold StackStep at this ⊢; rw [hSbSpEq] at this; exact this⟩
  have hPhase3 : ∀ (rem2 : UInt64) (st : SvmState),
      TradeCoreSideDelta mktK dData mData fBuyer fSeller 1496 s st →
      st.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr →
      readPubkey st mktKeyPtr = mktK →
      StackRoom st 736 →
      st.stackSp.toNat ≤ (s2.stackSp - 40).toNat →
      (if rem2 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem2
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' →
      TradeCoreSideDelta mktK dData mData fBuyer fSeller 2232 s s' := fun rem2 st hDSt hArg0 hMkSt hSpSt hSpLe hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · exact (hTradeCoreStep 0 rem2 st s' 1496 hDSt hArg0 hMkSt (hSpSt.mono (by omega)) hSpLe (Or.inl rfl) hPos).1.mono
        (by simp [tradeCoreStackNeed])
    · rw [pure_ok_iff] at hZero; rcases hZero with ⟨_, hs'⟩; subst s'; exact hDSt.mono (by omega)
  have hPhase2 : ∀ (rem1 : UInt64) (st : SvmState),
      TradeCoreSideDelta mktK dData mData fBuyer fSeller 776 s st →
      st.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr →
      readPubkey st mktKeyPtr = mktK →
      StackRoom st 1456 →
      st.stackSp.toNat ≤ (s2.stackSp - 40).toNat →
      (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
        let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 (s2.stackSp - 40) 8 2
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remS then rem1 else remS)
          Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remS then rem1 else remS))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if remB > 0 then do
          storeU64 (s2.stackSp - 40) 8 3
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB)
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remB then rem1 else remB))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if rem1 > 0 then do
          storeU64 (s2.stackSp - 40) 8 0
          storeU64 (s2.stackSp - 40) 16 rem1
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
        else pure ()
      else if rem1 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem1
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' →
      TradeCoreSideDelta mktK dData mData fBuyer fSeller 2232 s s' := fun rem1 st hDSt hArg0 hMkSt hSpSt hSpLe hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨remS, sa, hRS, hPos⟩
      have hCfa := cf_legCloseCapU64_c (hSpSt.mono (by omega)) hRS
      have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sa (hSpSt.mono (by omega)) hRS
      have hDsa := hDSt.trans (TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfB hfS hAa hSta ⟨hDSt.oiLLeR', hDSt.oiSLeR'⟩)
      have hSpa : StackRoom sa 1448 := hSta.room_after (need := 1448) hSpSt
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨remB, sb, hRB, hPos⟩
      have hCfb := cf_legCloseCapU64_c (hSpa.mono (by omega)) hRB
      have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb (hSpa.mono (by omega)) hRB
      have hDsb := hDsa.trans (TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfB hfS hAb hStb ⟨hDsa.oiLLeR', hDsa.oiSLeR'⟩)
      have hSpb : StackRoom sb 1440 := hStb.room_after (need := 1440) hSpa
      have hAab := hAa.trans hAb
      have hSpLeB : sb.stackSp.toNat ≤ (s2.stackSp - 40).toNat := by have := hSta.2; have := hStb.2; omega
      have hArg0b : sb.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := hCfArg0 (hCfa.trans hCfb) hSpLe hArg0
      have hMkb : readPubkey sb mktKeyPtr = mktK :=
        (readPubkey_eq_of_memEqRange hmNW fun x hx => hAab x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMkSt
      rcases ite_sol_cases hPos with hS | hNotS
      · rw [bind_ok_iff] at hS; rcases hS with ⟨_, sc, hW1, hS⟩; rw [storeU64_ok_iff] at hW1
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, sd, hW2, hS⟩; rw [storeU64_ok_iff] at hW2
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, se, hTC, hTail⟩
        have hAw1 : AccMemUnchanged sb sc := by rw [hW1]; exact hStackStore64 _ 8 2 sb hSubBound (by decide)
        have hAw2 : AccMemUnchanged sc sd := by rw [hW2]; exact hStackStore64 _ 16 _ sc hSubBound (by decide)
        have hAw : AccMemUnchanged sb sd := hAw1.trans hAw2
        have hSdSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
        have hStW : StackStep sb sd 0 := by unfold StackStep; rw [hSdSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        have hDsd := hDsb.trans (TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfB hfS hAw hStW ⟨hDsb.oiLLeR', hDsb.oiSLeR'⟩)
        have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
        have hSdArg0 : sd.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by rw [hW2, hW1]; exact hSubArg0_2 sb 2 _ hArg0b
        have hMode2 : sd.readU8 ((s2.stackSp - 40) + 8) = 2 := by rw [hW2, hW1]; exact hModeAt8_2 sb 2 _
        have hSdMk : readPubkey sd mktKeyPtr = mktK :=
          (readPubkey_eq_of_memEqRange hmNW fun x hx => hAw x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMkb
        have hNeed2 : tradeCoreStackNeed (sd.readU8 ((s2.stackSp - 40) + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hMode2]; rfl
        have hCfTC := cf_tradeCore hd hm hfS hfB (by rw [hNeed2]; exact hSpd.mono (by omega)) hTC
        have hPTC := (tradeCore_preserves_svm_side_sums mktK hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS)
          (by rw [hSdArg0]; exact hmNW) (by rw [hSdArg0]; exact hMkHi)
          (by rw [hSdArg0]; exact hDisjMKD) (by rw [hSdArg0]; exact hDisjMKM)
          (by rw [hSdArg0]; exact hDisjMKS) (by rw [hSdArg0]; exact hDisjMKB)
          (by rw [hSdArg0]; exact hSdMk) ⟨hDsd.oiLLeR', hDsd.oiSLeR'⟩ (hDsd.cohS hCohS) (hDsd.cohL hCohB)
          (by rw [hNeed2]; exact hSpd.mono (by omega)) hTC).symm_pfl
        rw [hNeed2] at hPTC
        have hDse := (hDsd.trans hPTC).mono (by omega : _ ≤ 1496)
        have hSpLeE : se.stackSp.toNat ≤ (s2.stackSp - 40).toNat := Nat.le_trans (by rw [← hSdSpEq]; exact hPTC.st.2) hSpLeB
        have hArg0e := hCfArg0 hCfTC (by rw [hSdSpEq]; exact hSpLeB) hSdArg0
        exact hPhase3 _ se hDse hArg0e ((hMkPres hPTC).trans hSdMk) (hPTC.st.room_after (need := 736) hSpd) hSpLeE hTail
      · rcases ite_sol_cases hNotS with hB | hSkip
        · rw [bind_ok_iff] at hB; rcases hB with ⟨_, sc, hW1, hB⟩; rw [storeU64_ok_iff] at hW1
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, sd, hW2, hB⟩; rw [storeU64_ok_iff] at hW2
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, se, hTC, hTail⟩
          have hRun3 : (do storeU64 (s2.stackSp - 40) 8 3
                           storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB)
                           Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)) sb = .ok () se := by
            rw [bind_ok_iff]; refine ⟨(), sc, (storeU64_ok_iff ..).mpr hW1, ?_⟩
            rw [bind_ok_iff]; exact ⟨(), sd, (storeU64_ok_iff ..).mpr hW2, hTC⟩
          have ⟨hDse, hArg0e, hMke, hSpLeE, hStSe⟩ := hTradeCoreStep 3 _ sb se 792 (hDsb.mono (by omega)) hArg0b hMkb
            (hSpb.mono (by omega)) hSpLeB (Or.inr rfl) hRun3
          have hStSe704 : StackStep sb se 704 := by
            have hN3 : tradeCoreStackNeed (3 : UInt64).toUInt8 = 704 := by decide
            rw [← hN3]; exact hStSe
          exact hPhase3 _ se (hDse.mono (by simp [tradeCoreStackNeed])) hArg0e hMke (hStSe704.room_after (need := 736) hSpb) hSpLeE hTail
        · exact hPhase3 rem1 sb (hDsb.mono (by omega)) hArg0b hMkb (hSpb.mono (by omega)) hSpLeB hSkip
    · exact hPhase3 rem1 st (hDSt.mono (by omega)) hArg0 hMkSt (hSpSt.mono (by omega)) hSpLe hZero
  -- Phase 1 (`cBoth > 0`, mode 1 flip `fSeller`/`fBuyer`) followed by `hPhase2`
  rcases ite_sol_cases hok with hBoth | hNoBoth
  · rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4a, hW1, hBoth⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4b, hW2, hBoth⟩; rw [storeU8_ok_iff] at hW2
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4c, hW3, hBoth⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4, hTC1, hTail⟩
    have hAw1 : AccMemUnchanged s3 s4a := by rw [hW1]; exact hStackStore64 _ 8 1 s3 hSubBound (by decide)
    have hAw2 : AccMemUnchanged s4a s4b := by rw [hW2]; exact hStackStore8 _ 9 _ s4a hSubBound (by decide)
    have hAw3 : AccMemUnchanged s4b s4c := by rw [hW3]; exact hStackStore64 _ 16 _ s4b hSubBound (by decide)
    have hAw : AccMemUnchanged s3 s4c := (hAw1.trans hAw2).trans hAw3
    have h4cSpEq : s4c.stackSp = s3.stackSp := by rw [hW3, hW2, hW1]; rfl
    have hStW : StackStep s3 s4c 0 := by unfold StackStep; rw [h4cSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hD04c := hD03.trans (TradeCoreSideDelta.of_accMem (dData := dData) mktK hm hfB hfS hAw hStW ⟨hD03.oiLLeR', hD03.oiSLeR'⟩)
    have hSp4c : StackRoom s4c 2176 := hStW.room_after (need := 2176) hSp3
    have h4cArg0 : s4c.readU64 ((s2.stackSp - 40) + 0) = mktKeyPtr := by rw [hW3, hW2, hW1]; exact hSubArg0_3 s3 1 _ _ hS3Arg0
    have hMode1 : s4c.readU8 ((s2.stackSp - 40) + 8) = 1 := by rw [hW3, hW2, hW1]; exact hModeAt8_3 s3 1 _ _
    have hMk4c : readPubkey s4c mktKeyPtr = mktK :=
      (readPubkey_eq_of_memEqRange hmNW fun x hx => hAw x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans
      ((readPubkey_eq_of_memEqRange hmNW fun x hx => (hA1.trans (hA2.trans hA23)) x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMktK)
    have hNeed1 : tradeCoreStackNeed (s4c.readU8 ((s2.stackSp - 40) + 8)) = 704 := by unfold tradeCoreStackNeed; rw [hMode1]; rfl
    have hCfTC1 := cf_tradeCore hd hm hfS hfB (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1
    have hPTC1 := (tradeCore_preserves_svm_side_sums mktK hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS)
      (by rw [h4cArg0]; exact hmNW) (by rw [h4cArg0]; exact hMkHi)
      (by rw [h4cArg0]; exact hDisjMKD) (by rw [h4cArg0]; exact hDisjMKM)
      (by rw [h4cArg0]; exact hDisjMKS) (by rw [h4cArg0]; exact hDisjMKB)
      (by rw [h4cArg0]; exact hMk4c) ⟨hD04c.oiLLeR', hD04c.oiSLeR'⟩ (hD04c.cohS hCohS) (hD04c.cohL hCohB)
      (by rw [hNeed1]; exact hSp4c.mono (by omega)) hTC1).symm_pfl
    rw [hNeed1] at hPTC1
    have hSpLe4c : s4c.stackSp.toNat ≤ (s2.stackSp - 40).toNat := by rw [h4cSpEq, hS3SpEq]; exact Nat.le_refl _
    have hSpLe4 : s4.stackSp.toNat ≤ (s2.stackSp - 40).toNat := by
      have h4 := hPTC1.st.2; rw [h4cSpEq, hS3SpEq] at h4; exact h4
    have hArg04 := hCfArg0 hCfTC1 hSpLe4c h4cArg0
    exact hPhase2 _ s4 ((hD04c.trans hPTC1).mono (by omega)) hArg04 ((hMkPres hPTC1).trans hMk4c)
      (hPTC1.st.room_after (need := 1456) (hSp4c.mono (by omega))) hSpLe4 hTail
  · have hMk3 : readPubkey s3 mktKeyPtr = mktK :=
      (readPubkey_eq_of_memEqRange hmNW fun x hx => (hA1.trans (hA2.trans hA23)) x (fun hlt => by have := Nat.le_trans hMkHi hx.1; omega)).trans hMktK
    exact hPhase2 _ s3 (hD03.mono (by omega)) hS3Arg0 hMk3 (hSp3.mono (by omega)) (by rw [hS3SpEq]; exact Nat.le_refl _) hNoBoth

/-! #### Section 5.3: Chain-Level Lifting & Compiled Handler Preservation (`Op 10`, `Op 11`, `Op 12`, `Op 19`, `Op 23`) -/

/-- Global portfolio-leg coherence across EVERY market on the DEX (`∀ mktKey, ChainMktLegCoherent df c mktKey`). -/
def ChainAllPflLegCoherent (df : DeploymentFacts) (c : Chain) : Prop :=
  ∀ pKey p slotIdx, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
    slotIdx < MAX_LEGS.toNat → acctLegActive p slotIdx ≠ 0 →
    ((acctLegSide p slotIdx = SIDE_FLAT ∧ acctLegRawBasis p slotIdx = 0) ∨
     ((acctLegSide p slotIdx = SIDE_LONG ∨ acctLegSide p slotIdx = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p slotIdx).toNat))

theorem chainAllPflLegCoherent_to_mkt {df : DeploymentFacts} {c : Chain}
    (hCoh : ChainAllPflLegCoherent df c) (mktKey : Pubkey) : ChainMktLegCoherent df c mktKey :=
  fun pKey p i hP hLP hDP hi hAct _ => hCoh pKey p i hP hLP hDP hi hAct

theorem chainAllPflLegCoherent_established_at_genesis {df : DeploymentFacts} {c : Chain}
    (hNoPfl : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → False) :
    ChainAllPflLegCoherent df c := fun pKey p _ hP hLP hDP =>
  False.elim (hNoPfl pKey p hP hLP hDP)

/-- DEX-wide side-sum invariant: `ChainMktSideRawSumInv df c mk pflKeys` holds for EVERY live `df` market `mk`. -/
def ChainAllMktsSideRawSumInv (df : DeploymentFacts) (c : Chain) (pflKeys : List Pubkey) : Prop :=
  pflKeys.Nodup ∧
  (∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys) ∧
  (∀ mk m, c.accts mk = some m → isLiveMktAcct df.percProgId m → acctMktDex m = df.dexKey →
    ChainMktSideRawSumInv df c mk pflKeys)

/-! ##### 5.3.1 Shared Serialization & Commit Bridges (`signers` generic) -/

theorem txSlot_disj_data_any {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (pid : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hNDi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {li lj : UInt64} (hli : li.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hlj : lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) li
                  (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj := by
  have hd := serializeTx_nonDup_disj_slots c metas signers ix pid hB hi hj hne hNDi hNDj
  have h1 := (serializeTx_slot_info c metas signers ix pid hB hi hNDi).2.1
  have h2 := (serializeTx_slot_info c metas signers ix pid hB hj hNDj).2.1
  have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
  have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  unfold spansDisjoint; rcases hd with h | h; exact Or.inl (by omega); exact Or.inr (by omega)

theorem txSlot_dataPtr_ge_accLo {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (pid : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat := by
  have hI := serializeTx_slot_info c metas signers ix pid hB hj hNDj
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  omega

theorem txSlot_spanValid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (pid : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {a : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some a) {sz : UInt64} (hSz : a.data.size = sz.toNat) :
    SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz := by
  have hI := serializeTx_slot_info c metas signers ix pid hB hj hNDj
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hGet]
  change ACC_MEM_LO.toNat ≤ _ ∧ _ + 88 + (c.acctOrEmpty _).data.size + _ < _ ∧ _ at hI
  rw [hOr, hSz] at hI
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

private theorem txSlot_keyPtr_bounds {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (pid : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    STACK_MEM_HI.toNat ≤ (AccountView.keyPtr p).toNat ∧ (AccountView.keyPtr p).toNat + 32 ≤ 2 ^ 64 := by
  have hI := serializeTx_slot_info c metas signers ix pid hB hj hNDj
  have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

private theorem txSlot_legOff_eq {fData : Ptr} (hf : PflPtrValid fData) {j : Nat} (hj : j < 8) {o : UInt64} (ho : o.toNat < 104) :
    Program.legPtrAt fData (UInt64.ofNat j) + o = fData + UInt64.ofNat (legOffNat j + o.toNat) := by
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl
  have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : PflOff.size.toNat = 976 := rfl
  have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSzP] at this; exact this
  apply UInt64.toNat_inj.mp
  have hLpE : (Program.legPtrAt fData (UInt64.ofNat j)).toNat = fData.toNat + 144 + j * 104 := by
    unfold Program.legPtrAt
    have hm1 : (UInt64.ofNat j * PflOff.legStride).toNat = j * 104 := by
      rw [UInt64.toNat_mul, UInt64.toNat_ofNat', hStrP, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]; omega),
        u64_add_toNat_noWrap (by rw [hHdrP]; omega), hm1, hHdrP]
  have hNW1 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + o.toNat < 2 ^ 64 := by omega
  have hNW2 : fData.toNat + (legOffNat j + o.toNat) < 2 ^ 64 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
  rw [u64_add_toNat_noWrap hNW1, hLpE, u64_add_ofNat_toNat_noWrap hNW2]; unfold legOffNat; rw [hHdrP, hStrP]; omega

theorem txSlot_pfl_sum_count_coh_pre
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLiveP : isLivePflAcct df.percProgId p)
    (hDexP : acctPflDex p = df.dexKey) {s : SvmState}
    (hAgree : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) PflOff.size x →
      s.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
    (∀ mktK sd, svmPflSum mktK sd fData s = sumN (legSideRawBasis df c mktK sd (metas[j]'hj).key) MAX_LEGS.toNat) ∧
    (∀ mktK, svmPflCount mktK fData s = countN (legOpenBool df c mktK (metas[j]'hj).key) MAX_LEGS.toNat) ∧
    (ChainAllPflLegCoherent df c → ∀ mktK, SvmPflMktCoherent mktK fData s) := by
  intro fData
  have hf := txSlot_spanValid df.percProgId hB hj hNDj hGet (sz := PflOff.size) hLiveP.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl
  have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : PflOff.size.toNat = 976 := rfl
  have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSzP] at this; exact this
  have hRd8' : ∀ idx < 8, ∀ o : UInt64, o.toNat < 104 →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayRead p.data (legOffNat idx + o.toNat) := fun idx hi o ho => by
    have hFit : legOffNat idx + o.toNat < 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [txSlot_legOff_eq hf hi ho]
    have hNWu : (fData + UInt64.ofNat (legOffNat idx + o.toNat)).toNat = fData.toNat + (legOffNat idx + o.toNat) :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hxIn : inSpan fData PflOff.size (fData + UInt64.ofNat (legOffNat idx + o.toNat)) :=
      ⟨by rw [hNWu]; omega, by rw [hNWu, hSzP]; omega⟩
    change s.mem _ = _
    rw [hAgree _ hxIn]
    have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + o.toNat))
      (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  have hRd64' : ∀ idx < 8, ∀ o : UInt64, o.toNat + 8 ≤ 104 →
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + o) = byteArrayReadU64 p.data (legOffNat idx + o.toNat) := fun idx hi o ho => by
    have hFit : legOffNat idx + o.toNat + 8 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP]; omega
    rw [txSlot_legOff_eq hf hi (by omega)]
    have hNW : (fData + UInt64.ofNat (legOffNat idx + o.toNat)).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
    rw [readU64_eq_of_memEqRange hNW fun x hx => hAgree x (hf.inSpan_sub (off := UInt64.ofNat (legOffNat idx + o.toNat)) (w := 8)
      (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSzP]; change _ + 8 ≤ 976; exact hFit) hx)]
    have hS := serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + o.toNat))
      (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  have hRdPk' : ∀ idx < 8,
      readPubkey s (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) = acctLegMarket p idx := fun idx hi => by
    have hMO : LegOff.market.toNat = 16 := rfl
    have hFit : legOffNat idx + LegOff.market.toNat + 32 ≤ 976 := by unfold legOffNat; rw [hHdrP, hStrP, hMO]; omega
    rw [txSlot_legOff_eq hf hi (by decide)]
    have hNW : (fData + UInt64.ofNat (legOffNat idx + LegOff.market.toNat)).toNat + 32 ≤ 2 ^ 64 := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
    rw [readPubkey_eq_of_memEqRange hNW fun x hx => hAgree x (hf.inSpan_sub (off := UInt64.ofNat (legOffNat idx + LegOff.market.toNat)) (w := 32)
      (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSzP]; change _ + 32 ≤ 976; exact hFit) hx)]
    have hS := serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hj hNDj hGet (UInt64.ofNat (legOffNat idx + LegOff.market.toNat))
      (by rw [hLiveP.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hFit)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hS
  have hLiveB : isLiveDexPflBool df p = true := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP, hDexP⟩
  refine ⟨fun mktK sd => sumN_congr _ _ 8 fun idx hi => ?_,
          fun mktK => countN_congr _ _ 8 fun idx hi => ?_,
          fun hCoh mktK idx hi hAct _ => ?_⟩
  · unfold svmLegSideRaw legSideRawBasis; dsimp only
    rw [hGet, hRd8' idx hi LegOff.active (by decide), hRd8' idx hi LegOff.side (by decide),
        hRdPk' idx hi, hRd64' idx hi LegOff.rawBasis (by decide)]
    change (if _ then _ else _) = if _ then _ else _
    simp only [hLiveB, Bool.true_and]; rfl
  · unfold svmLegOpen legOpenBool; dsimp only
    rw [hGet, hRd8' idx hi LegOff.active (by decide), hRd8' idx hi LegOff.side (by decide),
        hRdPk' idx hi, hRd64' idx hi LegOff.rawBasis (by decide)]
    simp only [hLiveB, Bool.true_and]; rfl
  · rw [hRd8' idx hi LegOff.active (by decide)] at hAct
    rw [hRd8' idx hi LegOff.side (by decide), hRd64' idx hi LegOff.rawBasis (by decide)]
    exact hCoh (metas[j]'hj).key p idx hGet hLiveP hDexP hi hAct

theorem commitTx_pfl_sum_count_coh_post
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p p' : ChainAcct} (hGet : c.accts (metas[j]'hj).key = some p) (hLiveP : isLivePflAcct df.percProgId p)
    {sPost : SvmState}
    (hCommit : (commitTx c metas signers sPost).accts (metas[j]'hj).key = some p')
    (_hSz' : p'.data.size = p.data.size)
    (hByte' : ∀ i < p.data.size, byteArrayRead p'.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hU64' : ∀ off, off + 8 ≤ p.data.size → byteArrayReadU64 p'.data off = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hPk' : ∀ off, off + 32 ≤ p.data.size → byteArrayReadPubkey p'.data off = readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off))
    (hLiveP' : isLivePflAcct df.percProgId p') (hDexP' : acctPflDex p' = df.dexKey) :
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
    let c' := commitTx c metas signers sPost
    (∀ mktK sd, sumN (legSideRawBasis df c' mktK sd (metas[j]'hj).key) MAX_LEGS.toNat = svmPflSum mktK sd fData sPost) ∧
    (∀ mktK, countN (legOpenBool df c' mktK (metas[j]'hj).key) MAX_LEGS.toNat = svmPflCount mktK fData sPost) ∧
    ((∀ mktK, SvmPflMktCoherent mktK fData sPost) →
      ∀ idx < MAX_LEGS.toNat, acctLegActive p' idx ≠ 0 →
        ((acctLegSide p' idx = SIDE_FLAT ∧ acctLegRawBasis p' idx = 0) ∨
         ((acctLegSide p' idx = SIDE_LONG ∨ acctLegSide p' idx = SIDE_SHORT) ∧ 0 < (acctLegRawBasis p' idx).toNat))) := by
  intro fData c'
  have hf := txSlot_spanValid df.percProgId hB hj hNDj hGet (sz := PflOff.size) hLiveP.2.1
  have hHdrP : PflOff.headerSize.toNat = 144 := rfl
  have hStrP : PflOff.legStride.toNat = 104 := rfl
  have hSzP : p.data.size = 976 := hLiveP.2.1
  have hActEq : ∀ idx < 8, acctLegActive p' idx = sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.active) := fun idx hi => by
    unfold acctLegActive; have hLA : LegOff.active.toNat = 0 := rfl
    rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; omega), txSlot_legOff_eq hf hi (by decide)]; rfl
  have hSideEq : ∀ idx < 8, acctLegSide p' idx = sPost.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.side) := fun idx hi => by
    unfold acctLegSide; have hLS : LegOff.side.toNat = 1 := rfl
    rw [hByte' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 1 < _; omega), txSlot_legOff_eq hf hi (by decide)]; rfl
  have hRawEq : ∀ idx < 8, acctLegRawBasis p' idx = sPost.readU64 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.rawBasis) := fun idx hi => by
    unfold acctLegRawBasis; rw [hU64' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega), txSlot_legOff_eq hf hi (by decide)]
  have hMktEq : ∀ idx < 8, acctLegMarket p' idx = readPubkey sPost (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market) := fun idx hi => by
    unfold acctLegMarket; have hMO : LegOff.market.toNat = 16 := rfl
    rw [hPk' _ (by unfold legOffNat; rw [hSzP, hHdrP, hStrP, hMO]; omega), txSlot_legOff_eq hf hi (by decide)]
  have hLiveB : isLiveDexPflBool df p' = true := isLiveDexPflBool_eq_true_iff.mpr ⟨hLiveP', hDexP'⟩
  refine ⟨fun mktK sd => sumN_congr _ _ 8 fun idx hi => ?_,
          fun mktK => countN_congr _ _ 8 fun idx hi => ?_,
          fun hCoh idx hi hAct => ?_⟩
  · unfold legSideRawBasis svmLegSideRaw; dsimp only [c']
    rw [hCommit]; dsimp only
    rw [hActEq idx hi, hSideEq idx hi, hMktEq idx hi, hRawEq idx hi]
    simp only [hLiveB, Bool.true_and]
  · unfold legOpenBool svmLegOpen; dsimp only [c']
    rw [hCommit]; dsimp only
    rw [hActEq idx hi, hSideEq idx hi, hMktEq idx hi, hRawEq idx hi]
    simp only [hLiveB, Bool.true_and]
  · rw [hActEq idx hi] at hAct
    rw [hSideEq idx hi, hRawEq idx hi]
    exact hCoh (readPubkey sPost (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.market)) idx hi hAct rfl

theorem commitTx_clean_accts_of_mem_outside
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} (Dirty : Pubkey → Prop)
    (hCleanMem : ∀ (j : Nat) (hj : j < metas.length), ¬ Dirty (metas[j]'hj).key →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : UInt64, inSpanNat (p + 40) (48 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    let c' := commitTx c metas signers sPost
    (∀ k a, ¬ Dirty k → c.accts k = some a → c'.accts k = some a) ∧
    (∀ k p, ¬ Dirty k → c'.accts k = some p → 0 < p.data.size → c.accts k = some p) := by
  intro c'
  have hKeep : ∀ k a, ¬ Dirty k → c.accts k = some a → c'.accts k = some a := fun k a hND hOld =>
    commitTx_acct_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k a hB hOld
      fun j hj hkj hnd => by
        have hOr : (c.acctOrEmpty (metas[j]'hj).key).data.size = a.data.size := by
          unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hM := hCleanMem j hj (by rw [hkj]; exact hND) hnd
        rwa [hOr] at hM
  refine ⟨hKeep, fun k p hND hPost hPos => ?_⟩
  cases hPre : c.accts k with
  | some a =>
    have hEq := hKeep k a hND hPre
    rw [hEq] at hPost; cases hPost; rfl
  | none =>
    exfalso
    by_cases hWrt : metaIsWritable metas k = true
    · obtain ⟨j, hj, hkj, hnd, hC⟩ := commitTx_writable_slot c metas signers sPost hWrt
      have hSz0 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by
        rw [hkj]; unfold Chain.acctOrEmpty; rw [hPre]; rfl
      have hMem := hCleanMem j hj (by rw [hkj]; exact hND) hnd
      rw [hSz0] at hMem
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
      have hPHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 0 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
        have := hI.2.1; rw [hSz0] at this; exact this
      have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
      have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hMem x (by
          unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; rw [hP80] at hx; rw [hP40]; omega)
      rw [hC] at hPost; cases hPost
      have hSzOut : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data.size = 0 := by
        rw [readChainAcctFromSlot_size, hLenEq, serializeTx_slot_accDataLen c metas signers ix df.percProgId hB hj hnd, hSz0]; rfl
      omega
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hPre] at hPost; cases hPost

theorem slot_checkOwnedMagic_of_mem_eq
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {s : SvmState} {exactLen : UInt64} {magic : UInt32} (hLenGe4 : 4 ≤ exactLen.toNat)
    (hAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 92 x →
      s.mem x = (serializeTx c metas signers ix progId).mem x)
    (hCheck : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) exactLen magic s = .ok () s)
    (hPidAgree : readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = progId) :
    ∃ a : ChainAcct, c.accts (metas[j]'hj).key = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ byteArrayReadU32 a.data 0 = magic := by
  have ⟨hOwn, hLen, hMag, _⟩ := (prog_checkOwnedMagic_ok_iff ..).mp hCheck
  have hOwn' : accOwner s (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = progId := hOwn.trans hPidAgree
  exact checkOwnedExactMagic_chain_facts_of_mem_eq hB hj hNDj hLenGe4 hAgree hOwn' hLen (by rwa [u64_add_0] at hMag)

theorem serializeTx_pidPtr_agree {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {s : SvmState}
    (hMem : ∀ x, inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) 32 x →
      s.mem x = (serializeTx c metas signers ix progId).mem x) :
    readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = progId := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hNo := hv.noWrap
  have hPid := serializeTx_progId_eq c metas signers ix progId hB
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAf : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (txAccSpecs c metas signers).length).toNat = _
    exact hv.accPtr_toNat (Nat.le_refl _)
  have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by
    have := hB.2.2
    have : ix.size < 2 ^ 64 := by omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]
  have hAdd8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat + 8 :=
    u64_add_toNat_noWrap (by rw [hAf, h8]; omega)
  have hNW : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by rw [hAdd8, hAf, hIxN]; omega), hAdd8, hAf, hIxN]; omega
  exact (readPubkey_eq_of_memEqRange hNW hMem).trans hPid

private theorem tradeCoreFootprint_sub_account_spans
    {dData mData fLData fSData x : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (h : TradeCoreFootprint dData mData fLData fSData x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
    inSpan fLData PflOff.size x ∨ inSpan fSData PflOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (h.subset_pfl hfL)))
  · exact Or.inr (Or.inr (Or.inr (h.subset_pfl hfS)))

private theorem tradeCoreFootprint_preserves_hdr_fields
    {dData mData fLData fSData : Ptr}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size) :
    (∀ x, inSpan (dData + 0) 4 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (mData + 0) 4 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (mData + MktOff.dex) 32 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fLData + 0) 4 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fLData + PflOff.dex) 32 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fSData + 0) 4 x → ¬ TradeCoreFootprint dData mData fLData fSData x) ∧
    (∀ x, inSpan (fSData + PflOff.dex) 32 x → ¬ TradeCoreFootprint dData mData fLData fSData x) := by
  have hDSz : DexOff.size.toNat = 136 := rfl
  have hMSz : MktOff.size.toNat = 464 := rfl
  have hFSz : PflOff.size.toNat = 976 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hd2 : dData.toNat + 136 < 2 ^ 64 := by have := hd.2; rw [hDSz] at this; exact this
  have hm2 : mData.toNat + 464 < 2 ^ 64 := by have := hm.2; rw [hMSz] at this; exact this
  have hfL2 : fLData.toNat + 976 < 2 ^ 64 := by have := hfL.2; rw [hFSz] at this; exact this
  have hfS2 : fSData.toNat + 976 < 2 ^ 64 := by have := hfS.2; rw [hFSz] at this; exact this
  have hPflNo : ∀ (fX : Ptr), PflPtrValid fX →
      ∀ o len : UInt64, (o.toNat + len.toNat ≤ 16 ∨ (24 ≤ o.toNat ∧ o.toNat + len.toNat ≤ 88)) →
      (∀ x, inSpan (fX + o) len x → ¬ PflMutableFootprint fX x) := fun fX hfX o len ho x hx hpm => by
    have hf2 : fX.toNat + 976 < 2 ^ 64 := by have := hfX.2; rw [hFSz] at this; exact this
    have hxb := inSpan_add_bounds (by rcases ho with h1 | h2 <;> omega) hx
    have c1 : PflOff.capital.toNat = 88 := rfl; have c2 : PflOff.totalLockedMm.toNat = 16 := rfl
    have c3 : PflOff.totalMm.toNat = 96 := rfl; have c4 : PflOff.totalIm.toNat = 104 := rfl
    have c5 : PflOff.headerSize.toNat = 144 := rfl
    have c6 : (PflOff.size - PflOff.headerSize).toNat = 832 := rfl
    rcases hpm with h | h | h | h | h
    · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
    · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
    · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
    · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
    · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
  have hDNo : ∀ x, inSpan (dData + 0) 4 x → ¬ TradeCoreFootprint dData mData fLData fSData x := fun x hx ht => by
    have hxd := hd.inSpan_sub (by decide) hx
    have hxb := inSpan_add_bounds (by omega) hx
    have d1 : DexOff.totalInsurance.toNat = 104 := rfl; have d2 : DexOff.totalCapital.toNat = 96 := rfl
    have d3 : DexOff.totalResidual.toNat = 112 := rfl; have d4 : DexOff.totalRewards.toNat = 120 := rfl
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have := inSpan_add_bounds (by omega) h; omega
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub (by decide) h) hxd
    · exact not_inSpan_of_spansDisjoint hDFL (h.subset_pfl hfL) hxd
    · exact not_inSpan_of_spansDisjoint hDFS (h.subset_pfl hfS) hxd
  have hMNo : ∀ (o len : UInt64), o.toNat + len.toNat ≤ 176 →
      ∀ x, inSpan (mData + o) len x → ¬ TradeCoreFootprint dData mData fLData fSData x := fun o len ho x hx ht => by
    have hxm := hm.inSpan_sub (by rw [hMSz]; omega) hx
    have hxb := inSpan_add_bounds (by omega) hx
    have m1 : MktOff.insurance.toNat = 184 := rfl; have m2 : MktOff.insFronted.toNat = 360 := rfl
    have m3 : MktOff.realizedPool.toNat = 176 := rfl; have m4 : MktOff.totalPosPnl.toNat = 192 := rfl
    have m5 : MktOff.oiLong.toNat = 208 := rfl; have m6 : MktOff.oiShort.toNat = 216 := rfl
    have m7 : MktOff.rawBasisLong.toNat = 224 := rfl; have m8 : MktOff.rawBasisShort.toNat = 232 := rfl
    have m9 : MktOff.adlLong.toNat = 240 := rfl; have m10 : MktOff.adlShort.toNat = 248 := rfl
    have m11 : MktOff.activeLegs.toNat = 288 := rfl; have m12 : MktOff.rewardAccrued.toNat = 304 := rfl
    have m13 : MktOff.cumFronted.toNat = 440 := rfl; have m14 : MktOff.cumRepaid.toNat = 448 := rfl
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact not_inSpan_of_spansDisjoint hDM.symm (hd.inSpan_sub (by decide) h) hxm
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · exact not_inSpan_of_spansDisjoint hDM.symm (hd.inSpan_sub (by decide) h) hxm
    · exact not_inSpan_of_spansDisjoint hDM.symm (hd.inSpan_sub (by decide) h) hxm
    · exact not_inSpan_of_spansDisjoint hDM.symm (hd.inSpan_sub (by decide) h) hxm
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · have := inSpan_add_bounds (by omega) h; omega
    · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) hxm
    · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) hxm
  have hLNo : ∀ (o len : UInt64), (o.toNat + len.toNat ≤ 16 ∨ (24 ≤ o.toNat ∧ o.toNat + len.toNat ≤ 88)) →
      ∀ x, inSpan (fLData + o) len x → ¬ TradeCoreFootprint dData mData fLData fSData x := fun o len ho x hx ht => by
    have hxf := hfL.inSpan_sub (by rw [hFSz]; rcases ho with h1 | h2 <;> omega) hx
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact not_inSpan_of_spansDisjoint hDFL.symm (hd.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hDFL.symm (hd.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hDFL.symm (hd.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hDFL.symm (hd.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFL.symm (hm.inSpan_sub (by decide) h) hxf
    · exact hPflNo fLData hfL o len ho x hx h
    · exact not_inSpan_of_spansDisjoint hLS (h.subset_pfl hfS) hxf
  have hSNo : ∀ (o len : UInt64), (o.toNat + len.toNat ≤ 16 ∨ (24 ≤ o.toNat ∧ o.toNat + len.toNat ≤ 88)) →
      ∀ x, inSpan (fSData + o) len x → ¬ TradeCoreFootprint dData mData fLData fSData x := fun o len ho x hx ht => by
    have hxf := hfS.inSpan_sub (by rw [hFSz]; rcases ho with h1 | h2 <;> omega) hx
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact not_inSpan_of_spansDisjoint hDFS.symm (hd.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hDFS.symm (hd.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hDFS.symm (hd.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hDFS.symm (hd.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hMFS.symm (hm.inSpan_sub (by decide) h) hxf
    · exact not_inSpan_of_spansDisjoint hLS.symm (h.subset_pfl hfL) hxf
    · exact hPflNo fSData hfS o len ho x hx h
  exact ⟨hDNo,
    hMNo 0 4 (by decide), hMNo MktOff.dex 32 (by decide),
    hLNo 0 4 (Or.inl (by decide)), hLNo PflOff.dex 32 (Or.inr ⟨by decide, by decide⟩),
    hSNo 0 4 (Or.inl (by decide)), hSNo PflOff.dex 32 (Or.inr ⟨by decide, by decide⟩)⟩

/-- **Reusable Chain Lift for ANY `TradeCoreSideDelta` (`chainMktSideRawSumInv_of_tradeCoreSideDelta`)**:
    Given `TradeCoreSideDelta opMktKey dData mData fLData fSData n sMid sPost` where `sMid` agrees
    with `serializeTx` on `dex`, `opMkt`, `pflL`, `pflS`, AND `sPost` agrees with `sPre` on all
    other non-dup slots outside `{jD, jM, jL, jS}` and headers of `{jD, jM, jL, jS}`,
    `commitTx` preserves `ChainMktSideRawSumInv df _ mktKey pflKeys` for EVERY `mktKey` (both
    `mktKey = opMktKey` AND cross-market `mktKey ≠ opMktKey`) AND `ChainAllPflLegCoherent df`! -/
private theorem chainMktSideRawSumInv_of_tradeCoreSideDelta
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey} {mktKey opMktKey : Pubkey}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {jD jM jL jS : Nat} (hjD : jD < metas.length) (hjM : jM < metas.length) (hjL : jL < metas.length) (hjS : jS < metas.length)
    (hNeDM : jD ≠ jM) (hNeDL : jD ≠ jL) (hNeDS : jD ≠ jS) (hNeML : jM ≠ jL) (hNeMS : jM ≠ jS) (hNeLS : jL ≠ jS)
    (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hNDM : ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hNDL : ((txAccSpecs c metas signers)[jL]'(by rw [txAccSpecs_length]; exact hjL)).isDup = false)
    (hNDS : ((txAccSpecs c metas signers)[jS]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false)
    (hWrtD : metaIsWritable metas (metas[jD]'hjD).key = true)
    (hWrtM : metaIsWritable metas (metas[jM]'hjM).key = true)
    (hWrtL : metaIsWritable metas (metas[jL]'hjL).key = true)
    (hWrtS : metaIsWritable metas (metas[jS]'hjS).key = true)
    {d mOp pL pS : ChainAcct}
    (hDGet : c.accts (metas[jD]'hjD).key = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hMGet : c.accts (metas[jM]'hjM).key = some mOp) (hLiveMOp : isLiveMktAcct df.percProgId mOp) (hDexMOp : acctMktDex mOp = df.dexKey)
    (hMKeyEq : (metas[jM]'hjM).key = opMktKey)
    (hLGet : c.accts (metas[jL]'hjL).key = some pL) (hLiveL : isLivePflAcct df.percProgId pL) (hDexL : acctPflDex pL = df.dexKey)
    (hSGet : c.accts (metas[jS]'hjS).key = some pS) (hLiveS : isLivePflAcct df.percProgId pS) (hDexS : acctPflDex pS = df.dexKey)
    {n : Nat} {sMid sPost : SvmState}
    (hMidAcct : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDelta : TradeCoreSideDelta opMktKey
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jL))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jS)) n sMid sPost) :
    let c' := commitTx c metas signers sPost
    ChainMktSideRawSumInv df c' mktKey pflKeys ∧ ChainAllPflLegCoherent df c' := by
  intro c'
  let specs := txAccSpecs c metas signers
  let slotD := accPtr ACC_MEM_LO specs jD; let slotM := accPtr ACC_MEM_LO specs jM
  let slotL := accPtr ACC_MEM_LO specs jL; let slotS := accPtr ACC_MEM_LO specs jS
  let dData := AccountView.dataPtr slotD; let mData := AccountView.dataPtr slotM
  let fLData := AccountView.dataPtr slotL; let fSData := AccountView.dataPtr slotS
  have hdV := txSlot_spanValid df.percProgId hB hjD hNDD hDGet (sz := DexOff.size) hLiveD.2.1
  have hmV := txSlot_spanValid df.percProgId hB hjM hNDM hMGet (sz := MktOff.size) hLiveMOp.2.1
  have hfL := txSlot_spanValid df.percProgId hB hjL hNDL hLGet (sz := PflOff.size) hLiveL.2.1
  have hfS := txSlot_spanValid df.percProgId hB hjS hNDS hSGet (sz := PflOff.size) hLiveS.2.1
  have hDisjDM := txSlot_disj_data_any df.percProgId hB hjD hjM hNeDM hNDD hNDM (li := DexOff.size) (lj := MktOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide)
  have hDisjDL := txSlot_disj_data_any df.percProgId hB hjD hjL hNeDL hNDD hNDL (li := DexOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
  have hDisjDS := txSlot_disj_data_any df.percProgId hB hjD hjS hNeDS hNDD hNDS (li := DexOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide)
  have hDisjML := txSlot_disj_data_any df.percProgId hB hjM hjL hNeML hNDM hNDL (li := MktOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
  have hDisjMS := txSlot_disj_data_any df.percProgId hB hjM hjS hNeMS hNDM hNDS (li := MktOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide)
  have hDisjLS := txSlot_disj_data_any df.percProgId hB hjL hjS hNeLS hNDL hNDS (li := PflOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide)
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hPostOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ TradeCoreFootprint dData mData fLData fSData x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hnf =>
    (hDelta.memOut x fun hm2 => hm2.elim (fun hlt => by omega) hnf).trans (hMidAcct x hx)
  have hNotWrtCore : ∀ {j : Nat} (hj : j < metas.length) (hNDj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro j hj hNDj x hx
    have hD0 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjD hj hNDD hNDj 0 DexOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) hx
    have hD1 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjM hj hNDM hNDj 0 MktOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) hx
    have hD2 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjL hj hNDL hNDj 0 PflOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) hx
    have hD3 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjS hj hNDS hNDj 0 PflOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) hx
    have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hNDj
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      dsimp only [specs] at hx
      rcases hx with h | h <;> (have h1 := h.1; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega)] at h1; omega)
    exact hPostOutAcc x hxLo fun htf => by
      rcases tradeCoreFootprint_sub_account_spans hdV hmV hfL hfS htf with h | h | h | h
      · exact hD0 (by rw [u64_add_0]; exact h)
      · exact hD1 (by rw [u64_add_0]; exact h)
      · exact hD2 (by rw [u64_add_0]; exact h)
      · exact hD3 (by rw [u64_add_0]; exact h)
  let pLKey := (metas[jL]'hjL).key
  let pSKey := (metas[jS]'hjS).key
  have hNeML_k : (metas[jM]'hjM).key ≠ pLKey := txAccSpecs_nonDup_key_ne c metas signers hjM hjL hNeML hNDM hNDL
  have hNeMS_k : (metas[jM]'hjM).key ≠ pSKey := txAccSpecs_nonDup_key_ne c metas signers hjM hjS hNeMS hNDM hNDS
  have hNeLS_k : pLKey ≠ pSKey := txAccSpecs_nonDup_key_ne c metas signers hjL hjS hNeLS hNDL hNDS
  obtain ⟨hCleanKeep, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB
    (fun k => k = (metas[jD]'hjD).key ∨ k = opMktKey ∨ k = pLKey ∨ k = pSKey) fun j hj hNDK hnd x hx => by
      have hne0 : j ≠ jD := fun e => hNDK (Or.inl (by subst e; rfl))
      have hne1 : j ≠ jM := fun e => hNDK (Or.inr (Or.inl (by subst e; exact hMKeyEq)))
      have hne2 : j ≠ jL := fun e => hNDK (Or.inr (Or.inr (Or.inl (by subst e; rfl))))
      have hne3 : j ≠ jS := fun e => hNDK (Or.inr (Or.inr (Or.inr (by subst e; rfl))))
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_toNat_noWrap (by have := hI.2.1; have : (40 : UInt64).toNat = 40 := rfl; omega)
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      have hInFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull inSpanNat; unfold inSpanNat at hx
        have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rw [hP40] at hx; omega
      exact hPostOutAcc x hxLo fun htf => by
        have hDisjK : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j)
            (hndIdx : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {len : UInt64},
            len.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size →
            ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) len x := fun {idx} hidx hne hndIdx {len} hfit hIn => by
          have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndIdx
          have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hidx hj hne hndIdx hnd
          have hDI := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hII.2.1; omega)
          have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
          have hX1 := hIn.1; have hX2 := hIn.2
          unfold inSlotFull inSpanNat at hInFull; rcases hDJ with h1 | h2 <;> omega
        rcases tradeCoreFootprint_sub_account_spans hdV hmV hfL hfS htf with h | h | h | h
        · exact hDisjK hjD hne0.symm hNDD (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) h
        · exact hDisjK hjM hne1.symm hNDM (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) h
        · exact hDisjK hjL hne2.symm hNDL (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) h
        · exact hDisjK hjS hne3.symm hNDS (by unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) h
  obtain ⟨mOp', hMOp', hMOwn', hMSz', _, _, _, hMU32', hMU64', hMPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jM]'hjM).key mOp hB hMGet jM hjM rfl hNDM hWrtM
      (fun x hx => hNotWrtCore hjM hNDM (Or.inl hx)) (fun x hx => hNotWrtCore hjM hNDM (Or.inr hx))
  obtain ⟨pL', hPL', hLOwn', hLSz', _, hLByte', _, hLU32', hLU64', hLPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost pLKey pL hB hLGet jL hjL rfl hNDL hWrtL
      (fun x hx => hNotWrtCore hjL hNDL (Or.inl hx)) (fun x hx => hNotWrtCore hjL hNDL (Or.inr hx))
  obtain ⟨pS', hPS', hSOwn', hSSz', _, hSByte', _, hSU32', hSU64', hSPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost pSKey pS hB hSGet jS hjS rfl hNDS hWrtS
      (fun x hx => hNotWrtCore hjS hNDS (Or.inl hx)) (fun x hx => hNotWrtCore hjS hNDS (Or.inr hx))
  have ⟨_, hNoM0, hNoMD, hNoL0, hNoLD, hNoS0, hNoSD⟩ :=
    tradeCoreFootprint_preserves_hdr_fields hdV hmV hfL hfS hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
  have hMidDataEq : ∀ j' (hj' : j' < metas.length)
      (hND' : (specs[j']'(by rw [txAccSpecs_length]; exact hj')).isDup = false) {a : ChainAcct}
      (_hG : c.accts (metas[j']'hj').key = some a) {sz : UInt64} (_hS : a.data.size = sz.toNat),
      ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j')) sz x →
        sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun j' hj' hND' {_} _ {_} _ x hx =>
    hMidAcct x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hj' hND') hx.1)
  have hMOp'Live : isLiveMktAcct df.percProgId mOp' := by
    refine ⟨hMOwn'.trans hLiveMOp.1, hMSz'.trans hLiveMOp.2.1, ?_⟩
    unfold acctMagic; rw [hMU32' 0 (by rw [hLiveMOp.2.1]; decide)]
    exact (readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjM hNDM) (hmV.inSpan_sub (off := 0) (w := 4) (by decide) hx).1)
        (hNoM0 x (by simpa [u64_add_0] using hx))).trans
      ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hjM hNDM hMGet 0 (by rw [hLiveMOp.2.1]; decide)).trans hLiveMOp.2.2)
  have hMOp'Dex : acctMktDex mOp' = df.dexKey := by
    unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [hLiveMOp.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjM hNDM) (hmV.inSpan_sub (off := MktOff.dex) (w := 32) (by decide) hx).1)
        (hNoMD x hx)).trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjM hNDM hMGet MktOff.dex (by rw [hLiveMOp.2.1]; decide)).trans hDexMOp)
  have hPL'Live : isLivePflAcct df.percProgId pL' := by
    refine ⟨hLOwn'.trans hLiveL.1, hLSz'.trans hLiveL.2.1, ?_⟩
    unfold acctMagic; rw [hLU32' 0 (by rw [hLiveL.2.1]; decide)]
    exact (readU32_eq_of_memEqRange (hfL.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjL hNDL) (hfL.inSpan_sub (off := 0) (w := 4) (by decide) hx).1)
        (hNoL0 x (by simpa [u64_add_0] using hx))).trans
      ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hjL hNDL hLGet 0 (by rw [hLiveL.2.1]; decide)).trans hLiveL.2.2)
  have hPL'Dex : acctPflDex pL' = df.dexKey := by
    unfold acctPflDex; rw [hLPk' PflOff.dex.toNat (by rw [hLiveL.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hfL.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjL hNDL) (hfL.inSpan_sub (off := PflOff.dex) (w := 32) (by decide) hx).1)
        (hNoLD x hx)).trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjL hNDL hLGet PflOff.dex (by rw [hLiveL.2.1]; decide)).trans hDexL)
  have hPS'Live : isLivePflAcct df.percProgId pS' := by
    refine ⟨hSOwn'.trans hLiveS.1, hSSz'.trans hLiveS.2.1, ?_⟩
    unfold acctMagic; rw [hSU32' 0 (by rw [hLiveS.2.1]; decide)]
    exact (readU32_eq_of_memEqRange (hfS.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjS hNDS) (hfS.inSpan_sub (off := 0) (w := 4) (by decide) hx).1)
        (hNoS0 x (by simpa [u64_add_0] using hx))).trans
      ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hjS hNDS hSGet 0 (by rw [hLiveS.2.1]; decide)).trans hLiveS.2.2)
  have hPS'Dex : acctPflDex pS' = df.dexKey := by
    unfold acctPflDex; rw [hSPk' PflOff.dex.toNat (by rw [hLiveS.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hfS.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjS hNDS) (hfS.inSpan_sub (off := PflOff.dex) (w := 32) (by decide) hx).1)
        (hNoSD x hx)).trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjS hNDS hSGet PflOff.dex (by rw [hLiveS.2.1]; decide)).trans hDexS)
  have hPreL := txSlot_pfl_sum_count_coh_pre hB hjL hNDL hLGet hLiveL hDexL (hMidDataEq jL hjL hNDL hLGet hLiveL.2.1)
  have hPreS := txSlot_pfl_sum_count_coh_pre hB hjS hNDS hSGet hLiveS hDexS (hMidDataEq jS hjS hNDS hSGet hLiveS.2.1)
  have hPostL := commitTx_pfl_sum_count_coh_post hB hjL hNDL hLGet hLiveL hPL' hLSz' hLByte' hLU64' hLPk' hPL'Live hPL'Dex
  have hPostS := commitTx_pfl_sum_count_coh_post hB hjS hNDS hSGet hLiveS hPS' hSSz' hSByte' hSU64' hSPk' hPS'Live hPS'Dex
  obtain ⟨hNd, hCover, mPre, hMPre, hLiveMPre, hDexMPre, hSumLPre, hSumSPre, hCntPre, hOiLPre, hOiSPre⟩ := hInv
  have hDSzN : DexOff.size.toNat = 136 := rfl
  have hMSzN : MktOff.size.toNat = 464 := rfl
  have hFSzN : PflOff.size.toNat = 976 := rfl
  have hNdCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hP' hLP' hDP' => by
    by_cases hL : pKey = pLKey
    · subst hL; exact hCover pLKey pL hLGet hLiveL hDexL
    by_cases hS : pKey = pSKey
    · subst hS; exact hCover pSKey pS hSGet hLiveS hDexS
    by_cases hD : pKey = (metas[jD]'hjD).key
    · exfalso; subst hD
      obtain ⟨d', hD', hDOwn', hDSz', _, _, _, hDU32', _, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jD]'hjD).key d hB hDGet jD hjD rfl hNDD hWrtD
          (fun x hx => hNotWrtCore hjD hNDD (Or.inl hx)) (fun x hx => hNotWrtCore hjD hNDD (Or.inr hx))
      rw [hD'] at hP'; cases hP'
      have hSzD := hDSz'.trans hLiveD.2.1; have hSzP := hLP'.2.1; omega
    by_cases hM : pKey = opMktKey
    · exfalso; subst hM
      rw [hMKeyEq] at hMOp'; rw [hMOp'] at hP'; cases hP'
      have hSzM := hMOp'Live.2.1; have hSzP := hLP'.2.1; omega
    · exact hCover pKey p (hCleanPre pKey p (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hP' (by rw [hLP'.2.1]; decide)) hLP' hDP'
  have hOthPfl : ∀ mktK k, k ≠ pLKey → k ≠ pSKey → ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktK SIDE_LONG k i = legSideRawBasis df c mktK SIDE_LONG k i ∧
      legSideRawBasis df c' mktK SIDE_SHORT k i = legSideRawBasis df c mktK SIDE_SHORT k i ∧
      legOpenBool df c' mktK k i = legOpenBool df c mktK k i := fun mktK k hkL hkS i _ => by
    have hLegEqSame : ∀ {a}, c.accts k = some a → c'.accts k = some a →
        legSideRawBasis df c' mktK SIDE_LONG k i = legSideRawBasis df c mktK SIDE_LONG k i ∧
        legSideRawBasis df c' mktK SIDE_SHORT k i = legSideRawBasis df c mktK SIDE_SHORT k i ∧
        legOpenBool df c' mktK k i = legOpenBool df c mktK k i := fun h1 h2 => by
      unfold legSideRawBasis legOpenBool; rw [h1, h2]; exact ⟨rfl, rfl, rfl⟩
    by_cases hD : k = (metas[jD]'hjD).key
    · subst hD
      obtain ⟨d', hD', _, hDSz', _, _, _, _, _, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jD]'hjD).key d hB hDGet jD hjD rfl hNDD hWrtD
          (fun x hx => hNotWrtCore hjD hNDD (Or.inl hx)) (fun x hx => hNotWrtCore hjD hNDD (Or.inr hx))
      have hNotL : isLiveDexPflBool df d = false := Bool.eq_false_iff.mpr fun h => by
        have hSz := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hLiveD.2.1; omega
      have hNotL' : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => by
        have hSz := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hDSz'.trans hLiveD.2.1; omega
      unfold legSideRawBasis legOpenBool; rw [hDGet, hD']; dsimp only; rw [hNotL, hNotL']; simp
    by_cases hM : k = opMktKey
    · have hM' : c'.accts k = some mOp' := hM ▸ (hMKeyEq ▸ hMOp')
      have hMC : c.accts k = some mOp := hM ▸ (hMKeyEq ▸ hMGet)
      have hNotL : isLiveDexPflBool df mOp = false := Bool.eq_false_iff.mpr fun h => by
        have hSz := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hLiveMOp.2.1; omega
      have hNotL' : isLiveDexPflBool df mOp' = false := Bool.eq_false_iff.mpr fun h => by
        have hSz := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hMOp'Live.2.1; omega
      unfold legSideRawBasis legOpenBool; rw [hMC, hM']; dsimp only; rw [hNotL, hNotL']; simp
    have hClean : ¬ (k = (metas[jD]'hjD).key ∨ k = opMktKey ∨ k = pLKey ∨ k = pSKey) := by
      rintro (rfl | rfl | rfl | rfl) <;> contradiction
    cases hPre : c.accts k with
    | some a => exact hLegEqSame hPre (hCleanKeep k a hClean hPre)
    | none =>
      cases hPost : c'.accts k with
      | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; exact ⟨rfl, rfl, rfl⟩
      | some a' =>
        have hSz0 : a'.data.size = 0 := by
          by_cases hnz : a'.data.size = 0
          · exact hnz
          · exfalso; have hPreSome := hCleanPre k a' hClean hPost (Nat.pos_of_ne_zero hnz)
            rw [hPre] at hPreSome; cases hPreSome
        have hNotL' : isLiveDexPflBool df a' = false := Bool.eq_false_iff.mpr fun h => by
          have hSz := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; omega
        unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [hNotL']; simp
  have hSumEq' : ∀ mktK sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      sumChainLegs (legSideRawBasis df c' mktK sd) MAX_LEGS.toNat pflKeys +
        svmPflSum mktK sd fLData sMid + svmPflSum mktK sd fSData sMid =
      sumChainLegs (legSideRawBasis df c mktK sd) MAX_LEGS.toNat pflKeys +
        svmPflSum mktK sd fLData sPost + svmPflSum mktK sd fSData sPost := fun mktK sd hsd => by
    have hS := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mktK sd)
      (legSideRawBasis df c' mktK sd) MAX_LEGS.toNat pflKeys pLKey pSKey hNd
      (hCover pLKey pL hLGet hLiveL hDexL) (hCover pSKey pS hSGet hLiveS hDexS) hNeLS_k
      fun k _ hkL hkS i hi => by
        rcases hsd with rfl | rfl
        · exact (hOthPfl mktK k hkL hkS i hi).1
        · exact (hOthPfl mktK k hkL hkS i hi).2.1
    change _ + sumN (legSideRawBasis df c mktK sd (metas[jL]'hjL).key) MAX_LEGS.toNat +
        sumN (legSideRawBasis df c mktK sd (metas[jS]'hjS).key) MAX_LEGS.toNat =
      _ + sumN (legSideRawBasis df c' mktK sd (metas[jL]'hjL).key) MAX_LEGS.toNat +
        sumN (legSideRawBasis df c' mktK sd (metas[jS]'hjS).key) MAX_LEGS.toNat at hS
    rw [← hPreL.1 mktK sd, ← hPreS.1 mktK sd, hPostL.1 mktK sd, hPostS.1 mktK sd] at hS
    exact hS
  have hCntEq' : ∀ mktK,
      countChainLegs (legOpenBool df c' mktK) MAX_LEGS.toNat pflKeys +
        svmPflCount mktK fLData sMid + svmPflCount mktK fSData sMid =
      countChainLegs (legOpenBool df c mktK) MAX_LEGS.toNat pflKeys +
        svmPflCount mktK fLData sPost + svmPflCount mktK fSData sPost := fun mktK => by
    have hC := countChainLegs_update_two_distinct_keys (legOpenBool df c mktK)
      (legOpenBool df c' mktK) MAX_LEGS.toNat pflKeys pLKey pSKey hNd
      (hCover pLKey pL hLGet hLiveL hDexL) (hCover pSKey pS hSGet hLiveS hDexS) hNeLS_k
      fun k _ hkL hkS i hi => (hOthPfl mktK k hkL hkS i hi).2.2
    change _ + countN (legOpenBool df c mktK (metas[jL]'hjL).key) MAX_LEGS.toNat +
        countN (legOpenBool df c mktK (metas[jS]'hjS).key) MAX_LEGS.toNat =
      _ + countN (legOpenBool df c' mktK (metas[jL]'hjL).key) MAX_LEGS.toNat +
        countN (legOpenBool df c' mktK (metas[jS]'hjS).key) MAX_LEGS.toNat at hC
    rw [← hPreL.2.1 mktK, ← hPreS.2.1 mktK, hPostL.2.1 mktK, hPostS.2.1 mktK] at hC
    exact hC
  have hCoh' : ChainAllPflLegCoherent df c' := fun pKey p slotIdx hP' hLP' hDP' hi hAct => by
    by_cases hL : pKey = pLKey
    · subst hL; rw [hPL'] at hP'; cases hP'
      exact hPostL.2.2 (hDelta.cohL (hPreL.2.2 hAllCoh)) slotIdx hi hAct
    by_cases hS : pKey = pSKey
    · subst hS; rw [hPS'] at hP'; cases hP'
      exact hPostS.2.2 (hDelta.cohS (hPreS.2.2 hAllCoh)) slotIdx hi hAct
    by_cases hD : pKey = (metas[jD]'hjD).key
    · exfalso; subst hD
      obtain ⟨d', hD', _, hDSz', _, _, _, _, _, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jD]'hjD).key d hB hDGet jD hjD rfl hNDD hWrtD
          (fun x hx => hNotWrtCore hjD hNDD (Or.inl hx)) (fun x hx => hNotWrtCore hjD hNDD (Or.inr hx))
      rw [hD'] at hP'; cases hP'; have := hDSz'.trans hLiveD.2.1; have := hLP'.2.1; omega
    by_cases hM : pKey = opMktKey
    · exfalso; subst hM; rw [hMKeyEq] at hMOp'; rw [hMOp'] at hP'; cases hP'
      have := hMOp'Live.2.1; have := hLP'.2.1; omega
    · exact hAllCoh pKey p slotIdx (hCleanPre pKey p (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hP' (by rw [hLP'.2.1]; decide)) hLP' hDP' hi hAct
  refine ⟨⟨hNd, hNdCover', ?_⟩, hCoh'⟩
  by_cases hSameMkt : mktKey = opMktKey
  · subst hSameMkt
    have hMPreEq : mPre = mOp := by rw [hMKeyEq] at hMGet; rw [hMPre] at hMGet; exact (Option.some.inj hMGet)
    subst mPre
    have hMidRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        sMid.readU64 (mData + off) = byteArrayReadU64 mOp.data off.toNat := fun off ho => by
      have hOffNW := hmV.off_noWrap (off := off) (w := 8) ho (by decide)
      exact (readU64_eq_of_memEqRange hOffNW.2.1 fun x hx =>
        hMidDataEq jM hjM hNDM hMGet hLiveMOp.2.1 x (hmV.inSpan_sub ho hx)).trans
        (serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjM hNDM hMGet off (by rw [hLiveMOp.2.1]; exact ho))
    have hPostRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        byteArrayReadU64 mOp'.data off.toNat = sPost.readU64 (mData + off) := fun off ho => by
      have h := hMU64' off.toNat (by rw [hLiveMOp.2.1]; exact ho)
      rwa [UInt64.ofNat_toNat] at h
    have hLSum := hSumEq' mktKey SIDE_LONG (Or.inl rfl)
    have hSSum := hSumEq' mktKey SIDE_SHORT (Or.inr rfl)
    have hCnt := hCntEq' mktKey
    have hDL := hDelta.sumL; have hDS := hDelta.sumS; have hDC := hDelta.cnt
    have hPreL64 := hMidRd MktOff.rawBasisLong (by decide)
    have hPreS64 := hMidRd MktOff.rawBasisShort (by decide)
    have hPreC64 := hMidRd MktOff.activeLegs (by decide)
    have hPostL64 := hPostRd MktOff.rawBasisLong (by decide)
    have hPostS64 := hPostRd MktOff.rawBasisShort (by decide)
    have hPostC64 := hPostRd MktOff.activeLegs (by decide)
    have hPostOiL := hPostRd MktOff.oiLong (by decide)
    have hPostOiS := hPostRd MktOff.oiShort (by decide)
    refine ⟨mOp', hMKeyEq ▸ hMOp', hMOp'Live, hMOp'Dex, ?_, ?_, ?_, ?_, ?_⟩
    · change (byteArrayReadU64 mOp'.data MktOff.rawBasisLong.toNat).toNat = _; rw [hPostL64]
      change (byteArrayReadU64 mOp.data MktOff.rawBasisLong.toNat).toNat = _ at hSumLPre
      rw [hPreL64] at hDL; dsimp only [specs, mData, slotM, fLData, fSData, slotL, slotS] at *; omega
    · change (byteArrayReadU64 mOp'.data MktOff.rawBasisShort.toNat).toNat = _; rw [hPostS64]
      change (byteArrayReadU64 mOp.data MktOff.rawBasisShort.toNat).toNat = _ at hSumSPre
      rw [hPreS64] at hDS; dsimp only [specs, mData, slotM, fLData, fSData, slotL, slotS] at *; omega
    · change (byteArrayReadU64 mOp'.data MktOff.activeLegs.toNat).toNat = _; rw [hPostC64]
      change (byteArrayReadU64 mOp.data MktOff.activeLegs.toNat).toNat = _ at hCntPre
      rw [hPreC64] at hDC; dsimp only [specs, mData, slotM, fLData, fSData, slotL, slotS] at *; omega
    · change (byteArrayReadU64 mOp'.data MktOff.oiLong.toNat).toNat ≤ (byteArrayReadU64 mOp'.data MktOff.rawBasisLong.toNat).toNat
      rw [hPostOiL, hPostL64]; exact hDelta.oiLLeR'
    · change (byteArrayReadU64 mOp'.data MktOff.oiShort.toNat).toNat ≤ (byteArrayReadU64 mOp'.data MktOff.rawBasisShort.toNat).toNat
      rw [hPostOiS, hPostS64]; exact hDelta.oiSLeR'
  · have hNotDirtyM : ¬ (mktKey = (metas[jD]'hjD).key ∨ mktKey = opMktKey ∨ mktKey = pLKey ∨ mktKey = pSKey) := by
      rintro (rfl | rfl | rfl | rfl)
      · rw [hDGet] at hMPre; cases hMPre; have := hLiveD.2.1; have := hLiveMPre.2.1; omega
      · exact hSameMkt rfl
      · rw [hLGet] at hMPre; cases hMPre; have := hLiveL.2.1; have := hLiveMPre.2.1; omega
      · rw [hSGet] at hMPre; cases hMPre; have := hLiveS.2.1; have := hLiveMPre.2.1; omega
    have hOth := hDelta.othMkt mktKey hSameMkt
    have hOthSL := hOth.1 SIDE_LONG
    have hOthSS := hOth.1 SIDE_SHORT
    have hOthC := hOth.2
    have hSL := hSumEq' mktKey SIDE_LONG (Or.inl rfl)
    have hSS := hSumEq' mktKey SIDE_SHORT (Or.inr rfl)
    have hC := hCntEq' mktKey
    rw [hOthSL.1, hOthSL.2] at hSL; rw [hOthSS.1, hOthSS.2] at hSS; rw [hOthC.1, hOthC.2] at hC
    dsimp only [specs, fLData, fSData, slotL, slotS] at hSL hSS hC
    exact ⟨mPre, hCleanKeep mktKey mPre hNotDirtyM hMPre, hLiveMPre, hDexMPre,
      by omega, by omega, by omega, hOiLPre, hOiSPre⟩

/-- DEX-wide corollary of `chainMktSideRawSumInv_of_tradeCoreSideDelta`: preserves
    `ChainAllMktsSideRawSumInv df _ pflKeys` AND `ChainAllPflLegCoherent df _`. -/
private theorem chainAllMktsSideRawSumInv_of_tradeCoreSideDelta
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey} {opMktKey : Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {jD jM jL jS : Nat} (hjD : jD < metas.length) (hjM : jM < metas.length) (hjL : jL < metas.length) (hjS : jS < metas.length)
    (hNeDM : jD ≠ jM) (hNeDL : jD ≠ jL) (hNeDS : jD ≠ jS) (hNeML : jM ≠ jL) (hNeMS : jM ≠ jS) (hNeLS : jL ≠ jS)
    (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hNDM : ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hNDL : ((txAccSpecs c metas signers)[jL]'(by rw [txAccSpecs_length]; exact hjL)).isDup = false)
    (hNDS : ((txAccSpecs c metas signers)[jS]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false)
    (hWrtD : metaIsWritable metas (metas[jD]'hjD).key = true)
    (hWrtM : metaIsWritable metas (metas[jM]'hjM).key = true)
    (hWrtL : metaIsWritable metas (metas[jL]'hjL).key = true)
    (hWrtS : metaIsWritable metas (metas[jS]'hjS).key = true)
    {d mOp pL pS : ChainAcct}
    (hDGet : c.accts (metas[jD]'hjD).key = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hMGet : c.accts (metas[jM]'hjM).key = some mOp) (hLiveMOp : isLiveMktAcct df.percProgId mOp) (hDexMOp : acctMktDex mOp = df.dexKey)
    (hMKeyEq : (metas[jM]'hjM).key = opMktKey)
    (hLGet : c.accts (metas[jL]'hjL).key = some pL) (hLiveL : isLivePflAcct df.percProgId pL) (hDexL : acctPflDex pL = df.dexKey)
    (hSGet : c.accts (metas[jS]'hjS).key = some pS) (hLiveS : isLivePflAcct df.percProgId pS) (hDexS : acctPflDex pS = df.dexKey)
    {n : Nat} {sMid sPost : SvmState}
    (hMidAcct : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDelta : TradeCoreSideDelta opMktKey
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jL))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jS)) n sMid sPost) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  intro c'
  have hOp := chainMktSideRawSumInv_of_tradeCoreSideDelta hB
    (hAll.2.2 opMktKey mOp (hMKeyEq ▸ hMGet) hLiveMOp hDexMOp) hAllCoh
    hjD hjM hjL hjS hNeDM hNeDL hNeDS hNeML hNeMS hNeLS hNDD hNDM hNDL hNDS hWrtD hWrtM hWrtL hWrtS
    hDGet hLiveD hMGet hLiveMOp hDexMOp hMKeyEq hLGet hLiveL hDexL hSGet hLiveS hDexS hMidAcct hDelta
  refine ⟨⟨hAll.1, hOp.1.2.1, fun mk m' hM' hLiveM' hDexM' => ?_⟩, hOp.2⟩
  by_cases hSame : mk = opMktKey
  · subst hSame; exact hOp.1
  · have hSpecs := @serializeTx_slot_info c metas signers ix df.percProgId hB
    have hPostOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ TradeCoreFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM))
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jL))
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jS)) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hnf =>
      (hDelta.memOut x fun hm2 => hm2.elim (fun hlt => by
        have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        omega) hnf).trans (hMidAcct x hx)
    have hdV := txSlot_spanValid df.percProgId hB hjD hNDD hDGet (sz := DexOff.size) hLiveD.2.1
    have hmV := txSlot_spanValid df.percProgId hB hjM hNDM hMGet (sz := MktOff.size) hLiveMOp.2.1
    have hfL := txSlot_spanValid df.percProgId hB hjL hNDL hLGet (sz := PflOff.size) hLiveL.2.1
    have hfS := txSlot_spanValid df.percProgId hB hjS hNDS hSGet (sz := PflOff.size) hLiveS.2.1
    obtain ⟨_, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB
      (fun k => k = (metas[jD]'hjD).key ∨ k = opMktKey ∨ k = (metas[jL]'hjL).key ∨ k = (metas[jS]'hjS).key)
      fun j hj hNDK hnd x hx => by
        have hne0 : j ≠ jD := fun e => hNDK (Or.inl (by subst e; rfl))
        have hne1 : j ≠ jM := fun e => hNDK (Or.inr (Or.inl (by subst e; exact hMKeyEq)))
        have hne2 : j ≠ jL := fun e => hNDK (Or.inr (Or.inr (Or.inl (by subst e; rfl))))
        have hne3 : j ≠ jS := fun e => hNDK (Or.inr (Or.inr (Or.inr (by subst e; rfl))))
        have hI := hSpecs hj hnd
        have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
          u64_add_toNat_noWrap (by have := hI.2.1; have : (40 : UInt64).toNat = 40 := rfl; omega)
        have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
        have hInFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
          unfold inSlotFull inSpanNat; unfold inSpanNat at hx
          have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          rw [hP40] at hx; omega
        exact hPostOutAcc x hxLo fun htf => by
          have hDisjK : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j)
              (hndIdx : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {len : UInt64},
              len.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size →
              ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) len x := fun {idx} hidx hne hndIdx {len} hfit hIn => by
            have hII := hSpecs hidx hndIdx
            have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hidx hj hne hndIdx hnd
            have hDI := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hII.2.1; omega)
            have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
            have hAO : ABI.accDataOffset.toNat = 88 := rfl
            have hX1 := hIn.1; have hX2 := hIn.2
            unfold inSlotFull inSpanNat at hInFull; rcases hDJ with h1 | h2 <;> omega
          rcases tradeCoreFootprint_sub_account_spans hdV hmV hfL hfS htf with h | h | h | h
          · exact hDisjK hjD hne0.symm hNDD (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) h
          · exact hDisjK hjM hne1.symm hNDM (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) h
          · exact hDisjK hjL hne2.symm hNDL (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) h
          · exact hDisjK hjS hne3.symm hNDS (by unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) h
    have hNotWrtCore : ∀ {j : Nat} (hj : j < metas.length)
        (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x →
          sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
      intro j hj hNDj x hx
      have hD0 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjD hj hNDD hNDj 0 DexOff.size
        (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) hx
      have hD1 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjM hj hNDM hNDj 0 MktOff.size
        (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) hx
      have hD2 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjL hj hNDL hNDj 0 PflOff.size
        (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) hx
      have hD3 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjS hj hNDS hNDj 0 PflOff.size
        (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) hx
      have hIJ := hSpecs hj hNDj
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
        rcases hx with h | h <;> (have h1 := h.1; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega)] at h1; omega)
      exact hPostOutAcc x hxLo fun htf => by
        rcases tradeCoreFootprint_sub_account_spans hdV hmV hfL hfS htf with h | h | h | h
        · exact hD0 (by rw [u64_add_0]; exact h)
        · exact hD1 (by rw [u64_add_0]; exact h)
        · exact hD2 (by rw [u64_add_0]; exact h)
        · exact hD3 (by rw [u64_add_0]; exact h)
    have hDSzN : DexOff.size.toNat = 136 := rfl
    have hMSzN : MktOff.size.toNat = 464 := rfl
    have hFSzN : PflOff.size.toNat = 976 := rfl
    have hNotDirty : ¬ (mk = (metas[jD]'hjD).key ∨ mk = opMktKey ∨ mk = (metas[jL]'hjL).key ∨ mk = (metas[jS]'hjS).key) := by
      rintro (rfl | rfl | rfl | rfl)
      · obtain ⟨d', hD', _, hDSz', _, _, _, _, _, _⟩ :=
          commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jD]'hjD).key d hB hDGet jD hjD rfl hNDD hWrtD
            (fun x hx => hNotWrtCore hjD hNDD (Or.inl hx)) (fun x hx => hNotWrtCore hjD hNDD (Or.inr hx))
        rw [hD'] at hM'; cases hM'; have := hDSz'.trans hLiveD.2.1; have := hLiveM'.2.1; omega
      · exact hSame rfl
      · obtain ⟨pL', hPL', _, hLSz', _, _, _, _, _, _⟩ :=
          commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jL]'hjL).key pL hB hLGet jL hjL rfl hNDL hWrtL
            (fun x hx => hNotWrtCore hjL hNDL (Or.inl hx)) (fun x hx => hNotWrtCore hjL hNDL (Or.inr hx))
        rw [hPL'] at hM'; cases hM'; have := hLSz'.trans hLiveL.2.1; have := hLiveM'.2.1; omega
      · obtain ⟨pS', hPS', _, hSSz', _, _, _, _, _, _⟩ :=
          commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jS]'hjS).key pS hB hSGet jS hjS rfl hNDS hWrtS
            (fun x hx => hNotWrtCore hjS hNDS (Or.inl hx)) (fun x hx => hNotWrtCore hjS hNDS (Or.inr hx))
        rw [hPS'] at hM'; cases hM'; have := hSSz'.trans hLiveS.2.1; have := hLiveM'.2.1; omega
    exact (chainMktSideRawSumInv_of_tradeCoreSideDelta hB
      (hAll.2.2 mk m' (hCleanPre mk m' hNotDirty hM' (by rw [hLiveM'.2.1]; decide)) hLiveM' hDexM') hAllCoh
      hjD hjM hjL hjS hNeDM hNeDL hNeDS hNeML hNeMS hNeLS hNDD hNDM hNDL hNDS hWrtD hWrtM hWrtL hWrtS
      hDGet hLiveD hMGet hLiveMOp hDexMOp hMKeyEq hLGet hLiveL hDexL hSGet hLiveS hDexS hMidAcct hDelta).1

/-! ##### 5.3.2 Compiled `Op 10` (`handleRefreshLeg`) & `Op 19` (`handleCloseAccount`) Preservation -/

theorem slot_isDup_false_of_nonDup {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen)
    {j : Nat} (hj : j < specs.length)
    (hND : s.readU8 (accPtr input specs j) = ABI.nonDupMarker) :
    (specs[j]'hj).isDup = false := by
  have hSl := hv.slotsValid j hj
  unfold ValidAccSlot at hSl
  cases hd : (specs[j]'hj).isDup with
  | false => rfl
  | true =>
    simp only [hd, ↓reduceIte] at hSl
    exact absurd (hSl.1.symm.trans hND) hSl.2

private theorem commitTx_writable_data_unchanged
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas (metas[j]'hj).key = true)
    {sPost : SvmState}
    (hAgreeOwnData : let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x, inSpan (p + ABI.accOwnerOffset) 32 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x, inSpanNat (p + ABI.accDataLenOffset) (8 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)) :
    let c' := commitTx c metas signers sPost
    let k := (metas[j]'hj).key
    (match c.accts k with
     | none => (∀ a', c'.accts k = some a' → a'.data.size = 0)
     | some a => ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
         (∀ off, off + 4 ≤ a.data.size → byteArrayReadU32 a'.data off = byteArrayReadU32 a.data off) ∧
         (∀ off, off + 8 ≤ a.data.size → byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off) ∧
         (∀ off, off + 32 ≤ a.data.size → byteArrayReadPubkey a'.data off = byteArrayReadPubkey a.data off) ∧
         (∀ i < a.data.size, byteArrayRead a'.data i = byteArrayRead a.data i)) := by
  intro c' k
  have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hNDj
  cases hOld : c.accts k with
  | none =>
    intro a' hC'
    have hOr0 : (c.acctOrEmpty k).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hOld]; rfl
    obtain ⟨j', hj', hkj', hnd', hSlotC⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have hJ : j = j' := by
      by_cases hne : j = j'
      · exact hne
      · exact absurd hkj'.symm (txAccSpecs_nonDup_key_ne c metas signers hj hj' hne hNDj hnd')
    rcases hJ with rfl
    rw [hSlotC] at hC'; cases hC'
    have hPHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 0 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      have := hI.2.1; rw [hOr0] at this; exact this
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
        (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx => hAgreeOwnData.2 x (by
        unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl
        rw [hP80] at hx; rw [hOr0, hP80]; omega)
    rw [readChainAcctFromSlot_size, hLenEq, serializeTx_slot_accDataLen c metas signers ix df.percProgId hB hj hNDj, hOr0]; rfl
  | some a =>
    have hOrA : (c.acctOrEmpty k).data.size = a.data.size := by unfold Chain.acctOrEmpty; rw [hOld]
    have hPHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      have := hI.2.1; rw [hOrA] at this; exact this
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    obtain ⟨a', hC', hOwn', hSz', _, hByte', _, hU32', hU64', hPk'⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost k a hB hOld j hj rfl hNDj hWrt
        hAgreeOwnData.1 fun x hx =>
          have hx' : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x := hx
          hAgreeOwnData.2 x (by unfold inSpanNat at hx' ⊢; omega)
    have hDNat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
    have hAgrD : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat a.data.size) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hSub : a.data.size < 2 ^ 64 := by omega
      have hN : (UInt64.ofNat a.data.size).toNat = a.data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSub]
      exact hAgreeOwnData.2 x (by unfold inSpan at hx; unfold inSpanNat; rw [hP80, hOrA]; omega)
    refine ⟨a', hC', hOwn', hSz', fun off ho => ?_, fun off ho => ?_, fun off ho => ?_, fun i hi => ?_⟩
    · rw [hU32' off ho]
      have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off).toNat + 4 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega), hDNat, hOffN]; omega
      have hRd := readU32_eq_of_memEqRange hNW fun x hx => hAgrD x (by
        unfold inSpan at hx ⊢; rw [u64_add_toNat_noWrap (by omega), hOffN] at hx
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have hN : (UInt64.ofNat a.data.size).toNat = a.data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      exact hRd.trans (by
        have hS := serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hj hNDj hOld (UInt64.ofNat off) (by rw [hOffN]; exact ho)
        rwa [hOffN] at hS)
    · rw [hU64' off ho]
      have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega), hDNat, hOffN]; omega
      have hRd := readU64_eq_of_memEqRange hNW fun x hx => hAgrD x (by
        unfold inSpan at hx ⊢; rw [u64_add_toNat_noWrap (by omega), hOffN] at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hN : (UInt64.ofNat a.data.size).toNat = a.data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      exact hRd.trans (by
        have hS := serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hj hNDj hOld (UInt64.ofNat off) (by rw [hOffN]; exact ho)
        rwa [hOffN] at hS)
    · rw [hPk' off ho]
      have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off).toNat + 32 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega), hDNat, hOffN]; omega
      have hRd := readPubkey_eq_of_memEqRange hNW fun x hx => hAgrD x (by
        unfold inSpan at hx ⊢; rw [u64_add_toNat_noWrap (by omega), hOffN] at hx
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hN : (UInt64.ofNat a.data.size).toNat = a.data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      exact hRd.trans (by
        have hS := serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hj hNDj hOld (UInt64.ofNat off) (by rw [hOffN]; exact ho)
        rwa [hOffN] at hS)
    · rw [hByte' i hi]
      have hIN : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAgr : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
          (serializeTx c metas signers ix df.percProgId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) :=
        hAgrD _ (by
          unfold inSpan; rw [u64_add_toNat_noWrap (by omega), hDNat, hIN]
          have hN : (UInt64.ofNat a.data.size).toNat = a.data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega)
      exact hAgr.trans (by
        have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB hj hNDj hOld (UInt64.ofNat i) (by rw [hIN]; exact hi)
        rwa [hIN] at hS)

/-- **Gap §2.3b `Op 10` (`Program.handleRefreshLeg`) SVM + Chain Preservation (`sideRawSumInv_preserved_by_refreshLeg`)**:
    Compiled `Program.handleRefreshLeg` (both `optFlag == 0` settle/free AND `optFlag == 2` probeBankrupt)
    preserves `ChainMktSideRawSumInv df _ mktKey pflKeys` AND `ChainAllPflLegCoherent df _`. -/
private theorem refreshLeg_preserves_chain_facts
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hNd : pflKeys.Nodup)
    (hCover : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    (∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys) ∧
    ChainAllPflLegCoherent df c' ∧
    (∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong mPre ∧ acctMktRawBasisShort m' = acctMktRawBasisShort mPre ∧
        acctMktOiLong m' = acctMktOiLong mPre ∧ acctMktOiShort m' = acctMktOiShort mPre ∧
        acctMktActiveLegs m' = acctMktActiveLegs mPre) ∧
    (∀ mk mPre, c.accts mk = some mPre → isLiveMktAcct df.percProgId mPre → acctMktDex mPre = df.dexKey →
      ∃ m', c'.accts mk = some m' ∧ isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong mPre ∧ acctMktRawBasisShort m' = acctMktRawBasisShort mPre ∧
        acctMktOiLong m' = acctMktOiLong mPre ∧ acctMktOiShort m' = acctMktOiShort mPre ∧
        acctMktActiveLegs m' = acctMktActiveLegs mPre) ∧
    (∀ mk sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      sumChainLegs (legSideRawBasis df c' mk sd) MAX_LEGS.toNat pflKeys =
        sumChainLegs (legSideRawBasis df c mk sd) MAX_LEGS.toNat pflKeys ∧
      countChainLegs (legOpenBool df c' mk) MAX_LEGS.toNat pflKeys =
        countChainLegs (legOpenBool df c mk) MAX_LEGS.toNat pflKeys) := by
  intro c'
  let sPre := serializeTx c metas signers ix df.percProgId
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun _ => rfl
  have hS0Sp : s0.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  let specs := txAccSpecs c metas signers
  have hRun' := hRun
  unfold Program.handleRefreshLeg at hRun'
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨⟨nAcc, pDex, ixSl, pidPtr⟩, s1, hParse, hRun'⟩
  rw [hv0.parseIxOnly_valid] at hParse; cases hParse
  have ⟨hNGe3, hRun'⟩ := bind_require_ok hRun'
  have h3 : 3 ≤ metas.length := by
    have hGe3N := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNGe3)
    have hLen : metas.length ≤ MAX_TX_ACCOUNTS := hB.1
    have hM : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hGe3N; exact hGe3N
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨pMkt, _, hNC1, hRun'⟩
  rw [hv0.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hNC1; cases hNC1
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨pPfl, _, hNC2, hRun'⟩
  rw [hv0.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; exact h1)] at hNC2; cases hNC2
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND2, hRun'⟩
  have hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 : (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  have hnd2 : (specs[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hND2).1
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW2, hRun'⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hW2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk2, hRun'⟩
  have hPidS0 : readPubkey s0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_pidPtr_agree hB (fun x _ => hS0Mem x)
  have ⟨d, hDGet, hDOwn, hDSz, hDMag⟩ :=
    slot_checkOwnedMagic_of_mem_eq hB h0 hnd0 (by decide) (fun x _ => hS0Mem x) hChk0 hPidS0
  have ⟨mOp, hMGet, hMOwn, hMSz, hMMag⟩ :=
    slot_checkOwnedMagic_of_mem_eq hB h1 hnd1 (by decide) (fun x _ => hS0Mem x) hChk1 hPidS0
  have ⟨pOp, hPGet, hPOwn, hPSz, hPMag⟩ :=
    slot_checkOwnedMagic_of_mem_eq hB h2 hnd2 (by decide) (fun x _ => hS0Mem x) hChk2 hPidS0
  have hLiveD : isLiveDexAcct df.percProgId d := ⟨hDOwn, hDSz, hDMag⟩
  have hLiveMOp : isLiveMktAcct df.percProgId mOp := ⟨hMOwn, hMSz, hMMag⟩
  have hLivePOp : isLivePflAcct df.percProgId pOp := ⟨hPOwn, hPSz, hPMag⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, _, hRun'⟩
  have hRun' := (bind_require_ok (bind_loadU8_ok hRun')).2
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨curSlot, sClk, hClk, hRun'⟩
  have hSp0 : StackRoom s0 96 := ⟨by rw [hS0Sp]; decide, by rw [hS0Sp]; exact Nat.le_refl _⟩
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s0 sClk (hSp0.mono (by decide)) hClk
  have hRun' := bind_loadU64_ok hRun'
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) hRun' with ⟨slotIdx, _, hRun'⟩
  have ⟨hSlotLt, hRun'⟩ := bind_require_ok hRun'
  have hSlotN : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLt)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, _, hRun'⟩
  have hClkMemAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = sPre.mem x := fun x hx =>
    (hAccClk x (by have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
                   omega)).trans (hS0Mem x)
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have hdV := txSlot_spanValid df.percProgId hB h0 hnd0 hDGet (sz := DexOff.size) hDSz
  have hmV := txSlot_spanValid df.percProgId hB h1 hnd1 hMGet (sz := MktOff.size) hMSz
  have hfV := txSlot_spanValid df.percProgId hB h2 hnd2 hPGet (sz := PflOff.size) hPSz
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide)
  have hDisjDF := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide)
  have hDisjMF := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide)
  have hPostProp :
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SettleRefreshFootprint dData mData fData slotIdx false x →
        ¬ FreeLegFootprint fData slotIdx x →
        ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.bankruptMark) 1 x →
        ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.lastRefreshSlot) 8 x →
        sPost.mem x = sPre.mem x) ∧
      sPost.readU64 (mData + MktOff.rawBasisLong) = sClk.readU64 (mData + MktOff.rawBasisLong) ∧
      sPost.readU64 (mData + MktOff.rawBasisShort) = sClk.readU64 (mData + MktOff.rawBasisShort) ∧
      sPost.readU64 (mData + MktOff.oiLong) = sClk.readU64 (mData + MktOff.oiLong) ∧
      sPost.readU64 (mData + MktOff.oiShort) = sClk.readU64 (mData + MktOff.oiShort) ∧
      sPost.readU64 (mData + MktOff.activeLegs) = sClk.readU64 (mData + MktOff.activeLegs) ∧
      (∀ mktK sd, svmPflSum mktK sd fData sPost = svmPflSum mktK sd fData sClk) ∧
      (∀ mktK, svmPflCount mktK fData sPost = svmPflCount mktK fData sClk) ∧
      (∀ mktK, SvmPflMktCoherent mktK fData sClk → SvmPflMktCoherent mktK fData sPost) := by
    have hLpV := legPtrAt_spanValid hfV hSlotN
    have hMSzN : MktOff.size.toNat = 464 := rfl
    have hFSzN : PflOff.size.toNat = 976 := rfl
    have hDSzN : DexOff.size.toNat = 136 := rfl
    have hStrN : PflOff.legStride.toNat = 104 := rfl
    have hHdrN : PflOff.headerSize.toNat = 144 := rfl
    have hFreeDisjM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → ∀ x, inSpan (mData + o) 8 x → ¬ FreeLegFootprint fData slotIdx x := fun o ho x hx hf =>
      not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotN hf) (hmV.inSpan_sub (by rw [hMSzN]; exact ho) hx)
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hOptCase : ∃ optFlag : UInt8,
        (if (optFlag == 2) = true then
          let lp := Program.legPtrAt fData slotIdx
          do let side ← loadU8 lp LegOff.side
             let rawB ← loadU64 lp LegOff.rawBasis
             SolanaM.require (side != SIDE_FLAT && decide (rawB > 0)) PErr.positionHealthy
             let kSide ← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
             let entryK ← loadU64 lp LegOff.entryK
             SolanaM.require (decide (entryK > kSide)) PErr.positionHealthy
             let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
             let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 fData PflOff.capital)
             let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
             SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
             storeU8 lp LegOff.bankruptMark 1
             storeU64 lp LegOff.lastRefreshSlot curSlot
        else do
          SolanaM.require (optFlag == 0) PErr.invalidParams
          let _ ← Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false
          Program.freeLegIfEmpty fData slotIdx) sClk = .ok () sPost := by
      by_cases hIx2 : UInt64.ofNat ix.size ≥ 2
      · simp only [hIx2, ↓reduceIte] at hRun'
        rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨optFlag, sOpt, hOpt, hRun'⟩
        rw [loadU8_ok_iff] at hOpt; rcases hOpt with ⟨_, hOpt⟩; subst sOpt
        exact ⟨optFlag, hRun'⟩
      · simp only [hIx2, ↓reduceIte] at hRun'
        exact ⟨0, hRun'⟩
    rcases hOptCase with ⟨optFlag, hRun'⟩
    by_cases hProbe : (optFlag == 2) = true
    · simp only [hProbe, ↓reduceIte] at hRun'
      have hRun' := bind_loadU8_ok hRun'
      have hRun' := bind_loadU64_ok hRun'
      have hRun' := (bind_require_ok hRun').2
      have hRun' := bind_loadU64_ok hRun'
      have hRun' := bind_loadU64_ok hRun'
      have hRun' := (bind_require_ok hRun').2
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨loss, sM, hMul, hRun'⟩
      have hSp0 : StackRoom s0 96 := ⟨by rw [hS0Sp]; decide, by rw [hS0Sp]; decide⟩
      have hSpClk : StackRoom sClk 56 := hStClk.room_after (need := 56) hSp0
      have ⟨_, hAccMul, _⟩ := mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) loss sClk sM (hSpClk.mono (by omega)) (by decide) hMul
      have hRun' := bind_loadU64_ok hRun'
      have hRun' := bind_loadU64_ok hRun'
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun' with ⟨_, _, hRun'⟩
      have hRun' := bind_loadU64_ok hRun'
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun' with ⟨_, _, hRun'⟩
      have hRun' := (bind_require_ok hRun').2
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨_, sW1, hW1, hW2⟩
      rw [storeU8_ok_iff] at hW1; subst hW1
      rw [storeU64_ok_iff] at hW2; subst sPost
      have hSMAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = sPre.mem x := fun x hx =>
        (hAccMul x (by omega)).trans (hClkMemAcc x hx)
      let lp := Program.legPtrAt fData slotIdx
      have hMemOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ SettleRefreshFootprint dData mData fData slotIdx false x →
          ¬ FreeLegFootprint fData slotIdx x →
          ¬ inSpan (lp + LegOff.bankruptMark) 1 x →
          ¬ inSpan (lp + LegOff.lastRefreshSlot) 8 x →
          ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot).mem x = sPre.mem x :=
        fun x hx _ _ hnb hnl => by
          have hLrs := (hLpV.off_noWrap (off := LegOff.lastRefreshSlot) (w := 8) (by decide) (by decide)).2.1
          have hBm := mem_writeU8_outside sM (lp + LegOff.bankruptMark) x 1 hnb
          rw [mem_writeU64_outside_span _ _ x _ hLrs hnl, hBm, hSMAcc x hx]
      have hNotBmLrsM : ∀ o : UInt64, o.toNat + 8 ≤ 464 →
          (∀ x, inSpan (mData + o) 8 x → ¬ inSpan (lp + LegOff.bankruptMark) 1 x ∧ ¬ inSpan (lp + LegOff.lastRefreshSlot) 8 x) :=
        fun o ho x hx =>
          ⟨fun hb => not_inSpan_of_spansDisjoint hDisjMF
            (legPtrAt_inSpan_pfl hfV hSlotN (hLpV.inSpan_sub (off := LegOff.bankruptMark) (w := 1) (by decide) (by dsimp only [lp, fData, specs] at hb; exact hb)))
            (hmV.inSpan_sub (by rw [hMSzN]; exact ho) hx),
           fun hl => not_inSpan_of_spansDisjoint hDisjMF
            (legPtrAt_inSpan_pfl hfV hSlotN (hLpV.inSpan_sub (off := LegOff.lastRefreshSlot) (w := 8) (by decide) (by dsimp only [lp, fData, specs] at hl; exact hl)))
            (hmV.inSpan_sub (by rw [hMSzN]; exact ho) hx)⟩
      have hMUnch : ∀ o : UInt64, o.toNat + 8 ≤ 464 →
          ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot).readU64 (mData + o) =
          sClk.readU64 (mData + o) := fun o ho =>
        readU64_eq_of_memEqRange (hmV.off_noWrap (off := o) (w := 8) (by rw [hMSzN]; exact ho) (by decide)).2.1 fun x hx =>
          by
            have hLrs := (hLpV.off_noWrap (off := LegOff.lastRefreshSlot) (w := 8) (by decide) (by decide)).2.1
            have ⟨hb1, hb2⟩ := hNotBmLrsM o ho x hx
            have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
              Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h1 hnd1) (hmV.inSpan_sub (by rw [hMSzN]; exact ho) hx).1
            rw [mem_writeU64_outside_span _ _ x _ hLrs hb2,
                mem_writeU8_outside sM (lp + LegOff.bankruptMark) x 1 hb1,
                hAccMul x (by omega)]
      have hLegUnch : ∀ j < 8,
          let lj := Program.legPtrAt fData (UInt64.ofNat j)
          ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot).readU8 (lj + LegOff.active) = sClk.readU8 (lj + LegOff.active) ∧
          ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot).readU8 (lj + LegOff.side) = sClk.readU8 (lj + LegOff.side) ∧
          readPubkey ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot) (lj + LegOff.market) = readPubkey sClk (lj + LegOff.market) ∧
          ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot).readU64 (lj + LegOff.rawBasis) = sClk.readU64 (lj + LegOff.rawBasis) :=
        fun j hj => by
          have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
          have hLjV := legPtrAt_spanValid hfV hjU
          have hFieldNo : ∀ o w : UInt64, o.toNat + w.toNat ≤ 56 →
              ((o.toNat + w.toNat ≤ 2) ∨ (16 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 56)) →
              ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j) + o) w x →
              ¬ inSpan (lp + LegOff.bankruptMark) 1 x ∧ ¬ inSpan (lp + LegOff.lastRefreshSlot) 8 x := fun o w how hsep x hx => by
            by_cases hjs : j = slotIdx.toNat
            · subst hjs; rw [UInt64.ofNat_toNat] at hx
              have hLp2 := hLpV.2; rw [hStrN] at hLp2
              dsimp only [lp, fData, specs] at hLp2 hx ⊢
              have hxb := inSpan_add_bounds (by omega) hx
              have cBm : LegOff.bankruptMark.toNat = 2 := rfl
              have cLrs : LegOff.lastRefreshSlot.toNat = 88 := rfl
              have h1n : (1 : UInt64).toNat = 1 := rfl
              have h8n : (8 : UInt64).toNat = 8 := rfl
              exact ⟨fun hb => by have := inSpan_add_bounds (by omega) hb; rcases hsep with _ | ⟨_, _⟩ <;> omega,
                     fun hl => by have := inSpan_add_bounds (by omega) hl; rcases hsep with _ | ⟨_, _⟩ <;> omega⟩
            · have hNeU : UInt64.ofNat j ≠ slotIdx := fun e => hjs (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
              have hDj := legPtrAt_disj_slots hfV hjU hSlotN hNeU
              have hInJ := hLjV.inSpan_sub (by rw [hStrN]; omega) hx
              exact ⟨fun hb => not_inSpan_of_spansDisjoint hDj (hLpV.inSpan_sub (off := LegOff.bankruptMark) (w := 1) (by decide) hb) hInJ,
                     fun hl => not_inSpan_of_spansDisjoint hDj (hLpV.inSpan_sub (off := LegOff.lastRefreshSlot) (w := 8) (by decide) hl) hInJ⟩
          have hWrMem : ∀ o w : UInt64, o.toNat + w.toNat ≤ 56 →
              ((o.toNat + w.toNat ≤ 2) ∨ (16 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 56)) →
              ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j) + o) w x →
              ((sM.writeU8 (lp + LegOff.bankruptMark) 1).writeU64 (lp + LegOff.lastRefreshSlot) curSlot).mem x = sClk.mem x :=
            fun o w how hsep x hx => by
              have ⟨hb1, hb2⟩ := hFieldNo o w how hsep x hx
              have hLrs := (hLpV.off_noWrap (off := LegOff.lastRefreshSlot) (w := 8) (by decide) (by decide)).2.1
              have hInF : inSpan fData PflOff.size x :=
                legPtrAt_inSpan_pfl hfV hjU (hLjV.inSpan_sub (by rw [hStrN]; omega) hx)
              have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
                have hInF' := hInF; dsimp only [fData, specs] at hInF'
                exact Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h2 hnd2) hInF'.1
              rw [mem_writeU64_outside_span _ _ x _ hLrs hb2,
                  mem_writeU8_outside sM (lp + LegOff.bankruptMark) x 1 hb1,
                  hAccMul x (by omega)]
          have hInBnd : ∀ {o : UInt64},
              inSpan (Program.legPtrAt fData (UInt64.ofNat j) + o) 1 (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun {_} =>
            ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
          refine ⟨hWrMem LegOff.active 1 (by decide) (Or.inl (by decide)) _ hInBnd,
                  hWrMem LegOff.side 1 (by decide) (Or.inl (by decide)) _ hInBnd,
                  readPubkey_eq_of_memEqRange (hLjV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
                    (hWrMem LegOff.market 32 (by decide) (Or.inr ⟨by decide, by decide⟩)),
                  readU64_eq_of_memEqRange (hLjV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
                    (hWrMem LegOff.rawBasis 8 (by decide) (Or.inr ⟨by decide, by decide⟩))⟩
      refine ⟨hMemOut, hMUnch MktOff.rawBasisLong (by decide), hMUnch MktOff.rawBasisShort (by decide),
        hMUnch MktOff.oiLong (by decide), hMUnch MktOff.oiShort (by decide), hMUnch MktOff.activeLegs (by decide),
        fun mktK sd => sumN_congr _ _ 8 fun j hj => by
          obtain ⟨hA, hS, hM, hR⟩ := hLegUnch j hj
          unfold svmLegSideRaw; dsimp only; rw [hA, hS, hM, hR],
        fun mktK => countN_congr _ _ 8 fun j hj => by
          obtain ⟨hA, hS, hM, hR⟩ := hLegUnch j hj
          unfold svmLegOpen; dsimp only; rw [hA, hS, hM, hR],
        fun mktK hCoh j hj hAct hMkt => by
          obtain ⟨hA, hS, hM, hR⟩ := hLegUnch j hj
          rw [hA] at hAct; rw [hM] at hMkt; rw [hS, hR]; exact hCoh j hj hAct hMkt⟩
    · simp only [hProbe, Bool.false_eq_true, ↓reduceIte] at hRun'
      have hRun' := (bind_require_ok hRun').2
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨_, sSet, hSet, hFree⟩
      have hSp0 : StackRoom s0 96 := ⟨by rw [hS0Sp]; decide, by rw [hS0Sp]; decide⟩
      have hSpClk : StackRoom sClk 56 := hStClk.room_after (need := 56) hSp0
      have hSetMem := (kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot _ false sClk sSet hdV hmV hfV hSlotN hDisjDM hDisjDF hDisjMF hSpClk hSet).1
      have hSetSide := settleAndRefreshLeg_preserves_svm_side hdV hmV hfV hSlotN hDisjDM hDisjDF hDisjMF hSpClk hSet
      have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx sSet sPost hfV hSlotN hFree
      have hFreeState := kernel_freeLegIfEmpty_state fData slotIdx sSet sPost hfV hSlotN hFree
      have hFreeM : ∀ o : UInt64, o.toNat + 8 ≤ 464 → sPost.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho =>
        readU64_eq_of_memEqRange (hmV.off_noWrap (off := o) (w := 8) (by rw [hMSzN]; exact ho) (by decide)).2.1
          fun x hx => hFreeSpec.1 x (hFreeDisjM o ho x hx)
      have hMemOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ SettleRefreshFootprint dData mData fData slotIdx false x →
          ¬ FreeLegFootprint fData slotIdx x →
          ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.bankruptMark) 1 x →
          ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.lastRefreshSlot) 8 x →
          sPost.mem x = sPre.mem x := fun x hx hns hnf _ _ => by
        rw [hFreeSpec.1 x hnf, hSetMem x fun hm2 => hm2.elim (fun hlt => by omega) hns, hClkMemAcc x hx]
      have hPflFree : (∀ mktK sd, svmPflSum mktK sd fData sPost = svmPflSum mktK sd fData sSet) ∧
          (∀ mktK, svmPflCount mktK fData sPost = svmPflCount mktK fData sSet) ∧
          (∀ mktK, SvmPflMktCoherent mktK fData sSet → SvmPflMktCoherent mktK fData sPost) := by
        rcases hFreeState with rfl | ⟨hSdF, hRw0, hAct0⟩
        · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
        · have hOthL : ∀ j < 8, j ≠ slotIdx.toNat →
              ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j)) PflOff.legStride x → sPost.mem x = sSet.mem x := fun j hj hne x hx => by
            have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
            have hNeU : UInt64.ofNat j ≠ slotIdx := fun e => hne (by rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
            exact hFreeSpec.1 x fun hf => by
              dsimp only [fData, specs] at hx
              exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfV hjU hSlotN hNeU).symm hx hf
          have hOthFields : ∀ j < 8, j ≠ slotIdx.toNat →
              let lj := Program.legPtrAt fData (UInt64.ofNat j)
              sPost.readU8 (lj + LegOff.active) = sSet.readU8 (lj + LegOff.active) ∧
              sPost.readU8 (lj + LegOff.side) = sSet.readU8 (lj + LegOff.side) ∧
              readPubkey sPost (lj + LegOff.market) = readPubkey sSet (lj + LegOff.market) ∧
              sPost.readU64 (lj + LegOff.rawBasis) = sSet.readU64 (lj + LegOff.rawBasis) := fun j hj hne => by
            have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
            have hLjV := legPtrAt_spanValid hfV hjU
            have hInBnd : ∀ {o : UInt64},
                inSpan (Program.legPtrAt fData (UInt64.ofNat j) + o) 1 (Program.legPtrAt fData (UInt64.ofNat j) + o) := fun {_} =>
              ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
            refine ⟨hOthL j hj hne _ (hLjV.inSpan_sub (by rw [hStrN]; decide) hInBnd),
                    hOthL j hj hne _ (hLjV.inSpan_sub (by rw [hStrN]; decide) hInBnd),
                    readPubkey_eq_of_memEqRange (hLjV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
                      fun x hx => hOthL j hj hne x (hLjV.inSpan_sub (by rw [hStrN]; decide) hx),
                    readU64_eq_of_memEqRange (hLjV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
                      fun x hx => hOthL j hj hne x (hLjV.inSpan_sub (by rw [hStrN]; decide) hx)⟩
          refine ⟨fun mktK sd => sumN_congr _ _ 8 fun j hj => ?_,
                  fun mktK => countN_congr _ _ 8 fun j hj => ?_,
                  fun mktK hCoh j hj hAct hMkt => ?_⟩
          · by_cases hjs : j = slotIdx.toNat
            · subst hjs; unfold svmLegSideRaw; dsimp only; rw [UInt64.ofNat_toNat, hAct0, hSdF]
              by_cases hA : (sSet.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
                  readPubkey sSet (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
                  SIDE_FLAT == sd) = true
              · have hActF0 : ((0 : UInt8) != 0) = false := rfl
                simp only [hActF0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hA, hRw0]; rfl
              · have hAF : (sSet.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0 &&
                    readPubkey sSet (Program.legPtrAt fData slotIdx + LegOff.market) == mktK &&
                    SIDE_FLAT == sd) = false := Bool.eq_false_iff.mpr hA
                have hActF0 : ((0 : UInt8) != 0) = false := rfl
                simp only [hActF0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hAF]
            · obtain ⟨hA, hS, hM, hR⟩ := hOthFields j hj hjs
              unfold svmLegSideRaw; dsimp only; rw [hA, hS, hM, hR]
          · by_cases hjs : j = slotIdx.toNat
            · subst hjs; unfold svmLegOpen; dsimp only; rw [UInt64.ofNat_toNat, hAct0, hSdF, hRw0]; simp
            · obtain ⟨hA, hS, hM, hR⟩ := hOthFields j hj hjs
              unfold svmLegOpen; dsimp only; rw [hA, hS, hM, hR]
          · by_cases hjs : j = slotIdx.toNat
            · subst hjs; rw [UInt64.ofNat_toNat, hAct0] at hAct; exact absurd rfl hAct
            · obtain ⟨hA, hS, hM, hR⟩ := hOthFields j hj hjs
              rw [hA] at hAct; rw [hM] at hMkt; rw [hS, hR]; exact hCoh j hj hAct hMkt
      refine ⟨hMemOut,
        (hFreeM MktOff.rawBasisLong (by decide)).trans hSetSide.1,
        (hFreeM MktOff.rawBasisShort (by decide)).trans hSetSide.2.1,
        (hFreeM MktOff.oiLong (by decide)).trans hSetSide.2.2.1,
        (hFreeM MktOff.oiShort (by decide)).trans hSetSide.2.2.2.1,
        (hFreeM MktOff.activeLegs (by decide)).trans hSetSide.2.2.2.2.1,
        fun mktK sd => (hPflFree.1 mktK sd).trans (hSetSide.2.2.2.2.2.2.2.1 mktK sd),
        fun mktK => (hPflFree.2.1 mktK).trans (hSetSide.2.2.2.2.2.2.2.2.1 mktK),
        fun mktK hCoh => hPflFree.2.2 mktK (hSetSide.2.2.2.2.2.2.2.2.2 mktK hCoh)⟩
  obtain ⟨hMemOut, hMRL, hMRS, hMOL, hMOS, hMAct, hPSum, hPCnt, hPCoh⟩ := hPostProp
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hMSzN : MktOff.size.toNat = 464 := rfl
  have hFSzN : PflOff.size.toNat = 976 := rfl
  have hDSzN : DexOff.size.toNat = 136 := rfl
  have hNotFootD : ∀ o len : UInt64, (o.toNat + len.toNat ≤ 96) →
      ∀ x, inSpan (dData + o) len x →
      ¬ SettleRefreshFootprint dData mData fData slotIdx false x ∧ ¬ FreeLegFootprint fData slotIdx x ∧
      ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.bankruptMark) 1 x ∧ ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.lastRefreshSlot) 8 x :=
    fun o len ho x hx => by
      have hxd := hdV.inSpan_sub (by rw [hDSzN]; omega) hx
      have hd2 : dData.toNat + 136 < 2 ^ 64 := by have := hdV.2; rw [hDSzN] at this; exact this
      have hxb := inSpan_add_bounds (by omega) hx
      refine ⟨fun hSF => ?_,
        fun hF => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotN hF) hxd,
        fun hB => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotN ((legPtrAt_spanValid hfV hSlotN).inSpan_sub (by decide) hB)) hxd,
        fun hL => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotN ((legPtrAt_spanValid hfV hSlotN).inSpan_sub (by decide) hL)) hxd⟩
      have d1 : DexOff.totalInsurance.toNat = 104 := rfl
      have d2 : DexOff.totalCapital.toNat = 96 := rfl
      have d3 : DexOff.totalResidual.toNat = 112 := rfl
      have d4 : DexOff.totalRewards.toNat = 120 := rfl
      have d5 : DexOff.totalBuffer.toNat = 128 := rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl
      rcases hSF with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
      · have := inSpan_add_bounds (by omega) h; omega
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
      · have := inSpan_add_bounds (by omega) h; omega
      · have := inSpan_add_bounds (by omega) h; omega
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
      · rcases h with h | h | h | h
        · have := inSpan_add_bounds (by omega) h; omega
        · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
        · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
        · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxd
      · rcases h with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDisjDF (hfV.inSpan_sub (by decide) h) hxd
        · exact not_inSpan_of_spansDisjoint hDisjDF (hfV.inSpan_sub (by decide) h) hxd
        · exact not_inSpan_of_spansDisjoint hDisjDF (hfV.inSpan_sub (by decide) h) hxd
        · exact not_inSpan_of_spansDisjoint hDisjDF (hfV.inSpan_sub (by decide) h) hxd
        · exact not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotN h) hxd
  have hNotFootM : ∀ o len : UInt64, o.toNat + len.toNat ≤ 176 →
      ∀ x, inSpan (mData + o) len x →
      ¬ SettleRefreshFootprint dData mData fData slotIdx false x ∧ ¬ FreeLegFootprint fData slotIdx x ∧
      ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.bankruptMark) 1 x ∧ ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.lastRefreshSlot) 8 x :=
    fun o len ho x hx => by
      have hxm := hmV.inSpan_sub (by rw [hMSzN]; omega) hx
      have hm2 : mData.toNat + 464 < 2 ^ 64 := by have := hmV.2; rw [hMSzN] at this; exact this
      have hxb := inSpan_add_bounds (by omega) hx
      refine ⟨fun hSF => ?_,
        fun hF => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotN hF) hxm,
        fun hB => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotN ((legPtrAt_spanValid hfV hSlotN).inSpan_sub (by decide) hB)) hxm,
        fun hL => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotN ((legPtrAt_spanValid hfV hSlotN).inSpan_sub (by decide) hL)) hxm⟩
      have m1 : MktOff.insurance.toNat = 184 := rfl; have m2 : MktOff.insFronted.toNat = 360 := rfl
      have m3 : MktOff.cumFronted.toNat = 440 := rfl; have m4 : MktOff.cumRepaid.toNat = 448 := rfl
      have m5 : MktOff.totalPosPnl.toNat = 192 := rfl; have m6 : MktOff.realizedPool.toNat = 176 := rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl
      rcases hSF with h | h | h | h | h | h | h | h | h | ⟨hF, _⟩ | h
      · exact not_inSpan_of_spansDisjoint hDisjDM.symm (hdV.inSpan_sub (by decide) h) hxm
      · have := inSpan_add_bounds (by omega) h; omega
      · have := inSpan_add_bounds (by omega) h; omega
      · have := inSpan_add_bounds (by omega) h; omega
      · have := inSpan_add_bounds (by omega) h; omega
      · exact not_inSpan_of_spansDisjoint hDisjDM.symm (hdV.inSpan_sub (by decide) h) hxm
      · exact not_inSpan_of_spansDisjoint hDisjDM.symm (hdV.inSpan_sub (by decide) h) hxm
      · have := inSpan_add_bounds (by omega) h; omega
      · have := inSpan_add_bounds (by omega) h; omega
      · cases hF
      · rcases h with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hxm
        · exact not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hxm
        · exact not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hxm
        · exact not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hxm
        · exact not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotN h) hxm
  have hNotFootP : ∀ o len : UInt64, (o.toNat + len.toNat ≤ 16 ∨ (24 ≤ o.toNat ∧ o.toNat + len.toNat ≤ 88)) →
      ∀ x, inSpan (fData + o) len x →
      ¬ SettleRefreshFootprint dData mData fData slotIdx false x ∧ ¬ FreeLegFootprint fData slotIdx x ∧
      ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.bankruptMark) 1 x ∧ ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.lastRefreshSlot) 8 x :=
    fun o len ho x hx => by
      have hxf := hfV.inSpan_sub (by rw [hFSzN]; rcases ho with h1 | h2 <;> omega) hx
      have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hfV.2; rw [hFSzN] at this; exact this
      have hxb := inSpan_add_bounds (by rcases ho with h1 | h2 <;> omega) hx
      have hHdrD : SpanValid fData PflOff.headerSize := ⟨hfV.1, by have := hfV.2; rw [hFSzN] at this; have : PflOff.headerSize.toNat = 144 := rfl; omega⟩
      have hDisjH := legPtrAt_disj_hdr hfV hSlotN
      have hInH : inSpan fData PflOff.headerSize x := hHdrD.inSpan_sub (by have : PflOff.headerSize.toNat = 144 := rfl; rcases ho with h1 | h2 <;> omega) hx
      refine ⟨fun hSF => ?_,
        fun hF => not_inSpan_of_spansDisjoint hDisjH hF hInH,
        fun hB => not_inSpan_of_spansDisjoint hDisjH ((legPtrAt_spanValid hfV hSlotN).inSpan_sub (by decide) hB) hInH,
        fun hL => not_inSpan_of_spansDisjoint hDisjH ((legPtrAt_spanValid hfV hSlotN).inSpan_sub (by decide) hL) hInH⟩
      have c1 : PflOff.capital.toNat = 88 := rfl; have c2 : PflOff.totalLockedMm.toNat = 16 := rfl
      have c3 : PflOff.totalMm.toNat = 96 := rfl; have c4 : PflOff.totalIm.toNat = 104 := rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl
      rcases hSF with h | h | h | h | h | h | h | h | h | ⟨hF, _⟩ | h
      · exact not_inSpan_of_spansDisjoint hDisjDF.symm (hdV.inSpan_sub (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint hDisjMF.symm (hmV.inSpan_sub (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint hDisjMF.symm (hmV.inSpan_sub (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint hDisjMF.symm (hmV.inSpan_sub (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint hDisjMF.symm (hmV.inSpan_sub (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint hDisjDF.symm (hdV.inSpan_sub (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint hDisjDF.symm (hdV.inSpan_sub (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint hDisjMF.symm (hmV.inSpan_sub (by decide) h) hxf
      · exact not_inSpan_of_spansDisjoint hDisjMF.symm (hmV.inSpan_sub (by decide) h) hxf
      · cases hF
      · rcases h with h | h | h | h | h
        · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
        · have := inSpan_add_bounds (by omega) h; rcases ho with h1 | h2 <;> omega
        · exact not_inSpan_of_spansDisjoint hDisjH h hInH
  have hPostOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → ¬ inSpan fData PflOff.size x →
      sPost.mem x = sPre.mem x := fun x hx hnd hnm hnf =>
    hMemOut x hx
      (fun hSF => by
        rcases hSF with h | h | h | h | h | h | h | h | h | ⟨hF, _⟩ | h
        · exact hnd (hdV.inSpan_sub (by decide) h)
        · exact hnm (hmV.inSpan_sub (by decide) h)
        · exact hnm (hmV.inSpan_sub (by decide) h)
        · exact hnm (hmV.inSpan_sub (by decide) h)
        · exact hnm (hmV.inSpan_sub (by decide) h)
        · exact hnd (hdV.inSpan_sub (by decide) h)
        · exact hnd (hdV.inSpan_sub (by decide) h)
        · exact hnm (hmV.inSpan_sub (by decide) h)
        · exact hnm (hmV.inSpan_sub (by decide) h)
        · cases hF
        · rcases h with h | h | h | h | h
          · exact hnf (hfV.inSpan_sub (by decide) h)
          · exact hnf (hfV.inSpan_sub (by decide) h)
          · exact hnf (hfV.inSpan_sub (by decide) h)
          · exact hnf (hfV.inSpan_sub (by decide) h)
          · exact hnf (legPtrAt_inSpan_pfl hfV hSlotN h))
      (fun hF => hnf (legPtrAt_inSpan_pfl hfV hSlotN hF))
      (fun hB => hnf (legPtrAt_inSpan_pfl hfV hSlotN ((legPtrAt_spanValid hfV hSlotN).inSpan_sub (by decide) hB)))
      (fun hL => hnf (legPtrAt_inSpan_pfl hfV hSlotN ((legPtrAt_spanValid hfV hSlotN).inSpan_sub (by decide) hL)))
  have hNotWrt : ∀ {j : Nat} (hj : j < metas.length)
      (hNDj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun {j} hj hNDj {x} hx => by
    have hD0 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB h0 hj hnd0 hNDj 0 DexOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide) hx
    have hD1 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB h1 hj hnd1 hNDj 0 MktOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide) hx
    have hD2 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB h2 hj hnd2 hNDj 0 PflOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide) hx
    have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hNDj
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      dsimp only [specs] at hx
      rcases hx with h | h <;> (have h1 := h.1; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega)] at h1; omega)
    exact hPostOutAcc x hxLo (by rw [← u64_add_0 dData]; exact hD0) (by rw [← u64_add_0 mData]; exact hD1) (by rw [← u64_add_0 fData]; exact hD2)
  let dKey := (metas[0]'h0).key; let mOpKey := (metas[1]'h1).key; let pOpKey := (metas[2]'h2).key
  have ⟨hCleanKeep, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB
    (fun k => k = dKey ∨ k = mOpKey ∨ k = pOpKey) fun j hj hNDK hnd x hx => by
      have hne0 : j ≠ 0 := fun e => hNDK (Or.inl (by subst e; rfl))
      have hne1 : j ≠ 1 := fun e => hNDK (Or.inr (Or.inl (by subst e; rfl)))
      have hne2 : j ≠ 2 := fun e => hNDK (Or.inr (Or.inr (by subst e; rfl)))
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
      have h40n : (40 : UInt64).toNat = 40 := rfl
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_toNat_noWrap (by have := hI.2.1; omega)
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      have hInFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hP40] at hx
        have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      have hDisjK : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j)
          (hndIdx : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {len : UInt64},
          len.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) len x := fun {idx} hidx hne hndIdx {len} hfit hIn => by
        have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndIdx
        have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hidx hj hne hndIdx hnd
        have hDI := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hII.2.1; omega)
        have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
        have hX1 := hIn.1; have hX2 := hIn.2
        unfold inSlotFull inSpanNat at hInFull; rcases hDJ with h1 | h2 <;> omega
      exact hPostOutAcc x hxLo
        (hDisjK h0 hne0.symm hnd0 (by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide))
        (hDisjK h1 hne1.symm hnd1 (by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide))
        (hDisjK h2 hne2.symm hnd2 (by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide))
  obtain ⟨d', hD', _, hDSz', _, _, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost dKey d hB hDGet 0 h0 rfl hnd0 hWrt0
      (fun x hx => hNotWrt h0 hnd0 (Or.inl hx)) (fun x hx => hNotWrt h0 hnd0 (Or.inr hx))
  obtain ⟨mOp', hMOp', hMOwn', hMSz', _, _, _, hMU32', hMU64', hMPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost mOpKey mOp hB hMGet 1 h1 rfl hnd1 hWrt1
      (fun x hx => hNotWrt h1 hnd1 (Or.inl hx)) (fun x hx => hNotWrt h1 hnd1 (Or.inr hx))
  obtain ⟨pOp', hPOp', hPOwn', hPSz', _, hPByte', _, hPU32', hPU64', hPPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost pOpKey pOp hB hPGet 2 h2 rfl hnd2 hWrt2
      (fun x hx => hNotWrt h2 hnd2 (Or.inl hx)) (fun x hx => hNotWrt h2 hnd2 (Or.inr hx))
  have hMOp'Live : isLiveMktAcct df.percProgId mOp' := by
    refine ⟨hMOwn'.trans hLiveMOp.1, hMSz'.trans hLiveMOp.2.1, ?_⟩
    unfold acctMagic; rw [hMU32' 0 (by rw [hLiveMOp.2.1]; decide)]
    exact (readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      fun x hx => by
        have hF := hNotFootM 0 4 (by decide) x hx
        exact hMemOut x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h1 hnd1) (hmV.inSpan_sub (by decide) hx).1) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2).trans
      ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h1 hnd1 hMGet 0 (by rw [hLiveMOp.2.1]; decide)).trans hLiveMOp.2.2)
  have hMOp'Dex : acctMktDex mOp' = acctMktDex mOp := by
    unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [hLiveMOp.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => by
        have hF := hNotFootM MktOff.dex 32 (by decide) x hx
        exact hMemOut x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h1 hnd1) (hmV.inSpan_sub (by decide) hx).1) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2).trans
      (serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.dex (by rw [hLiveMOp.2.1]; decide))
  have hPOp'Live : isLivePflAcct df.percProgId pOp' := by
    refine ⟨hPOwn'.trans hLivePOp.1, hPSz'.trans hLivePOp.2.1, ?_⟩
    unfold acctMagic; rw [hPU32' 0 (by rw [hLivePOp.2.1]; decide)]
    exact (readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      fun x hx => by
        have hF := hNotFootP 0 4 (Or.inl (by decide)) x hx
        exact hMemOut x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h2 hnd2) (hfV.inSpan_sub (by decide) hx).1) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2).trans
      ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h2 hnd2 hPGet 0 (by rw [hLivePOp.2.1]; decide)).trans hLivePOp.2.2)
  have hPOp'Dex : acctPflDex pOp' = acctPflDex pOp := by
    unfold acctPflDex; rw [hPPk' PflOff.dex.toNat (by rw [hLivePOp.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => by
        have hF := hNotFootP PflOff.dex 32 (Or.inr ⟨by decide, by decide⟩) x hx
        exact hMemOut x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h2 hnd2) (hfV.inSpan_sub (by decide) hx).1) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2).trans
      (serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h2 hnd2 hPGet PflOff.dex (by rw [hLivePOp.2.1]; decide))
  have hPreClk : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size x →
      sClk.mem x = sPre.mem x := fun x hx =>
    hClkMemAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h2 hnd2) hx.1)
  have hOthPfl : ∀ mk k, k ≠ pOpKey → ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mk SIDE_LONG k i = legSideRawBasis df c mk SIDE_LONG k i ∧
      legSideRawBasis df c' mk SIDE_SHORT k i = legSideRawBasis df c mk SIDE_SHORT k i ∧
      legOpenBool df c' mk k i = legOpenBool df c mk k i := fun mk k hkP i _ => by
    by_cases hD : k = dKey
    · subst hD
      have hNL : isLiveDexPflBool df d = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hLiveD.2.1; omega
      have hNL' : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hDSz'.trans hLiveD.2.1; omega
      unfold legSideRawBasis legOpenBool; rw [hDGet, hD']; dsimp only; rw [hNL, hNL']; simp
    by_cases hM : k = mOpKey
    · subst hM
      have hNL : isLiveDexPflBool df mOp = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hLiveMOp.2.1; omega
      have hNL' : isLiveDexPflBool df mOp' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hMOp'Live.2.1; omega
      unfold legSideRawBasis legOpenBool; rw [hMGet, hMOp']; dsimp only; rw [hNL, hNL']; simp
    have hClean : ¬ (k = dKey ∨ k = mOpKey ∨ k = pOpKey) := by rintro (rfl | rfl | rfl) <;> contradiction
    cases hPre : c.accts k with
    | some a => unfold legSideRawBasis legOpenBool; rw [hPre, hCleanKeep k a hClean hPre]; exact ⟨rfl, rfl, rfl⟩
    | none =>
      cases hPost : c'.accts k with
      | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; exact ⟨rfl, rfl, rfl⟩
      | some a' =>
        have hSz0 : a'.data.size = 0 := by by_cases hnz : a'.data.size = 0; exact hnz; exfalso; have := hCleanPre k a' hClean hPost (Nat.pos_of_ne_zero hnz); rw [hPre] at this; cases this
        have hNL' : isLiveDexPflBool df a' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; omega
        unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [hNL']; simp
  have hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hP' hLP' hDP' => by
    by_cases hP : pKey = pOpKey
    · subst hP; rw [hPOp'] at hP'; cases hP'; exact hCover pOpKey pOp hPGet hLivePOp (hPOp'Dex.symm.trans hDP')
    by_cases hD : pKey = dKey
    · exfalso; subst hD; rw [hD'] at hP'; cases hP'; have := hDSz'.trans hLiveD.2.1; have := hLP'.2.1; omega
    by_cases hM : pKey = mOpKey
    · exfalso; subst hM; rw [hMOp'] at hP'; cases hP'; have := hMOp'Live.2.1; have := hLP'.2.1; omega
    · exact hCover pKey p (hCleanPre pKey p (fun h => by rcases h with rfl | rfl | rfl; exact hD rfl; exact hM rfl; exact hP rfl) hP' (by rw [hLP'.2.1]; decide)) hLP' hDP'
  have hSumsCntEq : ∀ mk sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      sumChainLegs (legSideRawBasis df c' mk sd) MAX_LEGS.toNat pflKeys =
        sumChainLegs (legSideRawBasis df c mk sd) MAX_LEGS.toNat pflKeys ∧
      countChainLegs (legOpenBool df c' mk) MAX_LEGS.toNat pflKeys =
        countChainLegs (legOpenBool df c mk) MAX_LEGS.toNat pflKeys := fun mk sd hsd => by
    by_cases hDexP : acctPflDex pOp = df.dexKey
    · have hMemP : pOpKey ∈ pflKeys := hCover pOpKey pOp hPGet hLivePOp hDexP
      have hPreP := txSlot_pfl_sum_count_coh_pre hB h2 hnd2 hPGet hLivePOp hDexP hPreClk
      have hPostP := commitTx_pfl_sum_count_coh_post hB h2 hnd2 hPGet hLivePOp hPOp' hPSz' hPByte' hPU64' hPPk' hPOp'Live (hPOp'Dex.trans hDexP)
      have hS := sumChainLegs_update_one_key (legSideRawBasis df c mk sd) (legSideRawBasis df c' mk sd)
        MAX_LEGS.toNat pflKeys pOpKey hNd hMemP fun k _ hkP i hi => by
          rcases hsd with rfl | rfl
          · exact (hOthPfl mk k hkP i hi).1
          · exact (hOthPfl mk k hkP i hi).2.1
      have hC := countChainLegs_update_one_key (legOpenBool df c mk) (legOpenBool df c' mk)
        MAX_LEGS.toNat pflKeys pOpKey hNd hMemP fun k _ hkP i hi => (hOthPfl mk k hkP i hi).2.2
      change _ + sumN (legSideRawBasis df c mk sd pOpKey) MAX_LEGS.toNat =
        _ + sumN (legSideRawBasis df c' mk sd pOpKey) MAX_LEGS.toNat at hS
      change _ + countN (legOpenBool df c mk pOpKey) MAX_LEGS.toNat =
        _ + countN (legOpenBool df c' mk pOpKey) MAX_LEGS.toNat at hC
      rw [← hPreP.1 mk sd, hPostP.1 mk sd, hPSum mk sd] at hS
      rw [← hPreP.2.1 mk, hPostP.2.1 mk, hPCnt mk] at hC
      dsimp only [fData, specs] at hS hC
      exact ⟨by omega, by omega⟩
    · refine ⟨sumChainLegs_congr _ _ _ _ fun k _ i hi => ?_,
              countChainLegs_congr _ _ _ _ fun k _ i hi => ?_⟩
      · by_cases hP : k = pOpKey
        · subst hP
          have hNL : isLiveDexPflBool df pOp = false := Bool.eq_false_iff.mpr fun h => hDexP (isLiveDexPflBool_eq_true_iff.mp h).2
          have hNL' : isLiveDexPflBool df pOp' = false := Bool.eq_false_iff.mpr fun h => hDexP (hPOp'Dex ▸ (isLiveDexPflBool_eq_true_iff.mp h).2)
          unfold legSideRawBasis; rw [hPGet, hPOp']; dsimp only; rw [hNL, hNL']; simp
        · rcases hsd with rfl | rfl
          · exact (hOthPfl mk k hP i hi).1
          · exact (hOthPfl mk k hP i hi).2.1
      · by_cases hP : k = pOpKey
        · subst hP
          have hNL : isLiveDexPflBool df pOp = false := Bool.eq_false_iff.mpr fun h => hDexP (isLiveDexPflBool_eq_true_iff.mp h).2
          have hNL' : isLiveDexPflBool df pOp' = false := Bool.eq_false_iff.mpr fun h => hDexP (hPOp'Dex ▸ (isLiveDexPflBool_eq_true_iff.mp h).2)
          unfold legOpenBool; rw [hPGet, hPOp']; dsimp only; rw [hNL, hNL']; simp
        · exact (hOthPfl mk k hP i hi).2.2
  have hAllCoh' : ChainAllPflLegCoherent df c' := fun pKey p slotIdx hP' hLP' hDP' hi hAct => by
    by_cases hP : pKey = pOpKey
    · subst hP; rw [hPOp'] at hP'; cases hP'
      have hDexP : acctPflDex pOp = df.dexKey := hPOp'Dex.symm.trans hDP'
      have hPreP := txSlot_pfl_sum_count_coh_pre hB h2 hnd2 hPGet hLivePOp hDexP hPreClk
      have hPostP := commitTx_pfl_sum_count_coh_post hB h2 hnd2 hPGet hLivePOp hPOp' hPSz' hPByte' hPU64' hPPk' hPOp'Live hDP'
      exact hPostP.2.2 (fun mk => hPCoh mk (hPreP.2.2 hAllCoh mk)) slotIdx hi hAct
    by_cases hD : pKey = dKey
    · exfalso; subst hD; rw [hD'] at hP'; cases hP'; have := hDSz'.trans hLiveD.2.1; have := hLP'.2.1; omega
    by_cases hM : pKey = mOpKey
    · exfalso; subst hM; rw [hMOp'] at hP'; cases hP'; have := hMOp'Live.2.1; have := hLP'.2.1; omega
    · exact hAllCoh pKey p slotIdx (hCleanPre pKey p (fun h => by rcases h with rfl | rfl | rfl; exact hD rfl; exact hM rfl; exact hP rfl) hP' (by rw [hLP'.2.1]; decide)) hLP' hDP' hi hAct
  have hOpMktFields :
      acctMktRawBasisLong mOp' = acctMktRawBasisLong mOp ∧ acctMktRawBasisShort mOp' = acctMktRawBasisShort mOp ∧
      acctMktOiLong mOp' = acctMktOiLong mOp ∧ acctMktOiShort mOp' = acctMktOiShort mOp ∧
      acctMktActiveLegs mOp' = acctMktActiveLegs mOp := by
    have hClkM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        sClk.readU64 (mData + off) = byteArrayReadU64 mOp.data off.toNat := fun off ho => by
      have hNW := hmV.off_noWrap (off := off) (w := 8) ho (by decide)
      exact (readU64_eq_of_memEqRange hNW.2.1 fun x hx =>
        hClkMemAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h1 hnd1) (hmV.inSpan_sub ho hx).1)).trans
        (serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet off (by rw [hLiveMOp.2.1]; exact ho))
    have hPostM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        byteArrayReadU64 mOp'.data off.toNat = sPost.readU64 (mData + off) := fun off ho => by
      have h := hMU64' off.toNat (by rw [hLiveMOp.2.1]; exact ho)
      rwa [UInt64.ofNat_toNat] at h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change byteArrayReadU64 mOp'.data MktOff.rawBasisLong.toNat = byteArrayReadU64 mOp.data MktOff.rawBasisLong.toNat
      rw [hPostM MktOff.rawBasisLong (by decide), hMRL, hClkM MktOff.rawBasisLong (by decide)]
    · change byteArrayReadU64 mOp'.data MktOff.rawBasisShort.toNat = byteArrayReadU64 mOp.data MktOff.rawBasisShort.toNat
      rw [hPostM MktOff.rawBasisShort (by decide), hMRS, hClkM MktOff.rawBasisShort (by decide)]
    · change byteArrayReadU64 mOp'.data MktOff.oiLong.toNat = byteArrayReadU64 mOp.data MktOff.oiLong.toNat
      rw [hPostM MktOff.oiLong (by decide), hMOL, hClkM MktOff.oiLong (by decide)]
    · change byteArrayReadU64 mOp'.data MktOff.oiShort.toNat = byteArrayReadU64 mOp.data MktOff.oiShort.toNat
      rw [hPostM MktOff.oiShort (by decide), hMOS, hClkM MktOff.oiShort (by decide)]
    · change byteArrayReadU64 mOp'.data MktOff.activeLegs.toNat = byteArrayReadU64 mOp.data MktOff.activeLegs.toNat
      rw [hPostM MktOff.activeLegs (by decide), hMAct, hClkM MktOff.activeLegs (by decide)]
  have hMkt'Back : ∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong mPre ∧ acctMktRawBasisShort m' = acctMktRawBasisShort mPre ∧
        acctMktOiLong m' = acctMktOiLong mPre ∧ acctMktOiShort m' = acctMktOiShort mPre ∧
        acctMktActiveLegs m' = acctMktActiveLegs mPre := fun mk m' hM' hLM' hDM' => by
    by_cases hSame : mk = mOpKey
    · subst hSame; rw [hMOp'] at hM'; cases hM'
      exact ⟨mOp, hMGet, hLiveMOp, hMOp'Dex.symm.trans hDM', hOpMktFields⟩
    · have hNotDirty : ¬ (mk = dKey ∨ mk = mOpKey ∨ mk = pOpKey) := by
        rintro (rfl | rfl | rfl)
        · rw [hD'] at hM'; cases hM'; have := hDSz'.trans hLiveD.2.1; have := hLM'.2.1; omega
        · exact hSame rfl
        · rw [hPOp'] at hM'; cases hM'; have := hPOp'Live.2.1; have := hLM'.2.1; omega
      exact ⟨m', hCleanPre mk m' hNotDirty hM' (by rw [hLM'.2.1]; decide), hLM', hDM', rfl, rfl, rfl, rfl, rfl⟩
  have hMkt'Fwd : ∀ mk mPre, c.accts mk = some mPre → isLiveMktAcct df.percProgId mPre → acctMktDex mPre = df.dexKey →
      ∃ m', c'.accts mk = some m' ∧ isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong mPre ∧ acctMktRawBasisShort m' = acctMktRawBasisShort mPre ∧
        acctMktOiLong m' = acctMktOiLong mPre ∧ acctMktOiShort m' = acctMktOiShort mPre ∧
        acctMktActiveLegs m' = acctMktActiveLegs mPre := fun mk mPre hMPre hLMPre hDMPre => by
    by_cases hSame : mk = mOpKey
    · subst hSame; rw [hMGet] at hMPre; cases hMPre
      exact ⟨mOp', hMOp', hMOp'Live, hMOp'Dex.trans hDMPre, hOpMktFields⟩
    · have hNotDirty : ¬ (mk = dKey ∨ mk = mOpKey ∨ mk = pOpKey) := by
        rintro (rfl | rfl | rfl)
        · rw [hDGet] at hMPre; cases hMPre; have := hLiveD.2.1; have := hLMPre.2.1; omega
        · exact hSame rfl
        · rw [hPGet] at hMPre; cases hMPre; have := hLivePOp.2.1; have := hLMPre.2.1; omega
      exact ⟨mPre, hCleanKeep mk mPre hNotDirty hMPre, hLMPre, hDMPre, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hCover', hAllCoh', hMkt'Back, hMkt'Fwd, hSumsCntEq⟩

/-- **Gap §2.3b `Op 10` (`Program.handleRefreshLeg`) SVM + Chain Preservation (`sideRawSumInv_preserved_by_refreshLeg`)**:
    Compiled `Program.handleRefreshLeg` (both `optFlag == 0` settle/free AND `optFlag == 2` probeBankrupt)
    preserves `ChainMktSideRawSumInv df _ mktKey pflKeys` AND `ChainAllPflLegCoherent df _`. -/
theorem sideRawSumInv_preserved_by_refreshLeg
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey} {mktKey : Pubkey}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    ChainMktSideRawSumInv df c' mktKey pflKeys ∧ ChainAllPflLegCoherent df c' := by
  intro c'
  obtain ⟨hNd, hCover, mPre, hMPre, hLiveMPre, hDexMPre, hSumLPre, hSumSPre, hCntPre, hOiLPre, hOiSPre⟩ := hInv
  have ⟨hCover', hAllCoh', _, hMkt'Fwd, hSumsCntEq⟩ := refreshLeg_preserves_chain_facts hB hNd hCover hAllCoh hRun
  obtain ⟨m', hM', hLM', hDM', hEqRL, hEqRS, hEqOL, hEqOS, hEqAct⟩ := hMkt'Fwd mktKey mPre hMPre hLiveMPre hDexMPre
  have ⟨hSL', hC'⟩ := hSumsCntEq mktKey SIDE_LONG (Or.inl rfl)
  have ⟨hSS', _⟩ := hSumsCntEq mktKey SIDE_SHORT (Or.inr rfl)
  exact ⟨⟨hNd, hCover', m', hM', hLM', hDM', by rw [hEqRL, hSumLPre, hSL'], by rw [hEqRS, hSumSPre, hSS'],
    by rw [hEqAct, hCntPre, hC'], by rw [hEqOL, hEqRL]; exact hOiLPre, by rw [hEqOS, hEqRS]; exact hOiSPre⟩, hAllCoh'⟩

/-- DEX-wide corollary for compiled `Op 10` (`Program.handleRefreshLeg`). -/
theorem chainAllMktsSideRawSumInv_preserved_by_refreshLeg
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  intro c'
  have ⟨hCover', hAllCoh', hMkt'Back, _, hSumsCntEq⟩ := refreshLeg_preserves_chain_facts hB hAll.1 hAll.2.1 hAllCoh hRun
  refine ⟨⟨hAll.1, hCover', fun mk m' hM' hLM' hDM' => ?_⟩, hAllCoh'⟩
  obtain ⟨mPre, hMPre, hLMPre, hDMPre, hEqRL, hEqRS, hEqOL, hEqOS, hEqAct⟩ := hMkt'Back mk m' hM' hLM' hDM'
  obtain ⟨_, _, m0, hM0, _, _, hSL0, hSS0, hC0, hOL0, hOS0⟩ := hAll.2.2 mk mPre hMPre hLMPre hDMPre
  rw [hMPre] at hM0; cases hM0
  have ⟨hSL', hC'⟩ := hSumsCntEq mk SIDE_LONG (Or.inl rfl)
  have ⟨hSS', _⟩ := hSumsCntEq mk SIDE_SHORT (Or.inr rfl)
  exact ⟨hAll.1, hCover', m', hM', hLM', hDM', by rw [hEqRL, hSL0, hSL'], by rw [hEqRS, hSS0, hSS'],
    by rw [hEqAct, hC0, hC'], by rw [hEqOL, hEqRL]; exact hOL0, by rw [hEqOS, hEqRS]; exact hOS0⟩

/-- Dispatch wrapper for `Op 10` (`IxOp.refreshLeg`) via `executeChainTxnWithCpi`. -/
theorem dispatch_refreshLeg_preserves_sideRawSumInv
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey} {mktKey : Pubkey}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    (hIxLen : 1 ≤ ix.size) (hIxOp : byteArrayRead ix 0 = IxOp.refreshLeg) :
    let c' := executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi
    ChainMktSideRawSumInv df c' mktKey pflKeys ∧ ChainAllPflLegCoherent df c' := by
  refine executeChainTxnWithCpi_preserves (Inv := fun ch => ChainMktSideRawSumInv df ch mktKey pflKeys ∧ ChainAllPflLegCoherent df ch) ⟨hInv, hAllCoh⟩ fun sPost hDisp => ?_
  let sPre := serializeTx c metas signers ix df.percProgId
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun _ => rfl
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  unfold Program.dispatch at hDisp
  rw [bind_ok_iff] at hDisp; rcases hDisp with ⟨⟨_, _, ixSl, _⟩, _, hP0, hDisp⟩
  rw [hv0.parseIxOnly_valid] at hP0; cases hP0
  have ⟨_, hDisp⟩ := bind_require_ok hDisp
  have hOp := bind_loadU8_ok hDisp
  have hIx0 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = IxOp.refreshLeg := by
    change s0.mem _ = _; rw [u64_add_0, hS0Mem]
    have h := serializeTx_ix_readU8 c metas signers ix df.percProgId hB 0 hIxLen
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h; exact h.trans hIxOp
  rw [hIx0] at hOp
  simp only [show (IxOp.refreshLeg == IxOp.initDex) = false from by decide,
    show (IxOp.refreshLeg == IxOp.createMarket) = false from by decide,
    show (IxOp.refreshLeg == IxOp.updateOracle) = false from by decide,
    show (IxOp.refreshLeg == IxOp.initPortfolio) = false from by decide,
    show (IxOp.refreshLeg == IxOp.depositCollateral) = false from by decide,
    show (IxOp.refreshLeg == IxOp.withdrawCollateral) = false from by decide,
    show (IxOp.refreshLeg == IxOp.depositInsurance) = false from by decide,
    show (IxOp.refreshLeg == IxOp.withdrawInsurance) = false from by decide,
    show (IxOp.refreshLeg == IxOp.refreshLeg) = true from rfl,
    Bool.false_eq_true, ↓reduceIte] at hOp
  exact sideRawSumInv_preserved_by_refreshLeg hB hInv hAllCoh hOp

private theorem closeAccount_tail_writes
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {idxDest : Nat} (h0 : 0 < metas.length) (hIdxDest : idxDest < metas.length) (h0NeDest : 0 ≠ idxDest)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hndDest : ((txAccSpecs c metas signers)[idxDest]'(by rw [txAccSpecs_length]; exact hIdxDest)).isDup = false)
    {sPost : SvmState} {closeWords closeLen : UInt64}
    (hAccOwnS0 : accOwner (serializeTx c metas signers ix df.percProgId)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = df.percProgId)
    (hAccLenS0 : (serializeTx c metas signers ix df.percProgId).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[0]'h0).key).data.size)
    (hLenW : closeWords.toNat * 8 = closeLen.toNat)
    (hCloseFit : closeLen.toNat = (c.acctOrEmpty (metas[0]'h0).key).data.size)
    (hCLB : closeLen = PflOff.size ∨ closeLen = MktOff.size)
    (hDo : (do let data0 := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
               Program.zeroWordsLoop data0 0 closeWords
               storeU32 data0 0 MAGIC_CLOSED
               let accLam ← AccountView.lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
               let destLam ← AccountView.lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest)
               AccountView.setLamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest) (← checkedAdd64 destLam accLam)
               AccountView.setLamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 0)
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let specs := txAccSpecs c metas signers
    let data0 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    ∃ a0 : ChainAcct, c.accts (metas[0]'h0).key = some a0 ∧
      a0.owner = df.percProgId ∧ a0.data.size = closeLen.toNat ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan data0 closeLen x →
        ¬ inSpan (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 8 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      sPost.readU32 data0 = MAGIC_CLOSED ∧
      (sPost.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat = closeLen.toNat := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun _ => rfl
  let specs := txAccSpecs c metas signers
  let accKey := (metas[0]'h0).key
  let data0 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  have hA0Ex : ∃ a0, c.accts (metas[0]'h0).key = some a0 := by
    cases hC0 : c.accts (metas[0]'h0).key with
    | some a0 => exact ⟨a0, rfl⟩
    | none =>
      have h0sz : (c.acctOrEmpty (metas[0]'h0).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC0]; rfl
      rw [h0sz] at hCloseFit
      rcases hCLB with rfl | rfl <;> (have : PflOff.size.toNat = 976 := rfl; have : MktOff.size.toNat = 464 := rfl; omega)
  rcases hA0Ex with ⟨a0, hA0⟩
  have hSz0 : a0.data.size = closeLen.toNat := by
    unfold Chain.acctOrEmpty at hCloseFit; rw [hA0] at hCloseFit; exact hCloseFit.symm
  have hOwn0C : a0.owner = df.percProgId := by
    have hOwnPre := serializeTx_slot_accOwner c metas signers ix df.percProgId hB h0 hnd0
    have hOr0 : c.acctOrEmpty (metas[0]'h0).key = a0 := by unfold Chain.acctOrEmpty; rw [hA0]
    rw [hOr0] at hOwnPre; exact hOwnPre.symm.trans hAccOwnS0
  dsimp only at hDo
  rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sZ, hZ, hDo⟩
  rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sM, hM, hDo⟩
  rw [storeU32_ok_iff] at hM; subst hM
  rcases bind_pureM_ok (PureM.lamports _) hDo with ⟨accLam, _, hDo⟩
  rcases bind_pureM_ok (PureM.lamports _) hDo with ⟨destLam, _, hDo⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hDo with ⟨newLam, _, hDo⟩
  rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sL1, hL1, hL2⟩
  unfold AccountView.setLamports at hL1 hL2
  rw [rawStoreU64_ok_iff] at hL1 hL2; subst hL1 sPost
  have haV := txSlot_spanValid df.percProgId hB h0 hnd0 hA0 hSz0
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hID := serializeTx_slot_info c metas signers ix df.percProgId hB hIdxDest hndDest
  have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hIdxDest h0NeDest hnd0 hndDest
  have hHaV2 : data0.toNat + closeLen.toNat < 2 ^ 64 := haV.2
  have hI0_1 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1
  have hI0_2 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI0.2.1
  have hID_2 : (accPtr ACC_MEM_LO specs idxDest).toNat + 88 + (c.acctOrEmpty (metas[idxDest]'hIdxDest).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hID.2.1
  have h4n : (4 : UInt64).toNat = 4 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAO : ABI.accDataOffset.toNat = 88 := rfl
  have hNWZ : (data0 + 0).toNat + closeWords.toNat * 8 ≤ 2 ^ 64 := by
    rw [u64_add_0, hLenW]; omega
  have hZOut := zeroWordsLoop_writesWithin data0 0 closeWords hNWZ
    (by rw [h0n, Nat.zero_add, hLenW]; rcases hCLB with rfl | rfl <;> decide) s0 () sZ hZ
  have h0NW4 : (data0 + 0).toNat + 4 ≤ 2 ^ 64 := by
    rw [u64_add_0]
    have hGe : closeLen.toNat ≥ 464 := by rcases hCLB with rfl | rfl <;> decide
    omega
  have hLamNW0 : (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    have h2 := hI0_2; dsimp only [specs] at h2 ⊢
    rw [u64_add_toNat_noWrap (by omega)]; omega
  have hLamNWD : (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    have h2 := hID_2; dsimp only [specs] at h2 ⊢
    rw [u64_add_toNat_noWrap (by omega)]; omega
  have hMemOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan data0 closeLen x →
      ¬ inSpan (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 8 x →
      (((sZ.writeU32 (data0 + 0) MAGIC_CLOSED).writeU64 (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) newLam).writeU64
        (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 0).mem x = sPre.mem x := fun x hx hn0 hnLD hnL0 => by
    rw [mem_writeU64_outside_span _ _ x 0 hLamNW0 hnL0,
        mem_writeU64_outside_span _ _ x newLam hLamNWD hnLD,
        mem_writeU32_outside _ _ x MAGIC_CLOSED h0NW4 fun h4 => hn0 (by
          have hF4 : (4 : UInt64).toNat ≤ closeLen.toNat := by rcases hCLB with rfl | rfl <;> decide
          dsimp only [data0, specs] at h4 ⊢
          exact haV.inSpan_sub (off := 0) (w := 4) (by rw [h0n, Nat.zero_add]; exact hF4) h4)]
    rw [hZOut x fun hin => hn0 (by unfold inSpanNat at hin; rw [u64_add_0, hLenW] at hin; exact hin)]
    exact hS0Mem x
  have hRdMag : (((sZ.writeU32 (data0 + 0) MAGIC_CLOSED).writeU64 (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) newLam).writeU64
      (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 0).readU32 data0 = MAGIC_CLOSED := by
    have hDisj0L : spansDisjoint data0 4 (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 8 := by
      have h2 := hI0_2; dsimp only [specs] at h2
      have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
      have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      unfold spansDisjoint; dsimp only [data0, specs] at hDN hL72 ⊢; rw [hL72, hDN]; right; omega
    have hDisjDL : spansDisjoint data0 4 (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) 8 := by
      have h2 := hI0_2; have h2D := hID_2; dsimp only [specs] at h2 h2D
      have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
      have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have hClS : closeLen.toNat ≤ (c.acctOrEmpty (metas[0]'h0).key).data.size := by rw [← hCloseFit]; exact Nat.le_refl _
      have hDJ' := hDJ; dsimp only [data0, specs] at hDN hL72 hDJ' ⊢
      unfold spansDisjoint; rw [hL72, hDN]; rcases hDJ' with h1 | h2'
      · left; omega
      · right; omega
    have hEq1 : (((sZ.writeU32 (data0 + 0) MAGIC_CLOSED).writeU64 (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) newLam).writeU64
        (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 0).readU32 data0 =
        (sZ.writeU32 (data0 + 0) MAGIC_CLOSED).readU32 data0 :=
      readU32_eq_of_memEqRange (by rw [← u64_add_0 data0]; exact h0NW4) fun x hx => by
        rw [mem_writeU64_outside_span _ _ x 0 hLamNW0 fun hl => not_inSpan_of_spansDisjoint hDisj0L.symm hx hl,
            mem_writeU64_outside_span _ _ x newLam hLamNWD fun hl => not_inSpan_of_spansDisjoint hDisjDL.symm hx hl]
    exact (hEq1.trans (congrArg (SvmState.readU32 (sZ.writeU32 (data0 + 0) MAGIC_CLOSED)) (u64_add_0 data0).symm)).trans
      (readU32_writeU32_same sZ (data0 + 0) MAGIC_CLOSED)
  have hLenAg : ∀ x, inSpan (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) 8 x →
      (((sZ.writeU32 (data0 + 0) MAGIC_CLOSED).writeU64 (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) newLam).writeU64
        (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 0).mem x = sPre.mem x := fun x hx => by
    have h2 := hI0_2; have h2D := hID_2; have h1 := hI0_1; dsimp only [specs] at h2 h2D h1 hx
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hxB : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 80 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := by
      have hxb := inSpan_add_bounds (by omega) hx; omega
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hDJ' := hDJ
    exact hMemOut x (by omega)
      (fun h0d => by dsimp only [data0, specs] at h0d; have := h0d.1; omega)
      (fun hld => by
        dsimp only [specs] at hld
        have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest + ABI.accLamportsOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        have := inSpan_add_bounds (by omega) hld
        rcases hDJ' with h1' | h2' <;> omega)
      (fun hl0 => by
        dsimp only [specs] at hl0
        have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accLamportsOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        have := inSpan_add_bounds (by omega) hl0; omega)
  have hRdLen : ((((sZ.writeU32 (data0 + 0) MAGIC_CLOSED).writeU64 (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) newLam).writeU64
      (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 0).readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat = closeLen.toNat := by
    have h2 := hI0_2; dsimp only [specs] at h2
    have hP80 : (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 80 := by
      dsimp only [specs]; exact u64_add_toNat_noWrap (by omega)
    have hEqL : ((((sZ.writeU32 (data0 + 0) MAGIC_CLOSED).writeU64 (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) newLam).writeU64
        (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 0).readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)) =
        sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [hP80]; dsimp only [specs]; omega) hLenAg
    rw [hEqL]; dsimp only [specs]; rw [hAccLenS0]
    have : (c.acctOrEmpty (metas[0]'h0).key).data.size < 2 ^ 64 := by omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this, hCloseFit]
  exact ⟨a0, hA0, hOwn0C, hSz0, hMemOut, hRdMag, hRdLen⟩

private theorem closeAccount_exec_facts
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState}
    (hRun : Program.handleCloseAccount ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let specs := txAccSpecs c metas signers
    ∃ (idxDest : Nat) (h0 : 0 < metas.length) (hIdxDest : idxDest < metas.length)
      (_hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
      (_hndDest : (specs[idxDest]'(by rw [txAccSpecs_length]; exact hIdxDest)).isDup = false)
      (a0 : ChainAcct) (closeLen : UInt64),
      0 ≠ idxDest ∧
      metaIsWritable metas (metas[0]'h0).key = true ∧
      metaIsWritable metas (metas[idxDest]'hIdxDest).key = true ∧
      c.accts (metas[0]'h0).key = some a0 ∧
      a0.owner = df.percProgId ∧ a0.data.size = closeLen.toNat ∧
      (closeLen = PflOff.size ∨ closeLen = MktOff.size) ∧
      (closeLen = PflOff.size → ∀ j < 8, acctLegActive a0 j = 0 ∧ acctLegSide a0 j = SIDE_FLAT) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) closeLen x →
        ¬ inSpan (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 8 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) = MAGIC_CLOSED ∧
      (sPost.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat = closeLen.toNat := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨s0, hS0Def⟩ : ∃ s0, s0 = serializeTxWithCpi c metas signers ix df.percProgId hCpi := ⟨_, rfl⟩
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun x => by rw [hS0Def]; rfl
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  let specs := txAccSpecs c metas signers
  have hRun' : Program.handleCloseAccount ACC_MEM_LO s0 = .ok () sPost := by rw [hS0Def]; exact hRun
  unfold Program.handleCloseAccount at hRun'
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨⟨pAcc, pAuth, pDestRaw, ixSl, pidPtr⟩, s1, hParse, hRun'⟩
  obtain ⟨hs1Eq, hLen3, rfl, rfl, rfl, _, rfl⟩ := hv0.parse3_ok hParse
  rw [hs1Eq] at hRun'
  have h3 : 3 ≤ metas.length := by rwa [txAccSpecs_length] at hLen3
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND1, hRun'⟩
  have hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 : (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨pDest, sRes, hRes, hRun'⟩
  obtain ⟨hsResEq, idxDest, hIdxDest, _, hDestEq, hndDest, _⟩ :=
    resolveDup_txAccSpecs_ok hB (funext hS0Mem) h2 h1 hRes
  rw [hsResEq] at hRun'; subst hDestEq
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hWD, hRun'⟩
  have hW0' : sPre.mem (accPtr ACC_MEM_LO specs 0 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWD' : sPre.mem (accPtr ACC_MEM_LO specs idxDest + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hWD).1
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 hW0'
  have hWrtD := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hIdxDest hndDest hWD'
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun' with ⟨_, hNeAD, hRun'⟩
  have h0NeDest : 0 ≠ idxDest := fun h => by
    subst h; have hK := ((prog_requireKeyNe_ok_iff ..).mp hNeAD).1; exact hK rfl
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hOwn0, hRun'⟩
  rcases bind_pureM_ok (PureM.dataLen _) hRun' with ⟨dlen, hDLen, hRun'⟩
  have hDLenV : dlen = s0.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) := by
    unfold AccountView.dataLen rawLoadU64 at hDLen; cases hDLen; rfl
  have hRun' := bind_loadU32_ok hRun'
  have hPidS0 : readPubkey s0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_pidPtr_agree hB (fun x _ => hS0Mem x)
  have hAccOwnS0 : accOwner s0 (accPtr ACC_MEM_LO specs 0) = df.percProgId :=
    ((prog_requireKeyEq_ok_iff ..).mp hOwn0).1.trans hPidS0
  have hAccLenPre : sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[0]'h0).key).data.size :=
    serializeTx_slot_accDataLen c metas signers ix df.percProgId hB h0 hnd0
  have hAccLenS0 : s0.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[0]'h0).key).data.size := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have h80n : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have h80nw : (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
      have := hI0.2.1; dsimp only [specs] at this ⊢; rw [u64_add_toNat_noWrap (by omega)]; omega
    exact (readU64_eq_of_memEqRange h80nw fun x _ => hS0Mem x).trans hAccLenPre
  have hAccOwnPre : accOwner sPre (accPtr ACC_MEM_LO specs 0) = df.percProgId := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have h40n : ABI.accOwnerOffset.toNat = 40 := rfl
    have h40nw : (accPtr ACC_MEM_LO specs 0 + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64 := by
      have := hI0.2.1; dsimp only [specs] at this ⊢; rw [u64_add_toNat_noWrap (by omega)]; omega
    exact (readPubkey_eq_of_memEqRange h40nw fun x _ => (hS0Mem x).symm).trans hAccOwnS0
  let accKey := (metas[0]'h0).key
  let data0 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let magicPtr := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0
  by_cases hMagP : (s0.readU32 magicPtr == MAGIC_PORTFOLIO) = true
  · dsimp only [magicPtr] at hMagP; simp only [hMagP, ↓reduceIte] at hRun'
    have ⟨hDLenP, hRun'⟩ := bind_require_ok hRun'
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, _, hRun'⟩
    have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'
    have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'
    have ⟨_, hRun'⟩ := bind_require_ok hRun'
    rcases bind_pureM_ok (checkAllLegsFlatLoop_pure _ _) hRun' with ⟨_, hFlat, hRun'⟩
    rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨closeWords, sCW, hP, hDo⟩
    rw [pure_ok_iff] at hP; rcases hP with ⟨hCW1, hCW2⟩
    subst hCW1; rw [hCW2] at hDo
    have hCloseFit : PflOff.size.toNat = (c.acctOrEmpty accKey).data.size := by
      have := congrArg UInt64.toNat (hDLenV.trans hAccLenS0); rw [beq_iff_eq.mp hDLenP] at this
      have hBig : (c.acctOrEmpty accKey).data.size < 2 ^ 64 := by
        dsimp only [accKey]; have := (serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0).2.1; omega
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hBig] at this
    have ⟨a0, hA0, hOwn0C, hSz0, hMemOut, hRdMag, hRdLen⟩ :=
      closeAccount_tail_writes (sPost := sPost) (closeWords := PflOff.size >>> 3) (closeLen := PflOff.size)
        hB h0 hIdxDest h0NeDest hnd0 hndDest hAccOwnPre hAccLenPre
        (by decide) hCloseFit (Or.inl rfl) (by rw [← hS0Def]; exact hDo)
    have hFlatL : ∀ j < 8, acctLegActive a0 j = 0 ∧ acctLegSide a0 j = SIDE_FLAT := fun j hj => by
      have hF := (kernel_checkAllLegsFlatLoop_spec data0 0 s0 s0 (by dsimp only [data0, specs]; exact hFlat)).2 (UInt64.ofNat j)
        (by change (0 : Nat) ≤ _; omega) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj)
      have haV := txSlot_spanValid df.percProgId hB h0 hnd0 hA0 hSz0
      have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
      have hActN : LegOff.active.toNat = 0 := rfl; have hSdN : LegOff.side.toNat = 1 := rfl
      have hPflSzN : PflOff.size.toNat = 976 := rfl
      have hAct0 : s0.readU8 (Program.legPtrAt data0 (UInt64.ofNat j) + LegOff.active) = acctLegActive a0 j := by
        change s0.mem _ = _; rw [hS0Mem]; change sPre.readU8 _ = _
        rw [txSlot_legOff_eq haV hj (by decide)]
        have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB h0 hnd0 hA0
          (UInt64.ofNat (legOffNat j + LegOff.active.toNat))
          (by rw [hSz0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold legOffNat; rw [hHdrP, hStrP, hActN]; omega)]; unfold legOffNat; rw [hHdrP, hStrP, hActN]; omega)
        rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold legOffNat; rw [hHdrP, hStrP, hActN]; omega)] at hS
      have hSd0 : s0.readU8 (Program.legPtrAt data0 (UInt64.ofNat j) + LegOff.side) = acctLegSide a0 j := by
        change s0.mem _ = _; rw [hS0Mem]; change sPre.readU8 _ = _
        rw [txSlot_legOff_eq haV hj (by decide)]
        have hS := serializeTx_slot_readU8_at c metas signers ix df.percProgId hB h0 hnd0 hA0
          (UInt64.ofNat (legOffNat j + LegOff.side.toNat))
          (by rw [hSz0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold legOffNat; rw [hHdrP, hStrP, hSdN]; omega)]; unfold legOffNat; rw [hHdrP, hStrP, hSdN]; omega)
        rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold legOffNat; rw [hHdrP, hStrP, hSdN]; omega)] at hS
      rw [← hAct0, ← hSd0]; exact hF
    exact ⟨idxDest, h0, hIdxDest, hnd0, hndDest, a0, PflOff.size, h0NeDest, hWrt0, hWrtD, hA0, hOwn0C, hSz0, Or.inl rfl, fun _ => hFlatL, hMemOut, hRdMag, hRdLen⟩
  · dsimp only [magicPtr] at hMagP; simp only [hMagP, Bool.false_eq_true, ↓reduceIte] at hRun'
    by_cases hMagM : (s0.readU32 magicPtr == MAGIC_MARKET) = true
    · dsimp only [magicPtr] at hMagM; simp only [hMagM, ↓reduceIte] at hRun'
      have ⟨hDLenM, hRun'⟩ := bind_require_ok hRun'
      have ⟨_, hRun'⟩ := bind_require_ok (bind_loadU8_ok hRun')
      have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'
      have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'
      have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'
      have hRun' := bind_loadU64_ok hRun'; have hRun' := bind_loadU64_ok hRun'
      have ⟨_, hRun'⟩ := bind_require_ok hRun'
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨closeWords, sCW, hP, hDo⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨hCW1, hCW2⟩
      subst hCW1; rw [hCW2] at hDo
      have hCloseFit : MktOff.size.toNat = (c.acctOrEmpty accKey).data.size := by
        have := congrArg UInt64.toNat (hDLenV.trans hAccLenS0); rw [beq_iff_eq.mp hDLenM] at this
        have hBig : (c.acctOrEmpty accKey).data.size < 2 ^ 64 := by
          dsimp only [accKey]; have := (serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0).2.1; omega
        rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hBig] at this
      have ⟨a0, hA0, hOwn0C, hSz0, hMemOut, hRdMag, hRdLen⟩ :=
        closeAccount_tail_writes (sPost := sPost) (closeWords := MktOff.size >>> 3) (closeLen := MktOff.size)
          hB h0 hIdxDest h0NeDest hnd0 hndDest hAccOwnPre hAccLenPre
          (by decide) hCloseFit (Or.inr rfl) (by rw [← hS0Def]; exact hDo)
      exact ⟨idxDest, h0, hIdxDest, hnd0, hndDest, a0, MktOff.size, h0NeDest, hWrt0, hWrtD, hA0, hOwn0C, hSz0, Or.inr rfl,
        fun h => absurd (congrArg UInt64.toNat h) (by decide), hMemOut, hRdMag, hRdLen⟩
    · dsimp only [magicPtr] at hMagM; simp only [hMagM, Bool.false_eq_true, ↓reduceIte] at hRun'
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨_, _, hF, _⟩
      unfold SolanaM.fail at hF; cases hF

private theorem closeAccount_preserves_chain_facts
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (_hNd : pflKeys.Nodup)
    (hCover : ∀ pKey p, c.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleCloseAccount ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    (∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys) ∧
    ChainAllPflLegCoherent df c' ∧
    (∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong mPre ∧ acctMktRawBasisShort m' = acctMktRawBasisShort mPre ∧
        acctMktOiLong m' = acctMktOiLong mPre ∧ acctMktOiShort m' = acctMktOiShort mPre ∧
        acctMktActiveLegs m' = acctMktActiveLegs mPre) ∧
    (∀ mk mPre, c.accts mk = some mPre → isLiveMktAcct df.percProgId mPre → acctMktDex mPre = df.dexKey →
      (∃ m', c'.accts mk = some m' ∧ isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong mPre ∧ acctMktRawBasisShort m' = acctMktRawBasisShort mPre ∧
        acctMktOiLong m' = acctMktOiLong mPre ∧ acctMktOiShort m' = acctMktOiShort mPre ∧
        acctMktActiveLegs m' = acctMktActiveLegs mPre) ∨
      (∃ a', c'.accts mk = some a' ∧ acctMagic a' = MAGIC_CLOSED)) ∧
    (∀ mk sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      sumChainLegs (legSideRawBasis df c' mk sd) MAX_LEGS.toNat pflKeys =
        sumChainLegs (legSideRawBasis df c mk sd) MAX_LEGS.toNat pflKeys ∧
      countChainLegs (legOpenBool df c' mk) MAX_LEGS.toNat pflKeys =
        countChainLegs (legOpenBool df c mk) MAX_LEGS.toNat pflKeys) := by
  intro c'
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  obtain ⟨idxDest, h0, hIdxDest, hnd0, hndDest, a0, closeLen, h0NeDest, hWrt0, hWrtD,
      hA0, _hOwn0C, hSz0, hCLB, hFlatPfl, hMemOut, hRdMag, hRdLen⟩ :=
    closeAccount_exec_facts hB hRun
  let accKey := (metas[0]'h0).key
  let destKey := (metas[idxDest]'hIdxDest).key
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hID := serializeTx_slot_info c metas signers ix df.percProgId hB hIdxDest hndDest
  have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hIdxDest h0NeDest hnd0 hndDest
  obtain ⟨hCleanKeep, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB
    (fun k => k = accKey ∨ k = destKey) fun j hj hNDK hnd x hx => by
      have hne0 : j ≠ 0 := fun e => hNDK (Or.inl (by subst e; rfl))
      have hneD : j ≠ idxDest := fun e => hNDK (Or.inr (by subst e; rfl))
      have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_toNat_noWrap (by have := hIJ.2.1; omega)
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
      have hInFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        dsimp only [inSlotFull]; unfold inSpanNat at hx ⊢; rw [hP40] at hx; omega
      have hDJ0 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hnd
      have hDJD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hIdxDest hj hneD.symm hndDest hnd
      have hClLe : closeLen.toNat = (c.acctOrEmpty (metas[0]'h0).key).data.size := by
        unfold Chain.acctOrEmpty; rw [hA0, hSz0]
      have hDN0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
      have hNot0 : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) closeLen x := fun hin => by
        dsimp only [specs] at hin
        have h1 := hin.1; have h2 := hin.2
        unfold inSlotFull inSpanNat at hInFull
        rcases hDJ0 with h1' | h2' <;> omega
      have hNotL0 : ¬ inSpan (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 8 x := fun hin => by
        dsimp only [specs] at hin
        have h72a : ABI.accLamportsOffset.toNat = 72 := rfl
        have h1 := inSpan_add_bounds (by have := hI0.2.1; omega) hin
        unfold inSlotFull inSpanNat at hInFull; rcases hDJ0 with h1' | h2' <;> omega
      have hNotLD : ¬ inSpan (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) 8 x := fun hin => by
        dsimp only [specs] at hin
        have h72a : ABI.accLamportsOffset.toNat = 72 := rfl
        have h1 := inSpan_add_bounds (by have := hID.2.1; omega) hin
        unfold inSlotFull inSpanNat at hInFull; rcases hDJD with h1' | h2' <;> omega
      exact hMemOut x hxLo hNot0 hNotLD hNotL0
  have hDestOwnData :
      (∀ x, inSpan (accPtr ACC_MEM_LO specs idxDest + ABI.accOwnerOffset) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO specs idxDest + ABI.accDataLenOffset) (8 + (c.acctOrEmpty destKey).data.size) x → sPost.mem x = sPre.mem x) := by
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have hP80D : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest).toNat + 80 :=
      u64_add_toNat_noWrap (by have := hID.2.1; omega)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
    have hClLe : closeLen.toNat = (c.acctOrEmpty (metas[0]'h0).key).data.size := by
      unfold Chain.acctOrEmpty; rw [hA0, hSz0]
    have hDN0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
    have hDisjHelp : ∀ x : UInt64, (inSpan (accPtr ACC_MEM_LO specs idxDest + ABI.accOwnerOffset) 32 x ∨
        inSpanNat (accPtr ACC_MEM_LO specs idxDest + ABI.accDataLenOffset) (8 + (c.acctOrEmpty destKey).data.size) x) →
        sPost.mem x = sPre.mem x := fun x hx => by
      dsimp only [specs, destKey] at hx
      have hxb : ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest).toNat + 40 ≤ x.toNat ∧
            x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest).toNat + 72) ∨
          ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest).toNat + 80 ≤ x.toNat ∧
            x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idxDest).toNat + 88 + (c.acctOrEmpty (metas[idxDest]'hIdxDest).key).data.size) := by
        rcases hx with ho | hl
        · have h1 := inSpan_add_bounds (by have := hID.2.1; omega) ho; left; omega
        · unfold inSpanNat at hl; rw [hP80D] at hl; right; omega
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hID.1; rcases hxb with ⟨hL, _⟩ | ⟨hL, _⟩ <;> omega
      have hNot0 : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) closeLen x := fun hin => by
        dsimp only [specs] at hin; have h1 := hin.1; have h2 := hin.2
        rcases hxb with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rcases hDJ with h1' | h2' <;> omega
      have hNotL0 : ¬ inSpan (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 8 x := fun hin => by
        dsimp only [specs] at hin
        have h1 := inSpan_add_bounds (by have := hI0.2.1; omega) hin
        rcases hxb with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rcases hDJ with h1' | h2' <;> omega
      have hNotLD : ¬ inSpan (accPtr ACC_MEM_LO specs idxDest + ABI.accLamportsOffset) 8 x := fun hin => by
        dsimp only [specs] at hin
        have h1 := inSpan_add_bounds (by have := hID.2.1; omega) hin
        rcases hxb with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> omega
      exact hMemOut x hxLo hNot0 hNotLD hNotL0
    exact ⟨fun x hx => hDisjHelp x (Or.inl hx), fun x hx => hDisjHelp x (Or.inr hx)⟩
  have hDestUnch := commitTx_writable_data_unchanged hB hIdxDest hndDest hWrtD hDestOwnData
  obtain ⟨j0', hj0', hkj0', hnd0', hC0'⟩ := commitTx_writable_slot c metas signers sPost hWrt0
  have hJ0Eq : j0' = 0 := by by_cases hne : j0' = 0; exact hne; exact absurd hkj0' (txAccSpecs_nonDup_key_ne c metas signers hj0' h0 hne hnd0' hnd0)
  subst hJ0Eq
  let a0' := readChainAcctFromSlot sPost accKey (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty accKey).executable
  have hC0'' : c'.accts accKey = some a0' := hC0'
  have hA0'Mag : acctMagic a0' = MAGIC_CLOSED := by
    unfold acctMagic a0'
    have hNW0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat +
        (sPost.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
      dsimp only [specs, accKey] at hA0 ⊢
      rw [hRdLen]; have := hI0.2.1; have hC : closeLen.toNat ≤ (c.acctOrEmpty (metas[0]'h0).key).data.size := by unfold Chain.acctOrEmpty; rw [hA0, hSz0]; exact Nat.le_refl _
      have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega); omega
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hRdLen]; rcases hCLB with rfl | rfl <;> decide) hNW0]
    simpa [u64_add_0] using hRdMag
  have hA0'NotPfl : ¬ isLivePflAcct df.percProgId a0' := fun h => by
    have hM := h.2.2; rw [hA0'Mag] at hM; exact absurd hM (by decide)
  have hA0'NotMkt : ¬ isLiveMktAcct df.percProgId a0' := fun h => by
    have hM := h.2.2; rw [hA0'Mag] at hM; exact absurd hM (by decide)
  have hA0'PflBool : isLiveDexPflBool df a0' = false := Bool.eq_false_iff.mpr fun h => hA0'NotPfl (isLiveDexPflBool_eq_true_iff.mp h).1
  have hAccPrePflBool : ∀ mk sd i, legSideRawBasis df c mk sd accKey i = 0 ∧ legOpenBool df c mk accKey i = false := fun mk sd i => by
    dsimp only [accKey]
    rcases hCLB with rfl | rfl
    · by_cases hi : i < 8
      · have ⟨hAct, _⟩ := hFlatPfl rfl i hi
        exact ⟨by unfold legSideRawBasis; rw [hA0]; simp [hAct], by unfold legOpenBool; rw [hA0]; simp [hAct]⟩
      · have hNL : acctLegActive a0 i = 0 := by
          unfold acctLegActive legOffNat
          have hLA : LegOff.active.toNat = 0 := rfl
          have hOut : ¬ PflOff.headerSize.toNat + i * PflOff.legStride.toNat + LegOff.active.toNat < a0.data.size := by
            have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
            have hSzP : PflOff.size.toNat = 976 := rfl
            have hi8 : 8 ≤ i := Nat.not_lt.mp hi
            have hm8 : 8 * 104 ≤ i * 104 := Nat.mul_le_mul_right 104 hi8
            rw [hSz0, hSzP, hHdrP, hStrP, hLA]; omega
          unfold byteArrayRead; simp [hOut]
        unfold legSideRawBasis legOpenBool; rw [hA0]; simp [hNL]
    · have hNL : isLiveDexPflBool df a0 = false := Bool.eq_false_iff.mpr fun h => by
        have hSz1 := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have hSzP : PflOff.size.toNat = 976 := rfl; have hSzM : MktOff.size.toNat = 464 := rfl; rw [hSz0, hSzM] at hSz1; rw [hSzP] at hSz1; omega
      unfold legSideRawBasis legOpenBool; rw [hA0]; simp [hNL]
  have hDestSameAcct : ∀ mk k i, k = destKey →
      legSideRawBasis df c' mk SIDE_LONG k i = legSideRawBasis df c mk SIDE_LONG k i ∧
      legSideRawBasis df c' mk SIDE_SHORT k i = legSideRawBasis df c mk SIDE_SHORT k i ∧
      legOpenBool df c' mk k i = legOpenBool df c mk k i := fun mk k i hk => by
    subst hk; dsimp only [destKey]
    cases hPreD : c.accts (metas[idxDest]'hIdxDest).key with
    | none =>
      have hNone := hDestUnch; dsimp only at hNone; rw [hPreD] at hNone
      cases hPostD : c'.accts (metas[idxDest]'hIdxDest).key with
      | none => unfold legSideRawBasis legOpenBool; rw [hPreD, hPostD]; exact ⟨rfl, rfl, rfl⟩
      | some d' =>
        have hSzD := hNone d' hPostD
        have hNL' : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => by
          have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have : PflOff.size.toNat = 976 := rfl; omega
        unfold legSideRawBasis legOpenBool; rw [hPreD, hPostD]; dsimp only; rw [hNL']; simp
    | some dPre =>
      have hSome := hDestUnch; dsimp only at hSome; rw [hPreD] at hSome
      obtain ⟨d', hD', hOwn', hSz', hU32', hU64', hPk', hByte'⟩ := hSome
      have hLiveEq : isLiveDexPflBool df d' = isLiveDexPflBool df dPre := by
        cases hLPre : isLiveDexPflBool df dPre with
        | true =>
          have hLP := isLiveDexPflBool_eq_true_iff.mp hLPre
          refine isLiveDexPflBool_eq_true_iff.mpr ⟨⟨hOwn'.trans hLP.1.1, hSz'.trans hLP.1.2.1, ?_⟩, ?_⟩
          · unfold acctMagic; rw [hU32' 0 (by rw [hLP.1.2.1]; decide)]; exact hLP.1.2.2
          · unfold acctPflDex; rw [hPk' PflOff.dex.toNat (by rw [hLP.1.2.1]; decide)]; exact hLP.2
        | false =>
          refine Bool.eq_false_iff.mpr fun h => by
            have hLP' := isLiveDexPflBool_eq_true_iff.mp h
            have hLPreT : isLiveDexPflBool df dPre = true := isLiveDexPflBool_eq_true_iff.mpr
              ⟨⟨hOwn'.symm.trans hLP'.1.1, hSz'.symm.trans hLP'.1.2.1, by
                unfold acctMagic; rw [← hU32' 0 (by rw [hSz'.symm.trans hLP'.1.2.1]; decide)]; exact hLP'.1.2.2⟩,
               by unfold acctPflDex; rw [← hPk' PflOff.dex.toNat (by rw [hSz'.symm.trans hLP'.1.2.1]; decide)]; exact hLP'.2⟩
            rw [hLPreT] at hLPre; cases hLPre
      by_cases hIn : i < 8
      · have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
        have hSzPV : PflOff.size.toNat = 976 := rfl
        have hi7 : i ≤ 7 := Nat.le_of_lt_succ hIn
        have hm7 : i * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 hi7
        have hEqFields : ∀ (hLP : isLiveDexPflBool df dPre = true),
            acctLegActive d' i = acctLegActive dPre i ∧ acctLegSide d' i = acctLegSide dPre i ∧
            acctLegMarket d' i = acctLegMarket dPre i ∧ acctLegRawBasis d' i = acctLegRawBasis dPre i := fun hLP => by
          have hSzD := (isLiveDexPflBool_eq_true_iff.mp hLP).1.2.1
          have hMO : LegOff.market.toNat = 16 := rfl; have hLA : LegOff.active.toNat = 0 := rfl; have hLS : LegOff.side.toNat = 1 := rfl
          refine ⟨by unfold acctLegActive; exact hByte' _ (by unfold legOffNat; rw [hSzD, hSzPV, hHdrP, hStrP]; omega),
                  by unfold acctLegSide; exact hByte' _ (by unfold legOffNat; rw [hSzD, hSzPV, hHdrP, hStrP]; change _ + 1 < _; omega),
                  by unfold acctLegMarket; exact hPk' _ (by unfold legOffNat; rw [hSzD, hSzPV, hHdrP, hStrP, hMO]; omega),
                  by unfold acctLegRawBasis; exact hU64' _ (by unfold legOffNat; rw [hSzD, hSzPV, hHdrP, hStrP]; change _ + 48 + 8 ≤ _; omega)⟩
        cases hLPre : isLiveDexPflBool df dPre with
        | false => unfold legSideRawBasis legOpenBool; rw [hPreD, hD']; dsimp only; rw [hLiveEq, hLPre]; simp
        | true =>
          obtain ⟨hA, hS, hM, hR⟩ := hEqFields hLPre
          unfold legSideRawBasis legOpenBool; rw [hPreD, hD']; dsimp only; rw [hLiveEq, hLPre, hA, hS, hM, hR]; exact ⟨rfl, rfl, rfl⟩
      · have hSzNot : ∀ a : ChainAcct, isLiveDexPflBool df a = true → acctLegActive a i = 0 := fun a ha => by
          have hSzD := (isLiveDexPflBool_eq_true_iff.mp ha).1.2.1
          have hLA : LegOff.active.toNat = 0 := rfl
          have hi8 : 8 ≤ i := Nat.not_lt.mp hIn
          have hm8 : 8 * 104 ≤ i * 104 := Nat.mul_le_mul_right 104 hi8
          have hOut : ¬ PflOff.headerSize.toNat + i * PflOff.legStride.toNat + LegOff.active.toNat < a.data.size := by
            have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
            have hSzPV : PflOff.size.toNat = 976 := rfl; rw [hSzD, hSzPV, hHdrP, hStrP, hLA]; omega
          unfold acctLegActive legOffNat byteArrayRead; simp [hOut]
        cases hLPre : isLiveDexPflBool df dPre with
        | false => unfold legSideRawBasis legOpenBool; rw [hPreD, hD']; dsimp only; rw [hLiveEq, hLPre]; simp
        | true =>
          have h01 := hSzNot dPre hLPre; have h02 := hSzNot d' (hLiveEq.trans hLPre)
          unfold legSideRawBasis legOpenBool; rw [hPreD, hD']; simp [h01, h02]
  have hAllPflSame : ∀ mk k i,
      legSideRawBasis df c' mk SIDE_LONG k i = legSideRawBasis df c mk SIDE_LONG k i ∧
      legSideRawBasis df c' mk SIDE_SHORT k i = legSideRawBasis df c mk SIDE_SHORT k i ∧
      legOpenBool df c' mk k i = legOpenBool df c mk k i := fun mk k i => by
    by_cases hA : k = accKey
    · subst hA
      have hP1 := (hAccPrePflBool mk SIDE_LONG i).1
      have hP2 := (hAccPrePflBool mk SIDE_SHORT i).1
      have hP3 := (hAccPrePflBool mk SIDE_LONG i).2
      rw [hP1, hP2, hP3]; unfold legSideRawBasis legOpenBool; rw [hC0'']; dsimp only; rw [hA0'PflBool]; simp
    by_cases hD : k = destKey
    · exact hDestSameAcct mk k i hD
    have hClean : ¬ (k = accKey ∨ k = destKey) := by rintro (rfl | rfl) <;> contradiction
    cases hPre : c.accts k with
    | some a => unfold legSideRawBasis legOpenBool; rw [hPre, hCleanKeep k a hClean hPre]; exact ⟨rfl, rfl, rfl⟩
    | none =>
      cases hPost : c'.accts k with
      | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; exact ⟨rfl, rfl, rfl⟩
      | some a' =>
        have hSz0 : a'.data.size = 0 := by by_cases hnz : a'.data.size = 0; exact hnz; exfalso; have := hCleanPre k a' hClean hPost (Nat.pos_of_ne_zero hnz); rw [hPre] at this; cases this
        have hNL' : isLiveDexPflBool df a' = false := Bool.eq_false_iff.mpr fun h => by
          have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have : PflOff.size.toNat = 976 := rfl; omega
        unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [hNL']; simp
  have hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys := fun pKey p hP' hLP' hDP' => by
    by_cases hA : pKey = accKey
    · subst hA; rw [hC0''] at hP'; cases hP'; exact absurd hLP' hA0'NotPfl
    by_cases hD : pKey = destKey
    · subst hD; dsimp only [destKey] at hP' ⊢
      cases hPreD : c.accts (metas[idxDest]'hIdxDest).key with
      | none =>
        have hNone := hDestUnch; dsimp only at hNone; rw [hPreD] at hNone
        have hSzD := hNone p hP'; have := hLP'.2.1; have : PflOff.size.toNat = 976 := rfl; omega
      | some dPre =>
        have hSome := hDestUnch; dsimp only at hSome; rw [hPreD] at hSome
        obtain ⟨d', hD', hOwn', hSz', hU32', _, hPk', _⟩ := hSome
        rw [hD'] at hP'; cases hP'
        have hLPre : isLivePflAcct df.percProgId dPre := ⟨hOwn'.symm.trans hLP'.1, hSz'.symm.trans hLP'.2.1, by
          unfold acctMagic; rw [← hU32' 0 (by rw [hSz'.symm.trans hLP'.2.1]; decide)]; exact hLP'.2.2⟩
        have hDPre : acctPflDex dPre = df.dexKey := by
          unfold acctPflDex; rw [← hPk' PflOff.dex.toNat (by rw [hSz'.symm.trans hLP'.2.1]; decide)]; exact hDP'
        exact hCover (metas[idxDest]'hIdxDest).key dPre hPreD hLPre hDPre
    · exact hCover pKey p (hCleanPre pKey p (by rintro (rfl | rfl) <;> contradiction) hP' (by rw [hLP'.2.1]; decide)) hLP' hDP'
  have hAllCoh' : ChainAllPflLegCoherent df c' := fun pKey p slotIdx hP' hLP' hDP' hi hAct => by
    by_cases hA : pKey = accKey
    · subst hA; rw [hC0''] at hP'; cases hP'; exact absurd hLP' hA0'NotPfl
    by_cases hD : pKey = destKey
    · subst hD; dsimp only [destKey] at hP' ⊢
      cases hPreD : c.accts (metas[idxDest]'hIdxDest).key with
      | none =>
        have hNone := hDestUnch; dsimp only at hNone; rw [hPreD] at hNone
        have hSzD := hNone p hP'; have := hLP'.2.1; have : PflOff.size.toNat = 976 := rfl; omega
      | some dPre =>
        have hSome := hDestUnch; dsimp only at hSome; rw [hPreD] at hSome
        obtain ⟨d', hD', hOwn', hSz', hU32', hU64', hPk', hByte'⟩ := hSome
        rw [hD'] at hP'; cases hP'
        have hSzP := hLP'.2.1
        have hLPre : isLivePflAcct df.percProgId dPre := ⟨hOwn'.symm.trans hLP'.1, hSz'.symm.trans hSzP, by
          unfold acctMagic; rw [← hU32' 0 (by rw [hSz'.symm.trans hSzP]; decide)]; exact hLP'.2.2⟩
        have hDPre : acctPflDex dPre = df.dexKey := by
          unfold acctPflDex; rw [← hPk' PflOff.dex.toNat (by rw [hSz'.symm.trans hSzP]; decide)]; exact hDP'
        have hSzD := hSz'.symm.trans hSzP
        have hHdrP : PflOff.headerSize.toNat = 144 := rfl; have hStrP : PflOff.legStride.toNat = 104 := rfl
        have hSzPV : PflOff.size.toNat = 976 := rfl
        have hi8 : slotIdx < 8 := hi
        have hActEq : acctLegActive p slotIdx = acctLegActive dPre slotIdx := by
          unfold acctLegActive; exact hByte' _ (by unfold legOffNat; rw [hSzD, hSzPV, hHdrP, hStrP]; have : LegOff.active.toNat = 0 := rfl; omega)
        have hSideEq : acctLegSide p slotIdx = acctLegSide dPre slotIdx := by
          unfold acctLegSide; exact hByte' _ (by unfold legOffNat; rw [hSzD, hSzPV, hHdrP, hStrP]; have : LegOff.side.toNat = 1 := rfl; omega)
        have hRawEq : acctLegRawBasis p slotIdx = acctLegRawBasis dPre slotIdx := by
          unfold acctLegRawBasis; exact hU64' _ (by unfold legOffNat; rw [hSzD, hSzPV, hHdrP, hStrP]; have : LegOff.rawBasis.toNat = 48 := rfl; omega)
        rw [hActEq] at hAct; rw [hSideEq, hRawEq]
        exact hAllCoh (metas[idxDest]'hIdxDest).key dPre slotIdx hPreD hLPre hDPre hi hAct
    · exact hAllCoh pKey p slotIdx (hCleanPre pKey p (by rintro (rfl | rfl) <;> contradiction) hP' (by rw [hLP'.2.1]; decide)) hLP' hDP' hi hAct
  have hMktBack : ∀ mk m', c'.accts mk = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ∃ mPre, c.accts mk = some mPre ∧ isLiveMktAcct df.percProgId mPre ∧ acctMktDex mPre = df.dexKey ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong mPre ∧ acctMktRawBasisShort m' = acctMktRawBasisShort mPre ∧
        acctMktOiLong m' = acctMktOiLong mPre ∧ acctMktOiShort m' = acctMktOiShort mPre ∧
        acctMktActiveLegs m' = acctMktActiveLegs mPre := by
    intro mk m' hM' hLM' hDM'
    by_cases hA : mk = accKey
    · subst hA; rw [hC0''] at hM'; cases hM'; exact absurd hLM' hA0'NotMkt
    by_cases hD : mk = destKey
    · subst hD; dsimp only [destKey] at hM' ⊢
      cases hPreD : c.accts (metas[idxDest]'hIdxDest).key with
      | none =>
        have hNone := hDestUnch; dsimp only at hNone; rw [hPreD] at hNone
        have hSzD := hNone m' hM'; have := hLM'.2.1; have : MktOff.size.toNat = 464 := rfl; omega
      | some dPre =>
        have hSome := hDestUnch; dsimp only at hSome; rw [hPreD] at hSome
        obtain ⟨d', hD', hOwn', hSz', hU32', hU64', hPk', _⟩ := hSome
        rw [hD'] at hM'; cases hM'
        have hSzM := hLM'.2.1
        have hLPre : isLiveMktAcct df.percProgId dPre := ⟨hOwn'.symm.trans hLM'.1, hSz'.symm.trans hSzM, by
          unfold acctMagic; rw [← hU32' 0 (by rw [hSz'.symm.trans hSzM]; decide)]; exact hLM'.2.2⟩
        have hDPre : acctMktDex dPre = df.dexKey := by
          unfold acctMktDex; rw [← hPk' MktOff.dex.toNat (by rw [hSz'.symm.trans hSzM]; decide)]; exact hDM'
        refine ⟨dPre, rfl, hLPre, hDPre,
          hU64' _ (by rw [hLPre.2.1]; decide), hU64' _ (by rw [hLPre.2.1]; decide),
          hU64' _ (by rw [hLPre.2.1]; decide), hU64' _ (by rw [hLPre.2.1]; decide),
          hU64' _ (by rw [hLPre.2.1]; decide)⟩
    · exact ⟨m', hCleanPre mk m' (by rintro (rfl | rfl) <;> contradiction) hM' (by rw [hLM'.2.1]; decide), hLM', hDM', rfl, rfl, rfl, rfl, rfl⟩
  have hMktFwd : ∀ mk mPre, c.accts mk = some mPre → isLiveMktAcct df.percProgId mPre → acctMktDex mPre = df.dexKey →
      (∃ m', c'.accts mk = some m' ∧ isLiveMktAcct df.percProgId m' ∧ acctMktDex m' = df.dexKey ∧
        acctMktRawBasisLong m' = acctMktRawBasisLong mPre ∧ acctMktRawBasisShort m' = acctMktRawBasisShort mPre ∧
        acctMktOiLong m' = acctMktOiLong mPre ∧ acctMktOiShort m' = acctMktOiShort mPre ∧
        acctMktActiveLegs m' = acctMktActiveLegs mPre) ∨
      (∃ a', c'.accts mk = some a' ∧ acctMagic a' = MAGIC_CLOSED) := by
    intro mk mPre hMPre hLMPre hDMPre
    by_cases hA : mk = accKey
    · subst hA; exact Or.inr ⟨a0', hC0'', hA0'Mag⟩
    by_cases hD : mk = destKey
    · subst hD; dsimp only [destKey] at hMPre ⊢
      have hSome := hDestUnch; dsimp only at hSome; rw [hMPre] at hSome
      obtain ⟨d', hD', hOwn', hSz', hU32', hU64', hPk', _⟩ := hSome
      have hLM' : isLiveMktAcct df.percProgId d' := ⟨hOwn'.trans hLMPre.1, hSz'.trans hLMPre.2.1, by
        unfold acctMagic; rw [hU32' 0 (by rw [hLMPre.2.1]; decide)]; exact hLMPre.2.2⟩
      have hDM' : acctMktDex d' = df.dexKey := by
        unfold acctMktDex; rw [hPk' MktOff.dex.toNat (by rw [hLMPre.2.1]; decide)]; exact hDMPre
      exact Or.inl ⟨d', hD', hLM', hDM',
        hU64' _ (by rw [hLMPre.2.1]; decide), hU64' _ (by rw [hLMPre.2.1]; decide),
        hU64' _ (by rw [hLMPre.2.1]; decide), hU64' _ (by rw [hLMPre.2.1]; decide),
        hU64' _ (by rw [hLMPre.2.1]; decide)⟩
    · exact Or.inl ⟨mPre, hCleanKeep mk mPre (by rintro (rfl | rfl) <;> contradiction) hMPre, hLMPre, hDMPre, rfl, rfl, rfl, rfl, rfl⟩
  have hSumsCntEq : ∀ mk sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      sumChainLegs (legSideRawBasis df c' mk sd) MAX_LEGS.toNat pflKeys =
        sumChainLegs (legSideRawBasis df c mk sd) MAX_LEGS.toNat pflKeys ∧
      countChainLegs (legOpenBool df c' mk) MAX_LEGS.toNat pflKeys =
        countChainLegs (legOpenBool df c mk) MAX_LEGS.toNat pflKeys := fun mk sd hsd =>
    ⟨sumChainLegs_congr _ _ _ _ fun k _ i _ => by
      rcases hsd with rfl | rfl
      · exact (hAllPflSame mk k i).1
      · exact (hAllPflSame mk k i).2.1,
     countChainLegs_congr _ _ _ _ fun k _ i _ => (hAllPflSame mk k i).2.2⟩
  exact ⟨hCover', hAllCoh', hMktBack, hMktFwd, hSumsCntEq⟩

/-- **Gap §2.3b DEX-wide `Op 19` (`Program.handleCloseAccount`) Preservation (`chainAllMktsSideRawSumInv_preserved_by_op19_closeAccount`)**:
    Compiled `Program.handleCloseAccount` unconditionally preserves `ChainAllMktsSideRawSumInv df _ pflKeys`
    AND `ChainAllPflLegCoherent df _`, whether closing an empty `Portfolio` OR a drained `Resolved` `Market`! -/
theorem chainAllMktsSideRawSumInv_preserved_by_op19_closeAccount
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleCloseAccount ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  intro c'
  have ⟨hCover', hAllCoh', hMktBack, _, hSumsCntEq⟩ := closeAccount_preserves_chain_facts hB hAll.1 hAll.2.1 hAllCoh hRun
  refine ⟨⟨hAll.1, hCover', fun mk m' hM' hLM' hDM' => ?_⟩, hAllCoh'⟩
  obtain ⟨mPre, hMPre, hLMPre, hDMPre, hEqRL, hEqRS, hEqOL, hEqOS, hEqAct⟩ := hMktBack mk m' hM' hLM' hDM'
  obtain ⟨_, _, m0, hM0, _, _, hSL0, hSS0, hC0, hOL0, hOS0⟩ := hAll.2.2 mk mPre hMPre hLMPre hDMPre
  rw [hMPre] at hM0; cases hM0
  have ⟨hSL', hC'⟩ := hSumsCntEq mk SIDE_LONG (Or.inl rfl)
  have ⟨hSS', _⟩ := hSumsCntEq mk SIDE_SHORT (Or.inr rfl)
  exact ⟨hAll.1, hCover', m', hM', hLM', hDM', by rw [hEqRL, hSL0, hSL'], by rw [hEqRS, hSS0, hSS'],
    by rw [hEqAct, hC0, hC'], by rw [hEqOL, hEqRL]; exact hOL0, by rw [hEqOS, hEqRS]; exact hOS0⟩

/-- **Gap §2.3b Per-Market `Op 19` (`Program.handleCloseAccount`) Preservation (`sideRawSumInv_preserved_by_op19_closeAccount`)**:
    Preserves `ChainMktSideRawSumInv df _ mktKey pflKeys` whenever `mktKey` remains open in `c'`
    (e.g. closing any empty portfolio, or closing a different resolved market!). -/
theorem sideRawSumInv_preserved_by_op19_closeAccount
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey} {mktKey : Pubkey}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleCloseAccount ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost)
    (hNotClosedMkt : ∀ a', (commitTx c metas signers sPost).accts mktKey = some a' → acctMagic a' ≠ MAGIC_CLOSED) :
    let c' := commitTx c metas signers sPost
    ChainMktSideRawSumInv df c' mktKey pflKeys ∧ ChainAllPflLegCoherent df c' := by
  intro c'
  obtain ⟨hNd, hCover, mPre, hMPre, hLiveMPre, hDexMPre, hSumLPre, hSumSPre, hCntPre, hOiLPre, hOiSPre⟩ := hInv
  have ⟨hCover', hAllCoh', _, hMktFwd, hSumsCntEq⟩ := closeAccount_preserves_chain_facts hB hNd hCover hAllCoh hRun
  rcases hMktFwd mktKey mPre hMPre hLiveMPre hDexMPre with
    ⟨m', hM', hLM', hDM', hEqRL, hEqRS, hEqOL, hEqOS, hEqAct⟩ | ⟨a', hA', hMag⟩
  · have ⟨hSL', hC'⟩ := hSumsCntEq mktKey SIDE_LONG (Or.inl rfl)
    have ⟨hSS', _⟩ := hSumsCntEq mktKey SIDE_SHORT (Or.inr rfl)
    exact ⟨⟨hNd, hCover', m', hM', hLM', hDM', by rw [hEqRL, hSumLPre, hSL'], by rw [hEqRS, hSumSPre, hSS'],
      by rw [hEqAct, hCntPre, hC'], by rw [hEqOL, hEqRL]; exact hOiLPre, by rw [hEqOS, hEqRS]; exact hOiSPre⟩, hAllCoh'⟩
  · exact absurd hMag (hNotClosedMkt a' hA')

/-- Dispatch wrapper for `Op 19` (`IxOp.closeAccount`) via `executeChainTxnWithCpi` (DEX-wide). -/
theorem dispatch_closeAccount_preserves_chainAllMktsSideRawSumInv
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    (hIxLen : 1 ≤ ix.size) (hIxOp : byteArrayRead ix 0 = IxOp.closeAccount) :
    let c' := executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  refine executeChainTxnWithCpi_preserves (Inv := fun ch => ChainAllMktsSideRawSumInv df ch pflKeys ∧ ChainAllPflLegCoherent df ch) ⟨hAll, hAllCoh⟩ fun sPost hDisp => ?_
  let sPre := serializeTx c metas signers ix df.percProgId
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun _ => rfl
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  unfold Program.dispatch at hDisp
  rw [bind_ok_iff] at hDisp; rcases hDisp with ⟨⟨_, _, ixSl, _⟩, _, hP0, hDisp⟩
  rw [hv0.parseIxOnly_valid] at hP0; cases hP0
  have ⟨_, hDisp⟩ := bind_require_ok hDisp
  have hOp := bind_loadU8_ok hDisp
  have hIx0 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = IxOp.closeAccount := by
    change s0.mem _ = _; rw [u64_add_0, hS0Mem]
    have h := serializeTx_ix_readU8 c metas signers ix df.percProgId hB 0 hIxLen
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h; exact h.trans hIxOp
  rw [hIx0] at hOp
  simp only [show (IxOp.closeAccount == IxOp.initDex) = false from by decide,
    show (IxOp.closeAccount == IxOp.createMarket) = false from by decide,
    show (IxOp.closeAccount == IxOp.updateOracle) = false from by decide,
    show (IxOp.closeAccount == IxOp.initPortfolio) = false from by decide,
    show (IxOp.closeAccount == IxOp.depositCollateral) = false from by decide,
    show (IxOp.closeAccount == IxOp.withdrawCollateral) = false from by decide,
    show (IxOp.closeAccount == IxOp.depositInsurance) = false from by decide,
    show (IxOp.closeAccount == IxOp.withdrawInsurance) = false from by decide,
    show (IxOp.closeAccount == IxOp.refreshLeg) = false from by decide,
    show (IxOp.closeAccount == IxOp.trade) = false from by decide,
    show (IxOp.closeAccount == IxOp.liquidate) = false from by decide,
    show (IxOp.closeAccount == IxOp.clearDeadLeg) = false from by decide,
    show (IxOp.closeAccount == IxOp.startWindDown) = false from by decide,
    show (IxOp.closeAccount == IxOp.resolveMarket) = false from by decide,
    show (IxOp.closeAccount == IxOp.claimResolved) = false from by decide,
    show (IxOp.closeAccount == IxOp.closeAccount) = true from rfl,
    Bool.false_eq_true, ↓reduceIte] at hOp
  exact chainAllMktsSideRawSumInv_preserved_by_op19_closeAccount hB hAll hAllCoh hOp

/-! #### Section 5.3.0: Reusable Wrong-DEX & Frame Preservation Helpers -/

/-- Reusable chain helper: any transition `c → c'` preserving every live `df` Market and live `df`
    Portfolio bit-for-bit in both directions preserves `ChainAllMktsSideRawSumInv df _ pflKeys`
    AND `ChainAllPflLegCoherent df _`. -/
theorem chainAllMktsSideRawSumInv_of_unchanged_df_accounts
    {df : DeploymentFacts} {c c' : Chain} {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    (hKeep : ∀ k a, c.accts k = some a →
      ((isLiveMktAcct df.percProgId a ∧ acctMktDex a = df.dexKey) ∨
       (isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey)) → c'.accts k = some a)
    (hBack : ∀ k a', c'.accts k = some a' →
      ((isLiveMktAcct df.percProgId a' ∧ acctMktDex a' = df.dexKey) ∨
       (isLivePflAcct df.percProgId a' ∧ acctPflDex a' = df.dexKey)) → c.accts k = some a') :
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  have hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys :=
    fun pKey p hP' hLP' hDP' => hAll.2.1 pKey p (hBack pKey p hP' (Or.inr ⟨hLP', hDP'⟩)) hLP' hDP'
  have hLegEq : ∀ mk sd k i, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      legSideRawBasis df c' mk sd k i = legSideRawBasis df c mk sd k i ∧
      legOpenBool df c' mk k i = legOpenBool df c mk k i := fun mk sd k i _ => by
    by_cases hC : ∃ a, c.accts k = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = df.dexKey
    · rcases hC with ⟨a, hA, hLA, hDA⟩
      have hA' := hKeep k a hA (Or.inr ⟨hLA, hDA⟩)
      unfold legSideRawBasis legOpenBool; rw [hA, hA']; exact ⟨rfl, rfl⟩
    · have hNL : ∀ a, c.accts k = some a → isLiveDexPflBool df a = false := fun a hA =>
        Bool.eq_false_iff.mpr fun hT =>
          have hP := isLiveDexPflBool_eq_true_iff.mp hT
          hC ⟨a, hA, hP.1, hP.2⟩
      have hNL' : ∀ a', c'.accts k = some a' → isLiveDexPflBool df a' = false := fun a' hA' =>
        Bool.eq_false_iff.mpr fun hT =>
          have hP := isLiveDexPflBool_eq_true_iff.mp hT
          hC ⟨a', hBack k a' hA' (Or.inr hP), hP.1, hP.2⟩
      cases hPre : c.accts k with
      | none =>
        cases hPost : c'.accts k with
        | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; exact ⟨rfl, rfl⟩
        | some a' => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [hNL' a' hPost]; simp
      | some a =>
        cases hPost : c'.accts k with
        | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [hNL a hPre]; simp
        | some a' => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [hNL a hPre, hNL' a' hPost]; simp
  refine ⟨⟨hAll.1, hCover', fun mk m' hM' hLM' hDM' => ?_⟩, ?_⟩
  · have hPre := hBack mk m' hM' (Or.inl ⟨hLM', hDM'⟩)
    exact sideRawSumInv_preserved_by_frame (hAll.2.2 mk m' hPre hLM' hDM') hCover'
      ⟨m', hM', hLM', hDM', fun m0 h0 => by rw [hPre] at h0; cases h0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      fun k _ i _ => ⟨(hLegEq mk SIDE_LONG k i (Or.inl rfl)).1, (hLegEq mk SIDE_SHORT k i (Or.inr rfl)).1,
        (hLegEq mk SIDE_LONG k i (Or.inl rfl)).2⟩
  · intro pKey p slotIdx hP' hLP' hDP' hi hAct
    exact hAllCoh pKey p slotIdx (hBack pKey p hP' (Or.inr ⟨hLP', hDP'⟩)) hLP' hDP' hi hAct

/-- Reusable wrong-DEX lift for `TradeCoreFootprint` operations (`Op 11` and single-leg `tradeCore`):
    when the transaction DEX `d ≠ df.dexKey`, `{d, mOp, pL, pS}` cannot alias any `df` market or
    portfolio either before or after execution, and `TradeCoreFootprint` preserves headers and `.dex`. -/
private theorem wrong_dex_tradeCore_preserves
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {jD jM jL jS : Nat} (hjD : jD < metas.length) (hjM : jM < metas.length) (hjL : jL < metas.length) (hjS : jS < metas.length)
    (hNeDM : jD ≠ jM) (hNeDL : jD ≠ jL) (hNeDS : jD ≠ jS) (hNeML : jM ≠ jL) (hNeMS : jM ≠ jS) (hNeLS : jL ≠ jS)
    (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hNDM : ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hNDL : ((txAccSpecs c metas signers)[jL]'(by rw [txAccSpecs_length]; exact hjL)).isDup = false)
    (hNDS : ((txAccSpecs c metas signers)[jS]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false)
    (hWrtD : metaIsWritable metas (metas[jD]'hjD).key = true)
    (hWrtM : metaIsWritable metas (metas[jM]'hjM).key = true)
    (hWrtL : metaIsWritable metas (metas[jL]'hjL).key = true)
    (hWrtS : metaIsWritable metas (metas[jS]'hjS).key = true)
    {d mOp pL pS : ChainAcct}
    (hDGet : c.accts (metas[jD]'hjD).key = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hMGet : c.accts (metas[jM]'hjM).key = some mOp) (hLiveMOp : isLiveMktAcct df.percProgId mOp)
    (hDexMOpEq : acctMktDex mOp = (metas[jD]'hjD).key)
    (hLGet : c.accts (metas[jL]'hjL).key = some pL) (hLiveL : isLivePflAcct df.percProgId pL)
    (hDexLEq : acctPflDex pL = (metas[jD]'hjD).key)
    (hSGet : c.accts (metas[jS]'hjS).key = some pS) (hLiveS : isLivePflAcct df.percProgId pS)
    (hDexSEq : acctPflDex pS = (metas[jD]'hjD).key)
    (hDexNe : (metas[jD]'hjD).key ≠ df.dexKey)
    {sPost : SvmState}
    (hPostOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ TradeCoreFootprint
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jL))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jS)) x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  intro c'
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jD)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jM)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jL)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jS)
  have hdV := txSlot_spanValid df.percProgId hB hjD hNDD hDGet (sz := DexOff.size) hLiveD.2.1
  have hmV := txSlot_spanValid df.percProgId hB hjM hNDM hMGet (sz := MktOff.size) hLiveMOp.2.1
  have hfL := txSlot_spanValid df.percProgId hB hjL hNDL hLGet (sz := PflOff.size) hLiveL.2.1
  have hfS := txSlot_spanValid df.percProgId hB hjS hNDS hSGet (sz := PflOff.size) hLiveS.2.1
  have hDisjDM := txSlot_disj_data_any df.percProgId hB hjD hjM hNeDM hNDD hNDM (li := DexOff.size) (lj := MktOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide)
  have hDisjDL := txSlot_disj_data_any df.percProgId hB hjD hjL hNeDL hNDD hNDL (li := DexOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
  have hDisjDS := txSlot_disj_data_any df.percProgId hB hjD hjS hNeDS hNDD hNDS (li := DexOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide)
  have hDisjML := txSlot_disj_data_any df.percProgId hB hjM hjL hNeML hNDM hNDL (li := MktOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
  have hDisjMS := txSlot_disj_data_any df.percProgId hB hjM hjS hNeMS hNDM hNDS (li := MktOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide)
  have hDisjLS := txSlot_disj_data_any df.percProgId hB hjL hjS hNeLS hNDL hNDS (li := PflOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide)
  have hNotWrtCore : ∀ {j : Nat} (hj : j < metas.length)
      (hNDj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro j hj hNDj x hx
    have hD0 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjD hj hNDD hNDj 0 DexOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) hx
    have hD1 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjM hj hNDM hNDj 0 MktOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) hx
    have hD2 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjL hj hNDL hNDj 0 PflOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) hx
    have hD3 := inSlotOwnerDataLen_disj_data_span c metas signers ix hB hjS hj hNDS hNDj 0 PflOff.size
      (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) hx
    have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hNDj
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with h | h <;> (have h1 := h.1; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega)] at h1; omega)
    exact hPostOutAcc x hxLo fun htf => by
      rcases tradeCoreFootprint_sub_account_spans hdV hmV hfL hfS htf with h | h | h | h
      · exact hD0 (by rw [u64_add_0]; exact h)
      · exact hD1 (by rw [u64_add_0]; exact h)
      · exact hD2 (by rw [u64_add_0]; exact h)
      · exact hD3 (by rw [u64_add_0]; exact h)
  let dKey := (metas[jD]'hjD).key; let mOpKey := (metas[jM]'hjM).key
  let pLKey := (metas[jL]'hjL).key; let pSKey := (metas[jS]'hjS).key
  obtain ⟨hCleanKeep, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB
    (fun k => k = dKey ∨ k = mOpKey ∨ k = pLKey ∨ k = pSKey) fun j hj hNDK hnd x hx => by
      have hne0 : j ≠ jD := fun e => hNDK (Or.inl (by subst e; rfl))
      have hne1 : j ≠ jM := fun e => hNDK (Or.inr (Or.inl (by subst e; rfl)))
      have hne2 : j ≠ jL := fun e => hNDK (Or.inr (Or.inr (Or.inl (by subst e; rfl))))
      have hne3 : j ≠ jS := fun e => hNDK (Or.inr (Or.inr (Or.inr (by subst e; rfl))))
      have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_toNat_noWrap (by have := hI.2.1; have : (40 : UInt64).toNat = 40 := rfl; omega)
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      have hInFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull inSpanNat; unfold inSpanNat at hx
        have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rw [hP40] at hx; omega
      exact hPostOutAcc x hxLo fun htf => by
        have hDisjK : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j)
            (hndIdx : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {len : UInt64},
            len.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size →
            ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) len x := fun {idx} hidx hne hndIdx {len} hfit hIn => by
          have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndIdx
          have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hidx hj hne hndIdx hnd
          have hDI := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hII.2.1; omega)
          have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
          have hX1 := hIn.1; have hX2 := hIn.2
          unfold inSlotFull inSpanNat at hInFull; rcases hDJ with h1 | h2 <;> omega
        rcases tradeCoreFootprint_sub_account_spans hdV hmV hfL hfS htf with h | h | h | h
        · exact hDisjK hjD hne0.symm hNDD (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) h
        · exact hDisjK hjM hne1.symm hNDM (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) h
        · exact hDisjK hjL hne2.symm hNDL (by unfold Chain.acctOrEmpty; rw [hLGet, hLiveL.2.1]; decide) h
        · exact hDisjK hjS hne3.symm hNDS (by unfold Chain.acctOrEmpty; rw [hSGet, hLiveS.2.1]; decide) h
  obtain ⟨d', hD', _, hDSz', _, _, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost dKey d hB hDGet jD hjD rfl hNDD hWrtD
      (fun x hx => hNotWrtCore hjD hNDD (Or.inl hx)) (fun x hx => hNotWrtCore hjD hNDD (Or.inr hx))
  obtain ⟨mOp', hMOp', _, hMSz', _, _, _, _, _, hMPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost mOpKey mOp hB hMGet jM hjM rfl hNDM hWrtM
      (fun x hx => hNotWrtCore hjM hNDM (Or.inl hx)) (fun x hx => hNotWrtCore hjM hNDM (Or.inr hx))
  obtain ⟨pL', hPL', _, hLSz', _, _, _, _, _, hLPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost pLKey pL hB hLGet jL hjL rfl hNDL hWrtL
      (fun x hx => hNotWrtCore hjL hNDL (Or.inl hx)) (fun x hx => hNotWrtCore hjL hNDL (Or.inr hx))
  obtain ⟨pS', hPS', _, hSSz', _, _, _, _, _, hSPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost pSKey pS hB hSGet jS hjS rfl hNDS hWrtS
      (fun x hx => hNotWrtCore hjS hNDS (Or.inl hx)) (fun x hx => hNotWrtCore hjS hNDS (Or.inr hx))
  have ⟨_, _, hNoMD, _, hNoLD, _, hNoSD⟩ :=
    tradeCoreFootprint_preserves_hdr_fields hdV hmV hfL hfS hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
  have hMOp'Dex : acctMktDex mOp' = dKey := by
    unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [hLiveMOp.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjM hNDM) (hmV.inSpan_sub (off := MktOff.dex) (w := 32) (by decide) hx).1)
        (hNoMD x hx)).trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjM hNDM hMGet MktOff.dex (by rw [hLiveMOp.2.1]; decide)).trans hDexMOpEq)
  have hPL'Dex : acctPflDex pL' = dKey := by
    unfold acctPflDex; rw [hLPk' PflOff.dex.toNat (by rw [hLiveL.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hfL.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjL hNDL) (hfL.inSpan_sub (off := PflOff.dex) (w := 32) (by decide) hx).1)
        (hNoLD x hx)).trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjL hNDL hLGet PflOff.dex (by rw [hLiveL.2.1]; decide)).trans hDexLEq)
  have hPS'Dex : acctPflDex pS' = dKey := by
    unfold acctPflDex; rw [hSPk' PflOff.dex.toNat (by rw [hLiveS.2.1]; decide), UInt64.ofNat_toNat]
    exact (readPubkey_eq_of_memEqRange (hfS.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hPostOutAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB hjS hNDS) (hfS.inSpan_sub (off := PflOff.dex) (w := 32) (by decide) hx).1)
        (hNoSD x hx)).trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjS hNDS hSGet PflOff.dex (by rw [hLiveS.2.1]; decide)).trans hDexSEq)
  have hDSzN : DexOff.size.toNat = 136 := rfl; have hMSzN : MktOff.size.toNat = 464 := rfl; have hFSzN : PflOff.size.toNat = 976 := rfl
  refine chainAllMktsSideRawSumInv_of_unchanged_df_accounts hAll hAllCoh ?_ ?_
  · intro k a hKA hDfA
    by_cases hD : k = dKey
    · exfalso; subst hD; rw [hDGet] at hKA; cases hKA; rcases hDfA with ⟨hM, _⟩ | ⟨hP, _⟩
      · have := hLiveD.2.1; have := hM.2.1; omega
      · have := hLiveD.2.1; have := hP.2.1; omega
    by_cases hM : k = mOpKey
    · exfalso; subst hM; rw [hMGet] at hKA; cases hKA; rcases hDfA with ⟨_, hDM⟩ | ⟨hP, _⟩
      · exact hDexNe (hDexMOpEq.symm.trans hDM)
      · have := hLiveMOp.2.1; have := hP.2.1; omega
    by_cases hL : k = pLKey
    · exfalso; subst hL; rw [hLGet] at hKA; cases hKA; rcases hDfA with ⟨hM, _⟩ | ⟨_, hDL⟩
      · have := hLiveL.2.1; have := hM.2.1; omega
      · exact hDexNe (hDexLEq.symm.trans hDL)
    by_cases hS : k = pSKey
    · exfalso; subst hS; rw [hSGet] at hKA; cases hKA; rcases hDfA with ⟨hM, _⟩ | ⟨_, hDS⟩
      · have := hLiveS.2.1; have := hM.2.1; omega
      · exact hDexNe (hDexSEq.symm.trans hDS)
    exact hCleanKeep k a (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hKA
  · intro k a' hKA' hDfA'
    by_cases hD : k = dKey
    · exfalso; subst hD; rw [hD'] at hKA'; cases hKA'; rcases hDfA' with ⟨hM, _⟩ | ⟨hP, _⟩
      · have := hDSz'.trans hLiveD.2.1; have := hM.2.1; omega
      · have := hDSz'.trans hLiveD.2.1; have := hP.2.1; omega
    by_cases hM : k = mOpKey
    · exfalso; subst hM; rw [hMOp'] at hKA'; cases hKA'; rcases hDfA' with ⟨_, hDM⟩ | ⟨hP, _⟩
      · exact hDexNe (hMOp'Dex.symm.trans hDM)
      · have := hMSz'.trans hLiveMOp.2.1; have := hP.2.1; omega
    by_cases hL : k = pLKey
    · exfalso; subst hL; rw [hPL'] at hKA'; cases hKA'; rcases hDfA' with ⟨hM, _⟩ | ⟨_, hDL⟩
      · have := hLSz'.trans hLiveL.2.1; have := hM.2.1; omega
      · exact hDexNe (hPL'Dex.symm.trans hDL)
    by_cases hS : k = pSKey
    · exfalso; subst hS; rw [hPS'] at hKA'; cases hKA'; rcases hDfA' with ⟨hM, _⟩ | ⟨_, hDS⟩
      · have := hSSz'.trans hLiveS.2.1; have := hM.2.1; omega
      · exact hDexNe (hPS'Dex.symm.trans hDS)
    have hSzPos : 0 < a'.data.size := by rcases hDfA' with ⟨hM, _⟩ | ⟨hP, _⟩; rw [hM.2.1]; decide; rw [hP.2.1]; decide
    exact hCleanPre k a' (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hKA' hSzPos

/-! #### Section 5.3.3: `Op 11` (`Program.handleTrade`) Preservation of `ChainMktSideRawSumInv` -/

private theorem step_stackAlloc_ex {sz spNew : UInt64} {rest : Ptr → SolanaM Unit} {sCur sInit sPost : SvmState}
    (hAlign : (sz + 7) &&& 0xFFFFFFFFFFFFFFF8 = sz)
    (hSpEq : sCur.stackSp - sz = spNew)
    (hm : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sCur.mem x = sInit.mem x)
    (h : (stackAlloc sz >>= rest) sCur = .ok () sPost) :
    ∃ sNxt : SvmState, sNxt.stackSp = spNew ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sNxt.mem x = sInit.mem x) ∧
      rest spNew sNxt = .ok () sPost := by
  rw [bind_ok_iff] at h; rcases h with ⟨p, sNxt, hA, hR⟩
  rw [stackAlloc_ok_iff, hAlign] at hA; rcases hA with ⟨hp, hs⟩
  have hpN : p = spNew := hp.trans hSpEq
  have hSpN : sNxt.stackSp = spNew := by rw [hs]; exact hpN
  have hmN : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sNxt.mem x = sInit.mem x := fun x hx => by rw [hs]; exact hm x hx
  rw [hpN] at hR; exact ⟨sNxt, hSpN, hmN, hR⟩

private theorem step_storeU64_pre_ex {base off v sp : UInt64} {rest : Unit → SolanaM Unit} {sCur sInit sPost : SvmState}
    (hSpC : sCur.stackSp = sp) (hBnd : base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (hm : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sCur.mem x = sInit.mem x)
    (h : (storeU64 base off v >>= rest) sCur = .ok () sPost) :
    ∃ sNxt : SvmState, sNxt.stackSp = sp ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sNxt.mem x = sInit.mem x) ∧
      rest () sNxt = .ok () sPost := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, sNxt, hW, hR⟩
  rw [storeU64_ok_iff] at hW
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  refine ⟨sNxt, by rw [hW]; exact hSpC, fun x hx => ?_, hR⟩
  rw [hW]
  have hOut : ¬ inSpan (base + off) 8 x := fun hin => by
    have := hin.2; have h8n : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega)] at this; omega
  exact (mem_writeU64_outside_span sCur _ x v hNW hOut).trans (hm x hx)

private theorem step_storeU64_args_ex {off v mktKeyPtr : UInt64} {rest : Unit → SolanaM Unit} {sCur sInit sPost : SvmState}
    (ho8 : 8 ≤ off.toNat) (ho40 : off.toNat + 8 ≤ 40)
    (hSpC : sCur.stackSp = STACK_MEM_HI - 88)
    (hm : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sCur.mem x = sInit.mem x)
    (hRd : sCur.readU64 (STACK_MEM_HI - 88 + 0) = mktKeyPtr)
    (h : (storeU64 (STACK_MEM_HI - 88) off v >>= rest) sCur = .ok () sPost) :
    ∃ sNxt : SvmState, sNxt.stackSp = STACK_MEM_HI - 88 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sNxt.mem x = sInit.mem x) ∧
      sNxt.readU64 (STACK_MEM_HI - 88 + 0) = mktKeyPtr ∧ rest () sNxt = .ok () sPost := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, sNxt, hW, hR⟩
  rw [storeU64_ok_iff] at hW
  have hArgsN : (STACK_MEM_HI - 88).toNat = 0x300000000 - 88 := by decide
  have hNW0 : (STACK_MEM_HI - 88 + 0).toNat + 8 ≤ 2 ^ 64 := by decide
  have hNWo : (STACK_MEM_HI - 88 + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hDisj : spansDisjoint (STACK_MEM_HI - 88 + 0) 8 (STACK_MEM_HI - 88 + off) 8 := by
    have hAdd0 : (STACK_MEM_HI - 88 + 0).toNat = 0x300000000 - 88 := by decide
    have hAddOff : (STACK_MEM_HI - 88 + off).toNat = (0x300000000 - 88) + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hArgsN]
    have h8n : (8 : UInt64).toNat = 8 := rfl
    unfold spansDisjoint; left; rw [hAdd0, hAddOff]; omega
  refine ⟨sNxt, by rw [hW]; exact hSpC, fun x hx => ?_, ?_, hR⟩
  · rw [hW]
    have hOut : ¬ inSpan (STACK_MEM_HI - 88 + off) 8 x := fun hin => by
      have := hin.2; have h8n : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega)] at this; omega
    exact (mem_writeU64_outside_span sCur _ x v hNWo hOut).trans (hm x hx)
  · rw [hW]
    exact (readU64_eq_of_memEqRange hNW0 fun x hx =>
      mem_writeU64_outside_span sCur _ x v hNWo (not_inSpan_of_spansDisjoint hDisj.symm hx)).trans hRd

private theorem handleTrade_stack_prep
    (mkt progId trailStart trailCnt mktKeyPtr mode64 qty execPrice : UInt64)
    {k : Ptr → SolanaM Unit} {s sPost : SvmState} (hSp : s.stackSp = STACK_MEM_HI)
    (hPrep : (do
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mkt
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0  progId
        storeU64 freshCtx 8  mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 trailCnt
        let args ← stackAlloc 40
        storeU64 args 0  mktKeyPtr
        storeU64 args 8  mode64
        storeU8  args 9  1
        storeU64 args 16 qty
        storeU64 args 24 execPrice
        storeU64 args 32 freshCtx
        k args) s = .ok () sPost) :
    ∃ (args : Ptr) (sMid : SvmState),
      sMid.stackSp = STACK_MEM_HI - 88 ∧
      StackRoom sMid 2232 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x) ∧
      sMid.readU64 (args + 0) = mktKeyPtr ∧
      k args sMid = .ok () sPost := by
  obtain ⟨s1, hSp1, hM1, hPrep⟩ := step_stackAlloc_ex (spNew := STACK_MEM_HI - 8) (by decide) (by rw [hSp]) (fun _ _ => rfl) hPrep
  obtain ⟨s2, hSp2, hM2, hPrep⟩ := step_storeU64_pre_ex hSp1 (by decide) hM1 hPrep
  obtain ⟨s3, hSp3, hM3, hPrep⟩ := step_stackAlloc_ex (spNew := STACK_MEM_HI - 48) (by decide) (by rw [hSp2]; decide) hM2 hPrep
  obtain ⟨s4, hSp4, hM4, hPrep⟩ := step_storeU64_pre_ex hSp3 (by decide) hM3 hPrep
  obtain ⟨s5, hSp5, hM5, hPrep⟩ := step_storeU64_pre_ex hSp4 (by decide) hM4 hPrep
  obtain ⟨s6, hSp6, hM6, hPrep⟩ := step_storeU64_pre_ex hSp5 (by decide) hM5 hPrep
  obtain ⟨s7, hSp7, hM7, hPrep⟩ := step_storeU64_pre_ex hSp6 (by decide) hM6 hPrep
  obtain ⟨s8, hSp8, hM8, hPrep⟩ := step_storeU64_pre_ex hSp7 (by decide) hM7 hPrep
  obtain ⟨s9, hSp9, hM9, hPrep⟩ := step_stackAlloc_ex (spNew := STACK_MEM_HI - 88) (by decide) (by rw [hSp8]; decide) hM8 hPrep
  rw [bind_ok_iff] at hPrep; rcases hPrep with ⟨_, s10, hW10, hPrep⟩
  rw [storeU64_ok_iff] at hW10
  have hSp10 : s10.stackSp = STACK_MEM_HI - 88 := by rw [hW10]; exact hSp9
  have hNW0 : (STACK_MEM_HI - 88 + 0).toNat + 8 ≤ 2 ^ 64 := by decide
  have hM10 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s10.mem x = s.mem x := fun x hx => by
    rw [hW10]
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hOut : ¬ inSpan (STACK_MEM_HI - 88 + 0) 8 x := fun hin => by
      have := hin.2
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hB0 : (STACK_MEM_HI - 88 + 0).toNat + 8 ≤ STACK_MEM_HI.toNat := by decide
      omega
    exact (mem_writeU64_outside_span s9 _ x _ hNW0 hOut).trans (hM9 x hx)
  have hRd10 : s10.readU64 (STACK_MEM_HI - 88 + 0) = mktKeyPtr := by
    rw [hW10]; exact SvmState.readU64_writeU64_same s9 (STACK_MEM_HI - 88 + 0) mktKeyPtr
  obtain ⟨s11, hSp11, hM11, hRd11, hPrep⟩ := step_storeU64_args_ex (by decide) (by decide) hSp10 hM10 hRd10 hPrep
  rw [bind_ok_iff] at hPrep; rcases hPrep with ⟨_, s12, hW12, hPrep⟩
  rw [storeU8_ok_iff] at hW12
  have hSp12 : s12.stackSp = STACK_MEM_HI - 88 := by rw [hW12]; exact hSp11
  have hM12 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s12.mem x = s.mem x := fun x hx => by
    rw [hW12]
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hOut : ¬ inSpan (STACK_MEM_HI - 88 + 9) 1 x := fun hin => by
      have := hin.2
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have hB9 : (STACK_MEM_HI - 88 + 9).toNat + 1 ≤ STACK_MEM_HI.toNat := by decide
      omega
    exact (mem_writeU8_outside s11 _ x 1 hOut).trans (hM11 x hx)
  have hRd12 : s12.readU64 (STACK_MEM_HI - 88 + 0) = mktKeyPtr := by
    rw [hW12]
    have hDisj09 : spansDisjoint (STACK_MEM_HI - 88 + 0) 8 (STACK_MEM_HI - 88 + 9) 1 := by
      unfold spansDisjoint; left; decide
    exact (readU64_eq_of_memEqRange hNW0 fun x hx =>
      mem_writeU8_outside s11 _ x 1 (not_inSpan_of_spansDisjoint hDisj09.symm hx)).trans hRd11
  obtain ⟨s13, hSp13, hM13, hRd13, hPrep⟩ := step_storeU64_args_ex (by decide) (by decide) hSp12 hM12 hRd12 hPrep
  obtain ⟨s14, hSp14, hM14, hRd14, hPrep⟩ := step_storeU64_args_ex (by decide) (by decide) hSp13 hM13 hRd13 hPrep
  obtain ⟨s15, hSp15, hM15, hRd15, hPrep⟩ := step_storeU64_args_ex (by decide) (by decide) hSp14 hM14 hRd14 hPrep
  refine ⟨STACK_MEM_HI - 88, s15, hSp15, ⟨?_, ?_⟩, hM15, hRd15, hPrep⟩
  · rw [hSp15]; decide
  · rw [hSp15]; decide

theorem slot_mktDex_eq_of_requireKeyEq
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {jD jM : Nat} (hjD : jD < metas.length) (hjM : jM < metas.length)
    (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hNDM : ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    {m : ChainAcct} (hMGet : c.accts (metas[jM]'hjM).key = some m) (hMSz : m.data.size = MktOff.size.toNat)
    {s : SvmState} (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (serializeTx c metas signers ix progId).mem x)
    (hReq : Program.requireKeyEq
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.dex)
      PErr.dexMismatch s = .ok () s) :
    acctMktDex m = (metas[jD]'hjD).key := by
  have hID := serializeTx_slot_info c metas signers ix progId hB hjD hNDD
  have hKO : ABI.accKeyOffset.toNat = 8 := rfl
  have hKDNW : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)).toNat + 32 ≤ 2 ^ 64 := by
    have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD).toNat + 8 := by
      unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have := hID.2.1; omega)]; omega
    rw [hK8]; have := hID.2.1; omega
  have hmV := txSlot_spanValid progId hB hjM hNDM hMGet (sz := MktOff.size) hMSz
  have hMDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.dex).toNat + 32 ≤ 2 ^ 64 :=
    (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
  have hLoD : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)).toNat := by
    unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have := hID.2.1; omega)]; have := hID.1; omega
  have hLoM : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.dex).toNat :=
    Nat.le_trans (txSlot_dataPtr_ge_accLo progId hB hjM hNDM)
      (hmV.inSpan_sub (off := MktOff.dex) (w := 32) (by decide) ⟨Nat.le_refl _, by have : (32 : UInt64).toNat = 32 := rfl; omega⟩).1
  have hEq := ((prog_requireKeyEq_ok_iff ..).mp hReq).1
  have hLHS : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)) = (metas[jD]'hjD).key :=
    (readPubkey_eq_of_memEqRange hKDNW fun x hx => hMem x (Nat.le_trans hLoD hx.1)).trans hID.2.2.2.1
  have hRHS : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.dex) = acctMktDex m :=
    (readPubkey_eq_of_memEqRange hMDNW fun x hx => hMem x (Nat.le_trans hLoM hx.1)).trans
      (serializeTx_slot_readPubkey_at c metas signers ix progId hB hjM hNDM hMGet MktOff.dex (by rw [hMSz]; decide))
  exact hRHS.symm.trans (hEq.symm.trans hLHS)

theorem slot_pflDex_eq_of_requireKeyEq
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {jD jP : Nat} (hjD : jD < metas.length) (hjP : jP < metas.length)
    (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hNDP : ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false)
    {p : ChainAcct} (hPGet : c.accts (metas[jP]'hjP).key = some p) (hPSz : p.data.size = PflOff.size.toNat)
    {s : SvmState} (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (serializeTx c metas signers ix progId).mem x)
    (hReq : Program.requireKeyEq
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex)
      PErr.dexMismatch s = .ok () s) :
    acctPflDex p = (metas[jD]'hjD).key := by
  have hID := serializeTx_slot_info c metas signers ix progId hB hjD hNDD
  have hKO : ABI.accKeyOffset.toNat = 8 := rfl
  have hKDNW : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)).toNat + 32 ≤ 2 ^ 64 := by
    have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD).toNat + 8 := by
      unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have := hID.2.1; omega)]; omega
    rw [hK8]; have := hID.2.1; omega
  have hpV := txSlot_spanValid progId hB hjP hNDP hPGet (sz := PflOff.size) hPSz
  have hPDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex).toNat + 32 ≤ 2 ^ 64 :=
    (hpV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
  have hLoD : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)).toNat := by
    unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have := hID.2.1; omega)]; have := hID.1; omega
  have hLoP : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex).toNat :=
    Nat.le_trans (txSlot_dataPtr_ge_accLo progId hB hjP hNDP)
      (hpV.inSpan_sub (off := PflOff.dex) (w := 32) (by decide) ⟨Nat.le_refl _, by have : (32 : UInt64).toNat = 32 := rfl; omega⟩).1
  have hEq := ((prog_requireKeyEq_ok_iff ..).mp hReq).1
  have hLHS : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jD)) = (metas[jD]'hjD).key :=
    (readPubkey_eq_of_memEqRange hKDNW fun x hx => hMem x (Nat.le_trans hLoD hx.1)).trans hID.2.2.2.1
  have hRHS : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP) + PflOff.dex) = acctPflDex p :=
    (readPubkey_eq_of_memEqRange hPDNW fun x hx => hMem x (Nat.le_trans hLoP hx.1)).trans
      (serializeTx_slot_readPubkey_at c metas signers ix progId hB hjP hNDP hPGet PflOff.dex (by rw [hPSz]; decide))
  exact hRHS.symm.trans (hEq.symm.trans hLHS)

/-- **Gap §2.3b DEX-wide `Op 11` (`Program.handleTrade`) Preservation (`chainAllMktsSideRawSumInv_preserved_by_op11_trade`)**:
    Compiled `Program.handleTrade` (ALL modes: maker/taker open, reduce, handoff, AND mode 4 netted flip!)
    preserves `ChainAllMktsSideRawSumInv df _ pflKeys` AND `ChainAllPflLegCoherent df _`. -/
theorem chainAllMktsSideRawSumInv_preserved_by_op11_trade
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨s0, hS0Def⟩ : ∃ s0, s0 = serializeTxWithCpi c metas signers ix df.percProgId hCpi := ⟨_, rfl⟩
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun x => by rw [hS0Def]; rfl
  have hS0Sp : s0.stackSp = STACK_MEM_HI := by rw [hS0Def]; exact (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  let specs := txAccSpecs c metas signers
  have hRun' : Program.handleTrade ACC_MEM_LO s0 = .ok () sPost := by rw [hS0Def]; exact hRun
  unfold Program.handleTrade at hRun'
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ixSl, pidPtr⟩, s1, hParse, hRun'⟩
  obtain ⟨hs1Eq, hLen6, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hv0.parse6_ok hParse
  rw [hs1Eq] at hRun'
  have h6 : 6 ≤ metas.length := by rwa [txAccSpecs_length] at hLen6
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND2, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND3, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND4, hRun'⟩
  have hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 : (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  have hnd2 : (specs[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hND2).1
  have hnd4 : (specs[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false :=
    slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h4) ((prog_requireNonDup_ok_iff ..).mp hND4).1
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨ownerS, sRes, hRes, hRun'⟩
  obtain ⟨hsResEq, _, _, _, _, _, _⟩ := resolveDup_txAccSpecs_ok hB (funext hS0Mem) h5 h3 hRes
  rw [hsResEq] at hRun'
  have ⟨_, hRun'⟩ := bind_require_ok hRun'
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW2, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW4, hRun'⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW0).1)
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW1).1)
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW2).1)
  have hWrt4 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h4 hnd4 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW4).1)
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk2, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk4, hRun'⟩
  have hPidS0 : readPubkey s0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_pidPtr_agree hB (fun x _ => hS0Mem x)
  have ⟨d, hDGet, hDOwn, hDSz, hDMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h0 hnd0 (by decide) (fun x _ => hS0Mem x) hChk0 hPidS0
  have ⟨mOp, hMGet, hMOwn, hMSz, hMMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h1 hnd1 (by decide) (fun x _ => hS0Mem x) hChk1 hPidS0
  have ⟨pL, hLGet, hLOwn, hLSz, hLMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h2 hnd2 (by decide) (fun x _ => hS0Mem x) hChk2 hPidS0
  have ⟨pS, hSGet, hSOwn, hSSz, hSMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h4 hnd4 (by decide) (fun x _ => hS0Mem x) hChk4 hPidS0
  have hLiveD : isLiveDexAcct df.percProgId d := ⟨hDOwn, hDSz, hDMag⟩
  have hLiveMOp : isLiveMktAcct df.percProgId mOp := ⟨hMOwn, hMSz, hMMag⟩
  have hLiveL : isLivePflAcct df.percProgId pL := ⟨hLOwn, hLSz, hLMag⟩
  have hLiveS : isLivePflAcct df.percProgId pS := ⟨hSOwn, hSSz, hSMag⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqM, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqL, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqS, hRun'⟩
  have hDexMOpEq : acctMktDex mOp = (metas[0]'h0).key :=
    slot_mktDex_eq_of_requireKeyEq hB h0 h1 hnd0 hnd1 hMGet hMSz (fun x _ => hS0Mem x) hReqM
  have hDexLEq : acctPflDex pL = (metas[0]'h0).key :=
    slot_pflDex_eq_of_requireKeyEq hB h0 h2 hnd0 hnd2 hLGet hLSz (fun x _ => hS0Mem x) hReqL
  have hDexSEq : acctPflDex pS = (metas[0]'h0).key :=
    slot_pflDex_eq_of_requireKeyEq hB h0 h4 hnd0 hnd4 hSGet hSSz (fun x _ => hS0Mem x) hReqS
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, _, hRun'⟩
  have hRun' := bind_loadU8_ok hRun'
  have hRun' := bind_loadU64_ok hRun'
  have hExecCase : ∃ execPrice : UInt64,
      (do SolanaM.require (decide (execPrice ≤ MAX_PRICE)) PErr.invalidParams
          let nAccs ← numAccounts ACC_MEM_LO
          let trailCnt := if nAccs > 6 then nAccs - 6 else 0
          let trailStart ← if trailCnt > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) else pure 0
          let mktArr ← stackAlloc 8
          storeU64 mktArr 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
          storeU64 freshCtx 8 mktArr
          storeU64 freshCtx 16 1
          storeU64 freshCtx 24 trailStart
          storeU64 freshCtx 32 trailCnt
          let args ← stackAlloc 40
          storeU64 args 0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          storeU64 args 8 (s0.readU8 (ixSl.ptr + 1)).toUInt64
          storeU8 args 9 1
          storeU64 args 16 (s0.readU64 (ixSl.ptr + 2))
          storeU64 args 24 execPrice
          storeU64 args 32 freshCtx
          if (s0.readU8 (ixSl.ptr + 1) == 4) = true then
            Program.tradeNettedCore
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) args
          else
            Program.tradeCore
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) args) s0 = .ok () sPost := by
    by_cases h18 : ixSl.len ≥ 18
    · simp only [h18, ↓reduceIte] at hRun'; exact ⟨_, bind_loadU64_ok hRun'⟩
    · simp only [h18, ↓reduceIte] at hRun'
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨e, _, hP, hR⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩
      exact ⟨0, hR⟩
  rcases hExecCase with ⟨execPrice, hRun'⟩
  have ⟨_, hRun'⟩ := bind_require_ok hRun'
  rcases bind_pureM_ok (PureM.numAccounts _) hRun' with ⟨nAccs, _, hRun'⟩
  have hTrailCase : ∃ trailStart : Ptr,
      (do let mktArr ← stackAlloc 8
          storeU64 mktArr 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
          storeU64 freshCtx 8 mktArr
          storeU64 freshCtx 16 1
          storeU64 freshCtx 24 trailStart
          storeU64 freshCtx 32 (if nAccs > 6 then nAccs - 6 else 0)
          let args ← stackAlloc 40
          storeU64 args 0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          storeU64 args 8 (s0.readU8 (ixSl.ptr + 1)).toUInt64
          storeU8 args 9 1
          storeU64 args 16 (s0.readU64 (ixSl.ptr + 2))
          storeU64 args 24 execPrice
          storeU64 args 32 freshCtx
          if (s0.readU8 (ixSl.ptr + 1) == 4) = true then
            Program.tradeNettedCore
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) args
          else
            Program.tradeCore
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) args) s0 = .ok () sPost := by
    by_cases htc : ((if nAccs > 6 then nAccs - 6 else 0) > 0)
    · simp only [htc, ↓reduceIte] at hRun'; rcases bind_pureM_ok (PureM.nextCursor _) hRun' with ⟨ts, _, hR⟩; exact ⟨ts, hR⟩
    · simp only [htc, ↓reduceIte] at hRun'
      rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨_, _, hP, hR⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩
      exact ⟨0, hR⟩
  rcases hTrailCase with ⟨trailStart, hRun'⟩
  obtain ⟨args, sMid, hMidSp, hMidRoom, hMidAcc0, hMidMktPtr, hTrade⟩ :=
    handleTrade_stack_prep _ _ _ _ _ _ _ _ hS0Sp hRun'
  have hMidAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = sPre.mem x := fun x hx =>
    (hMidAcc0 x hx).trans (hS0Mem x)
  have hdV := txSlot_spanValid df.percProgId hB h0 hnd0 hDGet (sz := DexOff.size) hDSz
  have hmV := txSlot_spanValid df.percProgId hB h1 hnd1 hMGet (sz := MktOff.size) hMSz
  have hfL := txSlot_spanValid df.percProgId hB h2 hnd2 hLGet (sz := PflOff.size) hLSz
  have hfS := txSlot_spanValid df.percProgId hB h4 hnd4 hSGet (sz := PflOff.size) hSSz
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide)
  have hDisjDL := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLSz]; decide)
  have hDisjDS := txSlot_disj_data_any df.percProgId hB h0 h4 (by decide) hnd0 hnd4 (li := DexOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hSSz]; decide)
  have hDisjML := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLSz]; decide)
  have hDisjMS := txSlot_disj_data_any df.percProgId hB h1 h4 (by decide) hnd1 hnd4 (li := MktOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hSSz]; decide)
  have hDisjLS := txSlot_disj_data_any df.percProgId hB h2 h4 (by decide) hnd2 hnd4 (li := PflOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hLGet, hLSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hSGet, hSSz]; decide)
  by_cases hDex : (metas[0]'h0).key = df.dexKey
  · have hDexMOp : acctMktDex mOp = df.dexKey := hDexMOpEq.trans hDex
    have hDexL : acctPflDex pL = df.dexKey := hDexLEq.trans hDex
    have hDexS : acctPflDex pS = df.dexKey := hDexSEq.trans hDex
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hKO : ABI.accKeyOffset.toNat = 8 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    have hKP1Lo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat := by
      unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have := hI1.2.1; omega)]; have := hI1.1; omega
    have hKP1NW : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat + 32 ≤ 2 ^ 64 := by
      unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have := hI1.2.1; omega)]; have := hI1.2.1; omega
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hKP1Hi : STACK_MEM_HI.toNat ≤ (sMid.readU64 (args + 0)).toNat := by rw [hMidMktPtr]; omega
    have hKP1NW' : (sMid.readU64 (args + 0)).toNat + 32 ≤ 2 ^ 64 := by rw [hMidMktPtr]; exact hKP1NW
    have hMktK : readPubkey sMid (sMid.readU64 (args + 0)) = (metas[1]'h1).key := by
      rw [hMidMktPtr]; exact (readPubkey_eq_of_memEqRange hKP1NW fun x hx => hMidAcc x (Nat.le_trans hKP1Lo hx.1)).trans hI1.2.2.2.1
    have hDisjKPM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size (sMid.readU64 (args + 0)) 32 := by
      rw [hMidMktPtr]; dsimp only [specs]; unfold spansDisjoint; right
      have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 8 := by
        unfold AccountView.keyPtr; exact u64_add_toNat_noWrap (by have := hI1.2.1; omega)
      have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
      omega
    have hDisjKPOth : ∀ {j : Nat} (hj : j < metas.length) (hne : j ≠ 1)
        (hndj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {sz : UInt64}
        {a : ChainAcct} (hG : c.accts (metas[j]'hj).key = some a) (hS : a.data.size = sz.toNat),
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) sz (sMid.readU64 (args + 0)) 32 := fun {j} hj hne hndj {sz} {a} hG hS => by
      rw [hMidMktPtr]; dsimp only [specs]
      have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj h1 hne hndj hnd1
      have hDJD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIJ.2.1; omega)
      have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 8 := by
        unfold AccountView.keyPtr; exact u64_add_toNat_noWrap (by have := hI1.2.1; omega)
      have hFit : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size := by unfold Chain.acctOrEmpty; rw [hG, hS]; exact Nat.le_refl _
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hAO : ABI.accDataOffset.toNat = 88 := rfl
      unfold spansDisjoint; rcases hDJ with h12 | h21
      · left; omega
      · right; omega
    obtain ⟨_, _, m', hM', _, _, _, _, _, hOiL, hOiS⟩ := hAll.2.2 (metas[1]'h1).key mOp hMGet hLiveMOp hDexMOp
    rw [hMGet] at hM'; cases hM'
    have hPreOi : (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.oiLong)).toNat ≤
          (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rawBasisLong)).toNat ∧
        (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.oiShort)).toNat ≤
          (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rawBasisShort)).toNat := by
      have hMRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) = byteArrayReadU64 mOp.data off.toNat := fun off ho =>
        (readU64_eq_of_memEqRange (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1
          fun x hx => hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h1 hnd1) (hmV.inSpan_sub ho hx).1)).trans
          (serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet off (by rw [hMSz]; exact ho))
      rw [hMRd MktOff.oiLong (by decide), hMRd MktOff.rawBasisLong (by decide),
          hMRd MktOff.oiShort (by decide), hMRd MktOff.rawBasisShort (by decide)]
      exact ⟨hOiL, hOiS⟩
    have hCohL : ∀ m, SvmPflMktCoherent m (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) sMid :=
      (txSlot_pfl_sum_count_coh_pre hB h2 hnd2 hLGet hLiveL hDexL
        (fun x hx => hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h2 hnd2) hx.1))).2.2 hAllCoh
    have hCohS : ∀ m, SvmPflMktCoherent m (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)) sMid :=
      (txSlot_pfl_sum_count_coh_pre hB h4 hnd4 hSGet hLiveS hDexS
        (fun x hx => hMidAcc x (Nat.le_trans (txSlot_dataPtr_ge_accLo df.percProgId hB h4 hnd4) hx.1))).2.2 hAllCoh
    by_cases hMode4 : (s0.readU8 (ixSl.ptr + 1) == 4) = true
    · simp only [hMode4, ↓reduceIte] at hTrade
      have hDelta := tradeNettedCore_preserves_svm_side_sums (metas[1]'h1).key
        hdV hmV hfL hfS hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
        hKP1NW' hKP1Hi (hDisjKPOth h0 (by decide) hnd0 hDGet hDSz) hDisjKPM
        (hDisjKPOth h2 (by decide) hnd2 hLGet hLSz) (hDisjKPOth h4 (by decide) hnd4 hSGet hSSz)
        hMktK hPreOi hCohL hCohS hMidRoom hTrade
      exact chainAllMktsSideRawSumInv_of_tradeCoreSideDelta hB hAll hAllCoh h0 h1 h2 h4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hnd0 hnd1 hnd2 hnd4 hWrt0 hWrt1 hWrt2 hWrt4 hDGet hLiveD hMGet hLiveMOp hDexMOp rfl
        hLGet hLiveL hDexL hSGet hLiveS hDexS hMidAcc hDelta
    · simp only [hMode4, Bool.false_eq_true, ↓reduceIte] at hTrade
      have hNeed : tradeCoreStackNeed (sMid.readU8 (args + 8)) ≤ 2232 := by unfold tradeCoreStackNeed; split <;> omega
      have hDelta := tradeCore_preserves_svm_side_sums (metas[1]'h1).key
        hdV hmV hfL hfS hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
        hKP1NW' hKP1Hi (hDisjKPOth h0 (by decide) hnd0 hDGet hDSz) hDisjKPM
        (hDisjKPOth h2 (by decide) hnd2 hLGet hLSz) (hDisjKPOth h4 (by decide) hnd4 hSGet hSSz)
        hMktK hPreOi hCohL hCohS (hMidRoom.mono hNeed) hTrade
      exact chainAllMktsSideRawSumInv_of_tradeCoreSideDelta hB hAll hAllCoh h0 h1 h2 h4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hnd0 hnd1 hnd2 hnd4 hWrt0 hWrt1 hWrt2 hWrt4 hDGet hLiveD hMGet hLiveMOp hDexMOp rfl
        hLGet hLiveL hDexL hSGet hLiveS hDexS hMidAcc hDelta
  · have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hHiV : STACK_MEM_HI.toNat = 0x300000000 := by decide
    have hSpMidV : (STACK_MEM_HI - 88).toNat = 0x300000000 - 88 := by decide
    have hPostOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ TradeCoreFootprint
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)) x →
        sPost.mem x = sPre.mem x := by
      by_cases hMode4 : (s0.readU8 (ixSl.ptr + 1) == 4) = true
      · simp only [hMode4, ↓reduceIte] at hTrade
        have hSpec := kernel_tradeNettedCore_spec _ _ _ _ args sMid sPost hdV hmV hfL hfS
          hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS hMidRoom hTrade
        intro x hx hnf
        have hxSp : ¬ x.toNat < sPost.stackSp.toNat := by have ⟨_, hSpLe⟩ := hSpec.1.2; rw [hMidSp] at hSpLe; omega
        have hxHi : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
        exact (hSpec.1.1 x fun hm2 => hm2.elim (fun hlt => absurd hlt hxHi) hnf).trans (hMidAcc x hx)
      · simp only [hMode4, Bool.false_eq_true, ↓reduceIte] at hTrade
        have hSpec := kernel_tradeCore_spec _ _ _ _ args sMid sPost hdV hmV hfL hfS
          hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hMidRoom.mono (by decide)) hTrade
        intro x hx hnf
        have hxSp : ¬ x.toNat < sPost.stackSp.toNat := by have ⟨_, hSpLe⟩ := hSpec.1.2; rw [hMidSp] at hSpLe; omega
        have hxHi : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
        exact (hSpec.1.1 x fun hm2 => hm2.elim (fun hlt => absurd hlt hxHi) hnf).trans (hMidAcc x hx)
    exact wrong_dex_tradeCore_preserves hB hAll hAllCoh h0 h1 h2 h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hnd0 hnd1 hnd2 hnd4 hWrt0 hWrt1 hWrt2 hWrt4 hDGet hLiveD hMGet hLiveMOp hDexMOpEq
      hLGet hLiveL hDexLEq hSGet hLiveS hDexSEq hDex hPostOutAcc

/-- **Gap §2.3b Per-Market `Op 11` (`Program.handleTrade`) Preservation (`sideRawSumInv_preserved_by_op11_trade`)**:
    Compiled `Program.handleTrade` preserves `ChainMktSideRawSumInv df _ mktKey pflKeys` for EVERY
    live market `mktKey` on `df` AND `ChainAllPflLegCoherent df _`. -/
theorem sideRawSumInv_preserved_by_op11_trade
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey} {mktKey : Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    (∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ChainMktSideRawSumInv df c' mktKey pflKeys) ∧ ChainAllPflLegCoherent df c' := by
  have ⟨hAll', hCoh'⟩ := chainAllMktsSideRawSumInv_preserved_by_op11_trade hB hAll hAllCoh hRun
  exact ⟨fun m' hM' hLM' hDM' => hAll'.2.2 mktKey m' hM' hLM' hDM', hCoh'⟩

/-- Dispatch wrapper for `Op 11` (`IxOp.trade`) via `executeChainTxnWithCpi`. -/
theorem dispatch_trade_preserves_sideRawSumInv
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    (hIxLen : 1 ≤ ix.size) (hIxOp : byteArrayRead ix 0 = IxOp.trade) :
    let c' := executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  refine executeChainTxnWithCpi_preserves (Inv := fun ch => ChainAllMktsSideRawSumInv df ch pflKeys ∧ ChainAllPflLegCoherent df ch) ⟨hAll, hAllCoh⟩ fun sPost hDisp => ?_
  let sPre := serializeTx c metas signers ix df.percProgId
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun _ => rfl
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  unfold Program.dispatch at hDisp
  rw [bind_ok_iff] at hDisp; rcases hDisp with ⟨⟨_, _, ixSl, _⟩, _, hP0, hDisp⟩
  rw [hv0.parseIxOnly_valid] at hP0; cases hP0
  have ⟨_, hDisp⟩ := bind_require_ok hDisp
  have hOp := bind_loadU8_ok hDisp
  have hIx0 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = IxOp.trade := by
    change s0.mem _ = _; rw [u64_add_0, hS0Mem]
    have h := serializeTx_ix_readU8 c metas signers ix df.percProgId hB 0 hIxLen
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h; exact h.trans hIxOp
  rw [hIx0] at hOp
  simp only [show (IxOp.trade == IxOp.initDex) = false from by decide,
    show (IxOp.trade == IxOp.createMarket) = false from by decide,
    show (IxOp.trade == IxOp.updateOracle) = false from by decide,
    show (IxOp.trade == IxOp.initPortfolio) = false from by decide,
    show (IxOp.trade == IxOp.depositCollateral) = false from by decide,
    show (IxOp.trade == IxOp.withdrawCollateral) = false from by decide,
    show (IxOp.trade == IxOp.depositInsurance) = false from by decide,
    show (IxOp.trade == IxOp.withdrawInsurance) = false from by decide,
    show (IxOp.trade == IxOp.refreshLeg) = false from by decide,
    show (IxOp.trade == IxOp.trade) = true from rfl,
    Bool.false_eq_true, ↓reduceIte] at hOp
  exact chainAllMktsSideRawSumInv_preserved_by_op11_trade hB hAll hAllCoh hOp

/-! ### Op 23 & Telescope Helpers -/

theorem op23_loop_idx_noWrap
    (i k : UInt64) (hi : i < k) (hk : k.toNat ≤ 8) :
    (i + 1).toNat = i.toNat + 1 ∧
    (k.toNat - (i + 1).toNat) * 2232 + 2232 = (k.toNat - i.toNat) * 2232 ∧
    i.toNat * 8 < 64 ∧
    (i * 8).toNat = i.toNat * 8 ∧
    2 + i.toNat * 18 + 18 ≤ 2 + k.toNat * 18 ∧
    16 + i.toNat * 16 + 16 ≤ 16 + k.toNat * 16 ∧
    6 + i.toNat < 6 + k.toNat := by
  have h1 : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have h8 : (8 : UInt64).toNat = 8 := by decide +kernel
  have h1u : (1 : UInt64).toNat = 1 := by decide +kernel
  have h2 : (i + 1).toNat = i.toNat + 1 := by
    rw [u64_add_toNat_noWrap] <;> simp [h1u] <;> omega
  have h3 : (i * 8).toNat = i.toNat * 8 := by
    rw [UInt64.toNat_mul, h8]
    have hb : i.toNat * 8 < 2 ^ 64 := by
      have := UInt64.toNat_lt i
      omega
    rw [Nat.mod_eq_of_lt hb]
  exact ⟨h2, by omega, by omega, h3, by omega, by omega, by omega⟩

theorem op23_non_target_mkt_preserves_sideRawSumInv
    {df : DeploymentFacts} {c c' : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey}
    (hInv : ChainMktSideRawSumInv df c mktKey pflKeys)
    (hCover' : ∀ pKey p, c'.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hMktUnch : c'.accts mktKey = c.accts mktKey)
    (hLegsEq : ∀ pKey ∈ pflKeys, ∀ i < MAX_LEGS.toNat,
      legSideRawBasis df c' mktKey SIDE_LONG pKey i = legSideRawBasis df c mktKey SIDE_LONG pKey i ∧
      legSideRawBasis df c' mktKey SIDE_SHORT pKey i = legSideRawBasis df c mktKey SIDE_SHORT pKey i ∧
      legOpenBool df c' mktKey pKey i = legOpenBool df c mktKey pKey i) :
    ChainMktSideRawSumInv df c' mktKey pflKeys := by
  have hInv0 := hInv
  obtain ⟨_, _, m, hM, hLM, hDM, _⟩ := hInv0
  refine sideRawSumInv_preserved_by_frame hInv hCover'
    ⟨m, by rw [hMktUnch]; exact hM, hLM, hDM,
      fun m0 hm0 => by rw [hm0] at hM; cases hM; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩ hLegsEq

theorem op23_side_sum_three_phase_compose
    (mktK : Pubkey) (mData fLData fSData : Ptr) (s0 s1 s2 s3 : SvmState)
    (hPre : s1.readU64 (mData + MktOff.rawBasisLong) = s0.readU64 (mData + MktOff.rawBasisLong) ∧
            s1.readU64 (mData + MktOff.rawBasisShort) = s0.readU64 (mData + MktOff.rawBasisShort) ∧
            s1.readU64 (mData + MktOff.activeLegs) = s0.readU64 (mData + MktOff.activeLegs) ∧
            (∀ sd, svmPflSum mktK sd fLData s1 = svmPflSum mktK sd fLData s0) ∧
            (∀ sd, svmPflSum mktK sd fSData s1 = svmPflSum mktK sd fSData s0) ∧
            svmPflCount mktK fLData s1 = svmPflCount mktK fLData s0 ∧
            svmPflCount mktK fSData s1 = svmPflCount mktK fSData s0)
    (hMid : (s2.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fLData s1 + svmPflSum mktK SIDE_LONG fSData s1 =
              (s1.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fLData s2 + svmPflSum mktK SIDE_LONG fSData s2 ∧
            (s2.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fLData s1 + svmPflSum mktK SIDE_SHORT fSData s1 =
              (s1.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fLData s2 + svmPflSum mktK SIDE_SHORT fSData s2 ∧
            (s2.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fLData s1 + svmPflCount mktK fSData s1 =
              (s1.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fLData s2 + svmPflCount mktK fSData s2)
    (hPost : s3.readU64 (mData + MktOff.rawBasisLong) = s2.readU64 (mData + MktOff.rawBasisLong) ∧
             s3.readU64 (mData + MktOff.rawBasisShort) = s2.readU64 (mData + MktOff.rawBasisShort) ∧
             s3.readU64 (mData + MktOff.activeLegs) = s2.readU64 (mData + MktOff.activeLegs) ∧
             (∀ sd, svmPflSum mktK sd fLData s3 = svmPflSum mktK sd fLData s2) ∧
             (∀ sd, svmPflSum mktK sd fSData s3 = svmPflSum mktK sd fSData s2) ∧
             svmPflCount mktK fLData s3 = svmPflCount mktK fLData s2 ∧
             svmPflCount mktK fSData s3 = svmPflCount mktK fSData s2) :
    (s3.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fLData s0 + svmPflSum mktK SIDE_LONG fSData s0 =
      (s0.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fLData s3 + svmPflSum mktK SIDE_LONG fSData s3 ∧
    (s3.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fLData s0 + svmPflSum mktK SIDE_SHORT fSData s0 =
      (s0.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fLData s3 + svmPflSum mktK SIDE_SHORT fSData s3 ∧
    (s3.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fLData s0 + svmPflCount mktK fSData s0 =
      (s0.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fLData s3 + svmPflCount mktK fSData s3 := by
  obtain ⟨hA1, hB1, hC1, hL1, hLS1, hCL1, hCS1⟩ := hPre
  obtain ⟨hA2, hB2, hC2, hL2, hLS2, hCL2, hCS2⟩ := hPost
  obtain ⟨hM1, hM2, hM3⟩ := hMid
  have hA1n := congrArg UInt64.toNat hA1
  have hB1n := congrArg UInt64.toNat hB1
  have hC1n := congrArg UInt64.toNat hC1
  have hA2n := congrArg UInt64.toNat hA2
  have hB2n := congrArg UInt64.toNat hB2
  have hC2n := congrArg UInt64.toNat hC2
  have hL0 := hL1 SIDE_LONG
  have hLS0 := hLS1 SIDE_LONG
  have hS0 := hL1 SIDE_SHORT
  have hSS0 := hLS1 SIDE_SHORT
  have hL3 := hL2 SIDE_LONG
  have hLS3 := hLS2 SIDE_LONG
  have hS3 := hL2 SIDE_SHORT
  have hSS3 := hLS2 SIDE_SHORT
  constructor
  · omega
  · constructor
    · omega
    · omega

theorem sumChainLegs_and_count_telescope_steps {α : Type}
    (n k : Nat) (ks : List α)
    (f : Nat → α → Nat → Nat) (p : Nat → α → Nat → Bool)
    (r cnt : Nat → Nat)
    (hSumStep : ∀ t < k,
      r (t + 1) + sumChainLegs (f t) n ks = r t + sumChainLegs (f (t + 1)) n ks)
    (hCntStep : ∀ t < k,
      cnt (t + 1) + countChainLegs (p t) n ks = cnt t + countChainLegs (p (t + 1)) n ks) :
    r k + sumChainLegs (f 0) n ks = r 0 + sumChainLegs (f k) n ks ∧
    cnt k + countChainLegs (p 0) n ks = cnt 0 + countChainLegs (p k) n ks := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun t ht => hSumStep t (Nat.lt_succ_of_lt ht))
      (fun t ht => hCntStep t (Nat.lt_succ_of_lt ht))
    have h1 := hSumStep k (Nat.lt_succ_self k)
    have h2 := hCntStep k (Nat.lt_succ_self k)
    constructor
    · omega
    · omega

end Percolator.Verify.ProofC_WindDownLiveness
