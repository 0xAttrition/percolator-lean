/-
  Percolator.Verify.ProofB_MarketIsolation — Proof B: Explicit Two-Market Isolation (`mktE` vs `mktG`)
  Closes `/tmp/perc.md` §3 Proof B (lines 31 & 42–47), naming BOTH hostile `mktE` and healthy `mktG` (`mktE ≠ mktG`):
  1. `MarketTargetsOnly` / `AgaveStepTargetsOnly`: steps targeting at most `mktE` (all 15 single-market `E` ops
     incl. `Trade` & `TradeWithMatcher` batches on `mktE`).
  2. `hostile_market_E_step_preserves_good_market_G`: single-step frame preserving `mktG` (all 10 fields),
     cross-margined Bob's `mktG` leg at `slotG` (all 6 fields), and pure-`G` Alice.
  3. `hostile_E_only_trace_preserves_G_and_bob_leg`: `LeanSVM.Verify.disjoint_market_frame_lift` on `mktE`-only traces.
  4. `two_market_isolation_E_vs_G_trace`: all-sequences mixed-trace isolation.
  5. `keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace`: Proof B Step 3 / Change 4
     pure market-`G`-only keeper-hypothesis corollary (0 shortfall, 0 buffer charges & non-decreasing buffer,
     0 ADL dilution, and no bad-debt buffer-charge wind-down).
  Pure Lean 4 Core (`[propext, Classical.choice, Quot.sound]`): 0 `sorry`, 0 `axiom`, 0 warnings, 0 heartbeat bumps.
-/
import LeanSVM.Verify.ProgramTrace
import Percolator.Verify.Spec
import Percolator.Verify.Promises
import Percolator.Verify.Composition
import Percolator.Verify.KeeperTraceAlgebra
import Percolator.Verify.ChainPnlSolvent
import Percolator.Verify.PnlSolventDispatch

namespace Percolator.Verify.ProofB_MarketIsolation

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.Promises
open Percolator.Verify.Composition
open Percolator.Verify.KeeperTraceAlgebra Percolator.Verify.ChainPnlSolvent

/-! ### Section 1: Explicit `MarketTargetsOnly` Predicate & `mktG` / Bob-Leg Projections -/

/-- Portfolio step event targets at most hostile market `mktE` (never any distinct market `mktG ≠ mktE`). -/
def EventTargetsOnlyMkt (mktE : Pubkey) : BoundedStepEvent → Prop
  | .noop | .deposit _ | .withdraw _ => True
  | .refreshLeg m _ _ _ | .signedTrade m _ _ _ _ _ _ _ | .liquidation m _ _ _
  | .clearDeadLeg m _ _ _ | .claimResolved m _ _ _ _ _ => m = mktE
  | .matcherTrade _ _ legs _ => ∀ l ∈ legs, l.mktKey = mktE
  | .closedFlat => False

/-- Explicit hostile-market-only step predicate: all Core market accounts touched by `w` are at most `mktE`. -/
def MarketTargetsOnly (df : DeploymentFacts) (mktE : Pubkey)
    {c1 c2 : Chain} {signers : List Pubkey} (w : Spec.ChainStepSummary df c1 c2 signers) : Prop :=
  (∀ mKey a1, mKey ≠ mktE → c1.accts mKey = some a1 → isLiveMktAcct df.percProgId a1 → ¬ w.dirtyKeys mKey) ∧
  (∀ r ∈ w.settleRecords, r.mktKey = mktE) ∧ (∀ e ∈ w.mktEvents, e.mktKey = mktE) ∧
  (∀ u pKey, ChainActivePflOk df u pKey c1 →
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey c1 c2 signers ev ∧ EventTargetsOnlyMkt mktE ev)

/-- `PercolatorAgaveStep` targeting at most hostile market `mktE`. -/
def AgaveStepTargetsOnly (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktE : Pubkey) (c1 c2 : Chain) (signers : List Pubkey) : Prop :=
  PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers ∧
  ∃ w : PercolatorStepSummary df c1 c2 signers, MarketTargetsOnly df mktE w.core

/-- Embed any `PercolatorAgaveTrace` into `LeanSVM.Verify.RelTrace`. -/
theorem percolatorAgaveTrace_to_relTrace {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c0 cN : Chain}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN) :
    RelTrace (PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas) c0 cN := by
  induction hTr with
  | refl => exact RelTrace.nil _
  | step _ hS ih => exact RelTrace.snoc ih hS

/-- Exact 104-byte slice of leg slot `slotG` in portfolio `pKey` on chain `c`. -/
def chainLegBytes (c : Chain) (pKey : Pubkey) (slotG : Nat) : List UInt8 :=
  (List.range PflOff.legStride.toNat).map fun b => byteArrayRead (c.acctOrEmpty pKey).data (legOffNat slotG + b)

/-- Joint `mktG` + Bob `slotG` leg projection for `LeanSVM.Verify.disjoint_market_frame_lift`. -/
def goodMktAndLegProj (df : DeploymentFacts) (mktG bob bobPfl : Pubkey) (slotG : Nat) (c : Chain) :
    Option ChainAcct × List UInt8 × Prop :=
  (c.accts mktG, chainLegBytes c bobPfl slotG, ChainActivePflOk df bob bobPfl c)

/-- Bit-for-bit equality of `mktG` and all 10 accounting/state fields between `c1` and `c2`. -/
abbrev MktGFieldsEq (c1 c2 : Chain) (mktG : Pubkey) : Prop :=
  c2.accts mktG = c1.accts mktG ∧
  chainMktRealizedPool c2 mktG = chainMktRealizedPool c1 mktG ∧ chainMktInsurance c2 mktG = chainMktInsurance c1 mktG ∧
  chainMktInsFronted c2 mktG = chainMktInsFronted c1 mktG ∧ chainMktBuffer c2 mktG = chainMktBuffer c1 mktG ∧
  chainMktRewardAccrued c2 mktG = chainMktRewardAccrued c1 mktG ∧
  chainMktAdlLong c2 mktG = chainMktAdlLong c1 mktG ∧ chainMktAdlShort c2 mktG = chainMktAdlShort c1 mktG ∧
  chainMktOiLong c2 mktG = chainMktOiLong c1 mktG ∧ chainMktOiShort c2 mktG = chainMktOiShort c1 mktG ∧
  chainMktStatus c2 mktG = chainMktStatus c1 mktG

/-- Bit-for-bit equality of Bob's `mktG` leg at `slotG` (`legBytesEq` + all 6 position fields). -/
abbrev BobLegGFieldsEq (p1 p2 : ChainAcct) (slotG : Nat) : Prop :=
  legBytesEq p1 p2 slotG ∧
  acctLegLockedMm p2 slotG = acctLegLockedMm p1 slotG ∧ acctLegRawBasis p2 slotG = acctLegRawBasis p1 slotG ∧
  acctLegEntryK p2 slotG = acctLegEntryK p1 slotG ∧ acctLegPosPnl p2 slotG = acctLegPosPnl p1 slotG ∧
  acctLegSide p2 slotG = acctLegSide p1 slotG ∧ acctLegActive p2 slotG = acctLegActive p1 slotG

private theorem mktGFieldsEq_of_acctEq {c1 c2 : Chain} {mktG : Pubkey} (hEq : c2.accts mktG = c1.accts mktG) :
    MktGFieldsEq c1 c2 mktG := by
  have hOr : c2.acctOrEmpty mktG = c1.acctOrEmpty mktG := by unfold Chain.acctOrEmpty; rw [hEq]
  exact ⟨hEq, congrArg acctMktRealizedPool hOr, congrArg acctMktInsurance hOr, congrArg acctMktInsFronted hOr,
    congrArg acctMktBuffer hOr, congrArg acctMktRewardAccrued hOr, congrArg acctMktAdlLong hOr,
    congrArg acctMktAdlShort hOr, congrArg acctMktOiLong hOr, congrArg acctMktOiShort hOr, congrArg acctMktStatus hOr⟩

private theorem bobLegGFieldsEq_of_legBytesEq {p1 p2 : ChainAcct} {slotG : Nat} (h : legBytesEq p1 p2 slotG) :
    BobLegGFieldsEq p1 p2 slotG := by
  have hF := legBytesEq_preserves_fields h
  exact ⟨h, hF.2.2.2.2.2.2.2.2.2.symm, hF.2.2.2.2.1.symm, hF.2.2.2.2.2.1.symm, hF.2.2.2.2.2.2.1.symm, hF.2.1.symm, hF.1.symm⟩

theorem chainLegBytes_eq_of_legBytesEq {c1 c2 : Chain} {pKey : Pubkey} {a1 a2 : ChainAcct} {slotG : Nat}
    (h1 : c1.accts pKey = some a1) (h2 : c2.accts pKey = some a2) (hEq : legBytesEq a1 a2 slotG) :
    chainLegBytes c2 pKey slotG = chainLegBytes c1 pKey slotG := by
  unfold chainLegBytes Chain.acctOrEmpty; rw [h1, h2]
  exact List.map_congr_left fun b hb => (hEq b (List.mem_range.mp hb)).symm

theorem legBytesEq_of_chainLegBytes_eq {c1 c2 : Chain} {pKey : Pubkey} {a1 a2 : ChainAcct} {slotG : Nat}
    (h1 : c1.accts pKey = some a1) (h2 : c2.accts pKey = some a2)
    (hEq : chainLegBytes c2 pKey slotG = chainLegBytes c1 pKey slotG) : legBytesEq a1 a2 slotG := by
  intro b hb
  have hMap : ∀ {f g : Nat → UInt8} (xs : List Nat), xs.map f = xs.map g → ∀ x ∈ xs, f x = g x := by
    intro f g xs hM x hx; induction xs with
    | nil => cases hx
    | cons y ys ih => simp only [List.map_cons, List.cons.injEq] at hM; rcases List.mem_cons.mp hx with rfl | h; exact hM.1; exact ih hM.2 h
  unfold chainLegBytes Chain.acctOrEmpty at hEq; rw [h1, h2] at hEq
  exact (hMap _ hEq b (List.mem_range.mpr hb)).symm

/-! ### Section 2: Single-Step `E`-Does-Not-Touch-`G` Frame Theorem -/

/-- Any `BoundedEventValid` targeting only `mktE` preserves Bob's `mktG` leg at `slotG` bit-for-bit
    across all 10 event constructors (including `.signedTrade` and `.matcherTrade`). -/
theorem boundedEvent_mktE_preserves_bob_legG
    {df : DeploymentFacts} {mktE mktG bob pKey : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    {mE1 mG1 p1 : ChainAcct} {slotG : Nat} {ev : BoundedStepEvent}
    (hMktNe : mktE ≠ mktG) (hE1 : c1.accts mktE = some mE1) (hMidNe : acctMktMarketId mE1 ≠ acctMktMarketId mG1)
    (hP1 : c1.accts pKey = some p1) (hSlotG : slotG < MAX_LEGS.toNat) (hActG : acctLegActive p1 slotG ≠ 0)
    (hMktG : acctLegMarket p1 slotG = mktG) (hMidG : acctLegMarketId p1 slotG = acctMktMarketId mG1)
    (hVal : BoundedEventValid df bob pKey c1 c2 signers ev) (hOnly : EventTargetsOnlyMkt mktE ev) :
    ∃ p2, c2.accts pKey = some p2 ∧ isLivePflAcct df.percProgId p2 ∧
      acctPflDex p2 = df.dexKey ∧ acctPflOwner p2 = bob ∧ legBytesEq p1 p2 slotG := by
  cases ev with
  | noop => rcases hVal with ⟨a1, a2, h1, h2, _, hL2, hD2, hO2, _, _, hLegs⟩; rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hLegs slotG hSlotG⟩
  | deposit _ => rcases hVal with ⟨_, a1, a2, h1, h2, _, hL2, hD2, hO2, _, _, hLegs⟩; rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hLegs slotG hSlotG⟩
  | withdraw _ => rcases hVal with ⟨_, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, _, hLegs⟩; rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hLegs slotG hSlotG⟩
  | refreshLeg m _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, hLM, hOth, _, _, _⟩
    rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hOth slotG hSlotG fun h => hMktNe (hLM.symm.trans (h ▸ hMktG))⟩
  | signedTrade m _ _ _ _ _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, m1, hm1, _, _, _, _, _, _, _, _, _, hOthMid, _⟩
    rw [hP1] at h1; cases h1; rw [hE1] at hm1; cases hm1; exact ⟨a2, h2, hL2, hD2, hO2, hOthMid slotG hSlotG hActG (by rw [hMidG]; exact hMidNe.symm)⟩
  | matcherTrade _ _ legs _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; rcases hVal with ⟨_, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, _, _, _, _, hOthMids, _⟩
    rw [hP1] at h1; cases h1; refine ⟨a2, h2, hL2, hD2, hO2, hOthMids slotG hSlotG hActG fun l hl m1 hm1 => ?_⟩
    rw [hOnly l hl, hE1] at hm1; cases hm1; rw [hMidG]; exact hMidNe.symm
  | liquidation m _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, _, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, hLM, hOth, _⟩
    rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hOth slotG hSlotG fun h => hMktNe (hLM.symm.trans (h ▸ hMktG))⟩
  | clearDeadLeg m _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, hLM, hOth, _⟩
    rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hOth slotG hSlotG fun h => hMktNe (hLM.symm.trans (h ▸ hMktG))⟩
  | claimResolved m _ _ _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, _, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, hLM, _, _, _, hOth, _⟩
    rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hOth slotG hSlotG fun h => hMktNe (hLM.symm.trans (h ▸ hMktG))⟩
  | closedFlat => exact False.elim hOnly

/-- Any `BoundedEventValid` targeting only `mktE` cannot drain or mutate legs of non-signing pure-`G` Alice. -/
theorem boundedEvent_mktE_preserves_pureG_alice
    {df : DeploymentFacts} {mktE alice alicePfl : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    {a1 : ChainAcct} {ev : BoundedStepEvent}
    (hNoSig : alice ∉ signers) (hA1 : c1.accts alicePfl = some a1) (hNoMatcher : acctPflMatcherCtx a1 = Pubkey.zero)
    (hNoLegE : ∀ i < MAX_LEGS.toNat, acctLegActive a1 i ≠ 0 → acctLegMarket a1 i ≠ mktE)
    (hVal : BoundedEventValid df alice alicePfl c1 c2 signers ev) (hOnly : EventTargetsOnlyMkt mktE ev) :
    ∃ a2, c2.accts alicePfl = some a2 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = alice ∧ (acctPflCapital a1).toNat ≤ (acctPflCapital a2).toNat ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧ allLegsBytesEq a1 a2 := by
  cases ev with
  | noop => rcases hVal with ⟨p1, p2, h1, h2, _, hL2, hD2, hO2, hCap, hLk, hLegs⟩; rw [hA1] at h1; cases h1; exact ⟨p2, h2, hL2, hD2, hO2, by rw [hCap]; exact Nat.le_refl _, hLk, hLegs⟩
  | deposit _ => rcases hVal with ⟨_, p1, p2, h1, h2, _, hL2, hD2, hO2, hCap, hLk, hLegs⟩; rw [hA1] at h1; cases h1; exact ⟨p2, h2, hL2, hD2, hO2, by omega, hLk, hLegs⟩
  | withdraw _ | signedTrade _ _ _ _ _ _ _ _ => exact absurd hVal.1 hNoSig
  | matcherTrade _ _ _ isTaker =>
    rcases hVal with ⟨_, _, _, _, _, p1, _, h1, _, _, _, _, _, hTak, hLp, _⟩; rw [hA1] at h1; cases h1
    cases isTaker; exact absurd hNoMatcher (hLp rfl).2; exact absurd (hTak rfl) hNoSig
  | refreshLeg m s _ _ => dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨hLt, _, _, _, _, _, p1, _, h1, _, _, _, _, _, hAct, hLM, _⟩; rw [hA1] at h1; cases h1; exact absurd hLM (hNoLegE s hLt hAct)
  | liquidation m s _ _ => dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨hLt, _, _, _, _, _, _, _, p1, _, h1, _, _, _, _, _, hAct, hLM, _⟩; rw [hA1] at h1; cases h1; exact absurd hLM (hNoLegE s hLt hAct)
  | clearDeadLeg m s _ _ => dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨hLt, _, _, _, _, _, p1, _, h1, _, _, _, _, _, hAct, hLM, _⟩; rw [hA1] at h1; cases h1; exact absurd hLM (hNoLegE s hLt hAct)
  | claimResolved m s _ _ _ _ => dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨hLt, _, _, _, _, _, _, _, p1, _, h1, _, _, _, _, _, hAct, hLM, _⟩; rw [hA1] at h1; cases h1; exact absurd hLM (hNoLegE s hLt hAct)
  | closedFlat => exact False.elim hOnly

/-- **PROOF B — SINGLE-STEP TWO-MARKET ISOLATION (`hostile_market_E_step_preserves_good_market_G`)**:
    Every `mktE`-only step leaves `mktG` (all 10 fields), cross-margined Bob's `mktG` leg at `slotG`
    (all 6 fields, even when Bob also trades/settles in `mktE`), and pure-`G` Alice untouched. -/
theorem hostile_market_E_step_preserves_good_market_G
    {df : DeploymentFacts} {mktE mktG : Pubkey} {c1 c2 : Chain} {signers : List Pubkey} {mE1 mG1 : ChainAcct}
    (w : Spec.ChainStepSummary df c1 c2 signers) (hMktNe : mktE ≠ mktG) (hE1 : c1.accts mktE = some mE1)
    (hG1 : c1.accts mktG = some mG1) (hLiveG1 : isLiveMktAcct df.percProgId mG1)
    (hMidNe : acctMktMarketId mE1 ≠ acctMktMarketId mG1) (hOnly : MarketTargetsOnly df mktE w) :
    MktGFieldsEq c1 c2 mktG ∧
    (∀ (bob pKey : Pubkey) (p1 : ChainAcct) (slotG : Nat),
      c1.accts pKey = some p1 → isLivePflAcct df.percProgId p1 → acctPflDex p1 = df.dexKey → acctPflOwner p1 = bob →
      slotG < MAX_LEGS.toNat → acctLegActive p1 slotG ≠ 0 → acctLegMarket p1 slotG = mktG →
      acctLegMarketId p1 slotG = acctMktMarketId mG1 →
      ∃ p2, c2.accts pKey = some p2 ∧ isLivePflAcct df.percProgId p2 ∧ BobLegGFieldsEq p1 p2 slotG ∧
        (PflTotalLockedMmExact p1 →
          PflTotalLockedMmExact p2 ∧
          (acctLegLockedMm p2 slotG).toNat ≤ (acctPflTotalLockedMm p2).toNat ∧
          (acctPflTotalLockedMm p2).toNat ≤ acctPflTotalCap p2 ∧
          (acctLegLockedMm p2 slotG).toNat ≤ acctPflTotalCap p2)) ∧
    (∀ (alicePfl : Pubkey), ¬ w.dirtyKeys alicePfl →
      c2.accts alicePfl = c1.accts alicePfl ∧ chainPflCapital c2 alicePfl = chainPflCapital c1 alicePfl ∧
      chainPflTotalLockedMm c2 alicePfl = chainPflTotalLockedMm c1 alicePfl ∧
      allLegsBytesEq (c1.acctOrEmpty alicePfl) (c2.acctOrEmpty alicePfl)) ∧
    (∀ (alice alicePfl : Pubkey) (a1 : ChainAcct),
      alice ∉ signers → c1.accts alicePfl = some a1 → isLivePflAcct df.percProgId a1 →
      acctPflDex a1 = df.dexKey → acctPflOwner a1 = alice → acctPflMatcherCtx a1 = Pubkey.zero →
      (∀ i < MAX_LEGS.toNat, acctLegActive a1 i ≠ 0 → acctLegMarket a1 i ≠ mktE) →
      ∃ a2, c2.accts alicePfl = some a2 ∧ isLivePflAcct df.percProgId a2 ∧
        (acctPflCapital a1).toNat ≤ (acctPflCapital a2).toNat ∧
        acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧ allLegsBytesEq a1 a2) := by
  refine ⟨mktGFieldsEq_of_acctEq (w.untouchedPres mktG (hOnly.1 mktG mG1 hMktNe.symm hG1 hLiveG1)), ?_, ?_, ?_⟩
  · intro bob pKey p1 slotG hP1 hLiveP1 hDexP1 hOwnP1 hSlotG hActG hMktG hMidG
    obtain ⟨ev, hVal, hEvOnly⟩ := hOnly.2.2.2 bob pKey ⟨p1, hP1, hLiveP1, hDexP1, hOwnP1⟩
    obtain ⟨p2, hP2, hLiveP2, _, _, hLegEq⟩ :=
      boundedEvent_mktE_preserves_bob_legG hMktNe hE1 hMidNe hP1 hSlotG hActG hMktG hMidG hVal hEvOnly
    have hBob := bobLegGFieldsEq_of_legBytesEq hLegEq
    refine ⟨p2, hP2, hLiveP2, hBob, fun hEx1 => ?_⟩
    have hEx2 := w.pflTotalLockedMmPres pKey p2 hP2 hLiveP2 fun a1 ha1 _ => by
      rw [hP1] at ha1; cases ha1; exact hEx1
    have hAct2 : acctLegActive p2 slotG ≠ 0 := by rw [hBob.2.2.2.2.2.2]; exact hActG
    have ⟨hLe1, hLe2⟩ := pflTotalLockedMmExact_ge_leg hEx2 hSlotG hAct2
    exact ⟨hEx2, hLe1, Nat.le_add_left _ _, hLe2⟩
  · intro alicePfl hNotDirty
    have hAEq := w.untouchedPres alicePfl hNotDirty
    have hAOr : c2.acctOrEmpty alicePfl = c1.acctOrEmpty alicePfl := by unfold Chain.acctOrEmpty; rw [hAEq]
    exact ⟨hAEq, congrArg acctPflCapital hAOr, congrArg acctPflTotalLockedMm hAOr, by rw [hAOr]; exact allLegsBytesEq_refl _⟩
  · intro alice alicePfl a1 hNoSig hA1 hLiveA1 hDexA1 hOwnA1 hMc0 hNoLegE
    obtain ⟨ev, hVal, hEvOnly⟩ := hOnly.2.2.2 alice alicePfl ⟨a1, hA1, hLiveA1, hDexA1, hOwnA1⟩
    obtain ⟨a2, hA2, hLiveA2, _, _, hCapLe, hLkEq, hLegsEq⟩ :=
      boundedEvent_mktE_preserves_pureG_alice hNoSig hA1 hMc0 hNoLegE hVal hEvOnly
    exact ⟨a2, hA2, hLiveA2, hCapLe, hLkEq, hLegsEq⟩

/-! ### Section 3: `disjoint_market_frame_lift` on `mktE`-Only Traces -/

/-- Across ANY sequence of `mktE`-only steps, `mktG` and Bob's `mktG` leg at `slotG` remain
    100% bit-for-bit identical to `c0` (via `LeanSVM.Verify.disjoint_market_frame_lift`). -/
theorem hostile_E_only_trace_preserves_G_and_bob_leg
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {mktE mktG bob bobPfl : Pubkey} {mE0 mG0 p0 : ChainAcct} {slotG : Nat} {c0 cN : Chain}
    (hMktNe : mktE ≠ mktG) (hG0 : c0.accts mktG = some mG0) (hLiveG0 : isLiveMktAcct df.percProgId mG0)
    (hMidNe : acctMktMarketId mE0 ≠ acctMktMarketId mG0) (hP0 : c0.accts bobPfl = some p0)
    (hLiveP0 : isLivePflAcct df.percProgId p0) (hDexP0 : acctPflDex p0 = df.dexKey) (hOwnP0 : acctPflOwner p0 = bob)
    (hSlotG : slotG < MAX_LEGS.toNat) (hActG : acctLegActive p0 slotG ≠ 0)
    (hMktG : acctLegMarket p0 slotG = mktG) (hMidG : acctLegMarketId p0 slotG = acctMktMarketId mG0)
    (hTr : RelTrace (fun c1 c2 signers =>
      AgaveStepTargetsOnly df tcb allowedSigners allowedInboundPdas mktE c1 c2 signers ∧
      ∃ mE1, c1.accts mktE = some mE1 ∧ isLiveMktAcct df.percProgId mE1 ∧
        acctMktMarketId mE1 = acctMktMarketId mE0) c0 cN) :
    MktGFieldsEq c0 cN mktG ∧
    ∃ pN, cN.accts bobPfl = some pN ∧ isLivePflAcct df.percProgId pN ∧ BobLegGFieldsEq p0 pN slotG := by
  let proj := goodMktAndLegProj df mktG bob bobPfl slotG
  have hInvN : proj cN = proj c0 :=
    disjoint_market_frame_lift (CStep := _) (projG := proj) (GStep := fun g1 g2 => g1 = proj c0 → g2 = proj c0)
      (InvG := fun g => g = proj c0)
      (hFrame := fun c1 c2 _ ⟨⟨_, w, hOnly⟩, mE1, hE1, _, hMidE1⟩ => by
        by_cases hEq1 : proj c1 = proj c0
        · left
          have hG1 : c1.accts mktG = some mG0 := (congrArg Prod.fst hEq1).trans hG0
          rcases (congrArg (fun x => x.2.2) hEq1).mpr ⟨p0, hP0, hLiveP0, hDexP0, hOwnP0⟩ with ⟨p1, hP1, hLiveP1, hDexP1, hOwnP1⟩
          have hF01 := legBytesEq_preserves_fields (legBytesEq_of_chainLegBytes_eq hP0 hP1 (congrArg (fun x => x.2.1) hEq1))
          have hGEq2 := (hostile_market_E_step_preserves_good_market_G w.core hMktNe hE1 hG1 hLiveG0 (hMidE1.symm ▸ hMidNe) hOnly).1.1
          obtain ⟨ev, hVal, hEvOnly⟩ := hOnly.2.2.2 bob bobPfl ⟨p1, hP1, hLiveP1, hDexP1, hOwnP1⟩
          obtain ⟨p2, hP2, hLiveP2, hDexP2, hOwnP2, hLeg12⟩ :=
            boundedEvent_mktE_preserves_bob_legG hMktNe hE1 (hMidE1.symm ▸ hMidNe) hP1
              hSlotG (hF01.1 ▸ hActG) (hF01.2.2.2.1 ▸ hMktG) (hF01.2.2.1 ▸ hMidG) hVal hEvOnly
          exact Prod.ext hGEq2 (Prod.ext (chainLegBytes_eq_of_legBytesEq hP1 hP2 hLeg12)
            (propext ⟨fun _ => ⟨p1, hP1, hLiveP1, hDexP1, hOwnP1⟩, fun _ => ⟨p2, hP2, hLiveP2, hDexP2, hOwnP2⟩⟩))
        · exact Or.inr fun h => absurd h hEq1)
      (hGPres := fun _ _ hStep hInit => hStep hInit) hTr rfl
  rcases (congrArg (fun x => x.2.2) hInvN).mpr ⟨p0, hP0, hLiveP0, hDexP0, hOwnP0⟩ with ⟨pN, hPN, hLivePN, _, _⟩
  exact ⟨mktGFieldsEq_of_acctEq (congrArg Prod.fst hInvN), pN, hPN, hLivePN,
    bobLegGFieldsEq_of_legBytesEq (legBytesEq_of_chainLegBytes_eq hP0 hPN (congrArg (fun x => x.2.1) hInvN))⟩

/-- Companion to `hostile_E_only_trace_preserves_G_and_bob_leg` adding the Issue #41 sibling-leg
    backing floor on Bob's portfolio `pN` over any `mktE`-only `PercolatorAgaveTrace` prefix starting
    from `ChainGlobalInv df c0`. -/
theorem hostile_E_only_trace_preserves_G_bob_leg_and_backing_floor
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb) (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {mktE mktG bob bobPfl : Pubkey} {mE0 mG0 p0 : ChainAcct} {slotG : Nat} {c0 cN : Chain}
    (hInv0 : ChainGlobalInv df c0)
    (hMktNe : mktE ≠ mktG) (hG0 : c0.accts mktG = some mG0) (hLiveG0 : isLiveMktAcct df.percProgId mG0)
    (hMidNe : acctMktMarketId mE0 ≠ acctMktMarketId mG0) (hP0 : c0.accts bobPfl = some p0)
    (hLiveP0 : isLivePflAcct df.percProgId p0) (hDexP0 : acctPflDex p0 = df.dexKey) (hOwnP0 : acctPflOwner p0 = bob)
    (hSlotG : slotG < MAX_LEGS.toNat) (hActG : acctLegActive p0 slotG ≠ 0)
    (hMktG : acctLegMarket p0 slotG = mktG) (hMidG : acctLegMarketId p0 slotG = acctMktMarketId mG0)
    (hTr : RelTrace (fun c1 c2 signers =>
      AgaveStepTargetsOnly df tcb allowedSigners allowedInboundPdas mktE c1 c2 signers ∧
      ∃ mE1, c1.accts mktE = some mE1 ∧ isLiveMktAcct df.percProgId mE1 ∧
        acctMktMarketId mE1 = acctMktMarketId mE0) c0 cN) :
    MktGFieldsEq c0 cN mktG ∧
    ∃ pN, cN.accts bobPfl = some pN ∧ isLivePflAcct df.percProgId pN ∧ BobLegGFieldsEq p0 pN slotG ∧
      PflTotalLockedMmExact pN ∧
      (acctLegLockedMm pN slotG).toNat ≤ (acctPflTotalLockedMm pN).toNat ∧
      (acctPflTotalLockedMm pN).toNat ≤ acctPflTotalCap pN ∧
      (acctLegLockedMm pN slotG).toNat ≤ acctPflTotalCap pN := by
  have hAg : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN := by
    clear hInv0
    induction hTr with
    | nil => exact ProgramAgaveTrace.refl _
    | snoc _ hS ih => exact ProgramAgaveTrace.step ih hS.1.1
  have hInvN := hAg.preserves_globalInv hDisp hAvoid hInv0
  obtain ⟨hMktEq, pN, hPN, hLivePN, hBob⟩ :=
    hostile_E_only_trace_preserves_G_and_bob_leg hMktNe hG0 hLiveG0 hMidNe hP0 hLiveP0 hDexP0 hOwnP0 hSlotG hActG hMktG hMidG hTr
  have hExN := hInvN.pflTotalLockedMmExact hPN hLivePN
  have hActN : acctLegActive pN slotG ≠ 0 := by rw [hBob.2.2.2.2.2.2]; exact hActG
  have ⟨hLe1, hLe2⟩ := pflTotalLockedMmExact_ge_leg hExN hSlotG hActN
  exact ⟨hMktEq, pN, hPN, hLivePN, hBob, hExN, hLe1, Nat.le_add_left _ _, hLe2⟩

/-! ### Section 4: All-Sequences Two-Market Isolation (`E` vs `G`) & Mainnet / W4 Frozen Lifts -/

/-- Shared conclusion bundle for explicit two-market `mktE` vs `mktG` trace isolation (`mktE ≠ mktG`). -/
abbrev TwoMarketIsolationBundle (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktE mktG : Pubkey) (c0 cN : Chain) (aG0 aGN : ChainAcct) : Prop :=
  (ChainDexConserved df cN ∧ ChainMktAdlProRataInv df.percProgId aGN ∧ ChainMktMaxFrontValid df.percProgId aGN ∧
   (acctMktRealizedPool aGN = 0 ∨ acctMktInsFronted aGN = 0) ∧
   ((acctMktStatus aGN = STATUS_ACTIVE ∨ acctMktStatus aGN = STATUS_WINDDOWN) →
     acctMktInsFronted aGN + acctMktCumRepaid aGN = acctMktCumFronted aGN)) ∧
  (∀ (c1 c2 : Chain) (signers : List Pubkey) (w : Spec.ChainStepSummary df c1 c2 signers) (mE1 mG1 : ChainAcct),
    c1.accts mktE = some mE1 → c1.accts mktG = some mG1 → isLiveMktAcct df.percProgId mG1 →
    acctMktMarketId mE1 ≠ acctMktMarketId mG1 → MarketTargetsOnly df mktE w →
    MktGFieldsEq c1 c2 mktG ∧
    (∀ (bob pKey : Pubkey) (p1 : ChainAcct) (slotG : Nat),
      c1.accts pKey = some p1 → isLivePflAcct df.percProgId p1 → acctPflDex p1 = df.dexKey → acctPflOwner p1 = bob →
      slotG < MAX_LEGS.toNat → acctLegActive p1 slotG ≠ 0 → acctLegMarket p1 slotG = mktG →
      acctLegMarketId p1 slotG = acctMktMarketId mG1 →
      ∃ p2, c2.accts pKey = some p2 ∧ isLivePflAcct df.percProgId p2 ∧ BobLegGFieldsEq p1 p2 slotG ∧
        (PflTotalLockedMmExact p1 →
          PflTotalLockedMmExact p2 ∧
          (acctLegLockedMm p2 slotG).toNat ≤ (acctPflTotalLockedMm p2).toNat ∧
          (acctPflTotalLockedMm p2).toNat ≤ acctPflTotalCap p2 ∧
          (acctLegLockedMm p2 slotG).toNat ≤ acctPflTotalCap p2)) ∧
    (∀ (alicePfl : Pubkey), ¬ w.dirtyKeys alicePfl → c2.accts alicePfl = c1.accts alicePfl)) ∧
  (∃ L : MktTraceLedger df mktG c0 cN,
    (∀ r ∈ L.settleRecords, r.mktKey = mktG ∧ r.mktKey ≠ mktE) ∧
    listSum (L.events.map (·.bufCharge)) ≤ listSum (L.events.map (·.shortfall)) ∧
    listSum (L.events.map (·.shortfall)) ≤ listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm)) ∧
    ((∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm) →
      listSum (L.events.map (·.shortfall)) = 0 ∧ (∀ e ∈ L.events, e.shortfall = 0 ∧ e.bufCharge = 0 ∧ e.adlTriggered = false) ∧
      (acctMktAdlLong aG0).toNat ≤ (acctMktAdlLong aGN).toNat ∧ (acctMktAdlShort aG0).toNat ≤ (acctMktAdlShort aGN).toNat ∧
      (acctMktAdlLong aG0 = ADL_ONE ∧ acctMktAdlShort aG0 = ADL_ONE →
        acctMktOiLong aGN = acctMktRawBasisLong aGN ∧ acctMktOiShort aGN = acctMktRawBasisShort aGN ∧
        acctMktAdlLong aGN = ADL_ONE ∧ acctMktAdlShort aGN = ADL_ONE))) ∧
  (∃ steps : List BufferStepEntry,
    TraceLedger (BufferLawStep df) c0 cN steps ∧
    (∀ e ∈ steps, ∀ a1 a2, e.cBefore.accts mktG = some a1 → e.cAfter.accts mktG = some a2 →
      MktBufferStepLaw df.percProgId e.signers e.settleRecords mktG a1 a2) ∧
    acctMktBufferAuth aGN = acctMktBufferAuth aG0 ∧
    (UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktBufferAuth aG0) →
     (MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN ∨ acctMktBufferAuth aG0 ≠ Pubkey.zero) →
     (∀ e ∈ steps, ∀ r ∈ e.settleRecords, r.mktKey = mktG → r.shortfall = 0) →
     (acctMktBuffer aG0).toNat ≤ (acctMktBuffer aGN).toNat)) ∧
  (UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktInsuranceAuth aG0) →
    acctMktMaxFrontBps aGN = acctMktMaxFrontBps aG0 ∧ acctMktInsuranceAuth aGN = acctMktInsuranceAuth aG0 ∧
    (acctMktMaxFrontBps aG0 = 0 → acctMktInsuranceAuth aG0 ≠ Pubkey.zero → (acctMktInsurance aG0).toNat ≤ (acctMktInsurance aGN).toNat) ∧
    (MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN →
      (acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat ≤ (acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat ∧
      (((acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat) * (BPS_DEN.toNat - (acctMktMaxFrontBps aG0).toNat) ≤
        (acctMktInsurance aG0).toNat * BPS_DEN.toNat →
       ((acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat) * (BPS_DEN.toNat - (acctMktMaxFrontBps aG0).toNat) ≤
        (acctMktInsurance aGN).toNat * BPS_DEN.toNat))) ∧
  (∀ (alice alicePfl : Pubkey) (a0 : ChainAcct),
    UserNeverSigns tcb allowedSigners allowedInboundPdas alice → c0.accts alicePfl = some a0 →
    isLivePflAcct df.percProgId a0 → acctPflDex a0 = df.dexKey → acctPflOwner a0 = alice →
    acctPflMatcherCtx a0 = Pubkey.zero → (∀ i < MAX_LEGS.toNat, acctLegActive a0 i = 0) →
    ∃ aN, cN.accts alicePfl = some aN ∧ isLivePflAcct df.percProgId aN ∧ acctPflOwner aN = alice ∧
      acctPflDex aN = df.dexKey ∧ acctPflMatcherCtx aN = Pubkey.zero ∧
      (acctPflCapital a0).toNat ≤ (acctPflCapital aN).toNat ∧ (∀ i < MAX_LEGS.toNat, acctLegActive aN i = 0)) ∧
  (∀ (pKey : Pubkey) (p : ChainAcct) (slotG : Nat),
    cN.accts pKey = some p → isLivePflAcct df.percProgId p →
    slotG < MAX_LEGS.toNat → acctLegActive p slotG ≠ 0 → acctLegMarket p slotG = mktG →
    PflTotalLockedMmExact p ∧
    (acctLegLockedMm p slotG).toNat ≤ (acctPflTotalLockedMm p).toNat ∧
    (acctPflTotalLockedMm p).toNat ≤ acctPflTotalCap p ∧
    (acctLegLockedMm p slotG).toNat ≤ acctPflTotalCap p)

/-- **PROOF B HEADLINE — ALL-SEQUENCES TWO-MARKET ISOLATION (`two_market_isolation_E_vs_G_trace`)**:
    On ANY mixed `PercolatorAgaveTrace c0 cN`, explicitly naming BOTH `mktE` and `mktG` (`mktE ≠ mktG`). -/
theorem two_market_isolation_E_vs_G_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb) (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mktE mktG : Pubkey} {aG0 aGN : ChainAcct} (hMktNe : mktE ≠ mktG)
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN) (hInv0 : ChainGlobalInv df c0)
    (hG0 : c0.accts mktG = some aG0) (hLiveG0 : isLiveMktAcct df.percProgId aG0) (hDexG0 : acctMktDex aG0 = df.dexKey)
    (hGN : cN.accts mktG = some aGN) (hLiveGN : isLiveMktAcct df.percProgId aGN) :
    TwoMarketIsolationBundle df tcb allowedSigners allowedInboundPdas mktE mktG c0 cN aG0 aGN := by
  let MktGInv : Option ChainAcct → Prop := fun opt => ∀ a, opt = some a →
    ChainMktAdlProRataInv df.percProgId a ∧ ChainMktMaxFrontValid df.percProgId a ∧
    ChainMktPotMutex df.percProgId a ∧ ChainMktFrontCounterInv df.percProgId a
  have hMktGInvN : MktGInv (cN.accts mktG) :=
    disjoint_market_frame_lift (CStep := PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas)
      (projG := fun (c : Chain) => c.accts mktG) (GStep := fun g1 g2 => MktGInv g1 → MktGInv g2) (InvG := MktGInv)
      (hFrame := fun c1 c2 _ hS => by
        rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
        by_cases hUnch : c2.accts mktG = c1.accts mktG
        · exact Or.inl hUnch
        · right; intro hInv1 a2 h2; cases h1 : c1.accts mktG with
          | none => have hNL := w.noNoneToLiveMkt mktG a2 h1 h2; exact ⟨fun h => absurd h hNL, fun h => absurd h hNL, fun h => absurd h hNL, fun h => absurd h hNL⟩
          | some a1 => have ⟨h1a, h1b, h1c, h1d⟩ := hInv1 a1 h1; exact ⟨w.core.mktAdlProRataPres mktG a1 a2 h1 h2 h1a, w.core.mktMaxFrontPres mktG a1 a2 h1 h2 h1b, w.core.mktPotMutexPres mktG a1 a2 h1 h2 h1c, w.core.mktFrontCounterPres mktG a1 a2 h1 h2 h1d⟩)
      (hGPres := fun _ _ h h1 => h h1) (percolatorAgaveTrace_to_relTrace hTr) (fun a h => hInv0.2.1 mktG a h)
  have hInvN := hTr.preserves_globalInv hDisp hAvoid hInv0
  have ⟨hAdlGN, hMaxGN, hPotGN, hFcGN⟩ := hMktGInvN aGN hGN
  have ⟨hConsN, hIdleAlice⟩ := deposit_credited_and_vault_solvent hDisp hAvoid hTr hInv0
  obtain ⟨L, hFwLe, hZeroCont, _⟩ := cross_market_rug_isolation hDisp hAvoid hTr hInv0 hG0 hLiveG0 hDexG0 hGN hLiveGN
  obtain ⟨⟨steps, hBufLed, hBufAll, hBufTrace⟩, _⟩ := buffer_law_only_auth_or_own_market_shortfall hDisp hAvoid hTr
  have ⟨hBufAuthEq, hBufMono⟩ := hBufTrace mktG aG0 aGN hG0 hLiveG0 hGN hLiveGN
  refine ⟨⟨hConsN, hAdlGN, hMaxGN, hPotGN hLiveGN, hFcGN hLiveGN⟩, ?_, ?_, ?_, ?_, hIdleAlice, ?_⟩
  · intro c1 c2 _ w mE1 mG1 hE1 hG1 hLiveG1 hMidNe hOnly
    have hS := hostile_market_E_step_preserves_good_market_G w hMktNe hE1 hG1 hLiveG1 hMidNe hOnly
    exact ⟨hS.1, fun bob pKey p1 slotG hP1 hLP1 hDP1 hOP1 hSG hAG hMG hMidG =>
      hS.2.1 bob pKey p1 slotG hP1 hLP1 hDP1 hOP1 hSG hAG hMG hMidG,
      fun alicePfl hND => (hS.2.2.1 alicePfl hND).1⟩
  · refine ⟨L, fun r hr => ?_, L.bufChargeLe, hFwLe, hZeroCont⟩
    have hMktEq : r.mktKey = mktG := (L.recordsOk r hr).1
    exact ⟨hMktEq, fun hEqE => hMktNe (hEqE.symm.trans hMktEq)⟩
  · exact ⟨steps, hBufLed, fun e he a1 a2 h1 h2 => (hBufAll e he).2.1 mktG a1 a2 h1 h2, hBufAuthEq, hBufMono⟩
  · intro hNoInsSig
    have hLp := (lp_no_dilution_or_self_trade_drain hDisp hAvoid hTr hInv0 hNoInsSig hG0 hLiveG0 hGN hLiveGN).1
    exact ⟨hLp.1, hLp.2.1, hLp.2.2.2.1, hLp.2.2.2.2.1⟩
  · intro pKey p slotG hP hLP hSG hAG _
    have hEx := hInvN.pflTotalLockedMmExact hP hLP
    have ⟨hLe1, hLe2⟩ := pflTotalLockedMmExact_ge_leg hEx hSG hAG
    exact ⟨hEx, hLe1, Nat.le_add_left _ _, hLe2⟩

/-! ### Section 5: Proof B Step 3 — Keeper-Hypothesis Corollary (Change 4) -/

private theorem mktNeverResolvedOnTrace_prefix_pb
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {mKey : Pubkey} {c0 c1 c2 : Chain} {signers : List Pubkey}
    (hNoRes : MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mKey c0 c2)
    (hS : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers) :
    MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mKey c0 c1 :=
  fun cMid aMid h0M hM1 hGet hLive =>
    hNoRes cMid aMid h0M (ProgramAgaveTrace.step hM1 hS) hGet hLive

private theorem adlOne_implies_oi_eq_rawBasis_pb {progId : Pubkey} {a : ChainAcct}
    (hLive : isLiveMktAcct progId a) (hAdl : ChainMktAdlProRataInv progId a) :
    (acctMktAdlLong a = ADL_ONE → acctMktOiLong a = acctMktRawBasisLong a) ∧
    (acctMktAdlShort a = ADL_ONE → acctMktOiShort a = acctMktRawBasisShort a) := by
  have ⟨hLeL, hLeS, _, _, hMulL, hMulS, _⟩ := hAdl hLive
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  refine ⟨fun hL => UInt64.toNat_inj.mp ?_, fun hS => UInt64.toNat_inj.mp ?_⟩
  · rw [hL] at hMulL
    have hGeL : (acctMktRawBasisLong a).toNat ≤ (acctMktOiLong a).toNat :=
      Nat.le_of_mul_le_mul_left hMulL hOnePos
    omega
  · rw [hS] at hMulS
    have hGeS : (acctMktRawBasisShort a).toNat ≤ (acctMktOiShort a).toNat :=
      Nat.le_of_mul_le_mul_left hMulS hOnePos
    omega

private theorem foldl_shortfall_eq_listSum_pb (rs : List SettleRecord) (acc : Nat) :
    rs.foldl (fun a r => a + r.shortfall) acc = acc + listSum (rs.map (·.shortfall)) := by
  induction rs generalizing acc with
  | nil => simp [listSum]
  | cons r rest ih =>
    simp only [List.foldl_cons, List.map_cons, listSum, ih]
    omega

/-- Single-pass trace fold synchronizing a market-`mktG` `MktTraceLedger` with the trace's
    `BufferLawStep` ledger from the exact same `PercolatorStepSummary` witness at every step. -/
private theorem fold_mktG_joint_ledger_or_closed
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mktG : Pubkey} {aG0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hG0 : c0.accts mktG = some aG0) (hLiveG0 : isLiveMktAcct df.percProgId aG0)
    (hDexG0 : acctMktDex aG0 = df.dexKey) :
    (∃ aGN, cN.accts mktG = some aGN ∧ isLiveMktAcct df.percProgId aGN ∧ acctMktDex aGN = df.dexKey ∧
      acctMktBufferAuth aGN = acctMktBufferAuth aG0 ∧
      ∃ (L : MktTraceLedger df mktG c0 cN) (steps : List BufferStepEntry),
        TraceLedger (BufferLawStep df) c0 cN steps ∧
        (∀ s ∈ steps,
          (∀ r ∈ s.settleRecords, r.valid ∧ r.linkedToChain df.percProgId s.cBefore) ∧
          (∀ mKey a1 a2, s.cBefore.accts mKey = some a1 → s.cAfter.accts mKey = some a2 →
            MktBufferStepLaw df.percProgId s.signers s.settleRecords mKey a1 a2)) ∧
        (∀ s ∈ steps, ∀ r ∈ s.settleRecords, r.mktKey = mktG → r ∈ L.settleRecords) ∧
        (UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktBufferAuth aG0) →
          (MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN ∨
           acctMktBufferAuth aG0 ≠ Pubkey.zero) →
          (∀ r ∈ L.settleRecords, r.shortfall = 0) →
          (acctMktBuffer aG0).toNat ≤ (acctMktBuffer aGN).toNat)) ∨
    (∃ aGN, cN.accts mktG = some aGN ∧ isClosedAcct df.percProgId aGN) := by
  induction hTr with
  | refl =>
    left
    refine ⟨aG0, hG0, hLiveG0, hDexG0, rfl,
      { linkedRecords := []
        events := []
        stepEvents := []
        stepEventsMap := rfl
        linkedOk := fun _ h => by cases h
        eventsOk := fun _ h => by cases h
        stepEventsLaw := fun _ h => by cases h
        shortfallLe := Nat.le_refl 0
        bufChargeLe := Nat.le_refl 0
        valueIdentity := fun a0' aN' h1 h2 => by
          rw [hG0] at h1 h2; cases h1; cases h2; simp [listSum]
        composedValid := fun a0' aN' h1 h2 => by
          rw [hG0] at h1 h2; cases h1; cases h2
          exact MktValueEvent.zero_valid mktG aG0 },
      [], TraceLedger.nil c0, (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ _ _ => Nat.le_refl _⟩
  | @step c1 c2 signers hTr1 hS ih =>
    have hInv1 := PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hTr1 hInv0
    rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
    rcases ih with ⟨a1, h1, hLive1, hDex1, hAuth1, L1, steps1, hLed1, hAll1, hSync1, hBuf1⟩ | ⟨a1, h1, hCl1⟩
    · obtain ⟨a2, h2, hLive2 | hCl2⟩ := w.liveMktStayOrClose mktG a1 h1 hLive1
      · left
        have hFrz12 := w.core.mktBirthFrozen mktG a1 a2 h1 h2 hLive1 hLive2
        have hDex2 : acctMktDex a2 = df.dexKey :=
          (mktBirthFrozen_preserves_fields hFrz12).2.2.1.trans hDex1
        have hLaw12 := w.core.mktBufferStep mktG a1 a2 h1 h2
        have hAuth2 : acctMktBufferAuth a2 = acctMktBufferAuth aG0 :=
          (hLaw12 hLive1 hLive2).1.trans hAuth1
        have ⟨hAdl1, hMaxFr1, _, _⟩ := hInv1.2.1 mktG a1 h1
        obtain ⟨e, heSrc, heMkt, heValid, heWd, heSf⟩ :=
          w.core.mktValueConserved mktG a1 a2 h1 h2 hLive1 hLive2 hDex1 hAdl1 hMaxFr1
        let stepRecs := w.core.settleRecords.filter (fun r => r.mktKey == mktG)
        let stepPairs := stepRecs.map (fun r => (c1, r))
        have hStepPairsMap : stepPairs.map Prod.snd = stepRecs := by
          simp [stepPairs, List.map_map, Function.comp_def]
        have hStepPairsOk : ∀ p ∈ stepPairs, p.2.mktKey = mktG ∧ p.2.valid ∧ p.2.linkedToChain df.percProgId p.1 := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
          rw [List.mem_filter] at hr
          have ⟨hV, hL⟩ := w.core.settleRecordsValid r hr.1
          exact ⟨beq_iff_eq.mp hr.2, hV, hL⟩
        have heShortLe : e.shortfall ≤ listSum (stepRecs.map (·.shortfall)) := by
          rcases heSrc with heIn | heZero
          · have hFold := w.core.mktShortfallFromSettle e heIn
            rw [heMkt] at hFold
            rw [foldl_shortfall_eq_listSum_pb stepRecs 0, Nat.zero_add] at hFold
            exact hFold
          · rw [heZero]; exact Nat.zero_le _
        have hVal1 := L1.valueIdentity aG0 a1 hG0 h1
        have hVal12 := heValid.2.2.1
        let L2 : MktTraceLedger df mktG c0 c2 := {
          linkedRecords := L1.linkedRecords ++ stepPairs
          events := L1.events ++ [e]
          stepEvents := L1.stepEvents ++ [(c1, c2, e)]
          stepEventsMap := by simp [L1.stepEventsMap]
          linkedOk := fun p hp => by
            rcases List.mem_append.mp hp with hL | hR
            · exact L1.linkedOk p hL
            · exact hStepPairsOk p hR
          eventsOk := fun ev hev => by
            rcases List.mem_append.mp hev with hL | hR
            · exact L1.eventsOk ev hL
            · have hEq : ev = e := List.mem_singleton.mp hR
              subst hEq; exact ⟨heMkt, heValid.1⟩
          stepEventsLaw := fun x hx a1' a2' ha1 ha2 hL1 hL2 => by
            rcases List.mem_append.mp hx with hL | hR
            · exact L1.stepEventsLaw x hL a1' a2' ha1 ha2 hL1 hL2
            · have hEq := List.mem_singleton.mp hR; subst hEq
              rw [h1] at ha1; cases ha1; rw [h2] at ha2; cases ha2
              exact ⟨heMkt, heWd, heSf⟩
          shortfallLe := by
            simp only [List.map_append, hStepPairsMap, listSum_append, List.map_cons, List.map_nil, listSum, Nat.add_zero]
            exact Nat.add_le_add L1.shortfallLe heShortLe
          bufChargeLe := by
            simp only [List.map_append, listSum_append, List.map_cons, List.map_nil, listSum, Nat.add_zero]
            exact Nat.add_le_add L1.bufChargeLe heValid.2.1
          valueIdentity := fun a0' a2' h0' h2' => by
            rw [hG0] at h0'; cases h0'; rw [h2] at h2'; cases h2'
            simp only [List.map_append, List.map_cons, List.map_nil, listSum_append, listSum, Nat.add_zero]
            omega
          composedValid := fun a0' a2' h0' h2' => by
            rw [hG0] at h0'; cases h0'; rw [h2] at h2'; cases h2'
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact MktValueEvent.compose_valid (L1.composedValid aG0 a1 hG0 h1) heValid
        }
        have hL2Recs : L2.settleRecords = L1.settleRecords ++ stepRecs := by
          unfold MktTraceLedger.settleRecords
          change (L1.linkedRecords ++ stepPairs).map Prod.snd = L1.linkedRecords.map Prod.snd ++ stepRecs
          rw [List.map_append, hStepPairsMap]
        let eNew : BufferStepEntry := ⟨c1, c2, signers, w.core.settleRecords⟩
        refine ⟨a2, h2, hLive2, hDex2, hAuth2, L2, steps1 ++ [eNew],
          TraceLedger.snoc hLed1 ⟨rfl, rfl, w.core.settleRecordsValid, w.core.mktBufferStep⟩,
          fun s hs => ?_, fun s hs r hr hMkt => ?_, fun hNoSig0 hGuard0 hNoSf2 => ?_⟩
        · rcases List.mem_append.mp hs with hL | hR
          · exact hAll1 s hL
          · have hEq := List.mem_singleton.mp hR; subst hEq
            exact ⟨w.core.settleRecordsValid, w.core.mktBufferStep⟩
        · rw [hL2Recs]
          rcases List.mem_append.mp hs with hL | hR
          · exact List.mem_append_left stepRecs (hSync1 s hL r hr hMkt)
          · have hEq := List.mem_singleton.mp hR; subst hEq
            exact List.mem_append_right L1.settleRecords (List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hMkt⟩)
        · have hGuard1 : MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mktG c0 c1 ∨
              acctMktBufferAuth aG0 ≠ Pubkey.zero :=
            hGuard0.elim (fun hNR => Or.inl (mktNeverResolvedOnTrace_prefix_pb hNR hS)) Or.inr
          have hNoSf1 : ∀ r ∈ L1.settleRecords, r.shortfall = 0 := fun r hr =>
            hNoSf2 r (hL2Recs ▸ List.mem_append_left stepRecs hr)
          have hBuf01 := hBuf1 hNoSig0 hGuard1 hNoSf1
          have hGuard12 : acctMktStatus a2 ≠ STATUS_RESOLVED ∨ acctMktBufferAuth a1 ≠ Pubkey.zero := by
            rcases hGuard0 with hNR | hNZ
            · exact Or.inl (hNR c2 a2 (ProgramAgaveTrace.step hTr1 hS) (ProgramAgaveTrace.refl c2) h2 hLive2)
            · exact Or.inr (by rw [hAuth1]; exact hNZ)
          have hBuf12 := mktBufferStepLaw_nondec_of_no_auth_no_sf hLaw12 hLive1 hLive2
            (by rw [hAuth1]; exact hS.signer_not_mem hNoSig0) hGuard12
            (fun r hr hMkt => hNoSf2 r (hL2Recs ▸ List.mem_append_right L1.settleRecords
              (List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hMkt⟩)))
          exact Nat.le_trans hBuf01 hBuf12
      · exact Or.inr ⟨a2, h2, hCl2⟩
    · exact Or.inr (w.core.closedAbsorbing mktG a1 h1 hCl1)

/-- Shared conclusion bundle for Proof B Step 3 (Change 4 Keeper-Hypothesis Corollary on `mktE ≠ mktG`):
    synchronizes a single `MktTraceLedger` for `mktG` with the trace's `BufferLawStep` ledger so the
    pure market-`G`-only keeper hypothesis (`∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm`,
    mentioning ONLY `mktG` and NOTHING about `mktE`!) implies:
    1. Zero cumulative shortfall in `mktG` (`sumShortfall = 0`).
    2. Zero `mktG` buffer charges (`bufCharge = 0`) and non-decreasing `mktG` buffer when `bufferAuth`
       never signs Op 25 and `mktG` is not orphan-resolved.
    3. Zero ADL dilution in `mktG` (`adlLong`, `adlShort` never drop; un-ADL'd `mktG` stays `oi = rawBasis`).
    4. `mktG` never enters wind-down by a bad-debt buffer charge (every buffer-charge transition requires `sf > 0`). -/
abbrev KeeperHypothesisIsolationBundle (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktE mktG : Pubkey) (c0 cN : Chain) (aG0 aGN : ChainAcct) : Prop :=
  ∃ (L : MktTraceLedger df mktG c0 cN) (steps : List BufferStepEntry),
    TraceLedger (BufferLawStep df) c0 cN steps ∧
    (∀ r ∈ L.settleRecords, r.mktKey = mktG ∧ r.mktKey ≠ mktE) ∧
    (∀ s ∈ steps, ∀ r ∈ s.settleRecords, r.mktKey = mktG → r.mktKey ≠ mktE ∧ r ∈ L.settleRecords) ∧
    acctMktBufferAuth aGN = acctMktBufferAuth aG0 ∧
    ((∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm) →
      (listSum (L.events.map (·.shortfall)) = 0 ∧
       (∀ e ∈ L.events, e.shortfall = 0) ∧
       (∀ r ∈ L.settleRecords, r.shortfall = 0)) ∧
      (listSum (L.events.map (·.bufCharge)) = 0 ∧
       (∀ e ∈ L.events, e.bufCharge = 0) ∧
       (∀ s ∈ steps, ∀ r ∈ s.settleRecords, r.mktKey = mktG → r.shortfall = 0) ∧
       (UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktBufferAuth aG0) →
        (MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN ∨
         acctMktBufferAuth aG0 ≠ Pubkey.zero) →
        (acctMktBuffer aG0).toNat ≤ (acctMktBuffer aGN).toNat)) ∧
      ((∀ e ∈ L.events, e.adlTriggered = false) ∧
       (acctMktAdlLong aG0).toNat ≤ (acctMktAdlLong aGN).toNat ∧
       (acctMktAdlShort aG0).toNat ≤ (acctMktAdlShort aGN).toNat ∧
       (acctMktAdlLong aG0 = ADL_ONE ∧ acctMktAdlShort aG0 = ADL_ONE →
         acctMktOiLong aGN = acctMktRawBasisLong aGN ∧
         acctMktOiShort aGN = acctMktRawBasisShort aGN ∧
         acctMktAdlLong aGN = ADL_ONE ∧
         acctMktAdlShort aGN = ADL_ONE)) ∧
      (∀ s ∈ steps, ∀ a1 a2,
        s.cBefore.accts mktG = some a1 → s.cAfter.accts mktG = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        (¬ ∃ r ∈ s.settleRecords, r.mktKey = mktG ∧ 0 < min r.shortfall (acctMktBuffer a1).toNat) ∧
        ((acctMktBuffer a2).toNat < (acctMktBuffer a1).toNat →
          (acctMktBufferAuth a1 ≠ Pubkey.zero ∧ acctMktBufferAuth a1 ∈ s.signers) ∨
          (acctMktStatus a2 = STATUS_RESOLVED ∧ acctMktBufferAuth a1 = Pubkey.zero))))

/-- **PROOF B STEP 3 — KEEPER-HYPOTHESIS COROLLARY
    (`keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace`)**:
    On ANY `PercolatorAgaveTrace c0 cN` and any two distinct markets `mktE ≠ mktG`, under the
    **pure market-`G`-only keeper hypothesis** (`∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm`,
    mentioning ONLY `mktG` and nothing about `mktE`!):
    1. Cumulative shortfall in `mktG` is `0` (`sumShortfall = 0`).
    2. Every `mktG` buffer step has `bufCharge = 0` (and if `mktG`'s `bufferAuth` never signs Op 25
       and `mktG` is not orphan-resolved, `mktG`'s `buffer` NEVER decreases).
    3. `mktG` suffers `0` ADL dilution (`adlLong`, `adlShort` never drop, and un-ADL'd `mktG` stays exact).
    4. `mktG` never enters wind-down by a bad-debt buffer charge (every buffer-charge transition requires `sf > 0`). -/
theorem keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb) (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mktE mktG : Pubkey} {aG0 aGN : ChainAcct} (hMktNe : mktE ≠ mktG)
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN) (hInv0 : ChainGlobalInv df c0)
    (hG0 : c0.accts mktG = some aG0) (hLiveG0 : isLiveMktAcct df.percProgId aG0) (hDexG0 : acctMktDex aG0 = df.dexKey)
    (hGN : cN.accts mktG = some aGN) (hLiveGN : isLiveMktAcct df.percProgId aGN) :
    KeeperHypothesisIsolationBundle df tcb allowedSigners allowedInboundPdas mktE mktG c0 cN aG0 aGN := by
  rcases fold_mktG_joint_ledger_or_closed hDisp hAvoid hTr hInv0 hG0 hLiveG0 hDexG0 with
    ⟨aGN', hGN', _, _, hAuthEq, L, steps, hLed, hAllSteps, hSync, hBufMono⟩ | ⟨aGN', hGN', hCl⟩
  · rw [hGN] at hGN'; cases hGN'
    have hInvN := hTr.preserves_globalInv hDisp hAvoid hInv0
    refine ⟨L, steps, hLed, ?_, ?_, hAuthEq, fun hKeeperG => ?_⟩
    · intro r hr
      have hMktEq : r.mktKey = mktG := (L.recordsOk r hr).1
      exact ⟨hMktEq, fun hEqE => hMktNe (hEqE.symm.trans hMktEq)⟩
    · intro s hs r hr hMktEq
      exact ⟨fun hEqE => hMktNe (hEqE.symm.trans hMktEq), hSync s hs r hr hMktEq⟩
    · have hRecSf0 : ∀ r ∈ L.settleRecords, r.shortfall = 0 := fun r hr => by
        have hBound := (L.recordsOk r hr).2.1.2.2
        have hSafe := hKeeperG r hr
        omega
      have hRecSum0 : listSum (L.settleRecords.map (·.shortfall)) = 0 := by
        apply listSum_eq_zero_of_all_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        exact hRecSf0 r hr
      have hEvSum0 : listSum (L.events.map (·.shortfall)) = 0 := by
        have := L.shortfallLe; unfold MktTraceLedger.settleRecords at hRecSum0; omega
      have hBufSum0 : listSum (L.events.map (·.bufCharge)) = 0 := by
        have := L.bufChargeLe; omega
      have hEvSf0 : ∀ e ∈ L.events, e.shortfall = 0 := fun e he =>
        all_zero_of_listSum_eq_zero _ hEvSum0 e.shortfall (List.mem_map_of_mem he)
      have hEvBuf0 : ∀ e ∈ L.events, e.bufCharge = 0 := fun e he =>
        all_zero_of_listSum_eq_zero _ hBufSum0 e.bufCharge (List.mem_map_of_mem he)
      have hEvNoAdl : ∀ e ∈ L.events, e.adlTriggered = false := fun e he => by
        cases hTrig : e.adlTriggered with
        | false => rfl
        | true => have hPos := (L.eventsOk e he).2 hTrig; have h0 := hEvSf0 e he; omega
      have hStepSf0 : ∀ s ∈ steps, ∀ r ∈ s.settleRecords, r.mktKey = mktG → r.shortfall = 0 :=
        fun s hs r hr hMktEq => hRecSf0 r (hSync s hs r hr hMktEq)
      have ⟨hAdlLGe, hAdlSGe⟩ := L.adlNoDilute hG0 hGN (hInv0.mktAdlScaleBound hG0 hLiveG0) hEvSum0
      have hAdlInvN := (hInvN.2.1 mktG aGN hGN).1
      have hAdlN := hAdlInvN hLiveGN
      refine ⟨⟨hEvSum0, hEvSf0, hRecSf0⟩,
        ⟨hBufSum0, hEvBuf0, hStepSf0, fun hNoSig hGuard => hBufMono hNoSig hGuard hRecSf0⟩,
        ⟨hEvNoAdl, hAdlLGe, hAdlSGe, fun ⟨hL0, hS0⟩ => ?_⟩, ?_⟩
      · have hAdlLN : acctMktAdlLong aGN = ADL_ONE := UInt64.toNat_inj.mp (by rw [hL0] at hAdlLGe; omega)
        have hAdlSN : acctMktAdlShort aGN = ADL_ONE := UInt64.toNat_inj.mp (by rw [hS0] at hAdlSGe; omega)
        have ⟨hOiL, hOiS⟩ := adlOne_implies_oi_eq_rawBasis_pb hLiveGN hAdlInvN
        exact ⟨hOiL hAdlLN, hOiS hAdlSN, hAdlLN, hAdlSN⟩
      · intro s hs a1 a2 h1 h2 hLive1 hLive2
        have hLaw := (hAllSteps s hs).2 mktG a1 a2 h1 h2 hLive1 hLive2
        refine ⟨fun ⟨r, hr, hMktEq, hPos⟩ => ?_, fun hLt => ?_⟩
        · have h0 := hStepSf0 s hs r hr hMktEq
          rw [h0, Nat.zero_min] at hPos
          exact Nat.lt_irrefl 0 hPos
        · rcases hLaw.2.2 hLt with hAuthW | hOrph | ⟨r, hr, hMktEq, hSub, _⟩
          · exact Or.inl hAuthW
          · exact Or.inr hOrph
          · have h0 := hStepSf0 s hs r hr hMktEq
            rw [h0, Nat.zero_min] at hSub
            omega
  · rw [hGN] at hGN'; cases hGN'
    exact absurd hCl (isLiveMktAcct_not_closed hLiveGN)

/-! ### Section 6: Real-Trace Keeper Induction & `maxFrontBps = 5000` Zero Insurance Loss
    (Closes `/tmp/perc.md` §2.2 — NO Free `TraceLedger`!) -/

/-- **Real-Trace Per-Step Keeper-Guarded Agave Step (`PercolatorKeeperGuardedAgaveStep`)**:
    pairs `PercolatorAgaveStep` directly with `KeeperGuardedStep` on the exact same transition
    `c1 → c2` and `signers`, tying `StepHonestKeeper` (or `StepRefreshedWithinFiveMoves`) to
    THIS step's actual `w : Spec.ChainStepSummary df c1 c2 signers` (NO free `TraceLedger`). -/
def PercolatorKeeperGuardedAgaveStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktG : Pubkey)
    (c1 c2 : Chain) (signers : List Pubkey) : Prop :=
  PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers ∧
  KeeperGuardedStep df mktG c1 c2 signers

/-- Real-trace multi-step keeper-guarded Agave trace (`RelTrace`). -/
abbrev PercolatorKeeperGuardedAgaveTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktG : Pubkey) :
    Chain → Chain → Prop :=
  RelTrace (PercolatorKeeperGuardedAgaveStep df tcb allowedSigners allowedInboundPdas mktG)

/-- Forgetful embedding: any `PercolatorKeeperGuardedAgaveTrace` IS a genuine `PercolatorAgaveTrace`. -/
theorem percolatorKeeperGuardedAgaveTrace_to_agaveTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktG : Pubkey} {c0 cN : Chain}
    (hTr : PercolatorKeeperGuardedAgaveTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN) :
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN := by
  induction hTr with
  | nil => exact ProgramAgaveTrace.refl _
  | snoc _ hS ih => exact ProgramAgaveTrace.step ih hS.1

/-- Forgetful projection to `RelTrace (KeeperGuardedStep df mktG)`. -/
theorem percolatorKeeperGuardedAgaveTrace_to_keeperRelTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktG : Pubkey} {c0 cN : Chain}
    (hTr : PercolatorKeeperGuardedAgaveTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN) :
    RelTrace (KeeperGuardedStep df mktG) c0 cN := by
  induction hTr with
  | nil => exact RelTrace.nil _
  | snoc _ hS ih => exact RelTrace.snoc ih hS.2

/-- **5-Move Window Real-Trace Constructor (`realTrace_fiveMoveKeeper_step_constructor`)**:
    directly constructs `PercolatorKeeperGuardedAgaveStep` from `StepRefreshedWithinFiveMoves`
    under `ChainMktCreationRules` (`5 * maxMoveBps ≤ mmBps`). -/
theorem realTrace_fiveMoveKeeper_step_constructor
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktG : Pubkey}
    {c1 c2 : Chain} {signers : List Pubkey}
    (hAgave : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers)
    (w : Spec.ChainStepSummary df c1 c2 signers)
    (hRules : ChainMktCreationRules df c1 mktG)
    (hRef5 : StepRefreshedWithinFiveMoves df c1 mktG w)
    (hNoBuf : StepNoAuthBufWithdraw c1 mktG signers)
    (hNoIns : StepNoAuthInsWithdraw c1 mktG signers)
    (hNoStale : ¬ StepMktOracleStale c1 mktG) :
    PercolatorKeeperGuardedAgaveStep df tcb allowedSigners allowedInboundPdas mktG c1 c2 signers :=
  ⟨hAgave, keeperGuardedStep_of_fiveMoves w hRules hRef5 hNoBuf hNoIns hNoStale⟩

/-- Pre-proved real-trace bridge: any `mktE`-only `ChainStepSummary` satisfies `StepHonestKeeper` for `mktG ≠ mktE`. -/
theorem hostile_mktE_step_satisfies_keeper_for_mktG
    {df : DeploymentFacts} {mktE mktG : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    (hNe : mktE ≠ mktG)
    (w : Spec.ChainStepSummary df c1 c2 signers)
    (hOnlyE : ∀ r ∈ w.settleRecords, r.mktKey = mktE) :
    StepHonestKeeper df mktG w := by
  intro r hr hMkt
  exfalso
  exact hNe ((hOnlyE r hr).symm.trans hMkt)

/-- Pre-proved real-trace bridge: any `mktE`-only step preserving `mktG` and `mktG`-legs preserves `ChainMktPnlSolventInv`. -/
theorem hostile_mktE_step_preserves_pnlSolvent_for_mktG
    {df : DeploymentFacts} {mktG : Pubkey} {c1 c2 : Chain} {pflKeys : List Pubkey}
    (hInv : ChainMktPnlSolventInv df c1 mktG pflKeys)
    (hMktEq : c2.accts mktG = c1.accts mktG)
    (hPflClosed : ∀ pKey p, c2.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys)
    (hLegsEq : ∀ pKey ∈ pflKeys, ∀ slotIdx < MAX_LEGS.toNat,
      legSideRawBasis df c2 mktG SIDE_LONG pKey slotIdx = legSideRawBasis df c1 mktG SIDE_LONG pKey slotIdx ∧
      legSideRawBasis df c2 mktG SIDE_SHORT pKey slotIdx = legSideRawBasis df c1 mktG SIDE_SHORT pKey slotIdx ∧
      legSideEntryK df c2 mktG SIDE_LONG pKey slotIdx = legSideEntryK df c1 mktG SIDE_LONG pKey slotIdx ∧
      legSideEntryK df c2 mktG SIDE_SHORT pKey slotIdx = legSideEntryK df c1 mktG SIDE_SHORT pKey slotIdx) :
    ChainMktPnlSolventInv df c2 mktG pflKeys :=
  pnlSolventInv_preserved_by_frame hInv hPflClosed hLegsEq
    (fun m' hM' hL hD hA => ⟨m', by rw [← hMktEq]; exact hM', hL, hD, hA,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- **Hostile-`mktE` Agave Step Automatically Satisfies `mktG` Keeper & Solvency Bridges
    (`hostile_mktE_agaveStep_is_keeperGuarded_for_mktG`)**:
    ANY hostile `mktE`-only step (`AgaveStepTargetsOnly ... mktE` with `mktE ≠ mktG`)
    automatically preserves `mktG` unchanged, satisfies `StepHonestKeeper df mktG w.core`
    and `StepMktActiveTransitionLaw df mktG w.core`, yields `PercolatorKeeperGuardedAgaveStep`
    whenever `mktG`'s `bufferAuth`/`insuranceAuth` never sign and `mktG`'s oracle is fresh,
    and preserves `mktG`'s `ChainMktPnlSolventInv` across untouched `mktG` legs. -/
theorem hostile_mktE_agaveStep_is_keeperGuarded_for_mktG
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {mktE mktG : Pubkey} {c1 c2 : Chain} {signers : List Pubkey} {mG1 : ChainAcct}
    (hMktNe : mktE ≠ mktG)
    (hG1 : c1.accts mktG = some mG1)
    (hLiveG1 : isLiveMktAcct df.percProgId mG1)
    (hOnlyStep : AgaveStepTargetsOnly df tcb allowedSigners allowedInboundPdas mktE c1 c2 signers) :
    ∃ w : PercolatorStepSummary df c1 c2 signers,
      c2.accts mktG = c1.accts mktG ∧
      StepHonestKeeper df mktG w.core ∧
      StepMktActiveTransitionLaw df mktG w.core ∧
      (UserNeverSigns tcb allowedSigners allowedInboundPdas (chainMktBufferAuth c1 mktG) →
       UserNeverSigns tcb allowedSigners allowedInboundPdas (chainMktInsuranceAuth c1 mktG) →
       ¬ StepMktOracleStale c1 mktG →
       PercolatorKeeperGuardedAgaveStep df tcb allowedSigners allowedInboundPdas mktG c1 c2 signers) ∧
      (∀ {pflKeys : List Pubkey},
        ChainMktPnlSolventInv df c1 mktG pflKeys →
        (∀ pKey p, c2.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys) →
        (∀ pKey ∈ pflKeys, ∀ slotIdx < MAX_LEGS.toNat,
          legSideRawBasis df c2 mktG SIDE_LONG pKey slotIdx = legSideRawBasis df c1 mktG SIDE_LONG pKey slotIdx ∧
          legSideRawBasis df c2 mktG SIDE_SHORT pKey slotIdx = legSideRawBasis df c1 mktG SIDE_SHORT pKey slotIdx ∧
          legSideEntryK df c2 mktG SIDE_LONG pKey slotIdx = legSideEntryK df c1 mktG SIDE_LONG pKey slotIdx ∧
          legSideEntryK df c2 mktG SIDE_SHORT pKey slotIdx = legSideEntryK df c1 mktG SIDE_SHORT pKey slotIdx) →
        ChainMktPnlSolventInv df c2 mktG pflKeys) := by
  rcases hOnlyStep with ⟨hAg, w, hOnly⟩
  have hMktEq : c2.accts mktG = c1.accts mktG :=
    w.core.untouchedPres mktG (hOnly.1 mktG mG1 hMktNe.symm hG1 hLiveG1)
  have hKeeper : StepHonestKeeper df mktG w.core :=
    hostile_mktE_step_satisfies_keeper_for_mktG hMktNe w.core hOnly.2.1
  have hActLaw : StepMktActiveTransitionLaw df mktG w.core := fun m1 hm1 hL1 hSt1 =>
    ⟨m1, by rw [hMktEq]; exact hm1, hL1, Or.inl hSt1⟩
  refine ⟨w, hMktEq, hKeeper, hActLaw, fun hNoBufSig hNoInsSig hNoStale => ?_,
    fun hInv hPflClosed hLegsEq =>
      hostile_mktE_step_preserves_pnlSolvent_for_mktG hInv hMktEq hPflClosed hLegsEq⟩
  exact ⟨hAg, keeperGuardedStep_of_summary w.core hKeeper
    (hAg.signer_not_mem hNoBufSig) (hAg.signer_not_mem hNoInsSig) hNoStale⟩

private theorem keeperRelTrace_preserves_dex
    {df : DeploymentFacts} {mktKey : Pubkey} {c0 cN : Chain}
    (hTr : RelTrace (KeeperGuardedStep df mktKey) c0 cN)
    (hRules0 : ChainMktCreationRules df c0 mktKey)
    (hSt0 : chainMktStatus c0 mktKey = STATUS_ACTIVE)
    (hDex0 : chainMktDex c0 mktKey = df.dexKey)
    (hAdl0 : ∀ m0 : ChainAcct, c0.accts mktKey = some m0 → ChainMktAdlProRataInv df.percProgId m0)
    (hMaxFr0 : ∀ m0 : ChainAcct, c0.accts mktKey = some m0 → ChainMktMaxFrontValid df.percProgId m0) :
    chainMktDex cN mktKey = df.dexKey := by
  induction hTr with
  | nil => exact hDex0
  | @snoc c1 c2 signers hTr1 hStep ih =>
    have hMain1 := keeper_real_trace_zero_shortfall_buffer_ins_equity hTr1 hRules0 hSt0 hDex0 hAdl0 hMaxFr0
    rcases hMain1.1 with ⟨m1, h1, hLive1, _⟩
    have hSt1 := hMain1.2.2.1
    rcases hStep with ⟨w, _, _, _, _⟩
    have hM1St : acctMktStatus m1 = STATUS_ACTIVE := by
      unfold chainMktStatus Chain.acctOrEmpty at hSt1; rw [h1] at hSt1; exact hSt1
    obtain ⟨m2, h2, hLive2, _⟩ := w.mktActiveTransition mktKey m1 h1 hLive1 hM1St
    have hFrz := mktBirthFrozen_preserves_fields (w.mktBirthFrozen mktKey m1 m2 h1 h2 hLive1 hLive2)
    have hOr1 : c1.acctOrEmpty mktKey = m1 := by unfold Chain.acctOrEmpty; rw [h1]
    have hOr2 : c2.acctOrEmpty mktKey = m2 := by unfold Chain.acctOrEmpty; rw [h2]
    unfold chainMktDex at ih ⊢
    rw [hOr1] at ih
    rw [hOr2]
    exact hFrz.2.2.1.trans ih

/-- Pre-proved real-trace bridge: combines `keeper_real_trace_zero_shortfall_buffer_ins_equity`
    with `active_flat_market_zero_fronted_full_pot_and_ins_noloss` for flat active markets. -/
theorem keeper_and_pnlSolvent_real_trace_ins5000_noloss_and_full_pot
    {df : DeploymentFacts} {mktKey : Pubkey} {c0 cN : Chain} {pflKeys : List Pubkey} {m0 mN : ChainAcct}
    (hTr : RelTrace (KeeperGuardedStep df mktKey) c0 cN)
    (hM0 : c0.accts mktKey = some m0)
    (hL0 : isLiveMktAcct df.percProgId m0)
    (hDex0 : acctMktDex m0 = df.dexKey)
    (hAct0 : acctMktStatus m0 = STATUS_ACTIVE)
    (hRules0 : ChainMktCreationRules df c0 mktKey)
    (hAdl0 : ChainMktAdlProRataInv df.percProgId m0)
    (hMaxFr0 : ChainMktMaxFrontValid df.percProgId m0)
    (hF0 : acctMktInsFronted m0 = 0)
    (hMN : cN.accts mktKey = some mN)
    (hLN : isLiveMktAcct df.percProgId mN)
    (hDexN : acctMktDex mN = df.dexKey)
    (hPnlSolvN : ChainMktPnlSolventInv df cN mktKey pflKeys)
    (hFlatL : acctMktRawBasisLong mN = 0)
    (hFlatS : acctMktRawBasisShort mN = 0)
    (hMutexN : ChainMktPotMutex df.percProgId mN)
    (hFrontInvN : ChainMktFrontCounterInv df.percProgId mN) :
    acctMktStatus mN = STATUS_ACTIVE ∧
    acctMktInsFronted mN = 0 ∧
    (acctMktTotalPosPnl mN).toNat ≤ (acctMktRealizedPool mN).toNat ∧
    acctMktCumRepaid mN = acctMktCumFronted mN ∧
    (acctMktInsurance m0).toNat ≤ (acctMktInsurance mN).toNat ∧
    (acctMktBuffer m0).toNat ≤ (acctMktBuffer mN).toNat := by
  let _ := hL0
  have e0 : c0.acctOrEmpty mktKey = m0 := by simp [Chain.acctOrEmpty, hM0]
  have eN : cN.acctOrEmpty mktKey = mN := by simp [Chain.acctOrEmpty, hMN]
  obtain ⟨_, hBuf, hStN, hInsSum, _, _, _, _, _, _, _, _⟩ :=
    keeper_real_trace_zero_shortfall_buffer_ins_equity hTr hRules0
      (by simp only [chainMktStatus, e0]; exact hAct0)
      (by simp only [chainMktDex, e0]; exact hDex0)
      (fun m' hm' => by
        have : m' = m0 := Option.some.inj (hm'.symm.trans hM0)
        subst this; exact hAdl0)
      (fun m' hm' => by
        have : m' = m0 := Option.some.inj (hm'.symm.trans hM0)
        subst this; exact hMaxFr0)
  simp only [chainMktStatus, eN] at hStN
  simp only [chainMktBuffer, e0, eN] at hBuf
  have hInsSum' : (acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat + 0 ≥
      (acctMktInsurance m0).toNat + 0 + 0 := by
    simp only [chainMktInsurance, chainMktInsFronted, e0, eN] at hInsSum
    rw [hF0] at hInsSum
    simp at hInsSum
    omega
  obtain ⟨hIF, hPnl, hCum, hIns⟩ :=
    active_flat_market_zero_fronted_full_pot_and_ins_noloss hPnlSolvN hMN hLN hDexN hStN
      hFlatL hFlatS hMutexN hFrontInvN
      (acctMktInsurance m0).toNat 0 0 0 hInsSum' rfl rfl
  exact ⟨hStN, hIF, hPnl, hCum, hIns, hBuf⟩

/-- **THE DECISIVE REAL-TRACE THEOREM (`realTrace_honestKeeper_zero_bad_debt_zero_buffer_charge_ins5000_noloss`)**:
    Directly over `PercolatorKeeperGuardedAgaveTrace` (NO `∃ L`, NO free `TraceLedger`!):
    under `ChainGlobalInv`, `ChainMktCreationRules` (`5 * maxMoveBps ≤ mmBps`), `STATUS_ACTIVE`,
    and `insFronted₀ = 0`:
    1. `ChainGlobalInv df cN` (5-bucket vault conservation + `PotMutex` + `FrontCounterInv`),
    2. `ChainMktCreationRules df cN mktG` (birth-frozen margin rules preserved),
    3. `acctMktStatus aGN = STATUS_ACTIVE` (zero bad-debt wind-down),
    4. `(acctMktBuffer aG0).toNat ≤ (acctMktBuffer aGN).toNat` (zero buffer charges),
    5. Zero ADL dilution (`adlLong`, `adlShort` non-decreasing & `ADL_ONE` preserved),
    6. Insurance equity `(acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat ≤ (acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat`,
    7. Whenever `mktG` settles flat (`rawBasisLong = 0 ∧ rawBasisShort = 0`) with `ChainMktPnlSolventInv`:
       - `acctMktInsFronted aGN = 0` (100% of insurance fronts repaid),
       - `(acctMktTotalPosPnl aGN).toNat ≤ (acctMktRealizedPool aGN).toNat` (Gap 4: never cut while live!),
       - `acctMktCumRepaid aGN = acctMktCumFronted aGN`,
       - `(acctMktInsurance aG0).toNat ≤ (acctMktInsurance aGN).toNat` (zero insurance loss even at `maxFrontBps = 5000`!). -/
theorem realTrace_honestKeeper_zero_bad_debt_zero_buffer_charge_ins5000_noloss
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mktG : Pubkey} {aG0 aGN : ChainAcct}
    (hTr : PercolatorKeeperGuardedAgaveTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hRules0 : ChainMktCreationRules df c0 mktG)
    (hG0 : c0.accts mktG = some aG0)
    (hDexG0 : acctMktDex aG0 = df.dexKey)
    (hAct0 : acctMktStatus aG0 = STATUS_ACTIVE)
    (hF0 : acctMktInsFronted aG0 = 0)
    (hGN : cN.accts mktG = some aGN) :
    ChainGlobalInv df cN ∧
    ChainMktCreationRules df cN mktG ∧
    acctMktStatus aGN = STATUS_ACTIVE ∧
    (acctMktBuffer aG0).toNat ≤ (acctMktBuffer aGN).toNat ∧
    ((acctMktAdlLong aG0).toNat ≤ (acctMktAdlLong aGN).toNat ∧
     (acctMktAdlShort aG0).toNat ≤ (acctMktAdlShort aGN).toNat ∧
     (acctMktAdlLong aG0 = ADL_ONE → acctMktAdlLong aGN = ADL_ONE) ∧
     (acctMktAdlShort aG0 = ADL_ONE → acctMktAdlShort aGN = ADL_ONE)) ∧
    (acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat ≤
      (acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat ∧
    (∀ {pflKeys : List Pubkey},
      ChainMktPnlSolventInv df cN mktG pflKeys →
      acctMktRawBasisLong aGN = 0 →
      acctMktRawBasisShort aGN = 0 →
      acctMktInsFronted aGN = 0 ∧
      (acctMktTotalPosPnl aGN).toNat ≤ (acctMktRealizedPool aGN).toNat ∧
      acctMktCumRepaid aGN = acctMktCumFronted aGN ∧
      (acctMktInsurance aG0).toNat ≤ (acctMktInsurance aGN).toNat) := by
  have hAgTr := percolatorKeeperGuardedAgaveTrace_to_agaveTrace hTr
  have hKTr := percolatorKeeperGuardedAgaveTrace_to_keeperRelTrace hTr
  have hInvN := PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hAgTr hInv0
  have e0 : c0.acctOrEmpty mktG = aG0 := by unfold Chain.acctOrEmpty; rw [hG0]
  have eN : cN.acctOrEmpty mktG = aGN := by unfold Chain.acctOrEmpty; rw [hGN]
  have hSt0 : chainMktStatus c0 mktG = STATUS_ACTIVE := by unfold chainMktStatus; rw [e0]; exact hAct0
  have hDex0 : chainMktDex c0 mktG = df.dexKey := by unfold chainMktDex; rw [e0]; exact hDexG0
  have hAdl0 : ∀ m0, c0.accts mktG = some m0 → ChainMktAdlProRataInv df.percProgId m0 :=
    fun m0 hm0 => (hInv0.2.1 mktG m0 hm0).1
  have hMaxFr0 : ∀ m0, c0.accts mktG = some m0 → ChainMktMaxFrontValid df.percProgId m0 :=
    fun m0 hm0 => (hInv0.2.1 mktG m0 hm0).2.1
  obtain ⟨hRulesN, hBuf, hStN, hInsEq, _, hAdlL, hAdlS, hAdlL1, hAdlS1, _, _, _⟩ :=
    keeper_real_trace_zero_shortfall_buffer_ins_equity hKTr hRules0 hSt0 hDex0 hAdl0 hMaxFr0
  have hLiveG0 : isLiveMktAcct df.percProgId aG0 := by
    rcases hRules0 with ⟨m0, hm0, hL0, _⟩; rw [hG0] at hm0; cases hm0; exact hL0
  have hLiveGN : isLiveMktAcct df.percProgId aGN := by
    rcases hRulesN with ⟨mN, hmN, hLN, _⟩; rw [hGN] at hmN; cases hmN; exact hLN
  have hDexGN : acctMktDex aGN = df.dexKey := by
    have hD := keeperRelTrace_preserves_dex hKTr hRules0 hSt0 hDex0 hAdl0 hMaxFr0
    unfold chainMktDex at hD; rw [eN] at hD; exact hD
  simp only [chainMktBuffer, chainMktAdlLong, chainMktAdlShort, chainMktInsurance, chainMktInsFronted, e0, eN]
    at hBuf hInsEq hAdlL hAdlS hAdlL1 hAdlS1
  simp only [chainMktStatus, eN] at hStN
  refine ⟨hInvN, hRulesN, hStN, hBuf, ⟨hAdlL, hAdlS, hAdlL1, hAdlS1⟩, hInsEq, ?_⟩
  intro pflKeys hSolvN hFlatL hFlatS
  obtain ⟨_, _, hMutexN, hFrontInvN⟩ := hInvN.2.1 mktG aGN hGN
  obtain ⟨_, hIF, hPnl, hCum, hIns, _⟩ :=
    keeper_and_pnlSolvent_real_trace_ins5000_noloss_and_full_pot hKTr hG0 hLiveG0 hDexG0 hAct0
      hRules0 (hAdl0 aG0 hG0) (hMaxFr0 aG0 hG0) hF0 hGN hLiveGN hDexGN hSolvN hFlatL hFlatS
      hMutexN hFrontInvN
  exact ⟨hIF, hPnl, hCum, hIns⟩

/-- Joint keeper + P&L solvency step over a real `RelTrace`, propagating `ChainMktPnlSolventInv` from `c0` to `cN`. -/
def JointKeeperSolventStep (df : DeploymentFacts) (mktKey : Pubkey) (c1 c2 : Chain) (signers : List Pubkey) : Prop :=
  KeeperGuardedStep df mktKey c1 c2 signers ∧
  ((∃ pflKeys, ChainMktPnlSolventInv df c1 mktKey pflKeys) → ∃ pflKeys', ChainMktPnlSolventInv df c2 mktKey pflKeys')

theorem keeper_and_pnlSolvent_joint_step_relTrace_induction
    {df : DeploymentFacts} {mktKey : Pubkey} {c0 cN : Chain}
    (hTr : RelTrace (JointKeeperSolventStep df mktKey) c0 cN)
    (hSolv0 : ∃ pflKeys0, ChainMktPnlSolventInv df c0 mktKey pflKeys0) :
    RelTrace (KeeperGuardedStep df mktKey) c0 cN ∧
    (∃ pflKeysN, ChainMktPnlSolventInv df cN mktKey pflKeysN) := by
  induction hTr with
  | nil => exact ⟨RelTrace.nil _, hSolv0⟩
  | @snoc c1 c2 signers _ hStep ih =>
    rcases ih with ⟨hTr1, hSolv1⟩
    exact ⟨RelTrace.snoc hTr1 hStep.1, hStep.2 hSolv1⟩

/-- Joint keeper + P&L-solvency real-trace theorem from `c0` to flat `cN` (NO `TraceLedger`). -/
theorem joint_keeper_solvent_trace_flat_end_ins5000_noloss
    {df : DeploymentFacts} {mktKey : Pubkey} {c0 cN : Chain} {m0 mN : ChainAcct}
    (hTr : RelTrace (JointKeeperSolventStep df mktKey) c0 cN)
    (hM0 : c0.accts mktKey = some m0) (hL0 : isLiveMktAcct df.percProgId m0) (hDex0 : acctMktDex m0 = df.dexKey)
    (hAct0 : acctMktStatus m0 = STATUS_ACTIVE) (hRules0 : ChainMktCreationRules df c0 mktKey)
    (hAdl0 : ChainMktAdlProRataInv df.percProgId m0) (hMaxFr0 : ChainMktMaxFrontValid df.percProgId m0)
    (hF0 : acctMktInsFronted m0 = 0)
    (hSolv0 : ∃ pflKeys0, ChainMktPnlSolventInv df c0 mktKey pflKeys0)
    (hMN : cN.accts mktKey = some mN) (hLN : isLiveMktAcct df.percProgId mN) (hDexN : acctMktDex mN = df.dexKey)
    (hFlatL : acctMktRawBasisLong mN = 0) (hFlatS : acctMktRawBasisShort mN = 0)
    (hMutexN : ChainMktPotMutex df.percProgId mN) (hFrontInvN : ChainMktFrontCounterInv df.percProgId mN) :
    acctMktStatus mN = STATUS_ACTIVE ∧
    acctMktInsFronted mN = 0 ∧
    (acctMktTotalPosPnl mN).toNat ≤ (acctMktRealizedPool mN).toNat ∧
    acctMktCumRepaid mN = acctMktCumFronted mN ∧
    (acctMktInsurance m0).toNat ≤ (acctMktInsurance mN).toNat ∧
    (acctMktBuffer m0).toNat ≤ (acctMktBuffer mN).toNat := by
  obtain ⟨hKTr, ⟨_, hSolvN⟩⟩ := keeper_and_pnlSolvent_joint_step_relTrace_induction hTr hSolv0
  exact keeper_and_pnlSolvent_real_trace_ins5000_noloss_and_full_pot
    hKTr hM0 hL0 hDex0 hAct0 hRules0 hAdl0 hMaxFr0 hF0
    hMN hLN hDexN hSolvN hFlatL hFlatS hMutexN hFrontInvN

/-- **W4 Keeper-Guarded `ProgramLoaderLinkedStep`**:
    pairs `PercolatorLoaderLinkedStep` directly with `KeeperGuardedStep` on the exact same
    step `c1 → c2` and `signers` (and connects `execOfBytes (liveElfBytes c1 pdPerc) = Program.dispatch`
    to `PercolatorAgaveStep`). -/
def PercolatorKeeperGuardedLoaderLinkedStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (pdPerc : Pubkey) (execOfBytes : ByteArray → Ptr → SolanaM Unit)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktG : Pubkey)
    (c1 c2 : Chain) (signers : List Pubkey) : Prop :=
  PercolatorLoaderLinkedStep df tcb pdPerc execOfBytes allowedSigners allowedInboundPdas c1 c2 ∧
  (execOfBytes (liveElfBytes c1 pdPerc) = Program.dispatch →
    PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers) ∧
  KeeperGuardedStep df mktG c1 c2 signers

/-- W4 keeper-guarded `ProgramLoaderLinkedTrace` (`RelTrace`). -/
abbrev PercolatorKeeperGuardedLoaderLinkedTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (pdPerc : Pubkey) (execOfBytes : ByteArray → Ptr → SolanaM Unit)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktG : Pubkey) :
    Chain → Chain → Prop :=
  RelTrace (PercolatorKeeperGuardedLoaderLinkedStep df tcb pdPerc execOfBytes
    allowedSigners allowedInboundPdas mktG)

/-- Forgetful embedding into `PercolatorLoaderLinkedTrace`. -/
theorem percolatorKeeperGuardedLoaderLinkedTrace_to_loaderLinkedTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {pdPerc : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktG : Pubkey} {c0 cN : Chain}
    (hTr : PercolatorKeeperGuardedLoaderLinkedTrace df tcb pdPerc execOfBytes
             allowedSigners allowedInboundPdas mktG c0 cN) :
    PercolatorLoaderLinkedTrace df tcb pdPerc execOfBytes allowedSigners allowedInboundPdas c0 cN := by
  induction hTr with
  | nil => exact ProgramLoaderLinkedTrace.refl _
  | snoc _ hS ih => exact ProgramLoaderLinkedTrace.step ih hS.1

/-- Frozen W4 lift from `PercolatorKeeperGuardedLoaderLinkedTrace` to `PercolatorKeeperGuardedAgaveTrace`. -/
theorem frozen_keeperGuardedLoaderLinkedTrace_to_keeperGuardedAgaveTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {pdPerc : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {binding : CertifiedElfBinding df.percProgId}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktG : Pubkey}
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : PercolatorKeeperGuardedLoaderLinkedTrace df tcb pdPerc execOfBytes
             allowedSigners allowedInboundPdas mktG c0 cN)
    (hPd0 : c0.accts pdPerc = some a0) (hFrozen0 : a0.isFrozenProgramData)
    (hHolds0 : programDataHoldsElf binding.elfBytes a0)
    (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + binding.elfBytes.size)
    (hBindEp : binding.entrypoint = Program.dispatch)
    (hExecElf : execOfBytes binding.elfBytes = Program.dispatch) :
    (∃ aN, cN.accts pdPerc = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf binding.elfBytes aN ∧ liveElfBytes cN pdPerc = binding.elfBytes) ∧
    PercolatorKeeperGuardedAgaveTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN := by
  have hKAg : PercolatorKeeperGuardedAgaveTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN := by
    induction hTr with
    | nil => exact RelTrace.nil _
    | @snoc c1 c2 signers hTr1 hS ih =>
      have hElf1 := (loaderLinkedTrace_to_programTrace
        (percolatorKeeperGuardedLoaderLinkedTrace_to_loaderLinkedTrace hTr1)
        hPd0 hFrozen0 hHolds0 hExactSize hBindEp hExecElf).1
      rcases hElf1 with ⟨_, _, _, _, hLive1⟩
      have hExec1 : execOfBytes (liveElfBytes c1 pdPerc) = Program.dispatch := by
        rw [hLive1, hExecElf]
      exact RelTrace.snoc ih ⟨hS.2.1 hExec1, hS.2.2⟩
  have hFrzN := (loaderLinkedTrace_to_programTrace
    (percolatorKeeperGuardedLoaderLinkedTrace_to_loaderLinkedTrace hTr)
    hPd0 hFrozen0 hHolds0 hExactSize hBindEp hExecElf).1
  exact ⟨hFrzN, hKAg⟩

/-! ### Section 6: Gaps A + B + C Closed — From Compiled `Op 2 CreateMarket` Through Any
    Honest-Keeper Trace (Zero Assumed `ChainMktCreationRules` or `ChainMktPnlSolventInv`,
    Plus Non-Flat Refreshed-Snapshot Zero-Loss at Arbitrary `OI > 0` & Unrefreshed Backing) -/

/-- Keeper-guarded Agave step with non-saturating loss-settlement bound (`ChainMktNoSatLoss`,
    discharged automatically from bounded rawBasis/k-drift via
    `PnlSolventKernels.chainMktNoSatLoss_of_bounded_drift`). -/
def PercolatorKeeperSolventAgaveStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktG : Pubkey)
    (c1 c2 : Chain) (signers : List Pubkey) : Prop :=
  PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers ∧
  KeeperGuardedStep df mktG c1 c2 signers ∧
  PnlSolventKernels.ChainMktNoSatLoss df c1 mktG

abbrev PercolatorKeeperSolventAgaveTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktG : Pubkey) :
    Chain → Chain → Prop :=
  RelTrace (PercolatorKeeperSolventAgaveStep df tcb allowedSigners allowedInboundPdas mktG)

private theorem keeperSolventTrace_to_keeperGuardedAgaveTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktG : Pubkey} {c0 cN : Chain}
    (hTr : PercolatorKeeperSolventAgaveTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN) :
    PercolatorKeeperGuardedAgaveTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN := by
  induction hTr with
  | nil => exact RelTrace.nil _
  | snoc _ hS ih => exact RelTrace.snoc ih ⟨hS.1, hS.2.1⟩

private theorem keeperSolventTrace_preserves_pnlSolvent
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktG : Pubkey}
    {c0 cN : Chain} {pflKeys0 : List Pubkey}
    (hTr : PercolatorKeeperSolventAgaveTrace df tcb allowedSigners allowedInboundPdas mktG c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hRules0 : ChainMktCreationRules df c0 mktG)
    (hSt0 : chainMktStatus c0 mktG = STATUS_ACTIVE)
    (hDex0 : chainMktDex c0 mktG = df.dexKey)
    (hPnl0 : ChainMktPnlSolventInv df c0 mktG pflKeys0)
    (hCoh0 : ProofC_WindDownLiveness.ChainMktLegCoherent df c0 mktG) :
    ∃ pflKeysN,
      ChainMktPnlSolventInv df cN mktG pflKeysN ∧
      ProofC_WindDownLiveness.ChainMktLegCoherent df cN mktG := by
  have hPnlTr : RelTrace (PnlSolventDispatch.PnlSolventAgaveStep df tcb allowedSigners allowedInboundPdas mktG) c0 cN := by
    induction hTr with
    | nil => exact RelTrace.nil _
    | @snoc c1 c2 signers hTr1 hS ih =>
      have hKAg1 := keeperSolventTrace_to_keeperGuardedAgaveTrace hTr1
      have hK1 := percolatorKeeperGuardedAgaveTrace_to_keeperRelTrace hKAg1
      have hAdl0 : ∀ m0, c0.accts mktG = some m0 → ChainMktAdlProRataInv df.percProgId m0 :=
        fun m0 hm0 => (hInv0.2.1 mktG m0 hm0).1
      have hMaxFr0 : ∀ m0, c0.accts mktG = some m0 → ChainMktMaxFrontValid df.percProgId m0 :=
        fun m0 hm0 => (hInv0.2.1 mktG m0 hm0).2.1
      have hRules1 := (keeper_real_trace_zero_shortfall_buffer_ins_equity hK1 hRules0 hSt0 hDex0 hAdl0 hMaxFr0).1
      rcases hRules1 with ⟨m1, hm1, hLive1, _, _, _⟩
      exact RelTrace.snoc ih ⟨hS.1, ⟨m1, hm1, hLive1⟩, hS.2.2⟩
  exact PnlSolventDispatch.agaveTrace_preserves_pnlSolvent hPnlTr hPnl0 hCoh0

/-- **END-TO-END GAPS A + B + C THEOREM (`realTrace_from_createMarket_honestKeeper_ins5000_noloss`)**:
    Starts directly from a compiled `Op 2 CreateMarket` transaction (`cPre → c0`) followed by ANY
    honest-keeper `PercolatorKeeperSolventAgaveTrace` (`c0 → cN`):
    - **ZERO assumed `ChainMktCreationRules`** (derived directly from compiled `Op 2 CreateMarket` — Gap B!),
    - **ZERO assumed `ChainMktPnlSolventInv df cN`** (inductively preserved across ALL 21 compiled opcodes — Gap A!),
    - **Non-flat refreshed-snapshot zero-loss at arbitrary standing `OI > 0`** (Gap C: NO flat required!),
    - **Unrefreshed mid-flight backing bound**: whenever `insFronted > 0`, `realizedPool = 0` and
      `(totalPosPnl + insFronted) * D_PNL ≤ unrealLong + unrealShort`! -/
theorem realTrace_from_createMarket_honestKeeper_ins5000_noloss
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {cPre cN : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {mktG : Pubkey} {pflKeys0 : List Pubkey} {sPost : SvmState}
    {aG0 aGN : ChainAcct}
    (hNd0 : pflKeys0.Nodup)
    (hCover0 : ∀ pKey p, cPre.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pKey ∈ pflKeys0)
    (hNoLegsPre : ∀ pKey p, cPre.accts pKey = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat, acctLegActive p i ≠ 0 → acctLegMarket p i ≠ mktG)
    (hNewKey : ∀ h1 : 1 < metas.length, (metas[1]'h1).key = mktG)
    (hBCreate : AgaveTxBounds cPre metas signers ix)
    (hOkCreate : Program.handleCreateMarket ACC_MEM_LO
      (serializeTxWithCpi cPre metas signers ix df.percProgId defaultCpiHandler) = .ok () sPost)
    (hInv0 : ChainGlobalInv df (commitTx cPre metas signers sPost))
    (hG0 : (commitTx cPre metas signers sPost).accts mktG = some aG0)
    (hDexG0 : acctMktDex aG0 = df.dexKey)
    (hAct0 : acctMktStatus aG0 = STATUS_ACTIVE)
    (hF0 : acctMktInsFronted aG0 = 0)
    (hTr : PercolatorKeeperSolventAgaveTrace df tcb allowedSigners allowedInboundPdas mktG
      (commitTx cPre metas signers sPost) cN)
    (hGN : cN.accts mktG = some aGN) :
    ChainGlobalInv df cN ∧
    ChainMktCreationRules df cN mktG ∧
    acctMktStatus aGN = STATUS_ACTIVE ∧
    (acctMktBuffer aG0).toNat ≤ (acctMktBuffer aGN).toNat ∧
    ((acctMktAdlLong aG0).toNat ≤ (acctMktAdlLong aGN).toNat ∧
     (acctMktAdlShort aG0).toNat ≤ (acctMktAdlShort aGN).toNat ∧
     (acctMktAdlLong aG0 = ADL_ONE → acctMktAdlLong aGN = ADL_ONE) ∧
     (acctMktAdlShort aG0 = ADL_ONE → acctMktAdlShort aGN = ADL_ONE)) ∧
    (acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat ≤
      (acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat ∧
    (∃ pflKeysN,
      ChainMktPnlSolventInv df cN mktG pflKeysN ∧
      ProofC_WindDownLiveness.ChainMktLegCoherent df cN mktG ∧
      -- 1. Unrefreshed mid-flight backing at ANY state (`OI > 0`, `F_N > 0`):
      (0 < (acctMktInsFronted aGN).toNat →
        acctMktRealizedPool aGN = 0 ∧
        (((acctMktTotalPosPnl aGN).toNat : Int) + (acctMktInsFronted aGN).toNat) * D_PNL ≤
          sumChainLegsInt (legSideUnrealInt df cN mktG SIDE_LONG (acctMktKLong aGN).toNat) MAX_LEGS.toNat pflKeysN +
          sumChainLegsInt (legSideUnrealInt df cN mktG SIDE_SHORT (acctMktKShort aGN).toNat) MAX_LEGS.toNat pflKeysN) ∧
      -- 2. Non-flat refreshed-snapshot zero-loss at ARBITRARY standing `OI > 0` (Gap C):
      ((∀ pKey ∈ pflKeysN, ∀ p, cN.accts pKey = some p →
          isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
          ∀ i < MAX_LEGS.toNat,
            acctLegActive p i ≠ 0 → acctLegMarket p i = mktG → acctLegSide p i = SIDE_LONG →
            (acctLegEntryK p i).toNat = (acctMktKLong aGN).toNat) →
       (∀ pKey ∈ pflKeysN, ∀ p, cN.accts pKey = some p →
          isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
          ∀ i < MAX_LEGS.toNat,
            acctLegActive p i ≠ 0 → acctLegMarket p i = mktG → acctLegSide p i = SIDE_SHORT →
            (acctLegEntryK p i).toNat = (acctMktKShort aGN).toNat) →
        acctMktInsFronted aGN = 0 ∧
        (acctMktTotalPosPnl aGN).toNat ≤ (acctMktRealizedPool aGN).toNat ∧
        acctMktCumRepaid aGN = acctMktCumFronted aGN ∧
        (acctMktInsurance aG0).toNat ≤ (acctMktInsurance aGN).toNat) ∧
      -- 3. Flat-market zero-loss corollary:
      (acctMktRawBasisLong aGN = 0 → acctMktRawBasisShort aGN = 0 →
        acctMktInsFronted aGN = 0 ∧
        (acctMktTotalPosPnl aGN).toNat ≤ (acctMktRealizedPool aGN).toNat ∧
        acctMktCumRepaid aGN = acctMktCumFronted aGN ∧
        (acctMktInsurance aG0).toNat ≤ (acctMktInsurance aGN).toNat)) := by
  let c0 := commitTx cPre metas signers sPost
  have ⟨hRules0, hPnl0, hCoh0⟩ :=
    PnlSolventDispatchA.op2_createMarket_establishes_pnlSolvent_and_creationRules
      hNd0 hCover0 hNoLegsPre hNewKey hBCreate hOkCreate
  have hKAgTr := keeperSolventTrace_to_keeperGuardedAgaveTrace hTr
  have ⟨hInvN, hRulesN, hStN, hBufN, hAdlN, hInsEqN, hFlatFn⟩ :=
    realTrace_honestKeeper_zero_bad_debt_zero_buffer_charge_ins5000_noloss
      hDisp hAvoid hKAgTr hInv0 hRules0 hG0 hDexG0 hAct0 hF0 hGN
  have e0 : c0.acctOrEmpty mktG = aG0 := by unfold Chain.acctOrEmpty; rw [hG0]
  have hSt0 : chainMktStatus c0 mktG = STATUS_ACTIVE := by unfold chainMktStatus; rw [e0]; exact hAct0
  have hDex0 : chainMktDex c0 mktG = df.dexKey := by unfold chainMktDex; rw [e0]; exact hDexG0
  obtain ⟨pflKeysN, hPnlN, hCohN⟩ :=
    keeperSolventTrace_preserves_pnlSolvent hTr hInv0 hRules0 hSt0 hDex0 hPnl0 hCoh0
  have hLiveGN : isLiveMktAcct df.percProgId aGN := by
    rcases hRulesN with ⟨mN, hmN, hLN, _⟩; rw [hGN] at hmN; cases hmN; exact hLN
  have hDexGN : acctMktDex aGN = df.dexKey := by
    have hKTr := percolatorKeeperGuardedAgaveTrace_to_keeperRelTrace hKAgTr
    have hD := keeperRelTrace_preserves_dex hKTr hRules0 hSt0 hDex0
      (fun m0 hm0 => (hInv0.2.1 mktG m0 hm0).1) (fun m0 hm0 => (hInv0.2.1 mktG m0 hm0).2.1)
    unfold chainMktDex Chain.acctOrEmpty at hD; rw [hGN] at hD; exact hD
  obtain ⟨_, _, hMutexN, hCounterN⟩ := hInvN.2.1 mktG aGN hGN
  refine ⟨hInvN, hRulesN, hStN, hBufN, hAdlN, hInsEqN,
    ⟨pflKeysN, hPnlN, hCohN, ?_, ?_, fun hFL hFS => hFlatFn hPnlN hFL hFS⟩⟩
  · intro hFPos
    exact active_unrefreshed_fronted_backed_by_unrealized_losses hPnlN hGN hLiveGN hDexGN hStN hMutexN hFPos
  · intro hRefL hRefS
    have hF0Nat : (acctMktInsFronted aG0).toNat = 0 := by rw [hF0]; rfl
    have hCon : (acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat + 0 ≥
        (acctMktInsurance aG0).toNat + 0 + 0 := by omega
    exact active_refreshed_market_zero_fronted_full_pot_and_ins_noloss
      hPnlN hGN hLiveGN hDexGN hStN hRefL hRefS hMutexN hCounterN
      (acctMktInsurance aG0).toNat 0 0 0 hCon rfl rfl

end Percolator.Verify.ProofB_MarketIsolation
