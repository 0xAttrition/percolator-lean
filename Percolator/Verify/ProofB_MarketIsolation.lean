/-
  Percolator.Verify.ProofB_MarketIsolation — Proof B: Explicit Two-Market Isolation (`mktE` vs `mktG`)
  Closes `/tmp/perc.md` §3 Proof B (lines 31 & 42–47), naming BOTH hostile `mktE` and healthy `mktG` (`mktE ≠ mktG`):
  1. `MarketTargetsOnly` / `AgaveStepTargetsOnly`: steps targeting at most `mktE` (all 15 single-market `E` ops
     incl. `Trade` & `TradeWithMatcher` batches on `mktE`).
  2. `hostile_market_E_step_preserves_good_market_G`: single-step frame preserving `mktG` (all 10 fields),
     cross-margined Bob's `mktG` leg at `slotG` (all 6 fields), and pure-`G` Alice.
  3. `hostile_E_only_trace_preserves_G_and_bob_leg`: `LeanSVM.Verify.disjoint_market_frame_lift` on `mktE`-only traces.
  4. `two_market_isolation_E_vs_G_trace`, `mainnet_two_market_isolation_E_vs_G_trace`, &
     `mainnet_frozen_loaderLinked_two_market_isolation_E_vs_G_trace`: all-sequences mixed-trace isolation & W4 lifts.
  5. `keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace`,
     `mainnet_keeper_hypothesis_isolation_E_vs_G_trace`, &
     `mainnet_frozen_loaderLinked_keeper_hypothesis_isolation_E_vs_G_trace`: Proof B Step 3 / Change 4
     pure market-`G`-only keeper-hypothesis corollary (0 shortfall, 0 buffer charges & non-decreasing buffer,
     0 ADL dilution, and no bad-debt buffer-charge wind-down).
  Pure Lean 4 Core (`[propext, Classical.choice, Quot.sound]`): 0 `sorry`, 0 `axiom`, 0 warnings, 0 heartbeat bumps.
-/
import LeanSVM.Verify.ProgramTrace
import Percolator.Verify.Spec
import Percolator.Verify.Promises
import Percolator.Verify.Composition

namespace Percolator.Verify.ProofB_MarketIsolation

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.Promises
open Percolator.Verify.MainnetFacts Percolator.Verify.Composition

/-! ### Section 1: Explicit `MarketTargetsOnly` Predicate & `mktG` / Bob-Leg Projections -/

/-- Portfolio step event targets at most hostile market `mktE` (never any distinct market `mktG ≠ mktE`). -/
def EventTargetsOnlyMkt (mktE : Pubkey) : BoundedStepEvent → Prop
  | .noop | .deposit _ | .withdraw _ => True
  | .refreshLeg m _ _ _ | .signedTrade m _ _ _ _ _ _ _ | .liquidation m _ _ _
  | .clearDeadLeg m _ _ _ | .claimResolved m _ _ _ _ _ => m = mktE
  | .matcherTrade legs _ => ∀ l ∈ legs, l.mktKey = mktE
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
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, hLM, hOth, _, _⟩
    rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hOth slotG hSlotG fun h => hMktNe (hLM.symm.trans (h ▸ hMktG))⟩
  | signedTrade m _ _ _ _ _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, m1, hm1, _, _, _, _, _, _, _, _, hOthMid⟩
    rw [hP1] at h1; cases h1; rw [hE1] at hm1; cases hm1; exact ⟨a2, h2, hL2, hD2, hO2, hOthMid slotG hSlotG hActG (by rw [hMidG]; exact hMidNe.symm)⟩
  | matcherTrade legs _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; rcases hVal with ⟨_, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, _, _, _, hOthMids⟩
    rw [hP1] at h1; cases h1; refine ⟨a2, h2, hL2, hD2, hO2, hOthMids slotG hSlotG hActG fun l hl m1 hm1 => ?_⟩
    rw [hOnly l hl, hE1] at hm1; cases hm1; rw [hMidG]; exact hMidNe.symm
  | liquidation m _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, hLM, hOth, _⟩
    rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hOth slotG hSlotG fun h => hMktNe (hLM.symm.trans (h ▸ hMktG))⟩
  | clearDeadLeg m _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, hLM, hOth, _, _⟩
    rw [hP1] at h1; cases h1; exact ⟨a2, h2, hL2, hD2, hO2, hOth slotG hSlotG fun h => hMktNe (hLM.symm.trans (h ▸ hMktG))⟩
  | claimResolved m _ _ _ _ _ =>
    dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨_, _, _, _, _, _, _, _, a1, a2, h1, h2, _, hL2, hD2, hO2, _, hLM, hOth, _, _⟩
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
  | matcherTrade _ isTaker =>
    rcases hVal with ⟨_, _, p1, _, h1, _, _, _, _, _, hTak, hLp, _⟩; rw [hA1] at h1; cases h1
    cases isTaker; exact absurd hNoMatcher (hLp rfl); exact absurd (hTak rfl) hNoSig
  | refreshLeg m s _ _ => dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨hLt, _, _, _, _, _, p1, _, h1, _, _, _, _, _, hAct, hLM, _⟩; rw [hA1] at h1; cases h1; exact absurd hLM (hNoLegE s hLt hAct)
  | liquidation m s _ _ => dsimp only [EventTargetsOnlyMkt] at hOnly; subst hOnly; rcases hVal with ⟨hLt, _, _, _, _, _, _, p1, _, h1, _, _, _, _, _, hAct, hLM, _⟩; rw [hA1] at h1; cases h1; exact absurd hLM (hNoLegE s hLt hAct)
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
      ∃ p2, c2.accts pKey = some p2 ∧ isLivePflAcct df.percProgId p2 ∧ BobLegGFieldsEq p1 p2 slotG) ∧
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
    exact ⟨p2, hP2, hLiveP2, bobLegGFieldsEq_of_legBytesEq hLegEq⟩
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
      ∃ p2, c2.accts pKey = some p2 ∧ isLivePflAcct df.percProgId p2 ∧ BobLegGFieldsEq p1 p2 slotG) ∧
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
      (acctPflCapital a0).toNat ≤ (acctPflCapital aN).toNat ∧ (∀ i < MAX_LEGS.toNat, acctLegActive aN i = 0))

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
      (hGPres := fun _ _ h h1 => h h1) (percolatorAgaveTrace_to_relTrace hTr) (fun a h => hInv0.2 mktG a h)
  have ⟨hAdlGN, hMaxGN, hPotGN, hFcGN⟩ := hMktGInvN aGN hGN
  have ⟨hConsN, hIdleAlice⟩ := deposit_credited_and_vault_solvent hDisp hAvoid hTr hInv0
  obtain ⟨L, hFwLe, hZeroCont, _⟩ := cross_market_rug_isolation hDisp hAvoid hTr hInv0 hG0 hLiveG0 hDexG0 hGN hLiveGN
  obtain ⟨⟨steps, hBufLed, hBufAll, hBufTrace⟩, _⟩ := buffer_law_only_auth_or_own_market_shortfall hDisp hAvoid hTr
  have ⟨hBufAuthEq, hBufMono⟩ := hBufTrace mktG aG0 aGN hG0 hLiveG0 hGN hLiveGN
  refine ⟨⟨hConsN, hAdlGN, hMaxGN, hPotGN hLiveGN, hFcGN hLiveGN⟩, ?_, ?_, ?_, ?_, hIdleAlice⟩
  · intro c1 c2 _ w mE1 mG1 hE1 hG1 hLiveG1 hMidNe hOnly
    have hS := hostile_market_E_step_preserves_good_market_G w hMktNe hE1 hG1 hLiveG1 hMidNe hOnly
    exact ⟨hS.1, hS.2.1, fun alicePfl hND => (hS.2.2.1 alicePfl hND).1⟩
  · refine ⟨L, fun r hr => ?_, L.bufChargeLe, hFwLe, hZeroCont⟩
    have hMktEq : r.mktKey = mktG := (L.recordsOk r hr).1
    exact ⟨hMktEq, fun hEqE => hMktNe (hEqE.symm.trans hMktEq)⟩
  · exact ⟨steps, hBufLed, fun e he a1 a2 h1 h2 => (hBufAll e he).2.1 mktG a1 a2 h1 h2, hBufAuthEq, hBufMono⟩
  · intro hNoInsSig
    have hLp := (lp_no_dilution_or_self_trade_drain hDisp hAvoid hTr hInv0 hNoInsSig hG0 hLiveG0 hGN hLiveGN).1
    exact ⟨hLp.1, hLp.2.1, hLp.2.2.2.1, hLp.2.2.2.2.1⟩

/-- Mainnet lift of `two_market_isolation_E_vs_G_trace`. -/
theorem mainnet_two_market_isolation_E_vs_G_trace
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {mktE mktG : Pubkey} {aG0 aGN : ChainAcct} (hMktNe : mktE ≠ mktG)
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0) (hG0 : c0.accts mktG = some aG0)
    (hLiveG0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG aG0) (hDexG0 : acctMktDex aG0 = MAINNET_DEX)
    (hGN : cN.accts mktG = some aGN) (hLiveGN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aGN) :
    TwoMarketIsolationBundle mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
      allowedSigners mainnetAllowedInboundPdas mktE mktG c0 cN aG0 aGN :=
  two_market_isolation_E_vs_G_trace (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault
    hMktNe hTr hInv0 hG0 hLiveG0 hDexG0 hGN hLiveGN

/-- W4 Frozen `LoaderLinkedTrace` lift of `mainnet_two_market_isolation_E_vs_G_trace`. -/
theorem mainnet_frozen_loaderLinked_two_market_isolation_E_vs_G_trace
    (hUnique : MainnetVaultUnique) {pdPerc pdOrac pdAmm pdRew : Pubkey}
    {execOfBytes : ByteArray → Ptr → SolanaM Unit} {elfBytes : ByteArray} {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct} {mktE mktG : Pubkey} {aG0 aGN : ChainAcct} (hMktNe : mktE ≠ mktG)
    (hTr : PercolatorLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hPd0 : c0.accts pdPerc = some a0) (hAllFrozen : mainnetAllProgramsFrozen c0 pdPerc pdOrac pdAmm pdRew)
    (hHolds0 : programDataHoldsElf elfBytes a0) (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size)
    (hExecElf : execOfBytes elfBytes = Program.dispatch) (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0)
    (hG0 : c0.accts mktG = some aG0) (hLiveG0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG aG0)
    (hDexG0 : acctMktDex aG0 = MAINNET_DEX) (hGN : cN.accts mktG = some aGN)
    (hLiveGN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aGN) :
    (∃ aN, cN.accts pdPerc = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf elfBytes aN ∧ liveElfBytes cN pdPerc = elfBytes) ∧
    TwoMarketIsolationBundle mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
      allowedSigners mainnetAllowedInboundPdas mktE mktG c0 cN aG0 aGN :=
  let ⟨hFrzN, _, hAg⟩ := mainnet_frozen_loaderLinked_promises hUnique hTr hPd0 hAllFrozen hHolds0 hExactSize hExecElf hInv0
  ⟨hFrzN, mainnet_two_market_isolation_E_vs_G_trace hUnique hMktNe hAg hInv0 hG0 hLiveG0 hDexG0 hGN hLiveGN⟩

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
        linkedOk := fun _ h => by cases h
        eventsOk := fun _ h => by cases h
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
        have ⟨hAdl1, hMaxFr1, _, _⟩ := hInv1.2 mktG a1 h1
        obtain ⟨e, heSrc, heMkt, heValid⟩ :=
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
          linkedOk := fun p hp => by
            rcases List.mem_append.mp hp with hL | hR
            · exact L1.linkedOk p hL
            · exact hStepPairsOk p hR
          eventsOk := fun ev hev => by
            rcases List.mem_append.mp hev with hL | hR
            · exact L1.eventsOk ev hL
            · have hEq : ev = e := List.mem_singleton.mp hR
              subst hEq; exact ⟨heMkt, heValid.1⟩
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
      have hAdlInvN := (hInvN.2 mktG aGN hGN).1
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
        · rcases hLaw.2 hLt with hAuthW | hOrph | ⟨r, hr, hMktEq, hSub, _⟩
          · exact Or.inl hAuthW
          · exact Or.inr hOrph
          · have h0 := hStepSf0 s hs r hr hMktEq
            rw [h0, Nat.zero_min] at hSub
            omega
  · rw [hGN] at hGN'; cases hGN'
    exact absurd hCl (isLiveMktAcct_not_closed hLiveGN)

/-- Mainnet lift of `keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace`. -/
theorem mainnet_keeper_hypothesis_isolation_E_vs_G_trace
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {mktE mktG : Pubkey} {aG0 aGN : ChainAcct} (hMktNe : mktE ≠ mktG)
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0) (hG0 : c0.accts mktG = some aG0)
    (hLiveG0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG aG0) (hDexG0 : acctMktDex aG0 = MAINNET_DEX)
    (hGN : cN.accts mktG = some aGN) (hLiveGN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aGN) :
    KeeperHypothesisIsolationBundle mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
      allowedSigners mainnetAllowedInboundPdas mktE mktG c0 cN aG0 aGN :=
  keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault
    hMktNe hTr hInv0 hG0 hLiveG0 hDexG0 hGN hLiveGN

/-- W4 Frozen `LoaderLinkedTrace` lift of `mainnet_keeper_hypothesis_isolation_E_vs_G_trace`. -/
theorem mainnet_frozen_loaderLinked_keeper_hypothesis_isolation_E_vs_G_trace
    (hUnique : MainnetVaultUnique) {pdPerc pdOrac pdAmm pdRew : Pubkey}
    {execOfBytes : ByteArray → Ptr → SolanaM Unit} {elfBytes : ByteArray} {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct} {mktE mktG : Pubkey} {aG0 aGN : ChainAcct} (hMktNe : mktE ≠ mktG)
    (hTr : PercolatorLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hPd0 : c0.accts pdPerc = some a0) (hAllFrozen : mainnetAllProgramsFrozen c0 pdPerc pdOrac pdAmm pdRew)
    (hHolds0 : programDataHoldsElf elfBytes a0) (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size)
    (hExecElf : execOfBytes elfBytes = Program.dispatch) (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0)
    (hG0 : c0.accts mktG = some aG0) (hLiveG0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG aG0)
    (hDexG0 : acctMktDex aG0 = MAINNET_DEX) (hGN : cN.accts mktG = some aGN)
    (hLiveGN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aGN) :
    (∃ aN, cN.accts pdPerc = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf elfBytes aN ∧ liveElfBytes cN pdPerc = elfBytes) ∧
    KeeperHypothesisIsolationBundle mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
      allowedSigners mainnetAllowedInboundPdas mktE mktG c0 cN aG0 aGN :=
  let ⟨hFrzN, _, hAg⟩ := mainnet_frozen_loaderLinked_promises hUnique hTr hPd0 hAllFrozen hHolds0 hExactSize hExecElf hInv0
  ⟨hFrzN, mainnet_keeper_hypothesis_isolation_E_vs_G_trace hUnique hMktNe hAg hInv0 hG0 hLiveG0 hDexG0 hGN hLiveGN⟩

end Percolator.Verify.ProofB_MarketIsolation
