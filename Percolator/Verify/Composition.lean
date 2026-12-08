/-
  Percolator.Verify.Composition
  Generic Composition & Headline Exports over `Percolator.Verify.Promises`:
    - `dispatch_summary` (`HandlerFrames.dispatch_chainStepSummary` across all 21 live opcodes
      + dead opcodes on compiled `Percolator.Program.dispatch` under W2 `CpiPolicyAgave`),
    - `onCurve_userNeverSigns` (Ed25519 off-curve separation for arbitrary non-signing owners),
    - `bounty_not_claimable` (generic multi-market + idle-portfolio custody & solvency corollary
      parameterized by arbitrary `df : DeploymentFacts` and `tcb : PercolatorTCB`),
    - `nonvacuous_agave_matcher_cpi` (0-hypothesis `CpiPolicyAgave` matcher witness),
    - `export` block re-exporting all PDD headline theorems from `Percolator.Verify.Promises`.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 unconstrained existentials, 0 `UserSecurity.*` references.
-/
import Percolator.Verify.HandlerFrames
import Percolator.Verify.Promises
import Percolator.Verify.ChainPnlSolventRefreshed
import Percolator.Verify.PnlSolventDispatch
import Percolator.Verify.KeeperCadenceBridge
import Percolator.Verify.ResolveToWithdrawBridge
import Percolator.Verify.Op23LegCoherent
import Percolator.Verify.CrossMarginWindDown
import Percolator.Verify.ConstructiveOutageExit
import Percolator.Verify.T11InsLateFloor
import Percolator.Verify.T12TriggerPrice
import Percolator.Verify.ProofDChainTrace
import Percolator.Verify.WindDownReachabilityFinal

namespace Percolator.Verify.Composition

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Percolator.Verify.Promises

/-! ===========================================================================
    SECTION 1: GENERIC DISPATCH & SIGNER DISCHARGE
    =========================================================================== -/

/-- Master dispatch soundness (`PercolatorDispatchStepSummary`) across all live opcodes,
    dead opcodes, and arbitrary W2 `CpiPolicyAgave` external matchers on Op 23. -/
theorem dispatch_summary (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump) :
    PercolatorDispatchStepSummary df tcb :=
  HandlerFrames.dispatch_chainStepSummary df tcb

/-- Any non-signing on-curve user satisfies `UserNeverSigns` whenever `¬ allowedSigners u`. -/
theorem onCurve_userNeverSigns
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {u : Pubkey}
    (hNoSig : ¬ allowedSigners u) (hOnCurve : ¬ tcb.isOffCurve u) :
    UserNeverSigns tcb allowedSigners allowedInboundPdas u :=
  ⟨hNoSig, Or.inl hOnCurve⟩

/-! ===========================================================================
    SECTION 2: GENERIC CUSTODY & SOLVENCY COROLLARY (`bounty_not_claimable`)
    =========================================================================== -/

/-- **Generic Multi-Market & Idle-Portfolio Custody Corollary (`bounty_not_claimable`)**:
    Over ANY `PercolatorAgaveTrace` on arbitrary `(df : DeploymentFacts)` and
    `(tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)` where
    `bountyOwner ≠ Pubkey.zero` never signs (`UserNeverSigns`) and inbound PDAs avoid
    `df.vaultPdaKey`:
    1. **Global 5-bucket vault solvency** (`C+I+R+F+B = V ≤ T_actual`) holds at `cN`.
    2. **Market 1 Insurance Custody**: `insuranceAuth` & `maxFrontBps` remain frozen
       and `Mkt.insurance` cash balance can never shrink (`I_0 ≤ I_N`) when `maxFrontBps = 0`
       and `insuranceAuth = bountyOwner`.
    3. **Market 2 Insurance Custody**: `insuranceAuth` & `maxFrontBps` remain frozen
       and `Mkt.insurance` cash balance can never shrink (`I_0 ≤ I_N`) when `maxFrontBps = 0`
       and `insuranceAuth = bountyOwner`.
    4. **Loose Idle Portfolio**: stays live with `matcherCtx = 0`, all 8 leg slots inactive,
       and non-decreasing quote capital (`cap₀ ≤ capₙ`). -/
theorem bounty_not_claimable
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 cN : Chain} {bountyOwner mkt1 mkt2 loosePfl : Pubkey}
    {m1_0 m1_N m2_0 m2_N p3_0 : ChainAcct}
    (hInbound : InboundPdasAvoidVault df allowedInboundPdas)
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hNever : UserNeverSigns tcb allowedSigners allowedInboundPdas bountyOwner)
    (hOwnerNZ : bountyOwner ≠ Pubkey.zero)
    -- Market 1 initial state (Insurance Auth)
    (hM1_0 : c0.accts mkt1 = some m1_0) (hLiveM1_0 : isLiveMktAcct df.percProgId m1_0)
    (hAuth1 : acctMktInsuranceAuth m1_0 = bountyOwner)
    (hMax1 : acctMktMaxFrontBps m1_0 = 0)
    (hM1_N : cN.accts mkt1 = some m1_N) (hLiveM1_N : isLiveMktAcct df.percProgId m1_N)
    -- Market 2 initial state (Insurance Auth)
    (hM2_0 : c0.accts mkt2 = some m2_0) (hLiveM2_0 : isLiveMktAcct df.percProgId m2_0)
    (hAuth2 : acctMktInsuranceAuth m2_0 = bountyOwner)
    (hMax2 : acctMktMaxFrontBps m2_0 = 0)
    (hM2_N : cN.accts mkt2 = some m2_N) (hLiveM2_N : isLiveMktAcct df.percProgId m2_N)
    -- Idle Loose Portfolio initial state
    (hP3 : c0.accts loosePfl = some p3_0)
    (hLiveP3 : isLivePflAcct df.percProgId p3_0)
    (hDexP3 : acctPflDex p3_0 = df.dexKey)
    (hOwnP3 : acctPflOwner p3_0 = bountyOwner)
    (hNoMatcherP3 : acctPflMatcherCtx p3_0 = Pubkey.zero)
    (hIdleP3 : ∀ i < MAX_LEGS.toNat, acctLegActive p3_0 i = 0) :
    ChainDexConserved df cN ∧
    (acctMktInsuranceAuth m1_N = bountyOwner ∧
     (acctMktInsurance m1_0).toNat ≤ (acctMktInsurance m1_N).toNat) ∧
    (acctMktInsuranceAuth m2_N = bountyOwner ∧
     (acctMktInsurance m2_0).toNat ≤ (acctMktInsurance m2_N).toNat) ∧
    (∃ p3_N, cN.accts loosePfl = some p3_N ∧
      isLivePflAcct df.percProgId p3_N ∧
      acctPflOwner p3_N = bountyOwner ∧
      acctPflDex p3_N = df.dexKey ∧
      acctPflMatcherCtx p3_N = Pubkey.zero ∧
      (acctPflCapital p3_0).toNat ≤ (acctPflCapital p3_N).toNat ∧
      (∀ i < MAX_LEGS.toNat, acctLegActive p3_N i = 0)) := by
  have hDisp := dispatch_summary df tcb
  have ⟨hCons, hIdle⟩ := deposit_credited_and_vault_solvent hDisp hInbound hTr hInv0
  have hP1 := (lp_no_dilution_or_self_trade_drain hDisp hInbound hTr hInv0
    (by rw [hAuth1]; exact hNever) hM1_0 hLiveM1_0 hM1_N hLiveM1_N).1
  have hP2 := (lp_no_dilution_or_self_trade_drain hDisp hInbound hTr hInv0
    (by rw [hAuth2]; exact hNever) hM2_0 hLiveM2_0 hM2_N hLiveM2_N).1
  exact ⟨hCons,
    ⟨hP1.2.1.trans hAuth1, hP1.2.2.2.1 hMax1 (by rw [hAuth1]; exact hOwnerNZ)⟩,
    ⟨hP2.2.1.trans hAuth2, hP2.2.2.2.1 hMax2 (by rw [hAuth2]; exact hOwnerNZ)⟩,
    hIdle bountyOwner loosePfl p3_0
      hNever hP3 hLiveP3 hDexP3 hOwnP3 hNoMatcherP3 hIdleP3⟩

/-- **Generic `maxFrontBps ≤ 5000` Instantaneous 50% Floor, Unrefreshed Backing & Refreshed
    Zero-Loss Corollary (`bounty_not_claimable_maxFront5000`)**:
    Parameterized by arbitrary `DeploymentFacts` (no deployment-specific constants):
    for any active market with `maxFrontBps ≤ 5000`, `ChainMktPnlSolventInv`, `ChainMktPotMutex`,
    and non-decreasing NAV per share `I0 * SN ≤ (IN + FN) * S0` (`FN` within cap):
    1. Instantaneous 50% liquid cash floor at ANY state (`I0 * SN ≤ 2 * IN * S0`);
    2. Whenever `0 < FN` (unrefreshed, `OI > 0`), `realizedPool = 0` and every fronted dollar
       is backed by live unrealized loser debts `(totalPosPnl + FN) * D_PNL ≤ unrealLong + unrealShort`;
    3. At ANY refreshed snapshot (`entryK = kSide`, arbitrary standing `OI > 0` — NO flat required!),
       `FN = 0`, `totalPosPnl ≤ realizedPool`, `I0 * SN ≤ IN * S0`, and every LP share `sh` has
       `(sh * I0) / S0 ≤ (sh * IN) / SN`. -/
theorem bounty_not_claimable_maxFront5000
    {df : DeploymentFacts} {cN : Chain} {mktKey : Pubkey} {pflKeys : List Pubkey} {mN : ChainAcct}
    {maxFrontBps I0 S0 SN : Nat}
    (hBps : maxFrontBps ≤ 5000) (hS0 : 0 < S0) (hSN : 0 < SN)
    (hMN : cN.accts mktKey = some mN) (hLN : isLiveMktAcct df.percProgId mN)
    (hDexN : acctMktDex mN = df.dexKey) (hActN : acctMktStatus mN = STATUS_ACTIVE)
    (hPnlSolv : ChainPnlSolvent.ChainMktPnlSolventInv df cN mktKey pflKeys)
    (hMutex : ChainMktPotMutex df.percProgId mN)
    (hNav : I0 * SN ≤ ((acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat) * S0)
    (hCap : (acctMktInsFronted mN).toNat * 10_000 ≤
      ((acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat) * maxFrontBps) :
    I0 * SN ≤ 2 * (acctMktInsurance mN).toNat * S0 ∧
    (0 < (acctMktInsFronted mN).toNat →
      acctMktRealizedPool mN = 0 ∧
      (((acctMktTotalPosPnl mN).toNat : Int) + (acctMktInsFronted mN).toNat) * ChainPnlSolvent.D_PNL ≤
        ChainPnlSolvent.sumChainLegsInt (ChainPnlSolvent.legSideUnrealInt df cN mktKey SIDE_LONG (acctMktKLong mN).toNat) MAX_LEGS.toNat pflKeys +
        ChainPnlSolvent.sumChainLegsInt (ChainPnlSolvent.legSideUnrealInt df cN mktKey SIDE_SHORT (acctMktKShort mN).toNat) MAX_LEGS.toNat pflKeys) ∧
    ((∀ pKey ∈ pflKeys, ∀ p, cN.accts pKey = some p →
        isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
        ∀ i < MAX_LEGS.toNat,
          acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_LONG →
          (acctLegEntryK p i).toNat = (acctMktKLong mN).toNat) →
     (∀ pKey ∈ pflKeys, ∀ p, cN.accts pKey = some p →
        isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
        ∀ i < MAX_LEGS.toNat,
          acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_SHORT →
          (acctLegEntryK p i).toNat = (acctMktKShort mN).toNat) →
      acctMktInsFronted mN = 0 ∧
      (acctMktTotalPosPnl mN).toNat ≤ (acctMktRealizedPool mN).toNat ∧
      I0 * SN ≤ (acctMktInsurance mN).toNat * S0 ∧
      ∀ sh : Nat, (sh * I0) / S0 ≤ (sh * (acctMktInsurance mN).toNat) / SN) := by
  refine ⟨(ChainPnlSolvent.maxFront5000_bounty_not_claimable_arith hBps hS0 hSN hNav hCap).1,
    fun hFPos => ChainPnlSolvent.active_unrefreshed_fronted_backed_by_unrealized_losses
      hPnlSolv hMN hLN hDexN hActN hMutex hFPos,
    fun hRefL hRefS => ChainPnlSolvent.active_refreshed_multi_lp_zero_loss_per_share
      hS0 hSN hPnlSolv hMN hLN hDexN hActN hRefL hRefS hMutex hNav⟩

/-! ===========================================================================
    SECTION 3: NON-VACUITY `CpiPolicyAgave` EXTERNAL MATCHER WITNESS
    =========================================================================== -/

/-- **0-Hypothesis `CpiPolicyAgave` External Matcher Non-Vacuity Witness**:
    Confirms a concrete external matcher CPI handler exists that satisfies `CpiPolicyAgave`
    for any `percProgId` (mutating lamports + reallocating `+10,240 B` + passing
    `validateMatcherHeader` / `validateMatcherLeg`). -/
theorem nonvacuous_agave_matcher_cpi (percProgId : Pubkey) :
    ∀ (execPrice fillQty : UInt64),
      CpiPolicyAgave percProgId
        (HandlerFramesC.agaveReallocLamportMatcherCpi execPrice fillQty) :=
  fun execPrice fillQty =>
    HandlerFramesC.agaveReallocLamportMatcherCpi_satisfies_cpiPolicyAgave
      percProgId execPrice fillQty

/-! ===========================================================================
    SECTION 4: PDD HEADLINE THEOREM EXPORTS (RE-EXPORTED FROM `Promises`)
    =========================================================================== -/

export _root_.Percolator.Verify.Promises (
  op0_initDex_vaultPda_derived_and_offCurve
  op4_updateOracle_exact_k_direction_and_funding
  op4_updateOracle_fundingCfg0_zero_funding
  kernel_syncLegMargins_active_margin_spec
  kernel_tradeCore_effQtyPos_spec
  verifyLegFreshAgainstMkt_active_margin_ge_minMm
  op14_startWindDown_succeeds
  p8_all_outage_exit_ops_constructive
  p8_winddown_progress_liveness_bounded_steps
  p8_winddown_activeLegs_bounded_termination
  change1_winddown_step_progress
  pot_mutex_insurance_waits_for_losers_trace
  buffer_law_only_auth_or_own_market_shortfall
  front_counter_exact_until_resolution_trace
  bankruptcy_waterfall_end_to_end_promise
  change1_winddown_bounded_termination_promise
  compiled_creditSatGain_exact
  compiled_creditMarketFromLoser_senior_repayment
  compiled_realizeWinnerPnl_exact_payout_and_fronting_guards
  compiled_creditMarketFromLoser_preserves_frontCounter
  compiled_realizeWinnerPnl_preserves_frontCounter
  compiled_writeOffShortfall_nonBankrupt_fails
  compiled_writeOffShortfall_buffer_charge_exact
  compiled_initPool_checks
  combined_core_and_module_unconditional_cash_floor
  pv_setVaultMatcher_dex_pinned
  pv_takeoverLiquidate_dex_pinned
  pv_verifyLegMarketEntry_margin_ge_minMm
  amm_quote_dex_pinned
  amm_unauthenticated_op2_no_vol_mutation
  amm_post_adl_mode4_not_reducing
  nextReserveRateU64_ratchet_bounded_2x
  nextReserveRateU64_dust_bid_decays
  limitMatcher_fillOrders_authenticates_lpPfl_and_caller
  limitMatcher_cross_owner_grief_impossible
)

export _root_.Percolator.Verify.T10 (
  change3_k_scale_reduced_roundtrip_bleed_bound
  compiled_applySidePay_roundtrip_bleed_bound
)

export _root_.Percolator.Verify.PnlSolventDispatch (
  dispatch_preserves_pnlSolvent
  agaveStep_preserves_pnlSolvent
  agaveTrace_preserves_pnlSolvent
  from_createMarket_agaveTrace_establishes_and_preserves_pnlSolvent
)

export _root_.Percolator.Verify.KeeperCadenceBridge (
  k5_compound_move_bound
  adverse_loss_le_lockedMm_unreduced
  adverse_loss_le_lockedMm_reduced_adl
  compiled_settleAndRefreshLeg_zero_shortfall_of_keeper_cadence
  stepHonestKeeper_of_keeper_cadence
  keeperGuardedStep_of_keeper_cadence
)

export _root_.Percolator.Verify.ResolveToWithdrawBridge (
  op17_claimResolved_exact_credit_and_withdrawReady
  resolved_claim_then_withdraw_exact_token_delta
  winddown_to_resolve_claim_withdraw_full_exit
)

export _root_.Percolator.Verify.CrossMarginWindDown (
  op13_clearDeadLeg_crossMargin_trailing_succeeds
  op10_probeBankrupt_succeeds
  crossMargin_winddown_joined_progress_and_termination
)

export _root_.Percolator.Verify.T11LateFloor (
  ins35_guarded_deposit_preserves_cap
  ins35_guarded_deposit_nav_nondec
  late_depositor_unconditional_cash_floor
  compiled_handleDeposit_rejects_nonActive_and_overCap
  compiled_initPool_binds_cooldown_seed
)

export _root_.Percolator.Verify.Op23LegCoherent (
  op23_tradeWithMatcher_preserves_sideRawSumInv_and_legCoherent
  dispatch_preserves_sideRawSumInv_and_legCoherent
  agaveTrace_preserves_sideRawSumInv_and_legCoherent
  agaveTrace_discharges_pflLegsClean
  op0_initDex_agaveTrace_discharges_pflLegsClean
)

export _root_.Percolator.Verify.ConstructiveOutageExit (
  op14_startWindDown_chain_step
  constructive_stale_market_exit_single_market
  constructive_stale_market_exit_cross_margin
)

export _root_.Percolator.Verify.T12TriggerPrice (
  computeTriggerExecPrice_spec
  computeTriggerExecPrice_zero_slippage_exact_mark
  computeTriggerExecPrice_band_clamped
)

export _root_.Percolator.Verify.ProofDChainTrace (
  proofD_chainTrace_unconditional_cash_floor
  proofD_chainTrace_ins5000_any_state_floor
  proofD_chainTrace_ins5000_zero_loss_per_share_when_refreshed
)

export _root_.Percolator.Verify.WindDownReachabilityFinal (
  crossMarginWindDownReadyInv_reachable_from_genesis
  agaveTrace_preserves_lifecycleInv
)

end Percolator.Verify.Composition
