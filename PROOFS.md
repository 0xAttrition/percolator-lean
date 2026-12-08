# `percolator-lean` Formal Verification Architecture & TCB Reference

Verification architecture, module dependency map, trusted computing base (TCB), and certified binary pipeline for `Percolator.Verify.*`.

---

## 1. Pure Lean 4 Kernel Standards & Build-Enforced Hygiene

Every theorem in `Percolator.Verify.*` is verified directly in the Lean 4 kernel (`leanprover/lean4:v4.36.0`) atop `LeanSVM.Verify` (`lean-svm`, pinned to `0bf03527d7fb8c0872b9dfb488f173766e93a1d6` in [`lakefile.toml`](lakefile.toml) / [`lake-manifest.json`](lake-manifest.json)), with build-time enforcement by [`Percolator.Verify.HygieneCheck`](Percolator/Verify/HygieneCheck.lean) (imported by the root [`Percolator.lean`](Percolator.lean) target):

- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` only (`0` custom axioms).
- **Proof discipline:** `0 sorry`, `0` compiler warnings, `0` `maxHeartbeats` bumps, `0 bv_decide`, `0 native_decide`.
- **Statement hygiene (`LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."`):** Fails `lake build` if any public or private theorem in `Percolator.Verify.*` introduces an unused or unconstrained existential binder (`∃ x, ...`) or non-standard axiom.
- **Record-field linkage (`Hygiene.auditRecordLinkage` / `auditRecordLinkageMulti`):** Audits `Spec.SettleRecord` (`valid` + `linkedToChain`, including portfolio `freeCap`), `Spec.CompiledLiqTriggerAndFee` (`valid` + `linkedToChain`), `Spec.MktValueEvent` (`valid`), and `Spec.MatcherTradeLeg` (`valid`) to ensure every record field is constrained against serialized chain bytes.
- **Scale:** 43 verification modules under `Percolator/Verify/` totaling **150,185 LoC** (**26,330** audited public + private theorems reported by `Hygiene.auditNamespace`).
- **End-to-end runtime verification:** **17/17** LiteSVM suites plus **61/61** Rust/LiteSVM `boring_tests` (`cargo test --manifest-path svm-runner/Cargo.toml --release`, both run automatically by `./scripts/build-and-test.sh`).

---

## 2. Verification Module Dependency Map (`Percolator/Verify/`)

```
LeanSVM.Verify ──► Assumptions ──┬──► Spec ──► KernelSpecs ──► HandlerFramesA/B/C ──► HandlerFrames ──┐
                        │        │      │          │                                                   │
                        │        │      │          ├──► ChainPnlSolvent ──► ChainPnlSolventRefreshed ──┤
                        │        │      │          │         └──► PnlSolventKernels ──► DispatchA/C &  │
                        │        │      │          │              Op10/11/12/13 ──► PnlSolventDispatch ┤
                        │        │      │          ├──► KeeperTraceAlgebra ──► KeeperCadenceBridge ────┤
                        │        │      │          ├──► ProofA_ExactRules ─────────────────────────────┤
                        │        │      │          └──► ProofC_WindDownLiveness ──► ProofC_Op12Liquidate
                        │        │      │                    ├──► Op23LegCoherent ─────────────────────┤
                        │        │      │                    ├──► CrossMarginWindDown ─────────────────┤
                        │        │      │                    └──► ResolveToWithdrawBridge ──► ConstructiveOutageExit
                        │        │      └──► T11InsuranceModule ──► T11InsLateFloor                    │
                        │        │               └──► ProofD_CalleeLinkedModules ──► ProofDChainTrace ─┼──► HygieneCheck
                        │        ├──► T2OutflowAuth ──► Liveness ─────────┐                            │   ▲
                        │        ├──► T5OracleAuth ───────────────────────┼──► Promises ──► Composition ──► ProofB_MarketIsolation
                        │        ├──► T6ShareMath ────────────────────────┤
                        │        ├──► T9RewardModule ──► T10Rounding ─────┤
                        │        └──► T12LimitMatcher ──► T12TriggerPrice ┘
                        │
   LeanSVM.Verify ──────┴──────────► T7BlackoutAndT8AmmEdge ──────────────┘
```

| Module | LoC | Role in Verification Stack |
|---|---:|---|
| [`Assumptions.lean`](Percolator/Verify/Assumptions.lean) | 467 | `PercolatorTCB`, `DeploymentFacts`, W1 `Ed25519CryptoAssumptions`, 136 B `Dex` / 464 B `Market` `FieldSpan` disjointness, dead-opcode rejection (`1, 3, 15, 18, 20, ≥ 26`), and `Percolator.Program` → `LeanSVM.Verify` bridges. |
| [`Spec.lean`](Percolator/Verify/Spec.lean) | 2,715 | 5-bucket `ChainDexConserved` (`C + I + R + F + B = V ≤ T`), `K_SCALE = 10_000` scaled `SettleRecord` (with `freeCap` linked to `acctPflCapital`) / `OracleMarkClamped`, `openExecSpreadCapBps = imBps - mmBps`, chain-linked `CompiledLiqTriggerAndFee`, `PflTotalLockedMmExact`, `MktBufferStepLaw` (unconditional bad-debt charge & zero-buffer wind-down flip), `MktValueEvent`, `MatcherTradeLeg` (with `clampSpread` & `mode = 4` net-open band), `BoundedStepEvent` (with opted-in `matcherCtx`/`matcherProg` & post-state leg constraints), `ChainStepSummary`. |
| [`KernelSpecs.lean`](Percolator/Verify/KernelSpecs.lean) | 18,712 | Compiled specs for internal core kernels (`creditMarketFromLoser`, `realizeFrontedPnl`, `realizeWinnerPnl`, `writeOffShortfall`, `creditTradeFee`, `settleFirewallLoss`, `applyAdlToSide`, `applySidePay` with `K_SCALE`, `applyExecSpread` with `imBps - mmBps`, `settleAndRefreshLeg`, `syncLegMargins`, `checkAllLegsFlatLoop`, `sweepResolvedDust`, `tradeCore`/`tradeNettedCore`, `PflTotalLockedMmExact`, `OtherMktLegsPres`). |
| [`T2OutflowAuth.lean`](Percolator/Verify/T2OutflowAuth.lean) | 658 | Compiled 5-site SPL outflow authorization (`Op 7, 9, 12, 21, 25` — including `bufferAuth`-signed `Op 25 WithdrawBuffer`) and `Op 12` mode 0/1 separation across all 21 live opcodes. |
| [`T5OracleAuth.lean`](Percolator/Verify/T5OracleAuth.lean) | 4,124 | Compiled `handleUpdateOracle` speed limit, directional `K_SCALE` `kLong`/`kShort`, external `(fundSign, fundE6)` funding cap & budget (`diff + fundE6 ≤ maxAllowed`), empty-market snap with zero funding, full compiled `OracleAdapter` PythV2 + `fundingCfg`-gated `computeCrankStep` verification, and dead-op rejection in `OracleAdapter` / `OracleAmmMatcher`. |
| [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean) | 463 | `PercolatorVault` anti-inflation (`DEAD_PV_SHARES = 1_000`), `SharePool` round-trip bounds, owner-gated withdraw, DEX pinning, and entry margin `≥ minMm`. |
| [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean) | 2,216 | `K = 4`, `K = 72`, `K = 90`, `K = 145`, and `K = 200` blackout/censorship survival bounds, `issue20_openSpreadCapBps_bounds` (`imBps - mmBps`), compiled `OracleAmmMatcher` quote edge/staleness bounds, DEX & immutable `lpPfl` pinning (`amm_op2_rejects_unpinned_portfolio`), unauthenticated vol invariance, and post-ADL mode-4 guard. |
| [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean) | 795 | `RewardModule` `xy=k` batch auction conservation, solvency, quiet-epoch cap, `2×` reserve ratchet bound, dust-bid decay, and SPL transfer proof. |
| [`T10Rounding.lean`](Percolator/Verify/T10Rounding.lean) | 2,636 | Compiled rounding monotonicity (`MathSpecs`), Change 3 `K_SCALE = 10_000` unreduced exactness, asymmetric zero-sum & compiled `applySidePay` reduced-side round-trip bleed bound (`change3_k_scale_reduced_roundtrip_bleed_bound`, `compiled_applySidePay_roundtrip_bleed_bound`), 100%-to-rewards `creditTradeFee`, exact winner payout, senior `insFronted` repayment, exact `min(sf, buffer)` shortfall charge, and exact `UInt64` front-counter preservation. |
| [`T11InsuranceModule.lean`](Percolator/Verify/T11InsuranceModule.lean) | 3,825 | Compiled `InsuranceModule` handler specs (`InitPool` 4-seed PDA binding `cooldownSlots` + `cooldownSlots ≤ 1_512_000`, `DEAD_INS_SHARES = 1_000`, `STATUS_ACTIVE` + `F ≤ maxFrontBps` + `isSigner receipt` on `magic = 0` deposit, unblocked cash-only withdraw) and coupled Core + `InsuranceModule` → `InsPoolStep` cash-floor theorem. |
| [`T11InsLateFloor.lean`](Percolator/Verify/T11InsLateFloor.lean) | 349 | Universal late-depositor cash-floor & guard proofs (`late_depositor_unconditional_cash_floor`, `compiled_handleDeposit_rejects_nonActive_and_overCap`, `compiled_initPool_binds_cooldown_seed`). |
| [`T12LimitMatcher.lean`](Percolator/Verify/T12LimitMatcher.lean) | 212 | `LimitMatcher` `Sysvar1nstructions` caller & `lpPfl` authentication, cross-owner grief impossibility, and symmetric OCO partial-fill cleanup. |
| [`T12TriggerPrice.lean`](Percolator/Verify/T12TriggerPrice.lean) | 238 | Compiled `LimitMatcher.computeTriggerExecPrice` exact fill-price specification (`computeTriggerExecPrice_spec`, `computeTriggerExecPrice_zero_slippage_exact_mark`, `computeTriggerExecPrice_band_clamped`). |
| [`Liveness.lean`](Percolator/Verify/Liveness.lean) | 6,046 | Constructive 1-tx `SanitizedTx` withdrawal (`ChainWithdrawReady`), active-leg margin `≥ minMm`, constructive single-tx success for `Op 14/13/16/17` (immediate wind-down `Op 13`, unconditional `insFronted = 0` in `Op 16`), bounded outage exit (`≤ OI₀ + 4` txs), Change 1 single-leg wind-down step progress & `activeLegs` bounded termination, and dead-market non-interference. |
| [`HandlerFramesA.lean`](Percolator/Verify/HandlerFramesA.lean) | 4,398 | Compiled `ChainStepSummary` + footprint frames (`HandlerFootprint`) for Ops `0, 2, 4, 5, 6, 7, 8, 9, 24, 25`. |
| [`HandlerFramesB.lean`](Percolator/Verify/HandlerFramesB.lean) | 13,794 | Compiled `ChainStepSummary` + footprint frames for Ops `10–14, 16–17` (`K_SCALE = 10_000`, `imBps - mmBps` spread cap, chain-linked flat liq fee, unconditional buffer-charge waterfall & zero-buffer wind-down flip, post-state `.refreshLeg`/`.clearDeadLeg`/`.claimResolved` constraints, `PflTotalLockedMmExact`). |
| [`HandlerFramesC.lean`](Percolator/Verify/HandlerFramesC.lean) | 7,343 | Compiled `ChainStepSummary` + footprint frames for Ops `19, 21, 22, 23` (direct `Op 19 CloseAccount`, `CpiPolicyAgave` + concrete realloc witness, opted-in `matcherCtx`/`matcherProg` identity, `clampSpread` & `mode = 4` open band, `PflTotalLockedMmExact`) + dead ops (`1, 3, 15, 18, 20, ≥ 26`). |
| [`HandlerFrames.lean`](Percolator/Verify/HandlerFrames.lean) | 284 | Master 21-opcode + dead-op `dispatch_chainStepSummary` discharging `PercolatorDispatchStepSummary` on `Percolator.Program.dispatch`. |
| [`ChainPnlSolvent.lean`](Percolator/Verify/ChainPnlSolvent.lean) | 2,150 | **Unified P&L Solvency Engine:** Signed unrealized P&L sum `sumChainLegsInt`, `ChainMktPnlSolventInv` preservation across frame/oracle/settle/trade/liq/close steps, and flat-market zero-loss theorem. |
| [`ChainPnlSolventRefreshed.lean`](Percolator/Verify/ChainPnlSolventRefreshed.lean) | 244 | **Non-Flat Refreshed Zero-Loss & Unrefreshed Backing:** `active_refreshed_market_zero_fronted_full_pot_and_ins_noloss` (arbitrary standing `OI > 0`), `active_unrefreshed_fronted_backed_by_unrealized_losses`, and `maxFront5000_bounty_not_claimable_arith`. |
| [`PnlSolventKernels.lean`](Percolator/Verify/PnlSolventKernels.lean) | 1,436 | Compiled SVM-level `ChainMktPnlSolventInv` kernel bridges for `settleAndRefreshLeg`, `applySidePay`, `applyAdlToSide`, `tradeCore`, and `tradeNettedCore`. |
| [`PnlSolventDispatchA.lean`](Percolator/Verify/PnlSolventDispatchA.lean) | 2,371 | Compiled `ChainMktPnlSolventInv` preservation for all 17 non-trade opcodes + `Op 4 UpdateOracle` + **`Op 2 CreateMarket` genesis** (`op2_createMarket_establishes_pnlSolvent_and_creationRules`) + `externalTx`/`slotTick`. |
| [`PnlSolventOp10.lean`](Percolator/Verify/PnlSolventOp10.lean) | 599 | Compiled `Op 10 RefreshLeg` (including `optFlag = 2`) `ChainMktPnlSolventInv` preservation. |
| [`PnlSolventOp11.lean`](Percolator/Verify/PnlSolventOp11.lean) | 1,506 | Compiled `Op 11 Trade` (modes `0..4`) `ChainMktPnlSolventInv` preservation. |
| [`PnlSolventOp12.lean`](Percolator/Verify/PnlSolventOp12.lean) | 873 | Compiled `Op 12 Liquidate` (Mode 0 Pure ADL & Mode 1 Takeover under `CpiPolicyAgave`) `ChainMktPnlSolventInv` preservation. |
| [`PnlSolventOp13.lean`](Percolator/Verify/PnlSolventOp13.lean) | 592 | Compiled `Op 13 ClearDeadLeg` (including `checkAllLegsFreshLoop`) `ChainMktPnlSolventInv` preservation. |
| [`PnlSolventDispatchC.lean`](Percolator/Verify/PnlSolventDispatchC.lean) | 12,216 | Compiled `Op 23 TradeWithMatcher` `k`-leg loop `ChainMktPnlSolventInv` preservation under `CpiPolicyAgave` + 21 single-market coherence bridges. |
| [`PnlSolventDispatch.lean`](Percolator/Verify/PnlSolventDispatch.lean) | 355 | Master 21-opcode + dead-op + `Op 2 CreateMarket` genesis induction (`dispatch_preserves_pnlSolvent`, `agaveTrace_preserves_pnlSolvent`, `from_createMarket_agaveTrace_establishes_and_preserves_pnlSolvent`). |
| [`KeeperTraceAlgebra.lean`](Percolator/Verify/KeeperTraceAlgebra.lean) | 880 | **Real-Trace Keeper Induction Engine (NO free `TraceLedger`):** Birth-frozen `ChainMktCreationRules`, per-step `StepHonestKeeper` / `StepRefreshedWithinFiveMoves` tied to `Spec.ChainStepSummary`, `KeeperGuardedStep`, and whole-trace `keeper_real_trace_zero_shortfall_buffer_ins_equity`. |
| [`KeeperCadenceBridge.lean`](Percolator/Verify/KeeperCadenceBridge.lean) | 796 | **General Keeper-Cadence → `StepHonestKeeper` Firewall Bridge:** Proves `ChainMktCreationRules` + per-leg `lockedMm` firewall + `≤ 5` clamped oracle/funding moves → compiled `settleAndRefreshLeg` `shortfall = 0` → `StepHonestKeeper` / `KeeperGuardedStep` (unreduced & post-ADL reduced). |
| [`Promises.lean`](Percolator/Verify/Promises.lean) | 4,274 | Constructive `InitDex` genesis, trace folds, tightened `NonSignerStepAllowed` / `BoundedLedgerChain` (post-state leg constraints, chain-linked liquidation & `SettleRecord.freeCap`, opted-in matcher identity, `PflTotalLockedMmExact`, unconditional buffer law), whole-trace `PotMutex`, Change 1 wind-down termination, and W1/W4 lifts. |
| [`Composition.lean`](Percolator/Verify/Composition.lean) | 302 | Generic deployment instantiation of `Promises` with `HandlerFrames.dispatch_chainStepSummary`, generic `bounty_not_claimable` & `bounty_not_claimable_maxFront5000`, 0-hypothesis `nonvacuous_agave_matcher_cpi`, and headline re-exports (`T10`, `T12TriggerPrice`, `PnlSolventDispatch`, `KeeperCadenceBridge`, `Op23LegCoherent`, `ResolveToWithdrawBridge`, `CrossMarginWindDown`, `ConstructiveOutageExit`, `ProofDChainTrace`). |
| [`ProofA_ExactRules.lean`](Percolator/Verify/ProofA_ExactRules.lean) | 12,441 | **Proof A (Exact Rulebook — All 7 Rules Non-Vacuous at Chain Level):** Compiled `(c, commitTx c …)` proofs for `Op 4` oracle direction & external funding cap, `Op 12` exact trigger + contrapositive healthy rejection + flat fee, `Op 11`/`Op 23` exact user `limitPrice` & `imBps - mmBps` spread cap, `Op 10` exact `K_SCALE` gain & automatic `ChainPnlSolvent` full-payout discharge, and `Op 2` margin rules → 5-move keeper window (`proofA_exact_rules_bundle`). |
| [`ProofB_MarketIsolation.lean`](Percolator/Verify/ProofB_MarketIsolation.lean) | 1,315 | **Proof B (Two-Market Isolation, Sibling-Leg Header Backing & Genesis-to-Refreshed `maxFrontBps = 5000` Zero Loss):** Explicit `mktE ≠ mktG` isolation (`two_market_isolation_E_vs_G_trace` with `PflTotalLockedMmExact` & sibling `lockedMm ≤ totalLockedMm ≤ totalCap`), `hostile_mktE_agaveStep_is_keeperGuarded_for_mktG`, and `realTrace_from_createMarket_honestKeeper_ins5000_noloss`. |
| [`ProofC_WindDownLiveness.lean`](Percolator/Verify/ProofC_WindDownLiveness.lean) | 12,646 | **Proof C (Whole-Trace Wind-Down Liveness & `ChainMktSideRawSumInv` Preservation):** Unsettled & bankrupt `Op 13 ClearDeadLeg`, joined progress + termination into `Op 16`/`Op 17` (`proofC_winddown_joined_progress_and_termination`), generic `sideRawSumInv_preserved_by_*` combinators, and compiled preservation across `Op 10`, `Op 11`, `Op 13`, and `Op 19`. |
| [`ProofC_Op12Liquidate.lean`](Percolator/Verify/ProofC_Op12Liquidate.lean) | 4,864 | **Proof C (`Op 12 Liquidate` `ChainMktSideRawSumInv` Preservation):** Compiled `Program.handleLiquidate` (`mode = 0` ADL/wind-down + `mode = 1` takeover + optional SPL fee transfer) preservation of `ChainAllMktsSideRawSumInv` and `ChainAllPflLegCoherent` (`dispatch_liquidate_preserves_sideRawSumInv`). |
| [`Op23LegCoherent.lean`](Percolator/Verify/Op23LegCoherent.lean) | 11,771 | **Full 21-Opcode + `Op 23` `SideRawSumInv`/`LegCoherent` & `PflLegsClean` Discharge:** Proves `op23_tradeWithMatcher_preserves_sideRawSumInv_and_legCoherent`, `dispatch_preserves_sideRawSumInv_and_legCoherent`, `agaveTrace_preserves_sideRawSumInv_and_legCoherent`, and `op0_initDex_agaveTrace_discharges_pflLegsClean`. |
| [`CrossMarginWindDown.lean`](Percolator/Verify/CrossMarginWindDown.lean) | 4,145 | **Cross-Margin Wind-Down Progress & Termination:** Compiled `op13_clearDeadLeg_crossMargin_trailing_succeeds` (trailing market accounts for sibling legs), `op10_probeBankrupt_succeeds` (even on stale/wind-down markets), and `crossMargin_winddown_joined_progress_and_termination` without single-market restriction. |
| [`ResolveToWithdrawBridge.lean`](Percolator/Verify/ResolveToWithdrawBridge.lean) | 787 | **End-to-End Wind-Down → Resolve → Claim → Withdraw Bridge:** General `Op 13^k → Op 16 ResolveMarket → Op 17 ClaimResolved → ChainWithdrawReady → Op 7 WithdrawCollateral` proof (`winddown_to_resolve_claim_withdraw_full_exit`) establishing exact final portfolio capital and SPL token destination/vault balance deltas. |
| [`ConstructiveOutageExit.lean`](Percolator/Verify/ConstructiveOutageExit.lean) | 493 | **Constructive Stale-Market Outage Exit (`≤ activeLegs₀ + 4` Txs):** Compiled `op14_startWindDown_chain_step`, `constructive_stale_market_exit_single_market`, and `constructive_stale_market_exit_cross_margin` driving `Op 14 → Op 13^k → Op 16 → Op 17 → Op 7` directly on `Program.dispatch`. |
| [`WindDownReachability.lean`](Percolator/Verify/WindDownReachability.lean) | 15,247 | **Inductive Wind-Down Lifecycle Reachability (Ops 0..25 ex Op 23):** `ChainDexLifecycleInv`, `ChainMarketLifecycleInv`, `lifecycleInv_to_crossMarginWindDownReady`, and compiled per-opcode preservation across 20 opcodes. |
| [`WindDownReachabilityFinal.lean`](Percolator/Verify/WindDownReachabilityFinal.lean) | 2,791 | **End-to-End Genesis-to-Wind-Down Reachability:** Compiled `op23_dispatch_pres`, 21-opcode `dispatch_preserves_dexLifecycleInv`, `agaveTrace_preserves_lifecycleInv`, `op0_initDex_establishes_dexLifecycleInv`, and `crossMarginWindDownReadyInv_reachable_from_genesis` (`Op 0 →* Op 2 →* Op 14 → CrossMarginWindDownReadyInv`). |
| [`ProofD_CalleeLinkedModules.lean`](Percolator/Verify/ProofD_CalleeLinkedModules.lean) | 2,914 | **Proof D (Real-Chain Callee-Linked Core + Modules):** Concrete Agave CPI linkage via `LeanSVM.Verify.CalleeLink` (enforcing `cpiMetasMatchInfos` count, positional pubkey order & writable/signer privileges), `proofD_realChain_calleeLinked_unconditional_cash_floor`, `proofD_realChain_calleeLinked_ins5000_any_state_floor`, and non-flat `proofD_realChain_calleeLinked_ins5000_zero_loss_per_share_when_refreshed`. |
| [`ProofDChainTrace.lean`](Percolator/Verify/ProofDChainTrace.lean) | 899 | **True `Chain → Chain` `RelTrace` Core + `InsuranceModule` Linkage:** Unbroken `ChainInsLinkedStep`/`ChainInsLinkedTrace` chaining `PercolatorAgaveStep` + callee-linked `InsuranceModule` deposit/withdraw on the same `Chain` state (`proofD_chainTrace_unconditional_cash_floor`, `proofD_chainTrace_ins5000_any_state_floor`, `proofD_chainTrace_ins5000_zero_loss_per_share_when_refreshed`). |
| [`HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) | 41 | Build-enforced `Hygiene.auditNamespace` (`26,330` audited theorems) + 4 `auditRecordLinkage` checks (`SettleRecord`, `CompiledLiqTriggerAndFee`, `MktValueEvent`, `MatcherTradeLeg`) on every `lake build`. |
| **Total (`Percolator/Verify/`)** | **150,185** | **43 modules · `26,330` audited theorems · 0 `sorry`, 0 warnings, 0 heartbeat bumps, pure `[propext, Classical.choice, Quot.sound]`** |

---

## 3. Trusted Computing Base (TCB) & Residual Wiring Boundaries

| Component | Formal Status | Verification / Assumption Boundary |
|---|---|---|
| **Lean 4 Kernel & Build Hygiene** | `[propext, Classical.choice, Quot.sound]` | Enforced automatically on every `lake build` by `HygieneCheck` across all `26,330` audited theorems (`0 sorry`, `0` warnings, `0` heartbeat bumps, `0 bv_decide`, `0 native_decide`, `0` unconstrained existentials). |
| **Pinned `lean-svm` Dependency** | `0bf03527d7fb8c0872b9dfb488f173766e93a1d6` | Pinned by exact git commit in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json), including `CalleeLink`'s `cpiMetasMatchInfos` positional pubkey order & privilege checks and 2-arg `Exists` + private-theorem `Hygiene` auditing. |
| **Cryptographic PDA & Signature Assumptions** | `PercolatorTCB` (`Assumptions.lean`) | SHA-256 PDA derivations and off-curve Ed25519 checks are proven via `LeanSVM.Verify.CryptoPda`. Bounded `≤ 512 B` SHA-256 second-preimage resistance for `DexVault` (`hUnique`) and Ed25519 signature unforgeability (`Ed25519CryptoAssumptions`) remain explicit assumptions. |
| **`lean-svm` World Model (W1–W4)** | `LeanSVM.Verify` | Agave runtime/syscall faithfulness (`SanitizedTx`, `CpiPolicyAgave`, `AgaveExternalIxStep`, `LoaderLinkedTrace`, `HandlerFootprint`, `ProgramTrace`, `CalleeLink`) and classic SPL Token v1 (`Tokenkeg…`) semantics remain in the runtime TCB. |
| **sBPF Compiler Pipeline (`--certify`)** | `lean-svm build ... --certify` | All 9 production binaries pass `--certify` (`certifyLoweredProg`, `validateOptProgram`, `validateProgramRefinement` with `0` unverified peephole rewrites). The lowering/optimization validators and ELF encoder remain in the compiler TCB. |
| **On-Chain Immutability (W4)** | `LoaderLinkedTrace` | W4 bytecode immutability (`frozen_loaderLinked_preserves_promises`) requires BPF Loader v3 upgrade authorities for every program in the deployment to be burned to `None` (`data[12] = 0`). |
| **Remaining Open Proof Follow-Ups (Non-TCB)** | `ChainMktNoSatLoss` discharge (0 open GitHub issues) | Discharge `ChainMktNoSatLoss` automatically from `Op 2` `maxOi ≤ MAX_OI` + honest-keeper `≤ 5`-move drift and assemble one closed `bounty_not_claimable` theorem (`H1` + `H3`). |

---

## 4. Certified Binary Build & SHA-256 Overview

All 9 production sBPF v3 binaries are built with `lean-svm build ... --certify` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh) with `0 B` heap and `0 B` `.rodata`:

| Binary (`build/*.so`) | Lean Module | Size (Bytes) | Certification | ELF SHA-256 (`sha256sum build/*.so`) |
|---|---|---:|---|---|
| `percolator.so` | [`Percolator.Program`](Percolator/Program.lean) | **97,416** | `--certify` | `b5c6ff8bd87d29e3cb9e96205111a5640760aa0d5afeb3c98cb89f48dc7ad14f` |
| `insurance_module.so` | [`Percolator.InsuranceModule`](Percolator/InsuranceModule.lean) | **16,256** | `--certify` | `013d3dac31acab3f83adebb193c05a2058e91ec89b1feccf7f848de933e0ff2c` |
| `matcher.so` | [`Percolator.Matcher`](Percolator/Matcher.lean) | **7,408** | `--certify` | `58ed5ca1e41944aa1b711ce5123af3781fe8791c9bea731b946f741758bc8f27` |
| `limit_matcher.so` | [`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean) | **16,536** | `--certify` | `42a92ca709ee7f6cf967e8084a488af1b1568bcab28851ecdb06e77f778f69f5` |
| `oracle_amm_matcher.so` | [`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean) | **25,656** | `--certify` | `1fb047e96e73f109af8399765e236987af47b9cdaa87098f3764fde1aa56f02f` |
| `oracle_adapter.so` | [`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean) | **20,368** | `--certify` | `2f060ed911f41335a72591ab2e8aaad83202739fa59a0310ebe4b27b2221a9ef` |
| `ewma_oracle.so` | [`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean) | **23,408** | `--certify` | `daf3f3c476a46e65b125bed571dbec6a44e2470f4c08d35b8ed1dbf50f03b6d6` |
| `percolator_vault.so` | [`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean) | **30,944** | `--certify` | `0737a198fa2046ba1d3163c36f386652777069f628d0b587db66420c5163aa70` |
| `reward_module.so` | [`Percolator.RewardModule`](Percolator/RewardModule.lean) | **23,560** | `--certify` | `7f067ab8dfc04e8c7bd3ccbcdf996bd19b493b300cbb8f1298986a60755a279c` |
