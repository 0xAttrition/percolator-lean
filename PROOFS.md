# `percolator-lean` Formal Verification Architecture & TCB Reference

Verification architecture, module dependency map, trusted computing base (TCB), and certified binary pipeline for `Percolator.Verify.*`.

---

## 1. Pure Lean 4 Kernel Standards & Build-Enforced Hygiene

Every theorem in `Percolator.Verify.*` is verified directly in the Lean 4 kernel (`leanprover/lean4:v4.36.0`) atop `LeanSVM.Verify` (`lean-svm`), with build-time enforcement by [`Percolator.Verify.HygieneCheck`](Percolator/Verify/HygieneCheck.lean) (imported by the root [`Percolator.lean`](Percolator.lean) target):

- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` only (`0` custom axioms).
- **Proof discipline:** `0 sorry`, `0` compiler warnings, `0` `maxHeartbeats` bumps, `0 bv_decide`, `0 native_decide`.
- **Statement hygiene (`LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."`):** Fails `lake build` if any theorem in `Percolator.Verify.*` introduces an unused or unconstrained existential binder (`∃ x, ...`) or non-standard axiom.
- **Record-field linkage (`Hygiene.auditRecordLinkage` / `auditRecordLinkageMulti`):** Audits `Spec.SettleRecord` (`valid` + `linkedToChain`), `Spec.MktValueEvent` (`valid`), and `Spec.MatcherTradeLeg` (`valid`) to ensure every record field is constrained against serialized chain bytes.
- **Scale:** 24 verification modules under `Percolator/Verify/` totaling **72,880 LoC** (**4,401** audited kernel declarations reported by `Hygiene.auditNamespace`).
- **End-to-end runtime verification:** **17/17** LiteSVM suites plus **54/54** Rust/LiteSVM `boring_tests` (`cargo test --manifest-path svm-runner/Cargo.toml --release`, both run automatically by `./scripts/build-and-test.sh`).

---

## 2. Verification Module Dependency Map (`Percolator/Verify/`)

```
LeanSVM.Verify ──► Assumptions ──┬──► MainnetFacts ──────────────────────┐
                        │        ├──► Spec ──► KernelSpecs ──► HandlerFramesA/B/C ──► HandlerFrames ──┐
                        │        │      │          │                                                   │
                        │        │      │          ├──► ProofA_ExactRules ─────────────────────────┐   │
                        │        │      │          └──► ProofC_WindDownLiveness ───────────────────┤   ▼
                        │        │      └──► T11InsuranceModule ──► ProofD_CalleeLinkedModules ────┼──► HygieneCheck
                        │        ├──► T2OutflowAuth ──► Liveness ─────────┐                        │   ▲
                        │        ├──► T5OracleAuth ───────────────────────┼──► Promises ──► Composition ──► ProofB_MarketIsolation
                        │        ├──► T6ShareMath ────────────────────────┤
                        │        ├──► T9RewardModule ──► T10Rounding ─────┤
                        │        └──► T12LimitMatcher ────────────────────┘
                        │
   LeanSVM.Verify ──────┴──────────► T7BlackoutAndT8AmmEdge ──────────────┘
```

| Module | LoC | Role in Verification Stack |
|---|---:|---|
| [`Assumptions.lean`](Percolator/Verify/Assumptions.lean) | 501 | `PercolatorTCB`, `DeploymentFacts`, W1 `Ed25519CryptoAssumptions`, 136 B `Dex` / 464 B `Market` `FieldSpan` disjointness, dead-opcode rejection (`1, 3, 15, 20, ≥ 26`), and `Percolator.Program` → `LeanSVM.Verify` bridges. |
| [`MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean) | 346 | Concrete 0-hypothesis `mainnetDeploymentFacts`, 1-hypothesis `mainnetPercolatorTCB`, kernel-decided SHA-256 PDA & Ed25519 curve checks (`by decide`), certified ELF SHA-256 constants, and W4 `LoaderLinkedTrace` freeze helpers. |
| [`Spec.lean`](Percolator/Verify/Spec.lean) | 2,328 | 5-bucket `ChainDexConserved` (`C + I + R + F + B = V ≤ T`), `K_SCALE = 10_000` scaled `SettleRecord` / `OracleMarkClamped`, Issue `#20` `openExecSpreadCapBps`, `ChainMktMaxFrontValid`, `ChainMktPotMutex`, `ChainMktFrontCounterInv`, `MktBufferStepLaw`, `MktInsStepLaw`, `MktValueEvent.bufCharge`, `AdlScaleBound`, `BoundedStepEvent`, `NoNonBankruptcyAdlDilution`, `ChainStepSummary`. |
| [`KernelSpecs.lean`](Percolator/Verify/KernelSpecs.lean) | 15,202 | Compiled specs for internal core kernels (`creditMarketFromLoser`, `realizeFrontedPnl`, `realizeWinnerPnl`, `writeOffShortfall`, `creditTradeFee`, `computeBuiltInFunding`, `settleFirewallLoss`, `applyAdlToSide`, `applySidePay` with `K_SCALE`, `applyExecSpread` with `openCapBps`, `settleAndRefreshLeg`, `syncLegMargins`, `sweepResolvedDust` with orphan `buffer → insurance` fallback, `tradeCore`/`tradeNettedCore`, `OtherMktLegsPres`). |
| [`T2OutflowAuth.lean`](Percolator/Verify/T2OutflowAuth.lean) | 662 | Compiled 5-site SPL outflow authorization (`Op 7, 9, 12, 21, 25` — including `bufferAuth`-signed `Op 25 WithdrawBuffer`) and `Op 12` mode 0/1 separation across all 22 live opcodes. |
| [`T5OracleAuth.lean`](Percolator/Verify/T5OracleAuth.lean) | 4,129 | Compiled `handleUpdateOracle` speed limit, directional `K_SCALE` `kLong`/`kShort` & `computeBuiltInFunding` linkage, `checkFundingCfg`, survival slots, full compiled `OracleAdapter` PythV2 owner/feed-ID/price/exponent/staleness/conf verification, and dead-op rejection in `OracleAdapter` / `OracleAmmMatcher`. |
| [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean) | 463 | `PercolatorVault` anti-inflation (`DEAD_PV_SHARES = 1_000`), `SharePool` round-trip bounds, owner-gated withdraw, DEX pinning, and entry margin `≥ minMm`. |
| [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean) | 2,049 | `K = 4`, `K = 72`, `K = 90`, `K = 145`, and `K = 200` blackout/censorship survival bounds, Issue `#20` `issue20_openSpreadCapBps_bounds`, compiled `OracleAmmMatcher` quote edge/staleness bounds, DEX pinning, unauthenticated vol invariance, and post-ADL mode-4 guard. |
| [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean) | 795 | `RewardModule` `xy=k` batch auction conservation, solvency, quiet-epoch cap, `2×` reserve ratchet bound, dust-bid decay, and SPL transfer proof. |
| [`T10Rounding.lean`](Percolator/Verify/T10Rounding.lean) | 2,634 | Compiled rounding monotonicity (`MathSpecs`), Change 3 `K_SCALE = 10_000` unreduced exactness & asymmetric zero-sum (`change3_k_scale_unreduced_exact`, `change3_k_scale_asymmetric_zero_sum`, `compiled_settleGain_k_scale_exact`), 100%-to-rewards `creditTradeFee`, exact winner payout, senior `insFronted` repayment, exact `min(sf, buffer)` shortfall charge, exact `UInt64` front-counter preservation, and floored pro-rata `haircutPayoutU64`. |
| [`T11InsuranceModule.lean`](Percolator/Verify/T11InsuranceModule.lean) | 3,416 | Compiled `InsuranceModule` handler specs (`InitPool` PDA + cooldown, `DEAD_INS_SHARES = 1_000`, `I + F` deposit, unblocked cash-only withdraw) and coupled Core + `InsuranceModule` → `InsPoolStep` cash-floor theorem. |
| [`T12LimitMatcher.lean`](Percolator/Verify/T12LimitMatcher.lean) | 212 | `LimitMatcher` `Sysvar1nstructions` caller & `lpPfl` authentication, cross-owner grief impossibility, and symmetric OCO partial-fill cleanup. |
| [`Liveness.lean`](Percolator/Verify/Liveness.lean) | 6,048 | Constructive 1-tx `SanitizedTx` withdrawal (`ChainWithdrawReady`), active-leg margin `≥ minMm`, constructive single-tx success for `Op 14/13/16/17` (including orphan `buffer → insurance` fallback), bounded outage exit (`≤ OI₀ + 4` txs), Change 1 single-leg wind-down step progress & `activeLegs` bounded termination, and dead-market non-interference. |
| [`HandlerFramesA.lean`](Percolator/Verify/HandlerFramesA.lean) | 4,270 | Compiled `ChainStepSummary` + footprint frames (`HandlerFootprint`) for Ops `0, 2, 4, 5, 6, 7, 8, 9, 24, 25`. |
| [`HandlerFramesB.lean`](Percolator/Verify/HandlerFramesB.lean) | 11,877 | Compiled `ChainStepSummary` + footprint frames for Ops `10–14, 16–17` (`K_SCALE = 10_000`, Issue `#20` `openCapBps`, buffer-charge waterfall & buffer-zero wind-down close, single-leg wind-down `Op 13`, orphan buffer sweep in `Op 16`). |
| [`HandlerFramesC.lean`](Percolator/Verify/HandlerFramesC.lean) | 6,667 | Compiled `ChainStepSummary` + footprint frames for Ops `18, 19, 21, 22, 23` (Issue `#20` `openCapBps`, `Op 18 buffer == 0` guard, `CpiPolicyAgave` + concrete realloc witness) + dead ops (`1, 3, 15, 20, ≥ 26`). |
| [`HandlerFrames.lean`](Percolator/Verify/HandlerFrames.lean) | 290 | Master 22-opcode + dead-op `dispatch_chainStepSummary` discharging `PercolatorDispatchStepSummary` on `Percolator.Program.dispatch`. |
| [`Promises.lean`](Percolator/Verify/Promises.lean) | 4,115 | Constructive `InitDex` genesis, trace folds, whole-trace `PotMutex`, Change 1 wind-down termination, and Change 2 headline waterfall promises (`buffer_law_only_auth_or_own_market_shortfall`, `front_counter_exact_until_resolution_trace`, `bankruptcy_waterfall_end_to_end_promise`), plus W1 `SanitizedTx` & W4 `LoaderLinkedTrace` lifts. |
| [`Composition.lean`](Percolator/Verify/Composition.lean) | 1,506 | Concrete instantiation of `Promises` with `HandlerFrames.dispatch_chainStepSummary`, `MainnetFacts`, Mainnet + W4 frozen `LoaderLinkedTrace` lifts for all headline promises, and 0-hypothesis non-vacuity witnesses. |
| [`ProofA_ExactRules.lean`](Percolator/Verify/ProofA_ExactRules.lean) | 1,106 | **Proof A (Exact Rulebook):** Compiled byte-linked `Op 12` healthy-rejection & gradual liquidation fee, `Op 11`/`Op 23` exact user `limitPrice`, exact `K_SCALE = 10_000` gain credited, chain-level `Op 4` oracle direction & funding linkage, exact full-pot winner payout & senior repayment, and `Op 2` creation-margin rules → universal 5-move keeper window (`proofA_exact_rules_bundle`). |
| [`ProofB_MarketIsolation.lean`](Percolator/Verify/ProofB_MarketIsolation.lean) | 732 | **Proof B (Two-Market Isolation & Keeper Hypothesis):** Explicit `mktE ≠ mktG` isolation (`two_market_isolation_E_vs_G_trace`) and pure `mktG`-only keeper-hypothesis corollary (`keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace`) + Mainnet & W4 frozen `LoaderLinkedTrace` lifts. |
| [`ProofC_WindDownLiveness.lean`](Percolator/Verify/ProofC_WindDownLiveness.lean) | 1,150 | **Proof C (Whole-Trace Wind-Down Liveness):** Chain-level `ChainMktSideRawSumInv` via `LeanSVM.Verify.ChainLegSum`, discharging `rawB ≤ rSide` across compiled permissionless `Op 13 ClearDeadLeg` steps and joining progress + `liveness_bounded_steps` termination into `Op 16 ResolveMarket` & `Op 17 ClaimResolved` (`proofC_winddown_joined_progress_and_termination`, plus Mainnet + W4 frozen lift). |
| [`ProofD_CalleeLinkedModules.lean`](Percolator/Verify/ProofD_CalleeLinkedModules.lean) | 2,353 | **Proof D (Callee-Linked Core + Modules):** Concrete Agave CPI linkage via `LeanSVM.Verify.CalleeLink` proving `CoreInsDepositCpiContract` & `CoreInsWithdrawCpiContract` directly from compiled `Percolator.Program.dispatch` Ops `8`/`9`, yielding `proofD_calleeLinked_core_and_insurance_unconditional_cash_floor` with zero assumed CPI contracts. |
| [`HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) | 29 | Build-enforced `Hygiene.auditNamespace` (`4,401` audited kernel declarations) + 3 `auditRecordLinkage` checks on every `lake build`. |
| **Total (`Percolator/Verify/`)** | **72,880** | **24 modules · `4,401` audited kernel declarations · 0 `sorry`, 0 warnings, 0 heartbeat bumps, pure `[propext, Classical.choice, Quot.sound]`** |

---

## 3. Trusted Computing Base (TCB)

| TCB Component | Formal Status | Verification / Assumption Boundary |
|---|---|---|
| **Lean 4 Kernel & Build Hygiene** | `[propext, Classical.choice, Quot.sound]` | Enforced automatically on every `lake build` by `HygieneCheck` across all `4,401` audited kernel declarations (`0 sorry`, `0` warnings, `0` heartbeat bumps, `0 bv_decide`, `0 native_decide`, `0` unconstrained existentials). |
| **Cryptographic PDA & Signature Assumptions** | `PercolatorTCB` (`Assumptions.lean`, `MainnetFacts.lean`) | Concrete SHA-256 PDA derivations and 255-bit Ed25519 off-curve checks are decided in-kernel (`by decide`, `0` axioms). Bounded `≤ 512 B` SHA-256 second-preimage resistance for `DexVault` (`hUnique`) and Ed25519 signature unforgeability (`Ed25519CryptoAssumptions`) remain explicit assumptions. |
| **`lean-svm` World Model (W1–W4)** | `LeanSVM.Verify` | Agave runtime/syscall faithfulness (`SanitizedTx`, `CpiPolicyAgave`, `AgaveExternalIxStep`, `LoaderLinkedTrace`, `HandlerFootprint`, `ProgramTrace`, `CalleeLink`) and classic SPL Token v1 (`Tokenkeg…`) semantics remain in the runtime TCB. |
| **sBPF Compiler Pipeline (`--certify`)** | `lean-svm build ... --certify` | All 9 production binaries pass `--certify` (`certifyLoweredProg`, `validateOptProgram`, `validateProgramRefinement` with `0` unverified peephole rewrites). The lowering/optimization validators and ELF encoder remain in the compiler TCB. |
| **On-Chain Immutability (W4)** | `LoaderLinkedTrace` | W4 bytecode immutability (`mainnetAllProgramsFrozen`) requires BPF Loader v3 upgrade authorities to be burned to `None` (`data[12] = 0`). |

---

## 4. Certified Binary Build & SHA-256 Overview

All 9 production sBPF v3 binaries are built with `lean-svm build ... --certify` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh) with `0 B` heap and `0 B` `.rodata`, and their SHA-256 digests are pinned in [`MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean):

| Binary (`build/*.so`) | Lean Module | Size (Bytes) | Certification | ELF SHA-256 (`sha256sum build/*.so` & `MainnetFacts.lean`) |
|---|---|---:|---|---|
| `percolator.so` | [`Percolator.Program`](Percolator/Program.lean) | **103,536** | `--certify` | `395fdd2fce72761efe021f1badef6dfac6266c77842485c4d4584962c2df0e93` |
| `insurance_module.so` | [`Percolator.InsuranceModule`](Percolator/InsuranceModule.lean) | **15,824** | `--certify` | `f9114dfcbe44acd451ae105ea9688d7fdd0b53f0252109cd6cff110d6a8071c2` |
| `matcher.so` | [`Percolator.Matcher`](Percolator/Matcher.lean) | **7,408** | `--certify` | `58ed5ca1e41944aa1b711ce5123af3781fe8791c9bea731b946f741758bc8f27` |
| `limit_matcher.so` | [`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean) | **16,536** | `--certify` | `42a92ca709ee7f6cf967e8084a488af1b1568bcab28851ecdb06e77f778f69f5` |
| `oracle_amm_matcher.so` | [`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean) | **25,248** | `--certify` | `943a6756eb1386f7f65536186e83856a0eb2b815dc1edb3e72e8cab5ccc571e1` |
| `oracle_adapter.so` | [`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean) | **20,048** | `--certify` | `aa40b29e832eca748e04271ed3cd5b28551b21d65cb2ef78c533e589a0715cba` |
| `ewma_oracle.so` | [`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean) | **23,408** | `--certify` | `daf3f3c476a46e65b125bed571dbec6a44e2470f4c08d35b8ed1dbf50f03b6d6` |
| `percolator_vault.so` | [`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean) | **30,944** | `--certify` | `0737a198fa2046ba1d3163c36f386652777069f628d0b587db66420c5163aa70` |
| `reward_module.so` | [`Percolator.RewardModule`](Percolator/RewardModule.lean) | **23,560** | `--certify` | `7f067ab8dfc04e8c7bd3ccbcdf996bd19b493b300cbb8f1298986a60755a279c` |
