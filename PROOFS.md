# `percolator-lean` Formal Verification Architecture & TCB Reference

Verification architecture, module dependency map, trusted computing base (TCB), and certified binary pipeline for `Percolator.Verify.*`.

---

## 1. Pure Lean 4 Kernel Standards & Build-Enforced Hygiene

Every theorem in `Percolator.Verify.*` is verified directly in the Lean 4 kernel (`leanprover/lean4:v4.36.0`) atop `LeanSVM.Verify` (`lean-svm`), with build-time enforcement by [`Percolator.Verify.HygieneCheck`](Percolator/Verify/HygieneCheck.lean) (imported by the root [`Percolator.lean`](Percolator.lean) target):

- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` only (`0` custom axioms).
- **Proof discipline:** `0 sorry`, `0` compiler warnings, `0` `maxHeartbeats` bumps, `0 bv_decide`, `0 native_decide`.
- **Statement hygiene (`LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."`):** Fails `lake build` if any theorem in `Percolator.Verify.*` introduces an unused or unconstrained existential binder (`∃ x, ...`) or non-standard axiom.
- **Record-field linkage (`Hygiene.auditRecordLinkage` / `auditRecordLinkageMulti`):** Audits `Spec.SettleRecord` (`valid` + `linkedToChain`), `Spec.MktValueEvent` (`valid`), and `Spec.MatcherTradeLeg` (`valid`) to ensure every record field is constrained against serialized chain bytes.
- **Scale:** 20 verification modules under `Percolator/Verify/` totaling **64,324 LoC** (**4,046** audited kernel declarations reported by `Hygiene.auditNamespace`).
- **End-to-end runtime verification:** **17/17** LiteSVM suites plus **49/49** Rust/LiteSVM `boring_tests` (`cargo test --manifest-path svm-runner/Cargo.toml --release`, both run automatically by `./scripts/build-and-test.sh`).

---

## 2. Verification Module Dependency Map (`Percolator/Verify/`)

```
LeanSVM.Verify ──► Assumptions ──┬──► MainnetFacts ──────────────────────┐
                        │        ├──► Spec ──► KernelSpecs ──► HandlerFramesA/B/C ──► HandlerFrames ──┐
                        │        │      │                                                               │
                        │        │      └──► T11InsuranceModule ──────────┐                             ▼
                        │        ├──► T2OutflowAuth ──► Liveness ─────────┼──► Promises ──► Composition ──► HygieneCheck
                        │        ├──► T5OracleAuth ───────────────────────┤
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
| [`Spec.lean`](Percolator/Verify/Spec.lean) | 2,276 | 5-bucket `ChainDexConserved` (`C + I + R + F + B = V ≤ T`), `ChainMktMaxFrontValid`, `ChainMktPotMutex`, `ChainMktFrontCounterInv` (exact `UInt64` ring `insFronted + cumRepaid = cumFronted` while `ACTIVE ∨ WINDDOWN`), `MktBufferStepLaw`, `MktInsStepLaw`, `MktValueEvent.bufCharge`, `AdlScaleBound`, byte-linked `SettleRecord.linkedToChain` & `OracleMarkClamped`, `BoundedStepEvent`, `NoNonBankruptcyAdlDilution`, `ChainStepSummary`. |
| [`KernelSpecs.lean`](Percolator/Verify/KernelSpecs.lean) | 15,048 | Compiled specs for internal core kernels (`creditMarketFromLoser`, `realizeFrontedPnl`, `realizeWinnerPnl`, `writeOffShortfall`, `creditTradeFee`, `computeBuiltInFunding`, `settleFirewallLoss`, `applyAdlToSide`, `settleAndRefreshLeg`, `syncLegMargins`, `sweepResolvedDust`, `tradeCore`/`tradeNettedCore`, `OtherMktLegsPres`). |
| [`T2OutflowAuth.lean`](Percolator/Verify/T2OutflowAuth.lean) | 662 | Compiled 5-site SPL outflow authorization (`Op 7, 9, 12, 21, 25` — including `bufferAuth`-signed `Op 25 WithdrawBuffer`) and `Op 12` mode 0/1 separation across all 22 live opcodes. |
| [`T5OracleAuth.lean`](Percolator/Verify/T5OracleAuth.lean) | 2,081 | Compiled `handleUpdateOracle` speed limit, directional `kLong`/`kShort` & `computeBuiltInFunding` linkage, `checkFundingCfg`, survival slots, and dead-op rejection in `OracleAdapter` / `OracleAmmMatcher`. |
| [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean) | 463 | `PercolatorVault` anti-inflation (`DEAD_PV_SHARES = 1_000`), `SharePool` round-trip bounds, owner-gated withdraw, DEX pinning, and entry margin `≥ minMm`. |
| [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean) | 1,742 | `K = 4` blackout survival bound (`< 381 bps`), compiled `OracleAmmMatcher` quote edge/staleness bounds, DEX pinning, unauthenticated vol invariance, and post-ADL mode-4 guard (opening fills unpaused on haircut sides). |
| [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean) | 795 | `RewardModule` `xy=k` batch auction conservation, solvency, quiet-epoch cap, `2×` reserve ratchet bound, dust-bid decay, and SPL transfer proof. |
| [`T10Rounding.lean`](Percolator/Verify/T10Rounding.lean) | 2,458 | Compiled rounding monotonicity (`MathSpecs`), 100%-to-rewards `creditTradeFee`, exact winner payout, senior `insFronted` repayment, exact `min(sf, buffer)` shortfall charge (`compiled_writeOffShortfall_buffer_charge_exact`), exact `UInt64` front-counter preservation, and floored pro-rata `haircutPayoutU64`. |
| [`T11InsuranceModule.lean`](Percolator/Verify/T11InsuranceModule.lean) | 3,416 | Compiled `InsuranceModule` handler specs (`InitPool` PDA + cooldown, `DEAD_INS_SHARES = 1_000`, `I + F` deposit, unblocked cash-only withdraw) and coupled Core + `InsuranceModule` → `InsPoolStep` cash-floor theorem. |
| [`T12LimitMatcher.lean`](Percolator/Verify/T12LimitMatcher.lean) | 212 | `LimitMatcher` `Sysvar1nstructions` caller & `lpPfl` authentication, cross-owner grief impossibility, and symmetric OCO partial-fill cleanup. |
| [`Liveness.lean`](Percolator/Verify/Liveness.lean) | 5,945 | Constructive 1-tx `SanitizedTx` withdrawal (`ChainWithdrawReady`), active-leg margin `≥ minMm`, constructive single-tx success for `Op 14/13/16/17`, bounded outage exit (`≤ OI₀ + 4` txs), Change 1 single-leg wind-down step progress & `activeLegs` bounded termination, and dead-market non-interference. |
| [`HandlerFramesA.lean`](Percolator/Verify/HandlerFramesA.lean) | 4,268 | Compiled `ChainStepSummary` + footprint frames (`HandlerFootprint`) for Ops `0, 2, 4, 5, 6, 7, 8, 9, 24, 25` (including off-curve `DexVault` PDA check in `Op 0`, `Op 24 DepositBuffer`, and `bufferAuth`-signed `Op 25 WithdrawBuffer`). |
| [`HandlerFramesB.lean`](Percolator/Verify/HandlerFramesB.lean) | 11,719 | Compiled `ChainStepSummary` + footprint frames for Ops `10–14, 16–17` (`allowBankrupt := (mode == 0)`, buffer-charge waterfall & buffer-zero wind-down close, single-leg wind-down `Op 13`, stale-oracle `Op 14`, orphan buffer sweep in `Op 16`). |
| [`HandlerFramesC.lean`](Percolator/Verify/HandlerFramesC.lean) | 6,456 | Compiled `ChainStepSummary` + footprint frames for Ops `18, 19, 21, 22, 23` (including `Op 18 buffer == 0` guard and `CpiPolicyAgave` + concrete realloc witness) + dead ops (`1, 3, 15, 20, ≥ 26`). |
| [`HandlerFrames.lean`](Percolator/Verify/HandlerFrames.lean) | 290 | Master 22-opcode + dead-op `dispatch_chainStepSummary` discharging `PercolatorDispatchStepSummary` on `Percolator.Program.dispatch`. |
| [`Promises.lean`](Percolator/Verify/Promises.lean) | 4,115 | Constructive `InitDex` genesis, trace folds, whole-trace `PotMutex`, Change 1 wind-down termination, and Change 2 headline waterfall promises (`buffer_law_only_auth_or_own_market_shortfall`, `front_counter_exact_until_resolution_trace`, `bankruptcy_waterfall_end_to_end_promise`), plus W1 `SanitizedTx` & W4 `LoaderLinkedTrace` lifts. |
| [`Composition.lean`](Percolator/Verify/Composition.lean) | 1,506 | Concrete instantiation of `Promises` with `HandlerFrames.dispatch_chainStepSummary`, `MainnetFacts`, Mainnet + W4 frozen `LoaderLinkedTrace` lifts for all headline promises (including all 3 Change 2 waterfall theorems), and 0-hypothesis non-vacuity witnesses. |
| [`HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) | 25 | Build-enforced `Hygiene.auditNamespace` (`4,046` audited kernel declarations) + `auditRecordLinkage` check on every `lake build`. |
| **Total (`Percolator/Verify/`)** | **64,324** | **20 modules · `4,046` audited kernel declarations · 0 `sorry`, 0 warnings, 0 heartbeat bumps, pure `[propext, Classical.choice, Quot.sound]`** |

---

## 3. Trusted Computing Base (TCB)

| TCB Component | Formal Status | Verification / Assumption Boundary |
|---|---|---|
| **Lean 4 Kernel & Build Hygiene** | `[propext, Classical.choice, Quot.sound]` | Enforced automatically on every `lake build` by `HygieneCheck` across all `4,046` audited kernel declarations (`0 sorry`, `0` warnings, `0` heartbeat bumps, `0 bv_decide`, `0 native_decide`, `0` unconstrained existentials). |
| **Cryptographic PDA & Signature Assumptions** | `PercolatorTCB` (`Assumptions.lean`, `MainnetFacts.lean`) | Concrete SHA-256 PDA derivations and 255-bit Ed25519 off-curve checks are decided in-kernel (`by decide`, `0` axioms). Bounded `≤ 512 B` SHA-256 second-preimage resistance for `DexVault` (`hUnique`) and Ed25519 signature unforgeability (`Ed25519CryptoAssumptions`) remain explicit assumptions. |
| **`lean-svm` World Model (W1–W4)** | `LeanSVM.Verify` | Agave runtime/syscall faithfulness (`SanitizedTx`, `CpiPolicyAgave`, `AgaveExternalIxStep`, `LoaderLinkedTrace`, `HandlerFootprint`, `ProgramTrace`) and classic SPL Token v1 (`Tokenkeg…`) semantics remain in the runtime TCB. |
| **sBPF Compiler Pipeline (`--certify`)** | `lean-svm build ... --certify` | All 9 production binaries pass `--certify` (`certifyLoweredProg`, `validateOptProgram`, `validateProgramRefinement` with `0` unverified peephole rewrites). The lowering/optimization validators and ELF encoder remain in the compiler TCB. |
| **On-Chain Immutability (W4)** | `LoaderLinkedTrace` | W4 bytecode immutability (`mainnetAllProgramsFrozen`) requires BPF Loader v3 upgrade authorities to be burned to `None` (`data[12] = 0`). |

---

## 4. Certified Binary Build & SHA-256 Overview

All 9 production sBPF v3 binaries are built with `lean-svm build ... --certify` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh) with `0 B` heap and `0 B` `.rodata`, and their SHA-256 digests are pinned in [`MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean):

| Binary (`build/*.so`) | Lean Module | Size (Bytes) | Certification | ELF SHA-256 (`sha256sum build/*.so` & `MainnetFacts.lean`) |
|---|---|---:|---|---|
| `percolator.so` | [`Percolator.Program`](Percolator/Program.lean) | **128,912** | `--certify` | `54a6f00e04477771de2b75a3dc9493a5b19e5e6cf728637bbe2c8912cb0772be` |
| `insurance_module.so` | [`Percolator.InsuranceModule`](Percolator/InsuranceModule.lean) | **17,120** | `--certify` | `8d682bfa81321b32da3dad9d7e45dc25afc4bf89bc2295cebe61fda20ad23e85` |
| `matcher.so` | [`Percolator.Matcher`](Percolator/Matcher.lean) | **6,608** | `--certify` | `f3abad84c20d40b2c4b7229fffebac929fa504e32d93c58ce0fe039aa08d6156` |
| `limit_matcher.so` | [`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean) | **16,024** | `--certify` | `bbbdc8f38a63d5c07e01549ec89746da0c13d5689d5635925acc5bdfe1037e0a` |
| `oracle_amm_matcher.so` | [`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean) | **25,952** | `--certify` | `f89e660fcb8cd81d6f72e5fe704574742548d9b77d86f272c346216c2cfd55c1` |
| `oracle_adapter.so` | [`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean) | **19,408** | `--certify` | `e55d26c9cb290a66b00c4e70892599dd03d759c5055684346b3f0fe605f28008` |
| `ewma_oracle.so` | [`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean) | **22,864** | `--certify` | `8fe3fed6146c8ecadea111c2abe3f7c6f6c368f1c65fda280c20d2a19f3bd456` |
| `percolator_vault.so` | [`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean) | **34,456** | `--certify` | `0654187442e0a4a520af1e921cde81b4d57b5b485afdf16e7d1387e3ff441526` |
| `reward_module.so` | [`Percolator.RewardModule`](Percolator/RewardModule.lean) | **27,520** | `--certify` | `a433d3b60cb32bf59c8825fdcf5992c7cc54b9755f975a830212a315a27206a3` |
