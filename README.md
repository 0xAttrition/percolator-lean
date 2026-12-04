# `percolator-lean` — Formally Verified Realizable Cross-Margin Perpetuals DEX on Solana

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This repository, on-chain programs, and formal proofs are provided **strictly for educational and research purposes**. This code has **not** undergone an independent third-party security audit and is **not** intended for production deployment or handling real user funds.
>
> **Verification Scope, Honest Threat Model & Trusted Computing Base (TCB):**
> - **Formal proofs** verify the Lean 4 `SolanaM` program semantics directly over `SvmState.mem` and `LeanSVM.Verify`'s persistent account-database `Chain`/`serializeTx`/`commitTx`/`ExtendedChainTrace` world model (`0 sorry`, `0` custom axioms, `0` warnings). The entire **`Percolator/Verify/`** suite (**38 modules**, **50,119 LoC**, **602 public theorems** / 1,305 incl. private, **3,744** kernel theorem declarations audited automatically on every `lake build` by [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) with **0 unconstrained existentials** and **0 axiom violations**) uses **strictly pure Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]` ONLY** (`0 bv_decide`, `0 native_decide`, `0 ofReduceBool`, `0 trustCompiler`, `0 maxHeartbeats` bumps, `0 maxRecDepth` bumps, and **ZERO global `PdaInjective`** — using only finite `PdaListDistinct`, kernel-decided inbound-PDA separation, bounded fixed-target `PdaTargetSeedUnique` ≤ 512 B, and `IsOffCurvePda`/`UserSignersOnCurve`).
> - **Honest Conservation, User/LP & Bounty Scope:** Global custody conservation is **`C + I + R + S + F = V ∧ V ≤ T_actual`** (NOT `V == T_actual`, because unsolicited SPL Token donations to `vaultTok` strictly increase `T_actual - V`; proved in `T1.donation_increases_vault_slack`). Prizes 1–3 are protected at the compiled 24-opcode multi-tx trace level against non-signer / bug-based extraction — BOTH in the `World` model (`T1`–`T3`, `T4InsTrace`, `T4InsReceiptTrace`) AND on `LeanSVM.Verify`'s persistent Account-Database **`PercolatorBoundedTrace`** (`InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4` & `Z1BirthParams.percolator_extendedChainTrace_z1_birth_params_unconditional`) with **ZERO `hTargetCommit`**, **ZERO `hPosShares`**, **ZERO `hNoDup`**, **ZERO `hHandlerFrozen`**, **moving oracle prices via `inboundCpi`**, and **real arbitrary adversarial `Op 23` matchers via `matcherTx`** whose relaxed Agave isolation (allowing `matcherCtx` lamports, `dataLen`, and 10 KiB realloc) is **derived directly from `LeanSVM.Verify.CpiPolicy`** (with 0-hypothesis succeeding realloc matcher witness `Op23MatcherDerive.concrete_succeeding_matcher_cpi_witness`), plus a compiled 24-op **active-user equity ledger** (`UserLedger.percolator_extendedTrace_active_user_ledger`, lifted via `LeanSVM.Verify.extendedChainTrace_preserves_of_handler`), compiled U4/U6/M4-trace (`U4U6Compiled`), and concrete U2 instantiations (`Z1BirthParams`). All User & LP invariants are assembled concretely on Solana Mainnet-Beta Round 4 in **`Composition.mainnet_user_lp_and_bounty_invariants`**. Prizes 4 & 5 remain claimable **by design** via honest price moves, funding, legitimate liquidation of an unhealthy Prize 4, skilled flow against stale Pyth quotes (`T7BlackoutAndT8AmmEdge` `T8G`/`T8H`/`T8I`), or quiet-epoch reward auctions (`T9RewardModule` + `UserLpInvariants.r1_reward_claim_exact_once_derived_cpi`); mode-1 wide close with `limitPrice ≠ 0` is intentionally unclamped to `mark ± maxMove` (still gated by signed `limitPrice`); exit liveness covers stale/resolved markets (`≤ oi₀ + 4` txs) and flat portfolios (1-tx exit).
> - **Mainnet Upgrade Authority & Issue #14 Status:** The deployed mainnet **upgrade authority (`A3Mu2n…`)** remains live today until burned to `None` and is explicitly outside every theorem (`DeploymentFacts.upgradeAuthority`; `UserLpInvariants.z3_program_upgrade_immutability` activates permanently once `MainnetFacts.mainnetAllProgramsFrozen` holds under `LeanSVM.Verify.BpfLoaderTrace`, which is part of the runtime TCB). Issue `#14` Finding 1 (non-reducing `OracleAmmMatcher` divergence clamp) is fixed fail-closed in `Percolator/OracleAmmMatcher.lean` (`217e27a`, proved directly on compiled `oracleAmmQuoteBody` in `T7BlackoutAndT8AmmEdge` + LiteSVM `test_42`), and live mainnet `oracle_amm_matcher.so` matches `a1e48a5b…` bit-for-bit.
> - **Compiler Certification & 4/4 Mainnet ELF Byte-Compare:** All 8 production `.so` binaries are compiled with `lean-svm build --certify`, checking `Lower`/`Optimize`/`sBPF` refinement (`certifyLoweredProg = true`, `validateOptProgram = true`, `validateProgramRefinement = true`, 0 unverified peephole rewrites, shipped ELF = certified pre-peephole ELF). All **4/4** deployed Round 4 mainnet ELFs reproduce bit-for-bit identically (`percolator.so` `0cd5124b…`, `oracle_adapter.so` `81994867…`, `reward_module.so` `2f184aec…`, `oracle_amm_matcher.so` `a1e48a5b…`; full table in [`INVARIANTS.md`](INVARIANTS.md)). `Lower`/`Optimize`, ELF encoding, and the Solana/Agave runtime & CPI/syscall semantics remain in the compiler/runtime TCB. Use at your own risk — provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`percolator-lean` is a minimal, composable, **zero-operator-key**, formally verified Solana perpetuals DEX written in **Lean 4** and compiled directly to zero-heap **sBPF v3** (`e_flags = 3`) bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm).

It achieves **full cross-margin capital efficiency on healthy markets** (hedged spreads net 1:1 with zero warmup drag and optional `I_m`-contained cross-PnL fronting) while maintaining **machine-checked per-market risk isolation** and **zero persistent operator/admin/owner/strategist keys across all 5 shared programs** (`Program`, `OracleAdapter`, `OracleAmmMatcher`, `PercolatorVault`, `RewardModule`): permissionlessly created or adversarial markets cannot drain other markets, untouched users, or other markets' insurance pools, and all 6 legacy key/pause padding slots (`DexOff.unused32B`, `MktOff.unused32B`, `AdpOff.unused32B`, `AmmOff.unused32B`, `PvOff.unused32B`, `PvOff.unusedU8`) remain permanently zeroed with 100% byte-identical ABI layouts (`UserLpInvariants.z2_permissionless_rule_gated_transitions`).

The repository ships a minimal core clearinghouse ([`percolator.so`](Percolator/Program.lean)) plus **7 formally verified composable external programs** that integrate via CPI without bloating or modifying the core ABI:
- **[`Percolator.Matcher`](Percolator/Matcher.lean)** (`6,416 B`, certified) — zero-signer-delegation CPI-Out PropAMM supporting single- and multi-market batch fills (`k ∈ [1..8]`) with market allowlist pinning, automatic ramp-cooldown pause (`MErr.paused = 200` during oracle catch-up ramps), spread + inventory-impact quoting, and 0 custody.
- **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (`14,832 B`, certified) — **zero-ABI-change Percolator personal orderbook** (`896 B` `LimitBookCtx` pinning `dex` + `percolatorProg`, 8 independent order slots across any markets) bound via `SetPortfolioMatcher` + `TradeWithMatcher` with `Sysvar1nstructions` caller auth (`LErr.wrongCaller = 302`), opt-in `OrdFlag.pauseOnRamp` (bit 4) ramp protection, reciprocal OCO validation, and wrap-free TWAP intervals. Supports all 13 orderbook modes: multi-order ladders, GTC, GTD expiry, ALO Post-Only, FOK, Reduce-Only, Price Improvement, Stop-Loss Market/Limit, Take-Profit Market/Limit, Trailing Stop (+ permissionless DEX-pinned `Op 5 CrankTrailing`), TWAP Slicer, atomic linked OCO (`ocoLink ∈ 0..7`), Multi-Market Batch Fills (`k ∈ [1..8]`), limit-guarded wide real-price outage closes, and 1-tx crossing-order flash-arb clearing (`16,893 CU`, 0 maker sigs).
- **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (`23,696 B`, certified) — **100% zero-owner immutable (`AmmOff.unused32B = 0`, `Op 1`/`Op 3` dead) EV+ multi-market (`1..8` markets, `1,744 B` `OracleAmmCtx`) GLFT + Cross-Asset Beta + Ceiling-Decay Hawkes Vol + Authenticated-Delta VPIN Oracle AMM** consuming pinned on-chain oracle feeds (`Pyth Pull` / `Chainlink OCR2` / `Switchboard` / `Custom`) cryptographically verified against each market's `OracleAdapter` PDA via `sol_sha256` and immutable per-market `Market.tradeFeeBps` across multiple markets (e.g. BTC/USD + ETH/USD on ONE shared cross-margin `PercolatorVault`) with **zero core DEX changes**, featuring: (1) **Automatic Fee-on-Top Quoting**, (2) **Cross-Asset Correlated-Beta Skew** (`corrGroup` + `crossBetaBps` reading `lpPfl`'s `LegOff.lockedMm` with 0 extra accounts), (3) **Ceiling-Division Hawkes Time-Decay Vol + Saturating Authenticated-Delta VPIN EWMA** (`mulDiv64Ceil` prevents `dt=1` low-vol stripping even when `prevVol < decaySlots`, `ammVolHawkes_spam_cannot_strip`; saturating `ammAuthFlowMag` prevents flip wraparound; persists EWMA only on real fills or real feed moves), (4) **Quadratic GLFT Inventory Tail Curve** (`quadImpactBps`), (5) **Convex Mark-vs-Spot Basis-Lag Surcharge** (`basisSurchargeBps`), worst-of-two stale-lag shielding + confidence pad on BOTH increasing AND reducing fills, EV+ flat-price round-trip guard (`crossBetaBps ≤ baseSpreadBps ∧ maxSkewBps + crossBetaBps ≤ baseSpreadBps + reduceSpreadBps`), `lpPfl.owner == percolatorProg ∧ lpPfl.matcherCtx == ctx` pinning, per-market `maxInvQty`/`maxFillQty`, portfolio-wide split utilization cap (`postNot ≤ (lpEquity * maxUtilBps / 10_000) / nAllowed`), and **100% separate `Portfolio` / `PercolatorVault` risk & funds** from any liquidation takeover vault.
- **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (`18,616 B`, certified) — **100% zero-admin immutable (`AdpOff.unused32B = 0`, `Op 2`/`Op 3`/`Op 4` dead)** permissionless on-chain oracle bridge natively parsing **Pyth Pull (`PriceUpdateV2`, +30s forward clock-skew tolerant)**, **Chainlink OCR2 (`Transmissions`)**, **Switchboard On-Demand (`PullFeedAccountData`, 128-bit `PRECISION=18`)**, custom feeds, **2-leg composite ratios** (`base / quote`, e.g. `STOXX/SOL`), and **birth-only immutable EWMA / Hybrid After-Hours mode (`ix.len >= 117` at `InitAdapter`, closing any post-init Ed25519 keypair backdoor) with active `ewmaMaxDevBps` outlier-spike clamping**, with `isSigner adp` init-hijack protection, pinned feed owners/IDs, confidence & staleness checks, instant 1-slot snap when `OI == 0`, smooth multi-slot auto-clamped convergence, and seamless auto-detection of core built-in deadband funding (`fundBps = 0` when `mkt.fundingCfg != 0`).
- **[`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean)** (`22,160 B`, certified) — **100% zero-key standalone feed-agnostic EWMA & terminal-resolution oracle** (`368 B` `EwmaOracleCfg`, PDA `["ewo", cfg, bump]` verified via `!(isSigner pda)` + `sol_sha256`, supporting `Custom`, `Pyth PriceUpdateV2`, `Chainlink OCR2`, and `Switchboard 128b`) with two birth-immutable modes: **`MODE_AFTER_HOURS (0)`** (live feed when fresh/tight-conf; seamless EV≤0 `Market.premiumEwma` takeover when stale/wide-conf guaranteed by birth-enforced `2 * max(maxFundBps, maxMoveBps) * decaySlots * (markHorizonSlots + 72_000) ≤ irrecFeeBps * 72_000 * markHorizonSlots`; never terminates) and **`MODE_TERMINAL (1)`** (same EV≤0 EWMA until `curSlot >= expirySlot` and birth-pinned terminating feed publishes a post-expiry price in `[minSettlePrice, maxSettlePrice]`, latching immutable `settledPrice` via `LIVE → SETTLING`, stepping monotonically inside `maxMoveBps` to `TERMINATED`, then unconditionally refusing further `UpdateOracle` CPIs so Percolator's permissionless `StartWindDown → ForceClosePair → ResolveMarket` settles all positions at `settledPrice`).
- **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (`29,640 B`, certified) — **100% zero-strategist, zero-pause (`PvOff.unused32B = 0`, `PvOff.unusedU8 = 0`)** permissionless LP share vault (`PVLT` / `PVLR`) owning a SHA-256-verified PDA `Portfolio` (`verifyPvAuthPda` + `!(isSigner vaultAuthPda)` closing Issue `#13` Bug 1 EOA signer hijack!) for zero-ADL liquidation takeovers (`Liquidate mode=1`) and one-shot immutable `1,744 B` `OracleAmmMatcher` binding (pinning `ammCtx.percolatorProg == vault.percProg`, closing Audit A2!), permanent **`DEAD_PV_SHARES = 1_000`** locked on first deposit (`pv_dead_shares_invariant`, `pv_donation_attack_unprofitable` — closing Issue `#13` Bug 2 ERC-4626 share-inflation attacks so ~99.9% of any donation is burned permanently!), spot-divergence & 20% IM cap guards, strict `entryK == kSide` + same-slot coherent NAV valuation, symmetric deposit/redemption NAV (`navDep == totCap`, `#121`), and direct `SvmState.mem` proofs (`bounty5_dumb_operator_isolation_only_lvr`).
- **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (`21,856 B`, certified) — permissionless per-market Gavel $xy=k$ uniform-price batch buy-and-burn module supporting SPL Token, Token-2022, and wSOL with strict 5th-bucket (`F_tot`) isolation, `isSigner bidReceipt` on fresh `BidReceipt` init (closing Audit A6 mempool front-run), closed-market `StartEpoch` safety guard, and anti-rate-collapse reserve-rate floor (`MIN_RATE_E6 = 1_000`).

| Program | Certified ELF `.so` Size (sBPF v3) | sBPF Insns | Stack | Heap | `--certify` (`validateProgramRefinement`) | Formal Lean 4 Proofs (`0 sorry`, `0` custom axioms) |
|---|---:|---:|---:|---:|---|---|
| **[`Percolator.Program`](Percolator/Program.lean)** (Core DEX) | **106,544 B** | 13,276 | 864 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **`Percolator/Verify/`** (38 pure-kernel modules, 50.1k LoC, 602 public theorems / 1,305 incl. private, **3,744** kernel theorems audited automatically on every `lake build` via `HygieneCheck` with 0 unconstrained existentials, strictly `[propext, Classical.choice, Quot.sound]` ONLY, 0 `bv_decide`, 0 `sorry`, 0 `maxHeartbeats`: `Assumptions`, `MainnetFacts`, `T1`–`T10`, `Liveness`, `ChainLift` + `ChainBridge` + 14 `Chain*` 24-op discharge modules, `Op23MatcherDerive`, `InsReceiptSum`, `Z1BirthParams`, `U4U6Compiled`, `UserLedger`, `UserLpInvariants`, `Composition`, `HygieneCheck`) + `UserSecurityWorld` + `Dispatch*` + `AbiProofs` + `Layout` |
| **[`Percolator.Matcher`](Percolator/Matcher.lean)** (CPI-Out PropAMM) | **6,416 B** | 760 | 72 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **7 theorems** (layout, ask/bid bounds, `maxMove` clamp, LP-favorable spread, allowlist) |
| **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (Orderbook) | **14,832 B** | 1,812 | 312 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **9 theorems** (layout, fill conservation, OCO partner sync + reciprocal check, TWAP cap & wrap-free interval, ALO passive, SL/TP triggers, monotone trailing watermark) |
| **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (EV+ Multi-Mkt Oracle AMM) | **23,608 B** | 2,909 | 392 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **15 theorems** + **`T7BlackoutAndT8AmmEdge`** + **`UserLpInvariants.a1_a2_a3_oracle_amm_edge_and_unwind`** (Issue `#14` Finding 1 fail-closed fix + BEFORE-fix counterexamples + un-vacuated compiled `oracleAmmQuoteBody` refinement `T8G`/`T8H`/`T8I` with ZERO free existentials) |
| **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (Oracle Bridge) | **18,616 B** | 2,285 | 544 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **8 theorems** + **`T5OracleAuth`** (clamp + funding bounds, OCR2 ring-buffer, E6 scaling, 2-leg ratio, EWMA bounds/fixed-point/refinement, dead Op 2/3/4) |
| **[`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean)** (After-Hours & Terminal Oracle) | **22,160 B** | 2,728 | 312 B | 0 B | **CERTIFIED** (0 unverified rewrites) | Inline layout & economic invariants (EV≤0 after-hours budget, clamp-safe `SETTLING` convergence, `MODE_TERMINAL` resolution) |
| **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (Percolator Vault) | **29,640 B** | 3,663 | 2,032 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **9 public theorems** + **`T6ShareMath`** + **`UserLpInvariants.a4_vault_share_anti_inflation`** (layout, anti-inflation lock, permanent `DEAD_PV_SHARES = 1_000` floor, NAV non-dilution, symmetric deposit/redemption NAV `#121`, owner-gated withdraw) |
| **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (Buy & Burn) | **21,856 B** | 2,690 | 704 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **11 public theorems** + **`T9RewardModule` / `T10Rounding` / `UserLpInvariants.r1_reward_claim_exact_once_derived_cpi`** (layout, $xy=k$ invariant, batch solvency, quiet-epoch cap, un-vacuated compiled `handleStartEpoch`/`handleSubmitBid`/`handleClaimQuote` under Agave's derived SPL law) |
| *Total* | *8 certified production ELFs* | — | — | **0 B** | **8 / 8 CERTIFIED** | **976 public theorems** (1,866 incl. private across 85,831 LoC; 3,744 `Percolator.Verify.*` kernel theorems build-audited via `HygieneCheck`), `0 sorry`, `0` custom axioms, `0` compiler warnings |

---

## 1. Architecture & Composability

```
┌───────────────────────────┐  ┌───────────────────────────┐  ┌───────────────────────────┐
│ Percolator.Matcher (6.4KB)│  │ LimitMatcher (14.8KB)     │  │ OracleAmmMatcher (23.7KB) │
│ • CPI-Out PropAMM (k=1..8)│  │ • 8-Slot Personal Book    │  │ • Zero-Owner Immutable    │
│ • Zero Signer Delegation  │  │ • 13 Modes + OCO + TWAP   │  │ • EV+ GLFT+CrossBeta+VPIN │
│ • Allowlist + Ramp Pause  │  │ • DEX-Pinned + SysvarAuth │  │ • SHA-256 Adapter Pinning │
└─────────────┬─────────────┘  └─────────────┬─────────────┘  └─────────────┬─────────────┘
              └───────────────────────────┐  │  ┌───────────────────────────┘
                                          ▼  ▼  ▼  CPI-Out (`MRET`) · TradeWithMatcher
┌─────────────────────────────────────────────────────────────────────────────────────────┐
│       percolator-lean Core (106,544 B · 24 ops · sBPF v3 · 0 heap · ZERO KEYS!)         │
│ • Realizable 8-Leg Cross-Margin        • Per-Leg `lockedMm` Firewall                    │
│ • 5-Bucket Exact C+I+R+S+F = V ≤ T     • Built-In Deadband + Coalition-Safe Funding     │
│ • Same-Slot Coherent Freshness (`k`/ADL)• Order-Independent Deficit Escrow (`adl < 1`)  │
│ • Mode-4 Atomic Netting / Flip         • K+1=5 Exact-Ceil Compounded Oracle Envelope    │
│ • Post-ADL Monotone Recovery           • Zero-Heap sol_log_64_ Events · Certified sBPF  │
└─────────────────────────▲─────────────────────────────────────▲─────────────────────────┘
                          │ CPI                                 │ CPI
┌─────────────────────────┴──────────┐  ┌───────────────────────┴─────────────────────────┐
│ Percolator.OracleAdapter (18.6KB)  │  │ Percolator.PercolatorVault (29.6KB) &           │
│ • Pyth V2 / Chainlink / SB 128b    │  │ Percolator.RewardModule (21.9KB)                │
│ • Birth-Only EWMA + Outlier Clamp  │  │ • Zero-Key PDA Vault (1k Dead Shares, SHA256)   │
│ • 0 Admin Keys (Op 2/3/4 Dead)     │  │ • xy=k Buy & Burn (Signed Fresh BidReceipt)     │
└────────────────────────────────────┘  └─────────────────────────────────────────────────┘
```

Keeping matching, personal orderbooks, always-on oracle AMM quoting, external oracle parsing, LP vaults, and fee buy-and-burn in external composable programs keeps the core clearinghouse minimal, auditable, and ABI-stable:
- Any user EOA (or PDA vault) can bind an external matcher context (`Matcher`, `LimitMatcher`, or `OracleAmmMatcher`) to their `Portfolio` via `SetPortfolioMatcher` with **zero signer delegation** and **zero custody**: the matcher only writes `(execPrice_i, fillQty_i)` quotes into its `MRET` context during `TradeWithMatcher` CPI-Out, while `Percolator.Program` enforces margin, `maxMoveBps` clamp, and settlement.
- Any external oracle bridge (Pyth, Switchboard, Chainlink, composite ratio, birth-only EWMA) can hold `Market.oracleAuth` via its PDA and crank `UpdateOracle`, while `OracleAmmMatcher` cryptographically verifies `adpAcc` against `mkt.oracleAuth` via `sol_sha256` and reads the exact same feed account for worst-of-two EV+ quoting on a completely separate vault/portfolio from the liquidation vault.

---

## 2. Core Protocol Design, Zero-Key Isolation & Security Hardening

### 2.1 Zero-Key Architecture & Proven Unused Padding Fields (Bounty 5)

All 5 shared protocol programs (`Program`, `OracleAdapter`, `OracleAmmMatcher`, `PercolatorVault`, `RewardModule`) have **zero persistent admin, owner, strategist, or pause keys from birth**:
- **Core `Program`:** `DexOff.unused32B` (`@ 8`) and `MktOff.unused32B` (`@ 80`) are permanently `0`; `Op 1 UpdateCreateFee`, `Op 3 UpdateMarketAuth`, and `Op 20 SweepSurplus` unconditionally fail `PErr.unauthorized`; `Op 14 StartWindDown` is strictly permissionless stale-oracle only; `InitDex` blocks hostile Token-2022 mint extensions (`6`/`12`/`14`, `PErr.unsupportedMintExt = 128`).
- **`OracleAdapter`:** `AdpOff.unused32B` (`@ 8`) is permanently `0`; `Op 2 InitEwma`, `Op 3 PushEwmaMark`, and `Op 4 BurnAdmin` unconditionally fail `PErr.unauthorized`; `InitAdapter` requires `isSigner adp` and supports birth-only immutable EWMA / Hybrid-AH configuration (`ix.len >= 117`) with active `ewmaMaxDevBps` outlier-spike clamping.
- **`OracleAmmMatcher`:** `AmmOff.unused32B` (`@ 144`) is permanently `0`; `Op 1 UpdateOracleAmm` and `Op 3 BurnAmmOwner` unconditionally fail `PErr.unauthorized`; `InitOracleAmm` requires `isSigner ctx` and SHA-256 verifies each slot's `OracleAdapter` PDA against `mkt.oracleAuth`.
- **`PercolatorVault`:** `PvOff.unused32B` (`@ 8`) and `PvOff.unusedU8` (`@ 5`) are permanently `0`; `InitVault` requires `isSigner vault`, verifies `vaultAuthPda` via `sol_sha256` AND `!(isSigner vaultAuthPda)` (Issue `#13` Bug 1), and locks `DEAD_PV_SHARES = 1_000` on first deposit (Issue `#13` Bug 2); `SetVaultMatcher` is one-shot bind only (`vaultPfl.matcherCtx == 0`, authorized by `isSigner vault`), requires `1,744 B` `OracleAmmMatcher` with `ammCtx.percolatorProg == vault.percProg`, and permanently rejects swaps/revokes (`Op 4 SetPaused` is dead); Option-2 in-place upgrades remain seamless because `unused32B` is never read in `OracleAmmMatcher.verifyOracleAdapterPda` or `PercolatorVault.handleSetVaultMatcher`.
- **Zero-Admin Surface & Rule-Gated Transitions:** [`Percolator/Verify/UserLpInvariants.lean`](Percolator/Verify/UserLpInvariants.lean) (`z2_permissionless_rule_gated_transitions`) and [`Percolator/Verify/ChainBridge.lean`](Percolator/Verify/ChainBridge.lean) (`percolator_extendedChainTrace_z1_birth_params_immutable`) prove that all disabled admin opcodes unconditionally fail `PErr.unauthorized` and all market birth parameters remain immutable over arbitrary `PercolatorExtendedTrace` executions.

### 2.2 Realizable Shared Cross-Margin, SPL Token Custody & Order-Independent Payouts

1. **One shared quote custody vault (`DexVault` PDA `["dvlt", dex]`)**, created and initialized directly on-chain by `InitDex` via `SystemProgram::Transfer + Allocate + Assign + SPL Token InitializeAccount3` (immune to 1-lamport pre-funding griefing).
2. **Exact five-class accounting partition with unsolicited-donation custody inequality:**
   $$C_{\text{tot}} + I_{\text{tot}} + R_{\text{tot}} + S_{\text{tot}} + F_{\text{tot}} = V \le T_{\text{actual}}$$
   where $C_{\text{tot}} = \sum_p (\text{capital}_p + \text{totalLockedMm}_p)$, $I_{\text{tot}} = \sum_m I_m$, $R_{\text{tot}} = \sum_m R_m$, $S_{\text{tot}} = \sum_m S_m$, $F_{\text{tot}} = \sum_m \text{rewardAccrued}_m$, $V$ is `Dex.vaultBalance`, and $T_{\text{actual}}$ is the live SPL Token account balance of `DexVault`.
3. **Order-independent deficit payout fairness (Target #1):** On healthy markets (`adlLong == ADL_ONE && adlShort == ADL_ONE`), `RefreshLeg` immediately credits `posPnl` **1:1 into shared `pfl.capital`** with zero warmup drag. Whenever a market enters ADL bankruptcy deficit (`adlSide < ADL_ONE`) or unlatched `R < P` while live claims remain (`oi > 0 || rawBasis > 0`), `realizeWinnerPnl` escrows newly discovered winner claims inside `posPnl` until `ResolveMarket` / `ClaimResolved`, guaranteeing equal winners receive identical pro-rata shares `floor(posPnl * resolvedNum / resolvedDen)` (`threat_lazy_claim_order_independent_payout`, `realizeWinnerPnl_deficitMode_escrows_until_flat`, `realizeWinnerPnl_issue122_unlatched_forceHaircut_escrows_until_flat`).
4. **Insolvent haircut conservation:** Floor-division payouts never exceed face `posPnl` or isolated $R_m$, and strictly preserve or improve the backing ratio for remaining claimants (`haircutPayout_monotone_ratio`).

### 2.3 Per-Leg `lockedMm` Firewall, Same-Slot Coherent Freshness & Non-Vacuous 24-Op Dispatch Proofs

Each `Portfolio` splits collateral into shared free `capital` and per-leg isolated `leg.lockedMm` (`totalLockedMm = ∑ active_leg.lockedMm`). When leg $j$ incurs a loss or liquidation fee, debits are strictly capped at $\text{availCap}(j) = \text{capital} + \text{leg}_j.\text{lockedMm}$ — other legs' `lockedMm` are **never** touched or raided by market $j$:
- **Non-Circular 24-Opcode `Program.dispatch` Preservation & Master Composition ([`Percolator/Verify/`](Percolator/Verify/Composition.lean)):** `T1.dispatch_preserves_Inv`, `T2.vault_debit_authorized`, `T3.idle_user_no_unauthorized_loss`, and `Composition.bounty_not_claimable` case-split exhaustively across **all 24 opcodes** of compiled `Program.dispatch` on `SvmState.mem` — with **ZERO assumed postconditions**, free moving prices/funding/ADL/fronting, unforgeable `ChainStep`/`serializeTx` signers, and a 0-hypothesis 4-step real-`Program.dispatch` `ChainTrace` witness (`percolator_chainTrace_real_dispatch_witness`)!
- **Same-Slot Coherent Freshness Across ALL State Changes:** Every withdrawal, liquidation, margin-increasing trade, and vault NAV check verifies `leg.lastRefreshSlot == curSlot`, `leg.entryK == mkt.kSide`, `leg.adlFactor == mkt.adlSide`, and `leg.lastMarkPrice == mkt.markPrice`.
- **Overflow-Immune Settlement & `MAX_MKT_NOTIONAL` Cap:** `CreateMarket`, `UpdateOracle`, AND `Trade(mode=0)` enforce `max(oiL, oiS) * markPrice / POS_SCALE <= MAX_MKT_NOTIONAL` (`10^17` = `$100B` at E6), paired with saturating 128-bit settlement arithmetic (`#110`).
- **Bankrupt Settlement Containment, Exact `K+1=5` Ceil Envelope & Coalition-Safe Funding:** `settleAndRefreshLeg` enforces `allowBankrupt = false` on every non-liquidation path (`Custom(107)`); `Liquidate` unconditionally enforces all-leg freshness with `probeBankrupt` deadlock escape; `CreateMarket` enforces exact ceiling `k5MoveBps + liqAtP5 <= mmBps` (`threat_k5_liqFee_at_p5_ceil_exact_bound`), `dt == 1` half-step pacing, `OI == 0` instant snap, Pure-ADL bankruptcy (`$0` direct `I_m` draw), and coalition-safe `irrecFeeBps` in `checkFundingCfg` (Audit A3) + Issue `#124` `premDt = min(dt, decaySlots)` cap.

---

## 3. Account Layouts (0 ABI Size Changes)

| Account | Magic | Size | Key Fields |
|---|---|---:|---|
| **`Dex`** | `PDEX` | 208 B | `unused32B` (`@ 8`, permanently `0`), `quoteMint`, `vaultPda`, `vaultBump`, `decimals`, `allowFreeze`, `feeVault`, `nextMarketId`, `nextPortfolioId`, `createFee`, `vaultBalance (V)`, `totalCapital (C)`, `totalInsurance (I)`, `totalResidual (R)`, `totalSurplus (S)`, `totalRewards (F)` |
| **`Market`** | `MKTP` | 416 B | `status`, `maxFrontBps`, `marketId`, `dex`, `oracleAuth`, `unused32B` (`@ 80`, permanently `0`), `markPrice`, `lastOracleSlot`, `windDownSlot`, `lastRampSlot`, immutable risk params (`imBps`, `mmBps`, `liqFeeBps`, `tradeFeeBps`, `maxMoveBps`, `maxInsDrawBps`, `maxOi`, `exitWindow`, `maxStaleness`, `minMm`, `rewardBps`, `rewardRecipient`, `fundingCfg`), `premiumEwma`, `realizedPool`, `insurance`, `insFronted`, `totalPosPnl`, `totalInsShares`, `oiLong/Short`, `rawBasisLong/Short`, `adlLong/Short`, `kLong/Short`, `resolvedNum/Den`, `activeLegs`, `rewardAccrued` |
| **`Portfolio`** | `PFLO` | 976 B | 144 B header (`legCount`, `portfolioId`, `totalLockedMm`, `dex`, `owner`, `capital`, `totalMm`, `totalIm`, `matcherCtx`) + **8 × 104 B `Leg` slots** (incl. `lockedMm`, `entryK`, `adlFactor`, `lastMarkPrice`, `lastRefreshSlot`, `bankruptMark`) |
| **`InsReceipt`** | `INSR` | 88 B | `marketId`, `owner`, `market`, `shares` |
| **`LimitBookCtx`** | `MRET` | 896 B | 144 B standard `MatcherReturn` (16 B header + 8 × 16 B quotes) + `owner` + `percolatorProg` + `dex` + `paused` + **8 × 80 B `OrderSlot`** |
| **`OracleAmmCtx`** | `MRET` | 1,744 B | 144 B `MatcherReturn` + `unused32B` (`@ 144`, permanently `0`), global spreads/skew/impact/`confMultBps`/`maxUtilBps`, EV+ `u16` params (`crossBetaBps`, `toxicFlowMaxBps`, `basisSurchargeBps`, `quadImpactBps`, `volMultBps`, `ewmaDecaySlots`), `paused`, `allowedCount` (1..8), `allowedMarkets[8]`, immutable `percolatorProg` (32 B) + **8 × 176 B `AmmSlotOff`** |
| **`PercolatorVault`** | `PVLT` | 296 B | `unusedU8` (`@ 5`, permanently `0`), `unused32B` (`@ 8`, permanently `0`), `dex`, `vaultPda`, `portfolio`, `matcherCtx`, `totalShares` (`>= 1_000` dead shares once funded), `allowedMarkets[8]` (+ `PVLR` 88 B LP receipt) |

---

## 4. Core Instruction Set (24 Minimal Instructions)

| Op | Instruction | Purpose |
|---:|---|---|
| 0 | `InitDex` | Initialize `Dex` (208 B, `unused32B = 0`), reject hostile Token-2022 mint extensions (`6`/`12`/`14`), and create/initialize `DexVault` PDA on-chain |
| 1 | `UpdateCreateFee` | Permanently disabled (`PErr.unauthorized` — zero DEX admin key!) |
| 2 | `CreateMarket` | Permissionlessly create isolated `Market` (416 B, `unused32B = 0`) enforcing exact-ceil `K+1=5` solvency envelope, `MAX_MKT_NOTIONAL`, coalition-safe `irrecFeeBps` funding guard, `minMm` & `rewardBps` |
| 3 | `UpdateMarketAuth` | Permanently disabled (`PErr.unauthorized` — zero market admin key!) |
| 4 | `UpdateOracle` | Rate-limited (`curSlot > lastOracleSlot`), clamped mark price + funding step + `MAX_MKT_NOTIONAL` guard |
| 5 | `InitPortfolio` | Initialize 8-leg shared cross-margin `Portfolio` (976 B, EOA or PDA owner) |
| 6 | `DepositCollateral` | Permissionlessly deposit quote SPL tokens into any portfolio's shared `capital` |
| 7 | `WithdrawCollateral` | Owner-signed withdrawal enforcing same-slot coherent leg freshness + `freeCap' + totalLockedMm >= totalIm` |
| 8 | `DepositInsurance` | Mint isolated LP shares for `I_m` (`MIN_FIRST_INS_DEPOSIT`, `insFronted == 0`), or permanently donate (`donate=1`) |
| 9 | `WithdrawInsurance` | Burn LP shares for pro-rata `I_m` (immediate when `OI == 0 ∧ rawBasis == 0`; also live while `OI > 0` when `insFronted == 0 ∧ adl == ADL_ONE` after 160-slot anti-JIT cooldown `#117`; allows worthless share burn post-tombstone) |
| 10 | `RefreshLeg` | Permissionless $O(1)$ settle (`allowBankrupt = false`), backed/fronted `posPnl` realization (escrowed in deficit mode), firewall sync & coherent state stamp |
| 11 | `Trade` | Bilateral open (`mode=0`), proportional reduce (`mode=1`), same-side hand-off (`mode=2/3`), or atomic netting/flip (`mode=4`) with optional clamped `execPrice` spread & anti-IM-stripping (`#126`) |
| 12 | `Liquidate` | Permissionless partial/full liquidation (`mode=0` fallback or `mode=1` zero-ADL takeover) with post-`liqFee` solvency, unconditional coherent all-leg freshness, `probeBankrupt` deadlock escape, and Pure ADL |
| 13 | `ClearDeadLeg` | Permissionlessly clear zero-OI post-ADL leg & reset `adlSide → ADL_ONE` |
| 14 | `StartWindDown` | Strictly permissionless stale-oracle transition to `WindDown` (zero admin override!) |
| 15 | `ForceClosePair` | Permissionless post-`exitWindow` forced bilateral close |
| 16 | `ResolveMarket` | Snapshot immutable pro-rata payout ratio once `oi = rawBasis = activeLegs = 0` |
| 17 | `ClaimResolved` | Order-independent pro-rata claim from `R_m` into shared `pfl.capital` |
| 18 | `TombstoneMarket` | Permanently seal drained market (`I_m = 0 ∧ P^+_m = 0 ∧ rewardAccrued = 0`) |
| 19 | `CloseAccount` | Unified rent reclaim with permanent `MAGIC_CLOSED` (`DEAD`) stamp for empty `Portfolio`, `InsReceipt`, or `Tombstoned` `Market` |
| 20 | `SweepSurplus` | Permanently disabled (`PErr.unauthorized` — zero DEX admin key!) |
| 21 | `ClaimReward` | Permissionless-market `rewardRecipient`-signed claim of accrued `Market.rewardAccrued` (`F_m`) |
| 22 | `SetPortfolioMatcher` | Portfolio owner binds/unbinds an external `Matcher`, `LimitMatcher`, or `OracleAmmMatcher` context (`PflOff.matcherCtx`) with 0 signer delegation |
| 23 | `TradeWithMatcher` | Single- or multi-market batch (`k ∈ [1..8]`) taker fill via CPI-Out to maker's bound matcher |

---

## 5. Structured Zero-Heap Event Logs (`sol_log_64_`)

| Tag | Event | Payload `(arg0, arg1, arg2, arg3, arg4)` |
|---:|---|---|
| `1` | `Oracle` | `(1, marketId, newPrice, fundSign, fundE6)` |
| `2` | `Trade` | `(2, (marketId << 8) \| mode, qty, execPrice, markPrice)` |
| `3` | `Liquidate` | `(3, (marketId << 8) \| mode, rawClose, liqFee, shortfall)` |
| `4` | `Deposit` | `(4, portfolioId, amount, newCapital, 0)` |
| `5` | `Withdraw` | `(5, portfolioId, amount, newCapital, 0)` |
| `6` | `ForceClose` | `(6, marketId, closedQty, remainingOi, slot)` |
| `7` | `Resolve` | `(7, marketId, resolvedNum, resolvedDen, 0)` |
| `8` | `SweepSurplus` | `(8, sweepAmt, remainingSurplus, 0, 0)` |
| `9` | `ClaimReward` | `(9, marketId, claimAmt, remainingReward, 0)` |

---

## 6. Verification & Benchmarks (LiteSVM `0.18.2` / Agave `4.3.2`, Certified sBPF v3)

See [`INVARIANTS.md`](INVARIANTS.md) for the full catalog of formal Lean 4 theorems (including the 32-module `Percolator/Verify/` pure-kernel suite, `0 sorry`, `0` custom axioms, `0` compiler warnings, and `LeanSVM.Verify.Hygiene.auditNamespace` check) plus exact `#print axioms`, 4/4 mainnet ELF SHA-256 parity table, and TCB audit. All **17 end-to-end LiteSVM suites** in [`svm-runner/src/main.rs`](svm-runner/src/main.rs) + **42 standalone Cargo release tests** in [`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs) (including `test_42_issue14_oracle_amm_non_reducing_clamp_fail_closed`) pass 100% on certified sBPF v3 ELFs (`e_flags = 3`, 0 relocations, 0 heap, `validateProgramRefinement = true`):

### Worst-Case 8-Leg / 16-Leg CU & Legacy Wire-MTU Benchmarks (Suite 11)

| Role & Worst-Case Transaction | Compute Units | % of 200k Default CU | Legacy Wire Size | % of 1,232 B MTU |
|---|---:|---:|---:|---:|
| **User — 8-Leg Atomic Withdraw** `[8× RefreshLeg + WithdrawCollateral]` | **16,303 CU** | 8.2% | **801 B** | 65.0% |
| **User — Double-8-Leg Trade** `[16× RefreshLeg + Trade]` (16 legs) | **28,426 CU** | 14.2% | **872 B** | 70.8% |
| **User — Position Hand-Off** `[7× RefreshLeg + Trade(mode=2 / mode=3)]` | **15,181 / 15,686 CU** | 7.6% / 7.8% | **800 B** | 64.9% |
| **User — Post-ADL Open** `[15× RefreshLeg + Trade(mode=0)]` | **29,049 CU** | 14.5% | **864 B** | 70.1% |
| **Liquidation Keeper — 8-Leg Fallback** `[7× RefreshLeg + Liquidate(mode=0)]` | **16,189 CU** | 8.1% | **697 B** | 56.6% |
| **Liquidation Keeper — Double-8-Leg Post-ADL Takeover** `[14× RefreshLeg + Liquidate(mode=1)]` | **26,935 CU** | 13.5% | **883 B** | 71.7% |
| **Crank — 8-Market Oracle Batch** `[8× UpdateOracle]` (1 tx) | **5,696 CU** | 2.8% | **702 B** | 57.0% |
| **Crank — `OracleAdapter` CPI** (single / 8-market batch) | **2,338 / 18,704 CU** | 1.2% / 9.4% | — | — |
| **Percolator `LimitMatcher` — 1-Tx Crossing Flash-Arb** `[2× TradeWithMatcher]` (0 maker sigs) | **16,893 CU** | 8.4% | — | — |
| **PropAMM Batch CPI-Out** (`k=1` open/close, `k=2`, `k=5` open/close) | **6,002 / 4,849 / 10,232 / 27,663 / 19,405 CU** | 2.4%–13.8% | — | — |
| **Atomic Position Flip (`mode=4`)** (direct / `k=3` PropAMM batch flip) | **6,069 / 31,104 CU** | 3.0% / 15.6% | — | — |

### Full 17-Suite Verification Summary

1. **Suite 1 — On-Chain `InitDex` PDA Vault Creation (`5,590 CU`)**: Real SPL `DexVault` PDA creation despite 1-lamport pre-funding griefing; rejects fake token/system programs & bad bumps.
2. **Suite 2 — Multi-Market Creation (`3,560 CU`)**: Enforces `K+1=5` solvency envelope & isolated `I_m`.
3. **Suite 3 — Cross-Margin Capital Efficiency (`trade 3,589 CU`, `refresh 1,307 CU`, `atomic-wdr 5,032 CU`)**: Hedged BTC/ETH spread survives parallel drop with 0 liquidation and atomic withdrawal.
4. **Suite 4 — Permissionless 8-Leg Cross-Margin Firewall + God-Mode `RUG` Immunity (`liq 4,089 CU`)**: Zero shielding, zero cross-insurance leak, stale-leg non-blocking, Bug 1B/1C checks.
5. **Suite 5 — Runtime Security Regressions**: Rejects same-slot oracle spam, unclamped jumps, executable `noop.so` as `tokenProgram`, wrong mint/vault, aliased trades, live-OI insurance withdrawals.
6. **Suite 6 — Post-ADL Recovery, Wind-Down, Tombstone & Rent Reclaim (`clearDeadLeg 1,257 CU`, `closeAccount 1,125 CU`)**.
7. **Suite 7 — Bounded `execPrice` Spreads, Zero-Key Immutability, `minMm` Floor, Donated-Insurance Tombstone & `sol_log_64_` Events**.
8. **Suite 8 — 1,000-Step Stateful Fuzzer**: 423 valid randomized cross-margin txs checking exact 5-bucket global & per-market invariants — 0 violations.
9. **Suite 9 — External CPI (`OracleAdapter` Pyth/CL/SB/Ratio/EWMA + `Matcher` + Atomic Crank+LP Bundle + `K=4` Censored Liquidation)**.
10. **Suite 10 — Core Hardening & Partial Permissionless Takeover (`5,644 CU`, gradual fee `< max`, 0 ADL)**.
11. **Suite 11 — Worst-Case 8-Leg & 16-Leg CU/MTU Exhaustion + Anti-Selective-Liquidation + Post-ADL Recovery + Position Hand-Off**.
12. **Suite 12 — 42 Functional, Security, Orderbook, Outage, Built-In Funding, EV+ Multi-Market Oracle AMM, Bounty 5, Audit, Zero-Key `EwmaOracle` & Issue #14 Tests ([`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs))**:
    - `t01`–`t18`: Deposit/withdraw/reclaim, Long/Short PnL + fees, scale-in & partial closes, flips, spreads, funding, 3 exit-order permutations, partial/full liqs, `PercolatorVault` takeovers, cross-margin offset, margin/freshness guards, AMM fills, Insurance LP yield & redemption, wind-down lifecycle, revival/dirty-init regressions, `forceHaircut`, freeze flag, `I_m`-fronting & `mode=4` edge cases.
    - `t19`–`t28`: 13-mode `LimitMatcher` + 1-tx crossing flash-arb (`16,893 CU`), audited exploit kill regressions (`#109`, `#107`, `#110`, `#100`, `#113`), 12h halt + 30m outage suite, 7-cell UX matrix, built-in deadband funding, and 6-exploit + 4-landmine kill suite.
    - `t29`–`t38`: Same-slot staleness kill, User-POV Targets #1/#2/#3/#6/#8, `OracleAmmMatcher` LoF hardening, `#117` active-OI insurance withdraw liveness, `#121` symmetric vault NAV, BTC+ETH multi-market shared `OracleAmm` vault, EV+ GLFT + Cross-Beta + VPIN + Quad Impact, `#122` unlatched `R < P` `forceHaircut` block, `#124` `dt > decaySlots` wash negative-EV, and `#126` `mode=1/2` wide-spread IM stripping block.
    - **`t39` (`boring_39_bounty5_dumb_operator_isolation`)**: Verifies Bounty 5 zero-key isolation across all 5 shared programs — blocks mempool init-hijacks (`102`), wrong/fake Pyth feeds, `272 B` PropAMM binding (`507`), matcher swap/revoke (`102`), AMM takeover (`507`), `spotDiverged` (`509`), `>20%` IM cap (`510`), and hostile Token-2022 extensions `6`/`12`/`14` (`128`).
    - **`t40` (`boring_40_issue13_and_full_audit_regressions`)**: Verifies Issue `#13` + all 6 audit fixes — rejects signed attacker EOA & forged non-PDA `vaultAuthPda` (`102`), defeats exact `#13` share-inflation donation PoC via `DEAD_PV_SHARES = 1_000` (attacker loses ~99.9%, victim keeps >99.95%), verifies dead `OracleAdapter` Op 2 (`102`) + active `ewmaMaxDevBps` outlier-spike clamping, rejects `ammCtx` with spoofed `percolatorProg != vault.percProg` (`503`), proves ceiling Hawkes decay retains `volEwmaBps` across 10 `dt=1` spam quotes, and enforces `isSigner bidReceipt` on fresh `RewardModule.SubmitBid`.
    - **`t41` (`boring_41_ewma_oracle_after_hours_and_terminal_resolution`)**: Verifies zero-key standalone `Percolator.EwmaOracle` (`22,160 B`, certified) — blocks signed EOA/forged PDA (`705`), unsafe EV≤0 fee budgets (`704`), and unknown opcodes (`123`); verifies `MODE_AFTER_HOURS` with Pyth `PriceUpdateV2` stale takeover (`TriggerSettle` blocked `706`, smooth after-hours drift, wash attacker burns >2× irrecoverable fees into `Dex.totalSurplus`, smooth live Pyth resume); verifies feed-agnostic `MODE_TERMINAL` with BOTH Pyth (`$1.50 → $2.00` YES, 6 cranks) and Chainlink OCR2 (`$1.50 → $1.00` NO, 8 cranks) → `STATE_TERMINATED` (`700`) → permissionless `StartWindDown → ForceClosePair → ResolveMarket`!
    - **`t42` (`test_42_issue14_oracle_amm_non_reducing_clamp_fail_closed`)**: Verifies the hardened clean-room fix for Issue `#14` Finding 1 (`217e27a`): non-reducing buy/sell quotes fail closed with `AErr.oracleDiverged (604)` whenever full spread + fee would be truncated by `[markLo, markHi]` or underflow `refP <= dlt` (with `markLo = 1`), while healthy fills preserve full `edgeBps + mktFeeBps`!
13. **Suite 13 — Gavel $xy=k$ Uniform-Price Batch Reward Modules**: 8-leg user × 8 unique modules (6× SPL + Token-2022 + wSOL), R1–R6 verified (`settle max 3,401 CU`, `claim max 2,311 CU`).
14. **Suite 14 — Unified Single/Multi-Market CPI-Out PropAMM**: 0 signer delegation, 1-CPI `k=2` & `k=5` mixed Long/Short hedged discount, 12 attacks blocked (`evil_matcher.so`).
15. **Suite 15 — Atomic Position Flip (`mode=4`) + Zero-Key AMM & Liq `PercolatorVault`s**: Direct flip `6,069 CU`, `k=3` batch flip `31,104 CU`, `PercolatorVault` (`29,640 B`) AMM + Liq takeovers with 0 ADL and 0 keys.
16. **Suite 16 — Full Red-Team + Percolator-UX Capital Efficiency Regressions**: `16A` `M_atk -> I_BTC` contagion defeated, `16B` PropAMM allowlist, `16C` `PercolatorVault` rugs blocked, `16D` `mode=2/3` handoff fee, `16E` -20% hedged survival & 3rd-leg cross reuse.
17. **Suite 17 — Strict ABI Dup-Stub Regressions (`17A`) + 5,000-Step Multi-Program Adversarial Fuzzer (`17B`)**: 3,868 valid txs across all binaries + 516 adversarial probes blocked, 0 invariant violations.

---

## 7. Build & Reproduce

```bash
# Run full Lean 4 kernel proof verification (including the 32-module pure-kernel Percolator/Verify/ suite,
# 0 sorry, 0 custom axioms, 0 warnings), compile & --certify all 8 production sBPF v3 .so binaries
# (+ test evil_matcher.so), and run all 17 LiteSVM suites:
./scripts/build-and-test.sh

# Run all 42 standalone exchange, security, orderbook, outage, funding, EV+ multi-market Oracle AMM,
# Bounty 5, Issue #13, Issue #14 Finding 1, full-audit & zero-key EwmaOracle LiteSVM tests:
cargo test --manifest-path svm-runner/Cargo.toml --release
```

---

## 8. License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE).

This repository is experimental and provided **for educational and research purposes only**. Do not deploy these programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
