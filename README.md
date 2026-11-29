# `percolator-lean` — Formally Verified Realizable Cross-Margin Perpetuals DEX on Solana

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This repository, on-chain programs, and formal proofs are provided **strictly for educational and research purposes**. This code has **not** undergone an independent third-party security audit and is **not** intended for production deployment or handling real user funds. Formal proofs apply only to the explicitly modeled specifications and invariants and do not guarantee the absence of bugs across unverified handlers, external integrations, or the compiler/runtime boundary. Use at your own risk — provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`percolator-lean` is a minimal, composable, formally verified Solana perpetuals DEX written in **Lean 4** and compiled directly to zero-heap **sBPF v3** (`e_flags = 3`) bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm).

It achieves **full cross-margin capital efficiency on healthy markets** (hedged spreads net 1:1 with zero warmup drag and optional `I_m`-contained cross-PnL fronting) while maintaining **machine-checked per-market risk isolation**: permissionlessly created or adversarial markets cannot drain other markets, untouched users, or other markets' insurance pools.

The repository ships a minimal core clearinghouse ([`percolator.so`](Percolator/Program.lean)) plus **6 formally verified composable external programs** that integrate via CPI without bloating or modifying the core ABI:
- **[`Percolator.Matcher`](Percolator/Matcher.lean)** (`6,280 B`) — zero-signer-delegation CPI-Out PropAMM supporting single- and multi-market batch fills (`k ∈ [1..8]`) with market allowlist pinning, automatic ramp-cooldown pause (`MErr.paused = 200` during oracle catch-up ramps), spread + inventory-impact quoting, and 0 custody.
- **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (`14,480 B`) — **zero-ABI-change Percolator personal orderbook** (`896 B` `LimitBookCtx` pinning `dex` + `percolatorProg`, 8 independent order slots across any markets) bound via `SetPortfolioMatcher` + `TradeWithMatcher` with `Sysvar1nstructions` caller auth (`LErr.wrongCaller = 302`), opt-in `OrdFlag.pauseOnRamp` (bit 4) ramp protection, reciprocal OCO validation, and wrap-free TWAP intervals. Supports all 13 orderbook modes: multi-order ladders, GTC, GTD expiry, ALO Post-Only, FOK, Reduce-Only, Price Improvement, Stop-Loss Market/Limit, Take-Profit Market/Limit, Trailing Stop (+ permissionless DEX-pinned `Op 5 CrankTrailing`), TWAP Slicer, atomic linked OCO (`ocoLink ∈ 0..7`), Multi-Market Batch Fills (`k ∈ [1..8]`), limit-guarded wide real-price outage closes, and 1-tx crossing-order flash-arb clearing (`16,722 CU`, 0 maker sigs).
- **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (`24,392 B`) — **EV+ multi-market (`1..8` markets, `1,744 B` `OracleAmmCtx`) GLFT + Cross-Asset Beta + Hawkes Time-Decay Vol + Authenticated-Delta VPIN Oracle AMM** consuming pinned on-chain oracle feeds (`Pyth Pull` / `Chainlink OCR2` / `Switchboard` / `Custom`) and immutable per-market `Market.tradeFeeBps` across multiple markets (e.g. BTC/USD + ETH/USD on ONE shared cross-margin `PercolatorVault`) with **zero core DEX changes**, featuring: (1) **Automatic Fee-on-Top Quoting** (reads each market's immutable `Market.tradeFeeBps` at `InitOracleAmm` and automatically adds it on top of every inventory-increasing fill so net flat-price round-trip LP EV after fees is unconditionally `≥ 0`), (2) **Cross-Asset Correlated-Beta Skew** (`corrGroup` + `crossBetaBps` reading `lpPfl`'s `LegOff.lockedMm` with 0 extra accounts), (3) **Sampling-Frequency-Invariant Hawkes Time-Decay Vol + Authenticated-Delta VPIN EWMA** (`curVol = min(10_000, decVol + instVol)`, persists EWMA only on real fills or real feed moves so permissionless direct `Op 2` spam is 100% no-op on both `volEwmaBps` and `flowEwmaBiased`; strictly `≥ 0` on the hit side, `0` on contrarian & reducing fills), (4) **Quadratic GLFT Inventory Tail Curve** (`quadImpactBps`), (5) **Convex Mark-vs-Spot Basis-Lag Surcharge** (`basisSurchargeBps`), worst-of-two stale-lag shielding + confidence pad on BOTH increasing AND reducing fills, EV+ flat-price round-trip guard (`crossBetaBps ≤ baseSpreadBps ∧ maxSkewBps + crossBetaBps ≤ baseSpreadBps + reduceSpreadBps`), `lpPfl.owner == percolatorProg ∧ lpPfl.matcherCtx == ctx` pinning, per-market `maxInvQty`/`maxFillQty`, portfolio-wide split utilization cap (`postNot ≤ (lpEquity * maxUtilBps / 10_000) / nAllowed`), permanent `Op 3 BurnAmmOwner`, and **100% separate `Portfolio` / `PercolatorVault` risk & funds** from any liquidation takeover vault.
- **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (`20,360 B`) — permissionless on-chain oracle bridge natively parsing **Pyth Pull (`PriceUpdateV2`, +30s forward clock-skew tolerant)**, **Chainlink OCR2 (`Transmissions`)**, **Switchboard On-Demand (`PullFeedAccountData`, 128-bit `PRECISION=18`)**, custom feeds, **2-leg composite ratios** (`base / quote`, e.g. `STOXX/SOL`), **EWMA smoothing + Hybrid After-Hours mode**, and **Op 4 `BurnAdapterAdmin`** (permanently zeroing `AdpOff.admin` to lock pure feed pricing), with pinned feed owners/IDs, confidence & staleness checks, instant 1-slot snap when `OI == 0`, smooth multi-slot auto-clamped convergence (in lockstep with core `dt == 1` half-step pacing), and seamless auto-detection of core built-in deadband funding (`fundBps = 0` when `mkt.fundingCfg != 0`).
- **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (`20,328 B`) — permissionless LP share vault (`PVLT` / `PVLR`) owning a PDA `Portfolio` for zero-ADL liquidation takeovers (`Liquidate mode=1`) and allowlist-pinned market-making with exact `272 B` / `1,744 B` matcher pinning, anti-ERC-4626-inflation first-deposit locking, strict `entryK == kSide` + same-slot coherent NAV valuation (blocking same-slot oracle-front-run LP sandwiches), symmetric deposit/redemption NAV (`navDep == totCap`, blocking newcomer overcharge on unsettled `posPnl` while keeping withdrawals 100% live `#121`), and direct `SvmState.mem` deposit/withdraw auth, lockup, share-bound & NAV non-dilution proofs.
- **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (`20,712 B`) — permissionless per-market Gavel $xy=k$ uniform-price batch buy-and-burn module supporting SPL Token, Token-2022, and wSOL with strict 5th-bucket (`F_tot`) isolation, closed-market `StartEpoch` safety guard, and anti-rate-collapse reserve-rate floor (`MIN_RATE_E6 = 1_000`).

| Program | ELF `.so` Size (sBPF v3) | sBPF Insns | Stack | Heap | Formal Lean 4 Proofs (`0 sorry`, `0` custom axioms) |
|---|---:|---:|---:|---:|---|
| **[`Percolator.Program`](Percolator/Program.lean)** (Core DEX) | **91,800 B** | 11,433 | 864 B | 0 B | **387 public theorems** across `Spec`/`Proofs`/`TraceProofs`/`ThreatModel`/`BountyProofs`/`LivenessProofs`/`Refinement`/`AbiProofs`/`HandlerProofs`/`ExternalProofs`/`Layout` |
| **[`Percolator.Matcher`](Percolator/Matcher.lean)** (CPI-Out PropAMM) | **6,280 B** | 743 | 72 B | 0 B | **7 theorems** (layout, ask/bid bounds, `maxMove` clamp, LP-favorable spread, allowlist) |
| **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (Orderbook) | **14,480 B** | 1,768 | 312 B | 0 B | **9 theorems** (layout, fill conservation, OCO partner sync + reciprocal check, TWAP cap & wrap-free interval, ALO passive, SL/TP triggers, monotone trailing watermark) |
| **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (EV+ Multi-Mkt Oracle AMM) | **24,392 B** | 3,007 | 400 B | 0 B | **15 theorems** (1,744 B EV+ multi-market layout, worst-of-two lag shield, strictly favorable ask/bid, skew rebalancing, fee-aware full 4-algo EV+ non-negative round-trip proof, authenticated-delta VPIN anti-spoof, sampling-frequency-invariant Hawkes time-decay vol anti-strip, cross-beta amplifying > hedging, monotone bounded quadratic GLFT & VPIN surcharges, no stale reducing clamp, single- & multi-market portfolio leverage/liquidity cap, disjoint vault risk) |
| **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (Oracle Bridge) | **20,360 B** | 2,503 | 552 B | 0 B | **8 theorems** (clamp + funding bounds, OCR2 ring-buffer, E6 scaling, 2-leg ratio, EWMA bounds/fixed-point/refinement) |
| **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (Percolator Vault) | **20,328 B** | 2,499 | 2,032 B | 0 B | **7 public theorems** (8 incl. private + 3 direct `SvmState.mem` theorems in `ExternalProofs`: layout, anti-inflation lock, NAV non-dilution, symmetric deposit/redemption NAV `#121`, deposit/withdraw auth/lockup/shares, withdrawal solvency, allowlist subset anti-rug) |
| **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (Buy & Burn) | **20,712 B** | 2,547 | 704 B | 0 B | **11 public theorems** (12 incl. private; layout, $xy=k$ invariant, batch solvency, quiet-epoch cap, spam monotonicity, anti-collapse healthy/dust/empty rate proofs, exact fee-split conservation) |
| *Total* | *7 production ELFs* | — | — | **0 B** | **444 public theorems** (517 incl. private lemmas), `0 sorry`, `0` custom axioms |

---

## 1. Architecture & Composability

```
┌───────────────────────────┐  ┌───────────────────────────┐  ┌───────────────────────────┐
│ Percolator.Matcher (6.3KB)│  │ LimitMatcher (14.5KB)     │  │ OracleAmmMatcher (22.8KB) │
│ • CPI-Out PropAMM (k=1..8)│  │ • 8-Slot Personal Book    │  │ • EV+ GLFT+CrossBeta+VPIN │
│ • Zero Signer Delegation  │  │ • 13 Modes + OCO + TWAP   │  │ • Worst-of-2 Lag Shield   │
│ • Allowlist + Ramp Pause  │  │ • DEX-Pinned + SysvarAuth │  │ • Separate Vault & Risk   │
└─────────────┬─────────────┘  └─────────────┬─────────────┘  └─────────────┬─────────────┘
              └───────────────────────────┐  │  ┌───────────────────────────┘
                                          ▼  ▼  ▼  CPI-Out (`MRET`) · TradeWithMatcher
┌─────────────────────────────────────────────────────────────────────────────────────────┐
│             percolator-lean Core (91,368 B · 24 ops · sBPF v3 · 0 heap)                 │
│ • Realizable 8-Leg Cross-Margin        • Per-Leg `lockedMm` Firewall                    │
│ • 5-Bucket Exact C+I+R+S+F = V ≤ T     • Built-In Deadband + Coalition-Safe Funding     │
│ • Same-Slot Coherent Freshness (`k`/ADL)• Order-Independent Deficit Escrow (`adl < 1`)  │
│ • Mode-4 Atomic Netting / Flip         • K+1=5 Compounded Oracle Envelope               │
│ • Post-ADL Monotone Recovery           • Zero-Heap sol_log_64_ Events                   │
└─────────────────────────▲─────────────────────────────────────▲─────────────────────────┘
                          │ CPI                                 │ CPI
┌─────────────────────────┴──────────┐  ┌───────────────────────┴─────────────────────────┐
│ Percolator.OracleAdapter (20.4KB)  │  │ Percolator.PercolatorVault (20.3KB) &           │
│ • Pyth V2 / Chainlink / SB 128b    │  │ Percolator.RewardModule (20.7KB)                │
│ • 2-Leg Ratios + EWMA + BurnAdmin  │  │ • PDA Takeover Vault + xy=k Buy & Burn          │
└────────────────────────────────────┘  └─────────────────────────────────────────────────┘
```

Keeping matching, personal orderbooks, always-on oracle AMM quoting, external oracle parsing, LP vaults, and fee buy-and-burn in external composable programs keeps the core clearinghouse minimal, auditable, and ABI-stable:
- Any user EOA (or PDA vault) can bind an external matcher context (`Matcher`, `LimitMatcher`, or `OracleAmmMatcher`) to their `Portfolio` via `SetPortfolioMatcher` with **zero signer delegation** and **zero custody**: the matcher only writes `(execPrice_i, fillQty_i)` quotes into its `MRET` context during `TradeWithMatcher` CPI-Out, while `Percolator.Program` enforces margin, `maxMoveBps` clamp, and settlement.
- Any external oracle bridge (Pyth, Switchboard, Chainlink, composite ratio, EWMA) can hold `Market.oracleAuth` via its PDA and crank `UpdateOracle`, while `OracleAmmMatcher` reads the exact same feed account for worst-of-two EV+ quoting on a completely separate vault/portfolio from the liquidation vault.

---

## 2. Core Protocol Design & User-POV Adversarial Guarantees

### 2.1 Realizable Shared Cross-Margin, SPL Token Custody & Order-Independent Payouts

1. **One shared quote custody vault (`DexVault` PDA `["dvlt", dex]`)**, created and initialized directly on-chain by `InitDex` via `SystemProgram::Transfer + Allocate + Assign + SPL Token InitializeAccount3` (immune to 1-lamport pre-funding griefing).
2. **Exact five-class accounting partition with unsolicited-donation custody inequality:**
   $$C_{\text{tot}} + I_{\text{tot}} + R_{\text{tot}} + S_{\text{tot}} + F_{\text{tot}} = V \le T_{\text{actual}}$$
   where $C_{\text{tot}} = \sum_p (\text{capital}_p + \text{totalLockedMm}_p)$ (shared free collateral + per-leg isolated maintenance margin), $I_{\text{tot}} = \sum_m I_m$ (per-market isolated insurance), $R_{\text{tot}} = \sum_m R_m$ (per-market isolated realized loser pools), $S_{\text{tot}} = \sum_m S_m$ (rounding sinks + orphan dust), $F_{\text{tot}} = \sum_m \text{rewardAccrued}_m$ (per-market reward module accruals), $V$ is `Dex.vaultBalance`, and $T_{\text{actual}}$ is the live SPL Token account balance of `DexVault` (unsolicited direct SPL transfers strictly increase $T_{\text{actual}} - V \ge 0$ without breaking solvency or inflating any account's claim).
3. **Order-independent deficit payout fairness (Target #1):** On healthy markets (`adlLong == ADL_ONE && adlShort == ADL_ONE`), `RefreshLeg` immediately credits `posPnl` **1:1 into shared `pfl.capital`** with zero warmup drag. Whenever a market enters ADL bankruptcy deficit (`adlSide < ADL_ONE`) while live claims remain (`oi > 0 || rawBasis > 0`), `realizeWinnerPnl` escrows newly discovered winner claims inside `posPnl` (never letting a faster bot drain scarce `R_m` at 100% ahead of unrefreshed equal winners!) until the market resolves (`ResolveMarket` / `ClaimResolved`), where every winner receives the exact order-independent pro-rata share `floor(posPnl * resolvedNum / resolvedDen)` (`threat_lazy_claim_order_independent_payout`, `realizeWinnerPnl_deficitMode_escrows_until_flat`, verified in `t30`: Alice/Bob get exact `$110/$110` under both refresh orders!).
4. **Insolvent haircut conservation:** Floor-division payouts never exceed face `posPnl` or isolated $R_m$, and strictly preserve or improve the backing ratio for remaining claimants (`haircutPayout_monotone_ratio`).

### 2.2 Per-Leg `lockedMm` Firewall, Same-Slot Coherent Freshness & Cross-Market Non-Contagion

Each `Portfolio` splits collateral into shared free `capital` and per-leg isolated `leg.lockedMm` (`totalLockedMm = ∑ active_leg.lockedMm`), with exact accounting invariant $C_{\text{tot}} = \sum_p (\text{capital}_p + \text{totalLockedMm}_p)$. When leg $j$ incurs a loss or liquidation fee, debits are strictly capped at:

$$\text{availCap}(j) = \text{capital} + \text{leg}_j.\text{lockedMm}$$

Other legs' `lockedMm` (`otherLocked = totalLockedMm - leg_j.lockedMm`) are **never** touched or raided by market $j$:
- **Same-Slot Coherent Freshness Across ALL State Changes (Target #2):** Every withdrawal (`WithdrawCollateral`), liquidation (`Liquidate`), margin-increasing trade (`Trade` / `TradeWithMatcher`), and vault NAV check (`PercolatorVault`) verifies not only `leg.lastRefreshSlot == curSlot`, but also `leg.entryK == mkt.kSide`, `leg.adlFactor == mkt.adlSide`, and `leg.lastMarkPrice == mkt.markPrice` (`verifyLegFreshAgainstMkt_sound`, `checkAllLegsFreshLoop_sound`, `pvVault_verifyLegMarketEntryK_enforces_postOracle_entryK`). Updating an oracle, funding, or ADL mid-slot immediately invalidates stale legs until refreshed (`t29` & `t30`!).
- **Strict Permissionless Non-Contagion:** Even a god-mode attacker who creates a malicious market `M_atk`, pumps it +25%–+1000%, and drains shared `freeCapital -> 0` and `M_atk.lockedMm -> 0` leaves `BTC.lockedMm` **bit-for-bit intact** (`svm_to_firewall_multi_market_isolation`, `threat_multi_market_permissionless_firewall_non_contagion`), guaranteeing `shortfall = 0` and `0` draw on `I_BTC`.
- **Full Percolator-UX Capital Efficiency:** Free excess capital above `totalLockedMm` (plus instant realized profits) flows 1:1 across all 8 legs, letting hedged cross-margin portfolios survive deep parallel moves (`Suite 16E` -20% survival & 3rd-leg cross reuse) without liquidation.
- **Overflow-Immune Settlement & `MAX_MKT_NOTIONAL` Cap:** `CreateMarket`, `UpdateOracle`, AND `Trade(mode=0)` all enforce `max(oiL, oiS) * markPrice / POS_SCALE <= MAX_MKT_NOTIONAL` (`10^17` = `$100B` at E6), and `settleAndRefreshLeg` uses saturating 128-bit arithmetic (`mulDiv64Sat`, `mulDiv64CeilSat`, `creditSatGain`) so adversarial self-made markets can never trigger `ArithmeticOverflow` DoS (`#110`).

### 2.3 Bankrupt Settlement Containment, All-Leg Freshness & Post-Fee Partial-Liq Solvency

- **No silent bad-debt write-offs outside `Liquidate` (`#109` / PR #8):** `settleAndRefreshLeg` enforces `allowBankrupt = false` on every non-liquidation path (`RefreshLeg`, `Trade` `mode=0..4`, `TradeWithMatcher`, and `Liquidate` takeover liquidator), rejecting any `shortfall > 0` with `PErr.insufficientMargin` (`Custom(107)`).
- **Anti-selective-liquidation without 2-bankrupt-leg deadlock (`#109` / `#110`):** `Liquidate` **unconditionally** enforces `checkAllLegsFreshLoop` across all active legs. To prevent 2-bankrupt-leg deadlocks without bypassing freshness, `RefreshLeg` supports permissionless `optFlag == 2` (`probeBankrupt`), which proves a leg is genuinely bankrupt (`loss > posPnl + freeCap + lockedMm`) with zero balance mutation and stamps `LegOff.bankruptMark = 1, lastRefreshSlot = curSlot` (blocking `WithdrawCollateral`/`Trade` while unblocking `Liquidate`).
- **Post-`liqFee` partial-liquidation solvency (`#107`):** Any partial liquidation (`remRaw > 0`) enforces `remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm` (`PErr.invalidParams` / `Custom(103)`).
- **Exact `K+1=5` compounded oracle envelope + `liqFeeBps <= mmBps` overflow guard + `dt == 1` half-step pacing + empty-market instant snap:** `CreateMarket` enforces `liqFeeBps <= mmBps`, exact 5-step compounding `k5MoveBps + liqAtP5 <= mmBps`, consecutive-slot (`dt == 1`) half-step pacing (`maxMoveBps / 2` => **0 bad debt across 5–8 slot censorship**), and 1-slot instant snap when `OI == 0 && rawBasis == 0`.
- **Zero-Latent-Loss-Shift Insurance Accounting (Target #8):** `handleDepositInsurance` rejects deposits while `insFronted > 0` (`handleDepositInsurance_enforces_zero_insFronted`) and `WithdrawInsurance` requires `OI == 0 && rawBasis == 0 && insFronted == 0`, guaranteeing zero latent-loss transfer between incoming/exiting insurance LPs (`threat_insurance_zero_latent_loss_shift_and_advance_vs_lifetime`, verified in `t30`).
- **Outage-resilient cross-backing (`I_m` fronting + 150-slot ramp auto-pause + Pure-ADL bankruptcy + unclamped `mode = 1` exits):** `I_m` is dedicated strictly to async cross-backing fronting (`insFronted`, `maxFrontBps` cap), auto-pausing for **`RAMP_FRONT_COOLDOWN = 150` slots** (~1 min) whenever `UpdateOracle` moves `>= 50%` of `maxAllowed` OR any bankruptcy settles, while `handleLiquidate` uses **Pure ADL on bankruptcy (`$0` direct `I_m` draw)** and rejects bankrupt `mode = 1` takeovers (`#113` N-pair self-trade extraction = **$0**).

### 2.4 Coalition-Safe Built-In Funding, Atomic Flip (`mode=4`), Post-ADL Recovery & Bounded Lifecycle

- **Built-in trustless deadband funding with coalition-net-wealth wash immunity (Target #3):**
  - `tradeCore` (`mode=0/2/3`, fee-gated `fee > 0`) updates OI-weighted `premiumEwma` (`min(25%, qty / oiRef)`).
  - `handleUpdateOracle` computes deadband funding `clamp(prem + clamp(baseInt - prem, ±deadband), ±maxFund8h)` scaled by `min(dt, maxStaleness) / 72_000`, capped to `remBudget = maxAllowed - diff` (`$0` funding during saturated outage ramps), and decays `premiumEwma` linearly over `decaySlots`.
  - **Coalition-proof irrecoverable fee check (`CreateMarket`):** When `fundingCfg != 0`, `CreateMarket` computes `irrecFeeBps` (accounting for non-rebated fee share — strictly excluding `rewardBps` that a market creator controlling `rewardRecipient` could recover!) and enforces `max(maxFund8hBps, maxMoveBps) * decaySlots <= irrecFeeBps * 72_000` (`threat_coalition_funding_net_wealth_nonpositive`, `handleCreateMarket_params_no_u64_wraparound`, verified in `t30`!).
  - **Tamper-proof Pyth/Adapter wiring:** When `fundingCfg != 0`, `handleUpdateOracle` rejects external `ixFundE6 != 0` (`Custom(103)`), and `OracleAdapter::Crank` sends pure spot `(newP, 0, 0)` — once `oracleAuth = adapterPda` and `marketAdmin = 0` (burned), nobody can fake spot price or funding.
- **Zero trusted liquidation oracle & atomic position flip (`mode=4`):** Partial/full closes (`mode=0` fallback, `mode=1` zero-ADL takeover via `PercolatorVault`) derive strictly from on-chain mark prices and exact `oiSide / rawBasisSide` ratios; `mode=4` atomically closes opposite exposure and opens net new exposure in 1 instruction (`k ∈ [1..8]`).
- **Complete per-user debit attribution & bounded recovery (Targets #5, #6, #7, #9, #10):** Every reduction in a user's balance has an exhaustive rule-authorized cause (`threat_complete_per_user_debit_attribution`), hostile matchers cannot touch collateral outside bounded fills (`threat_hostile_matcher_delegation_boundary`), abandoned markets admit a constructive permissionless recovery strategy (`threat_constructive_abandoned_market_recovery_strategy`), order splitting/rescheduling cannot extract rounding profit (`threat_split_and_reschedule_rounding_non_extraction`), and all 24 `Program.dispatch` opcodes are exhaustively proven directly on `SvmState.mem` (`program_dispatch_all_24_ops_exhaustive`, `round4_bounty_inductive_impossibility`, `program_dispatch_ux_progress_master`).

---

## 3. Account Layouts

| Account | Magic | Size | Key Fields |
|---|---|---:|---|
| **`Dex`** | `PDEX` | 208 B | `admin`, `quoteMint`, `vaultPda`, `vaultBump`, `decimals`, `allowFreeze`, `feeVault`, `nextMarketId`, `nextPortfolioId`, `createFee`, `vaultBalance (V)`, `totalCapital (C)`, `totalInsurance (I)`, `totalResidual (R)`, `totalSurplus (S)`, `totalRewards (F)` |
| **`Market`** | `MKTP` | 416 B | `status`, `maxFrontBps`, `marketId`, `dex`, `oracleAuth`, `marketAdmin`, `markPrice`, `lastOracleSlot`, `windDownSlot`, `lastRampSlot`, immutable risk params (`imBps`, `mmBps`, `liqFeeBps`, `tradeFeeBps`, `maxMoveBps`, `maxInsDrawBps`, `maxOi`, `exitWindow`, `maxStaleness`, `minMm`, `rewardBps`, `rewardRecipient`, `fundingCfg`), `premiumEwma`, `realizedPool`, `insurance`, `insFronted`, `totalPosPnl`, `totalInsShares`, `oiLong/Short`, `rawBasisLong/Short`, `adlLong/Short`, `kLong/Short`, `resolvedNum/Den`, `activeLegs`, `rewardAccrued` |
| **`Portfolio`** | `PFLO` | 976 B | 144 B header (`legCount`, `portfolioId`, `totalLockedMm`, `dex`, `owner`, `capital`, `totalMm`, `totalIm`, `matcherCtx`) + **8 × 104 B `Leg` slots** (incl. `lockedMm`, `entryK`, `adlFactor`, `lastMarkPrice`, `lastRefreshSlot`, `bankruptMark`) |
| **`InsReceipt`** | `INSR` | 88 B | `marketId`, `owner`, `market`, `shares` |
| **`LimitBookCtx`** | `MRET` | 896 B | 144 B standard `MatcherReturn` (16 B header + 8 × 16 B quotes) + `owner` + `percolatorProg` + `dex` + `paused` + **8 × 80 B `OrderSlot`** |
| **`OracleAmmCtx`** | `MRET` | 1,744 B | 144 B `MatcherReturn` + `owner`, global spreads/skew/impact/`confMultBps`/`maxUtilBps`, EV+ `u16` params (`crossBetaBps`, `toxicFlowMaxBps`, `basisSurchargeBps`, `quadImpactBps`, `volMultBps`, `ewmaDecaySlots`), `paused`, `allowedCount` (1..8), `allowedMarkets[8]`, immutable `percolatorProg` (32 B) + **8 × 176 B `AmmSlotOff`** (per-market immutable `feedType`/`flags`/`corrGroup`/`tradeFeeBps`/`maxFeedAge`/`maxConfBps`/`feedAccount`/`feedOwner`/`feedId`, `maxInvQty`/`maxFillQty`, and live `lastFeedPrice`/`lastQuoteSlot`/`volEwmaBps`/`flowEwmaBiased`/`lastAmmInv`/`lastAmmSide` EWMA & authenticated-delta state) |
| **`PercolatorVault`** | `PVLT` | 272 B | `dex`, `vaultPda`, `portfolio`, `strategist`, `matcherCtx`, `totalShares`, `allowedMarkets[8]`, `paused` (+ `PVLR` 88 B LP receipt) |

---

## 4. Core Instruction Set (24 Minimal Instructions)

| Op | Instruction | Purpose |
|---:|---|---|
| 0 | `InitDex` | Initialize `Dex` (208 B) and create/initialize `DexVault` PDA on-chain (`Transfer + Allocate + Assign + InitializeAccount3`) |
| 1 | `UpdateCreateFee` | Update future `createFee` (`<= MAX_CREATE_FEE`) and optionally rotate `dex.admin` |
| 2 | `CreateMarket` | Permissionlessly create isolated `Market` (416 B) enforcing `K+1=5` solvency envelope, `MAX_MKT_NOTIONAL`, coalition-safe `fundingCfg` wash negative-EV guard, `minMm` & `rewardBps` |
| 3 | `UpdateMarketAuth` | Transfer or permanently burn `marketAdmin` (`role=0`), or rotate `oracleAuth` (`role=1`) |
| 4 | `UpdateOracle` | Rate-limited (`curSlot > lastOracleSlot`), clamped mark price + funding step + `MAX_MKT_NOTIONAL` guard |
| 5 | `InitPortfolio` | Initialize 8-leg shared cross-margin `Portfolio` (976 B, EOA or PDA owner) |
| 6 | `DepositCollateral` | Permissionlessly deposit quote SPL tokens into any portfolio's shared `capital` |
| 7 | `WithdrawCollateral` | Owner-signed withdrawal enforcing same-slot coherent leg freshness + `freeCap' + totalLockedMm >= totalIm` |
| 8 | `DepositInsurance` | Mint isolated LP shares for `I_m` (`MIN_FIRST_INS_DEPOSIT`, `insFronted == 0`), or permanently donate (`donate=1`) |
| 9 | `WithdrawInsurance` | Burn LP shares for pro-rata `I_m` (immediate when `OI == 0 ∧ rawBasis == 0`; also allowed while `OI > 0` when `insFronted == 0 ∧ adl == ADL_ONE` after 160-slot anti-JIT cooldown `#117`; allows worthless share burn post-tombstone) |
| 10 | `RefreshLeg` | Permissionless $O(1)$ settle (`allowBankrupt = false`), backed/fronted `posPnl` realization (escrowed in deficit mode), firewall sync & coherent state stamp |
| 11 | `Trade` | Bilateral open (`mode=0`), proportional reduce (`mode=1`), same-side hand-off (`mode=2/3`), or atomic netting/flip (`mode=4`) with optional clamped `execPrice` spread |
| 12 | `Liquidate` | Permissionless partial/full liquidation (`mode=0` fallback or `mode=1` zero-ADL takeover) with post-`liqFee` solvency, unconditional coherent all-leg freshness, `probeBankrupt` deadlock escape, and Pure ADL |
| 13 | `ClearDeadLeg` | Permissionlessly clear zero-OI post-ADL leg & reset `adlSide → ADL_ONE` |
| 14 | `StartWindDown` | Admin or permissionless stale-oracle transition to `WindDown` |
| 15 | `ForceClosePair` | Permissionless post-`exitWindow` forced bilateral close |
| 16 | `ResolveMarket` | Snapshot immutable pro-rata payout ratio once `oi = rawBasis = activeLegs = 0` |
| 17 | `ClaimResolved` | Order-independent pro-rata claim from `R_m` into shared `pfl.capital` |
| 18 | `TombstoneMarket` | Permanently seal drained market (`I_m = 0 ∧ P^+_m = 0 ∧ rewardAccrued = 0`) |
| 19 | `CloseAccount` | Unified rent reclaim with permanent `MAGIC_CLOSED` (`DEAD`) stamp for empty `Portfolio`, `InsReceipt`, or `Tombstoned` `Market` |
| 20 | `SweepSurplus` | Admin sweep strictly bounded to `Dex.totalSurplus` (`S_tot`); never touches `C`, `I`, `R`, or `F` |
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

## 6. Verification & Benchmarks (LiteSVM `0.18.2` / Agave `4.3.2`, sBPF v3)

See [`INVARIANTS.md`](INVARIANTS.md) for the full catalog of **444 public Lean 4 theorems** (`517` incl. private lemmas, `0 sorry`, `0` custom axioms). All **17 end-to-end LiteSVM suites** in [`svm-runner/src/main.rs`](svm-runner/src/main.rs) + **37 standalone tests** in [`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs) pass 100% on strict sBPF v3 ELFs (`e_flags = 3`, 0 relocations, 0 heap):

### Worst-Case 8-Leg / 16-Leg CU & Legacy Wire-MTU Benchmarks (Suite 11)

| Role & Worst-Case Transaction | Compute Units | % of 200k Default CU | Legacy Wire Size | % of 1,232 B MTU |
|---|---:|---:|---:|---:|
| **User — 8-Leg Atomic Withdraw** `[8× RefreshLeg + WithdrawCollateral]` | **16,406 CU** | 8.2% | **801 B** | 65.0% |
| **User — Double-8-Leg Trade** `[16× RefreshLeg + Trade]` (16 legs) | **28,819 CU** | 14.4% | **872 B** | 70.8% |
| **User — Position Hand-Off** `[7× RefreshLeg + Trade(mode=2 / mode=3)]` | **15,310 / 15,753 CU** | 7.7% / 7.9% | **800 B** | 64.9% |
| **User — Post-ADL Open** `[15× RefreshLeg + Trade(mode=0)]` | **29,301 CU** | 14.7% | **864 B** | 70.1% |
| **Liquidation Keeper — 8-Leg Fallback** `[7× RefreshLeg + Liquidate(mode=0)]` | **16,321 CU** | 8.2% | **697 B** | 56.6% |
| **Liquidation Keeper — Double-8-Leg Post-ADL Takeover** `[14× RefreshLeg + Liquidate(mode=1)]` | **27,382 CU** | 13.7% | **883 B** | 71.7% |
| **Crank — 8-Market Oracle Batch** `[8× UpdateOracle]` (1 tx) | **5,704 CU** | 2.9% | **702 B** | 57.0% |
| **Crank — `OracleAdapter` CPI** (single / 8-market batch) | **2,498 / 19,970 CU** | 1.2% / 10.0% | — | — |
| **Percolator `LimitMatcher` — 1-Tx Crossing Flash-Arb** `[2× TradeWithMatcher]` (0 maker sigs) | **16,722 CU** | 8.4% | — | — |
| **PropAMM Batch CPI-Out** (`k=1` open/close, `k=2`, `k=5` open/close) | **5,930 / 4,769 / 10,097 / 27,677 / 19,263 CU** | 2.4%–13.8% | — | — |
| **Atomic Position Flip (`mode=4`)** (direct / `k=3` PropAMM batch flip) | **5,962 / 30,863 CU** | 3.0% / 15.4% | — | — |

### Full 17-Suite Verification Summary

1. **Suite 1 — On-Chain `InitDex` PDA Vault Creation (`5,603 CU`)**: Real SPL `DexVault` PDA creation despite 1-lamport pre-funding griefing; rejects fake token/system programs & bad bumps.
2. **Suite 2 — Multi-Market Creation (`3,511 CU`)**: Enforces `K+1=5` solvency envelope & isolated `I_m`.
3. **Suite 3 — Cross-Margin Capital Efficiency (`trade 3,565 CU`, `refresh 1,289 CU`, `atomic-wdr 5,071 CU`)**: Hedged BTC/ETH spread survives parallel drop with 0 liquidation and atomic withdrawal.
4. **Suite 4 — Permissionless 8-Leg Cross-Margin Firewall + God-Mode `RUG` Immunity (`liq 4,088 CU`)**: Zero shielding, zero cross-insurance leak, stale-leg non-blocking, Bug 1B/1C checks.
5. **Suite 5 — Runtime Security Regressions**: Rejects same-slot oracle spam, unclamped jumps, executable `noop.so` as `tokenProgram`, wrong mint/vault, aliased trades, live-OI insurance withdrawals.
6. **Suite 6 — Post-ADL Recovery, Wind-Down, Tombstone & Rent Reclaim (`clearDeadLeg 1,250 CU`, `closeAccount 1,134 CU`)**.
7. **Suite 7 — Bounded `execPrice` Spreads, Authority Rotation, `minMm` Floor, Donated-Insurance Tombstone & `sol_log_64_` Events**.
8. **Suite 8 — 1,000-Step Stateful Fuzzer**: 423 valid randomized cross-margin txs checking exact 5-bucket global & per-market invariants — 0 violations.
9. **Suite 9 — External CPI (`OracleAdapter` Pyth/CL/SB/Ratio/EWMA + `Matcher` + Atomic Crank+LP Bundle + `K=4` Censored Liquidation)**.
10. **Suite 10 — Core Hardening & Partial Permissionless Takeover (`5,611 CU`, gradual fee `< max`, 0 ADL)**.
11. **Suite 11 — Worst-Case 8-Leg & 16-Leg CU/MTU Exhaustion + Anti-Selective-Liquidation + Post-ADL Recovery + Position Hand-Off**.
12. **Suite 12 — 36 Functional, Security, Orderbook, Outage, Built-In Funding, EV+ Multi-Market Oracle AMM & User-POV Adversarial Kill Tests ([`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs))**:
    - `t01`–`t18`: Deposit/withdraw/reclaim, Long/Short PnL + fees, scale-in & partial closes, flips, spreads, funding, 3 exit-order permutations, partial/full liqs, `PercolatorVault` takeovers, cross-margin offset, margin/freshness guards, AMM fills, Insurance LP yield & redemption, wind-down lifecycle, revival/dirty-init regressions, `forceHaircut`, freeze flag, `I_m`-fronting & `mode=4` edge cases.
    - `t19` (`test_19_flash_arb_crossing_limit_order_matchers`): Full **13-mode Percolator `LimitMatcher`** suite + 1-tx crossing flash-arb (`16,722 CU`).
    - `t20`–`t24`: Audited exploit kill regressions (`#109`/PR #8, `#107`/PR #10, `#110` overflow & 2-bankrupt-leg `probeBankrupt`, PR #9/`#100`, `#113` 10-pair `$0` insurance drain + 8-slot censorship).
    - `t25`–`t28`: 12h Solana halt + 30m outage suite, 7-cell Percolator product-UX outage matrix, built-in deadband funding + burned-admin Pyth adapter + wash negative-EV, and 6-exploit + 4-landmine kill suite + `$1,000` positive-PnL principal exit.
    - **`t29` (`test_29_same_slot_staleness_kill_and_always_on_oracle_amm_vault`)**: Kills same-slot mid-slot oracle staleness across Withdraw, Liquidate, and Trade (`1A/1B/1C`), and proves **`OracleAmmMatcher`** always-on EV+ quoting on a separate LP vault (`+2,807,800 uUSDC` calm round-trip AMM profit, Liquidation Vault A 100% isolated!).
    - **`t30` (`test_30_user_pov_adversarial_counterexamples`)**: End-to-end LiteSVM verification of User-POV Adversarial Targets: **#1** Alice/Bob exact `$110/$110` under both refresh orders + fronted Bob `$150`, **#2** same-slot ADL stale kill, **#3** coalition reward-rebate wash funding blocked, **#6** reciprocal OCO validation, and **#8** zero latent-loss shift on insurance deposit while `insFronted > 0`.
    - **`t31` (`test_31_oracle_amm_lof_hardening_skew_cap_and_reducing_divergence`)**: Verifies `OracleAmmMatcher` LoF hardening — rejects negative-EV `maxSkewBps > baseSpread + reduceSpread` (`Custom(103)`), kills stale-mark clamp arb on inventory-reducing fills (`AErr.oracleDiverged = Custom(604)`), and rejects spoofed unbound `lpPfl` (`AErr.badPortfolio = Custom(605)`).
    - **`t32` (`test_32_issue117_active_oi_insurance_withdraw_liveness`)**: Verifies Issue `#117` active-OI insurance withdrawal liveness — blocks JIT fee-sniping inside the 160-slot cooldown (`Custom(118)`), while allowing honest LPs to exit burned-admin active-OI markets in 1 tx once `insFronted == 0 ∧ adl == ADL_ONE`.
    - **`t33` (`test_33_issue121_pv_symmetric_nav_no_newcomer_loss`)**: Verifies Issue `#121` `PercolatorVault` symmetric deposit/redemption NAV — rejects `DepositVault` while `posPnl > 0` (`Custom(119)`), keeps `WithdrawVault` 100% live, and proves post-refresh deposits round-trip with 0% newcomer overcharge and 0% incumbent dilution.
    - **`t34` (`test_34_btc_eth_multi_market_oracle_amm_vault_and_bounty_invariants`)**: Verifies ONE shared cross-margin `PercolatorVault` + multi-market `OracleAmmMatcher` (`1,744 B`, `[BTC, ETH]`) quoting BOTH BTC and ETH (`+$8.70` calm round-trip profit), blocking aliased/mismatched markets at init (`109`/`601`), unlisted SCAM markets (`601`), cross-market feed spoofing (`302`), and per-market split-utilization breaches (`603`), while verifying BTC+ETH user, vault LP, and burned-admin active-OI insurance LP withdrawals all succeed cleanly.
    - **`t35` (`test_35_ev_plus_glft_cross_beta_vpin_and_quad_impact`)**: Verifies all 4 EV+ multi-market AMM algorithms + automatic fee-on-top quoting (`BTC=25 bps`, `ETH=10 bps`) + `Op 2` anti-spoof live on BTC + ETH — rejects unsafe `maxSkew + crossBeta > base + reduce` (`103`), rejects fake non-Percolator `lpPfl` (`605`), proves direct spoofed `Op 2` leaves `flowEwmaBiased` untouched (`delta == 0`), verifies automatic `+25 bps` fee-on-top + toxic-flow + quadratic GLFT widening, cross-asset correlated-beta skew (`amp_edge > hedge_edge`), strictly positive net vault EV after fees, and full user collateral withdrawals with 0 friction.
    - **`t36` (`test_36_issue122_unlatched_deficit_self_handoff_force_haircut_blocked`)**: Verifies Issue `#122` regression — blocks self-handoff (`Trade(mode=3)`) + `RefreshLeg(optFlag=1)` (`forceHaircut`) early payout on live or legacy unlatched `R < P` markets while any open `rawBasis > 0` exists (`0` atoms leaked), preserving exact order-independent `$110/$110` pro-rata payouts once flat.
    - **`t37` (`test_37_issue124_funding_dt_gt_decay_slots_wash_negative_ev`)**: Verifies Issue `#124` regression on exact Round 4 params (`decaySlots = 1,440`, `maxStaleness = 9,000`, `tradeFeeBps = 2`, `maxMoveBps = 100`) — caps trade-driven `premiumEwma` accrual to `premDt = min(dt, decaySlots)` while accruing immutable `zeroPremRateE6` over `tailDt = dt - premDt`, proving calm `dt = 9,000` still accrues exact baseline (`$1.25/BTC`) while single-sided `mode = 2` bull/bear washes right before `dt = 9,000` stay strictly negative-EV (`extra = $10.61 <= $20.00` fees burned).
13. **Suite 13 — Gavel $xy=k$ Uniform-Price Batch Reward Modules**: 8-leg user × 8 unique modules (6× SPL + Token-2022 + wSOL), R1–R6 verified (`settle max 3,373 CU`, `claim max 2,272 CU`).
14. **Suite 14 — Unified Single/Multi-Market CPI-Out PropAMM**: 0 signer delegation, 1-CPI `k=2` & `k=5` mixed Long/Short hedged discount, 12 attacks blocked (`evil_matcher.so`).
15. **Suite 15 — Atomic Position Flip (`mode=4`) + External `PercolatorVault`**: Direct flip `5,962 CU`, `k=3` batch flip `30,863 CU`, `PercolatorVault` takeovers with 0 ADL and 0 rug.
16. **Suite 16 — Full Red-Team + Percolator-UX Capital Efficiency Regressions**: `16A` `M_atk -> I_BTC` contagion defeated, `16B` PropAMM allowlist, `16C` `PercolatorVault` strategist rugs blocked, `16D` `mode=2/3` handoff fee, `16E` -20% hedged survival & 3rd-leg cross reuse.
17. **Suite 17 — Strict ABI Dup-Stub Regressions (`17A`) + 5,000-Step Multi-Program Adversarial Fuzzer (`17B`)**: 3,537+ valid txs across all binaries + 516 adversarial probes blocked, 0 invariant violations.

---

## 7. Build & Reproduce

```bash
# Run full Lean 4 kernel proof verification (444 public / 517 total theorems, 0 sorry, 0 custom axioms),
# compile all 8 sBPF v3 .so binaries, and execute all 17 LiteSVM suites:
./scripts/build-and-test.sh

# Run all 37 standalone exchange, security, orderbook, outage, funding, EV+ multi-market Oracle AMM & adversarial LiteSVM tests:
cargo test --manifest-path svm-runner/Cargo.toml --release
```

---

## 8. License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE).

This repository is experimental and provided **for educational and research purposes only**. Do not deploy these programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
