# Human Auditor's Guide to Core 2,651 LoC (`percolator-lean` v2)

> **Purpose:** This guide maps every struct, byte offset, internal kernel, and instruction handler in the **2,651-line core on-chain program** ([`Percolator/Layout.lean`](Percolator/Layout.lean) + [`Percolator/Program.lean`](Percolator/Program.lean)) directly to its machine-checked formal specification, invariant theorems, and LiteSVM runtime tests.
>
> **No proof bodies need to be read by a human auditor.** The Lean 4 kernel (`leanprover/lean4:v4.36.0`) together with [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) automatically verifies every proof body, rejects `sorry`, rejects non-standard axioms outside `[propext, Classical.choice, Quot.sound]`, rejects unconstrained existentials, and enforces 4/4 `auditRecordLinkage` byte-level checks on every `lake build`.

---

## 1. What a Human Auditor Actually Has to Read

Assuming trust in the Lean 4 kernel, the `lean-svm` world model (`0bf03527d7fb8c0872b9dfb488f173766e93a1d6`), and the `--certify` compiler pipeline, the **complete human-auditable surface** is **`~6,338` raw LoC** (`~4,700–5,100` code/signature LoC) — less than **4.5%** of the verification codebase:

| Layer | Files / Scope | Raw LoC | Code / Statement LoC | Human Audit Role |
|---|---|---:|---:|---|
| **A. Core On-Chain Program** | [`Layout.lean`](Percolator/Layout.lean) (`279`) + [`Program.lean`](Percolator/Program.lean) (`2,372`) | **`2,651`** | `2,074` (`212 + 1,862`) | **Primary audit target**: exact byte layouts, constants, accounting, and all 21 instruction handlers. |
| **B. Percolator TCB & Disjointness** | [`Assumptions.lean#L24-L198`](Percolator/Verify/Assumptions.lean#L24-L198) + [`HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) (`42`) | **`216`** | `151` (`122 + 29`) | **Trust assumptions & layout tables**: `PercolatorTCB`, `DeploymentFacts`, `isDeadOp`, `FieldSpan` disjointness (`by decide`), and `HygieneCheck` triggers. |
| **C. Headline Spec & Promise Statements** | [`Spec.lean`](Percolator/Verify/Spec.lean) (`pubDefs 1,040` + `pubSig 518`) + [`Promises.lean`](Percolator/Verify/Promises.lean) (`pubDefs 416` + `pubSig 1,413`) + [`Composition.lean`](Percolator/Verify/Composition.lean) (`pubSig 84`) | **`3,471`** *(stmt slices)* | `~2,500–2,900` *(excl. docstrings)* | **What is proved**: 5-bucket conservation, isolated risk invariants, bounded fronting/buffer, and Promises 1–12. |
| **Human-Auditable Total (A + B + C)** | — | **`~6,338`** | **`~4,725–5,125`** | Everything a human auditor needs to inspect. |
| **D. Full Verify Statement Surface** *(optional)* | All Verify modules' `pubDef` + `pubSig` | `~15,400` | — | Detailed per-rule/per-kernel signatures (`ProofA/B/C`, `Liveness`, `T2`, `T5`, `T10`, `CoreKernelClose`, etc.). |
| **E. Machine-Checked Proof Bodies** *(NOT human-trusted)* | `pubPrf` + `priv` across `Percolator/Verify/*.lean` | **`~133,000`** | — | Checked mechanically by Lean 4 + `HygieneCheck`; zero trust required. |
| **F. LeanSVM Runtime & Agave Model TCB** | `.lake/packages/lean-svm/LeanSVM/*.lean` (`Runtime` 3,060, `Math` 1,841, `CPI` 855, `Input` 851, `Keccak256` 414, `Sha256` 170, `Ed25519` 103, `Types` 73, `Verify` 25) | `7,392` | — | Pinned Agave/sBPF world model (`0bf03527d7fb8c0872b9dfb488f173766e93a1d6`). |

---

## 2. `Layout.lean` Struct-by-Struct Disjointness & Invariant Map

All four on-chain account structures are zero-copy fixed-size byte buffers validated at compile time by [`layout_sizes_valid`](Percolator/Layout.lean#L216-L230) (`by decide`) and proven pairwise field-disjoint in [`Assumptions.lean#L153-L197`](Percolator/Verify/Assumptions.lean#L153-L197) (`by decide`).

> **Precision Note:** Each `Portfolio` (`976` B) consists of a `144`-byte header plus `8` (`MAX_LEGS`) × `104`-byte `Leg` slots (`PflOff.legStride = 104`, `144 + 8 × 104 = 976`, `LegOff.lockedMm (96) + 8 = 104`).

### 2.1 `Dex` (`DexOff`, `136` B, magic `"PDEX"` `0x58454450`, version `2`)
* [`Layout.lean#L108-L125`](Percolator/Layout.lean#L108-L125) · Disjointness: [`dexFieldLayout`](Percolator/Verify/Assumptions.lean#L154-L159), [`dexFieldLayout_disjoint`](Percolator/Verify/Assumptions.lean#L161) (`by decide`)
* Invariants ([`Spec.lean`](Percolator/Verify/Spec.lean)): `isLiveDexAcct` (`L588`), readers (`L621-647`), `DexBirthFrozenOff` (`L1054`, bytes `< 72`), `ChainDexConserved` (`L1146`: 5-bucket `C + I + R + F + B = V ≤ vaultTok.splAmount`).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"PDEX"` (`0x58454450`) |
| `4` | `1` | `version` | `2` |
| `5` | `1` | `vaultBump` | PDA bump for `vaultPda` (`TAG_DEX_VAULT = "dvlt"`) |
| `6` | `1` | `decimals` | SPL quote mint decimals |
| `7` | `1` | `allowFreeze` | `0` forbid freeze authority; `1` allow |
| `8` | `32` | `quoteMint` | Birth-frozen quote SPL mint |
| `40` | `32` | `vaultPda` | Birth-frozen vault token account owner PDA |
| `72` | `8` | `nextMarketId` | Monotonic market ID counter |
| `80` | `8` | `nextPortfolioId` | Monotonic portfolio ID counter |
| `88` | `8` | `vaultBalance` | `V` — tracked vault balance |
| `96` | `8` | `totalCapital` | `C_tot` — sum of portfolio `capital + totalLockedMm` |
| `104` | `8` | `totalInsurance` | `I_tot` — sum of market `insurance` |
| `112` | `8` | `totalResidual` | `R_tot` — sum of market `realizedPool` |
| `120` | `8` | `totalRewards` | `F_tot` — sum of market `rewardAccrued` |
| `128` | `8` | `totalBuffer` | `B_tot` — sum of market `buffer` (`C+I+R+F+B = V`) |

### 2.2 `Market` (`MktOff`, `464` B, magic `"MKTP"` `0x50544B4D`)
* [`Layout.lean#L129-L177`](Percolator/Layout.lean#L129-L177) · Disjointness: [`mktFieldLayout`](Percolator/Verify/Assumptions.lean#L164-L178), [`mktFieldLayout_disjoint`](Percolator/Verify/Assumptions.lean#L180) (`by decide`)
* Invariants ([`Spec.lean`](Percolator/Verify/Spec.lean)): `isLiveMktAcct` (`L591`), readers (`L651-739`), `MktBirthFrozenOff` (`L1066`), `ChainMktAdlProRataInv` (`L1166`), `ChainMktMaxFrontValid` (`L1277`), `ChainMktPotMutex` (`L1286`), `ChainMktFrontCounterInv` (`L1302`), `MktInsStepLaw` (`L1392`), `MktValueEvent` (`L1679`), `MktBufferStepLaw` (`L1793`), `MktActiveTransitionLaw` (`L2197`).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"MKTP"` (`0x50544B4D`) |
| `4` | `1` | `status` | `0=ACTIVE`, `1=WINDDOWN`, `2=RESOLVED`, `3=TOMBSTONED` *(byte 5 reserved 0)* |
| `6` | `2` | `maxFrontBps` | Birth-frozen cap (`0..10000`) on `I_m` fronting |
| `8` | `8` | `marketId` | Unique market ID (`< nextMarketId`) |
| `16` | `32` | `dex` | Owning `Dex` pubkey |
| `48` | `32` | `oracleAuth` | Authorized oracle signer/program |
| `80` | `8` | `markPrice` | Latest mark price (`E6`) |
| `88` | `8` | `lastOracleSlot` | Last oracle update slot |
| `96` | `8` | `windDownSlot` | Slot wind-down started |
| `104` | `8` | `exitWindow` | Exit window duration in slots (`[10, 216_000]`) |
| `112` | `8` | `maxStaleness` | Max oracle age (`≤ 9_000` slots) *(bytes 120..127 reserved 0)* |
| `128` | `8` | `imBps` | Initial margin (bps) |
| `136` | `8` | `mmBps` | Maintenance margin (bps) |
| `144` | `8` | `liqFeeBps` | Liquidation fee cap (bps) |
| `152` | `8` | `tradeFeeBps` | Trade fee (bps, 100% routed to `rewardAccrued`) |
| `160` | `8` | `maxMoveBps` | Per-oracle-update price clamp (bps) |
| `168` | `8` | `maxOi` | Open interest cap (`≤ MAX_OI`) |
| `176` | `8` | `realizedPool` | `R_m` — isolated market loser backing |
| `184` | `8` | `insurance` | `I_m` — isolated market insurance |
| `192` | `8` | `totalPosPnl` | `P^+_m` — total unclaimed positive PnL |
| `200` | `8` | `totalInsShares` | Reserved zero (LP shares live in `InsuranceModule`) |
| `208` | `8` | `oiLong` | Effective long OI |
| `216` | `8` | `oiShort` | Effective short OI |
| `224` | `8` | `rawBasisLong` | Raw long basis sum across legs |
| `232` | `8` | `rawBasisShort` | Raw short basis sum across legs |
| `240` | `8` | `adlLong` | Derived long ADL factor (scale `10^9`) |
| `248` | `8` | `adlShort` | Derived short ADL factor (scale `10^9`) |
| `256` | `8` | `kLong` | Cumulative long PnL/funding index (biased `K_ZERO = 2^62`) |
| `264` | `8` | `kShort` | Cumulative short PnL/funding index (biased `K_ZERO = 2^62`) |
| `272` | `8` | `resolvedNum` | Terminal pro-rata payout numerator |
| `280` | `8` | `resolvedDen` | Terminal pro-rata payout denominator |
| `288` | `8` | `activeLegs` | Count of active open legs on this market |
| `296` | `8` | `minMm` | Mandatory nonzero MM floor |
| `304` | `8` | `rewardAccrued` | `F_m` — accrued trade fees (`rewardRecipient`-only) |
| `312` | `32` | `rewardRecipient` | Birth-frozen reward authority |
| `344` | `8` | `fundingCfg` | Packed immutable funding config (`baseInt\|deadband\|max8h\|decay`) |
| `352` | `8` | `premiumEwma` | Perp-vs-spot premium EWMA (biased `PREM_ZERO = 2^62`) |
| `360` | `8` | `insFronted` | Active USDC fronted from `I_m` (repaid senior to `R_m`) |
| `368` | `32` | `insuranceAuth` | Birth-frozen `I_m` withdraw authority (`0` = donate-only) |
| `400` | `8` | `buffer` | `B_m` — isolated bad-debt buffer cash |
| `408` | `32` | `bufferAuth` | Birth-frozen buffer withdraw authority (`0` = donate-only) |
| `440` | `8` | `cumFronted` | Monotonic counter of USDC fronted from `I_m` |
| `448` | `8` | `cumRepaid` | Monotonic counter of USDC repaid to `insFronted` |
| `456` | `8` | `cumBadDebtPaid` | Monotonic counter of bad debt paid from `buffer` |

### 2.3 `Portfolio` Header (`PflOff`, `144` B header + `8 × 104` B legs = `976` B, `"PFLO"` `0x4F4C4650`)
* [`Layout.lean#L181-L196`](Percolator/Layout.lean#L181-L196) · Disjointness: [`pflHdrFieldLayout`](Percolator/Verify/Assumptions.lean#L183-L186), [`pflHdrFieldLayout_disjoint`](Percolator/Verify/Assumptions.lean#L188) (`by decide`)
* Invariants ([`Spec.lean`](Percolator/Verify/Spec.lean)): `isLivePflAcct` (`L594`), readers (`L743-782`), `PflTotalLockedMmExact` (`L908`), `PflBirthFrozenOff` (`L1078`), `PflLegsClean` (`L1229`), `acctPflMktLossSum` (`L1245`), `ChainActivePflOk` (`L1524`), `ChainClosedPflOk` (`L1532`), `BoundedEventValid` (`L2044`).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"PFLO"` (`0x4F4C4650`) |
| `4` | `1` | `legCount` | Active leg count (`0..8`) *(bytes 5..7 reserved 0)* |
| `8` | `8` | `portfolioId` | Monotonic portfolio ID |
| `16` | `8` | `totalLockedMm` | Sum of active legs' isolated `lockedMm` |
| `24` | `32` | `dex` | Owning `Dex` pubkey |
| `56` | `32` | `owner` | Owner pubkey |
| `88` | `8` | `capital` | Free shared cross-margin collateral |
| `96` | `8` | `totalMm` | Sum of active legs' `cachedMm` |
| `104` | `8` | `totalIm` | Sum of active legs' `cachedIm` |
| `112` | `32` | `matcherCtx` | Optional CPI-out matcher context (`0` = disabled) |

### 2.4 `Leg` (`LegOff`, `104` B = `PflOff.legStride`, 8 slots at `144 + i * 104`)
* [`Layout.lean#L198-L212`](Percolator/Layout.lean#L198-L212) · Disjointness: [`legFieldLayout`](Percolator/Verify/Assumptions.lean#L191-L195), [`legFieldLayout_disjoint`](Percolator/Verify/Assumptions.lean#L197) (`by decide`)
* Invariants ([`Spec.lean`](Percolator/Verify/Spec.lean)): `legOffNat` (`L758`), readers (`L761-790`), `legBytesEq` (`L793`), `allLegsBytesEq` (`L798`), `otherLegsBytesEq` (`L802`), `otherMktIdLegsBytesEq` (`L806`), `acctLegSettleLoss` (`L1234`), `MatcherTradeLeg` (`L1994`).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `1` | `active` | `0=empty`, `1=active` |
| `1` | `1` | `side` | `0=flat`, `1=long`, `2=short` |
| `2` | `1` | `bankruptMark` | `1` iff stamped by permissionless bankrupt probe |
| `3` | `1` | `postOracle` | `1` iff `syncLegMargins` ran at `mkt.lastOracleSlot == curSlot` *(bytes 4..7 reserved 0)* |
| `8` | `8` | `marketId` | Market ID |
| `16` | `32` | `market` | Market pubkey |
| `48` | `8` | `rawBasis` | Pre-ADL raw basis quantity |
| `56` | `8` | `entryK` | Last settled cumulative `k` |
| `64` | `8` | `posPnl` | Unclaimed positive PnL claimable on `R_m` |
| `72` | `8` | `cachedMm` | Latest MM requirement for this leg |
| `80` | `8` | `cachedIm` | Latest IM requirement for this leg |
| `88` | `8` | `lastRefreshSlot` | Same-slot refresh witness |
| `96` | `8` | `lockedMm` | Isolated per-leg MM firewall |

---

## 3. `Program.lean` 1-to-1 Internal Kernel Table

Every internal helper in [`Percolator/Program.lean`](Percolator/Program.lean) maps directly to compiled SvmState/footprint/math specifications:

| `Program.lean` Symbol | `Program.lean` Lines | Compiled Spec Theorem Locations |
|---|---|---|
| `requireNonDup`, `requireSigner`, `requireWritable`, `requireKeyEq`, `requireKeyNe`, `pubkeyIsZero`, `checkTokenProg`, `checkSysProg`, `checkOwnedMagic`, `addU64At`, `subU64At`, `getClockSlot`, `zeroWordsLoop` | [`#L26-L102`](Percolator/Program.lean#L26-L102) | [`Assumptions.lean#L203-L465`](Percolator/Verify/Assumptions.lean#L203-L465) (`prog_*_ok_iff`, `pureM_prog_*`, `@[spec] prog_*_spec`, `writesWithin_prog_*`, `prog_getClockSlot_ok_spec`), [`KernelSpecs.lean#L544-L559`](Percolator/Verify/KernelSpecs.lean#L544-L559) |
| `loadOptU8`, `loadOptU64`, `checkOracleFresh`, `checkDexVaultAndMint`, `checkFreshAccount` | [`#L91-L132`](Percolator/Program.lean#L91-L132) | [`Assumptions.lean#L310`](Percolator/Verify/Assumptions.lean#L310) (`prog_checkDexVaultAndMint_ok_iff`), [`KernelSpecs.lean#L1267`](Percolator/Verify/KernelSpecs.lean#L1267) (`checkOracleFresh_pure`) |
| `sweepResolvedDust` | [`#L133-L175`](Percolator/Program.lean#L133-L175) | [`KernelSpecs.lean#L3377-L3385`](Percolator/Verify/KernelSpecs.lean#L3377-L3385) (`SweepDustFootprint`, `kernel_sweepResolvedDust_spec`) |
| `legPtrAt`, `findLegLoop`, `findEmptySlotLoop` | [`#L176-L223`](Percolator/Program.lean#L176-L223) | [`KernelSpecs.lean#L161-L209`](Percolator/Verify/KernelSpecs.lean#L161-L209) (`legPtrAt_*`), [`KernelSpecs.lean#L1071-L1266`](Percolator/Verify/KernelSpecs.lean#L1071-L1266) (`findLegLoop_*`, `findEmptySlotLoop_*`), [`T2OutflowAuth.lean#L113`](Percolator/Verify/T2OutflowAuth.lean#L113) |
| `mulDiv64CeilSat`, `mulDiv64Sat`, `satAddGain`, `creditSatGain` | [`#L234-L242`](Percolator/Program.lean#L234-L242), [`#L632-L655`](Percolator/Program.lean#L632-L655) | [`KernelSpecs.lean#L260-L405`](Percolator/Verify/KernelSpecs.lean#L260-L405), [`KernelSpecs.lean#L968`](Percolator/Verify/KernelSpecs.lean#L968), [`T10Rounding.lean#L61-L138`](Percolator/Verify/T10Rounding.lean#L61-L138) |
| `computeMarginReq`, `computeMarginWithFloor` | [`#L243-L259`](Percolator/Program.lean#L243-L259) | [`KernelSpecs.lean#L703-L721`](Percolator/Verify/KernelSpecs.lean#L703-L721), [`T10Rounding.lean#L139`](Percolator/Verify/T10Rounding.lean#L139) (`compiled_computeMarginReq_rounds_up`) |
| `verifyLegFreshAgainstMkt`, `findMktInArrLoop`, `findMktInTrailLoop`, `verifyLegMktFresh`, `checkAllLegsFreshLoop`, `requirePortfolioIm` | [`#L260-L378`](Percolator/Program.lean#L260-L378) | [`KernelSpecs.lean#L8067-L8366`](Percolator/Verify/KernelSpecs.lean#L8067-L8366) (`verifyLegFreshAgainstMkt_spec`, `kernel_checkAllLegsFreshLoop_spec`, `kernel_requirePortfolioIm_spec`), [`Liveness.lean#L1268`](Percolator/Verify/Liveness.lean#L1268) |
| `findOrAllocLegSlot`, `freeLegIfEmpty`, `checkAllLegsFlatLoop` | [`#L379-L438`](Percolator/Program.lean#L379-L438) | [`KernelSpecs.lean#L1274-L1539`](Percolator/Verify/KernelSpecs.lean#L1274-L1539) (`kernel_checkAllLegsFlatLoop_spec`, `findOrAllocLegSlot_spec`), [`KernelSpecs.lean#L5271-L5374`](Percolator/Verify/KernelSpecs.lean#L5271-L5374) (`kernel_freeLegIfEmpty_spec`) |
| `deriveAdlU64`, `proportionalRawRedU64`, `postAdlRawAddU64`, `legEffectiveQty` | [`#L439-L485`](Percolator/Program.lean#L439-L485) | [`KernelSpecs.lean#L667-L962`](Percolator/Verify/KernelSpecs.lean#L667-L962), [`T10Rounding.lean#L165-L182`](Percolator/Verify/T10Rounding.lean#L165-L182) |
| `proportionalOiForRawU64` | [`#L466-L473`](Percolator/Program.lean#L466-L473) | **[`CoreKernelClose.lean#L59-L135`](Percolator/Verify/CoreKernelClose.lean#L59-L135)** (`kernel_proportionalOiForRawU64_spec`, `proportionalOiForRawNat`, Wave 5 leaves `L21-L54`) |
| `syncLegMargins` | [`#L486-L534`](Percolator/Program.lean#L486-L534) | [`KernelSpecs.lean#L4172-L4711`](Percolator/Verify/KernelSpecs.lean#L4172-L4711), [`KernelSpecs.lean#L16775`](Percolator/Verify/KernelSpecs.lean#L16775) |
| `creditMarketFromLoser` | [`#L535-L548`](Percolator/Program.lean#L535-L548) | [`KernelSpecs.lean#L1633`](Percolator/Verify/KernelSpecs.lean#L1633), [`T10Rounding.lean#L1254-L1315`](Percolator/Verify/T10Rounding.lean#L1254-L1315) |
| `realizeFrontedPnl`, `realizeWinnerPnl` | [`#L549-L617`](Percolator/Program.lean#L549-L617) | [`KernelSpecs.lean#L2632-L3245`](Percolator/Verify/KernelSpecs.lean#L2632-L3245), [`T10Rounding.lean#L1626-L2136`](Percolator/Verify/T10Rounding.lean#L1626-L2136) |
| `writeOffShortfall` | [`#L618-L631`](Percolator/Program.lean#L618-L631) | [`KernelSpecs.lean#L1860-L2021`](Percolator/Verify/KernelSpecs.lean#L1860-L2021), [`T10Rounding.lean#L2159-L2173`](Percolator/Verify/T10Rounding.lean#L2159-L2173) |
| `settleFirewallLoss` | [`#L656-L688`](Percolator/Program.lean#L656-L688) | [`KernelSpecs.lean#L2042-L2444`](Percolator/Verify/KernelSpecs.lean#L2042-L2444), [`KernelSpecs.lean#L17060`](Percolator/Verify/KernelSpecs.lean#L17060) |
| `settleAndRefreshLeg` | [`#L689-L725`](Percolator/Program.lean#L689-L725) | [`KernelSpecs.lean#L5411-L7025`](Percolator/Verify/KernelSpecs.lean#L5411-L7025), [`PnlSolventKernels.lean#L402-L456`](Percolator/Verify/PnlSolventKernels.lean#L402-L456) |
| `checkFundingCfg`, `applySidePay` | [`#L773-L799`](Percolator/Program.lean#L773-L799), [`#L879-L893`](Percolator/Program.lean#L879-L893) | [`KernelSpecs.lean#L7747-L7919`](Percolator/Verify/KernelSpecs.lean#L7747-L7919), [`T10Rounding.lean#L2509`](Percolator/Verify/T10Rounding.lean#L2509), [`T5OracleAuth.lean#L3025`](Percolator/Verify/T5OracleAuth.lean#L3025) |
| `applyExecSpread`, `creditTradeFee`, `creditLegRaw`, `debitLegRaw`, `sideCapAndRedU64` | [`#L1218-L1287`](Percolator/Program.lean#L1218-L1287) | [`KernelSpecs.lean#L826`](Percolator/Verify/KernelSpecs.lean#L826), [`KernelSpecs.lean#L3320`](Percolator/Verify/KernelSpecs.lean#L3320), [`KernelSpecs.lean#L4966-L5133`](Percolator/Verify/KernelSpecs.lean#L4966-L5133), [`KernelSpecs.lean#L7540`](Percolator/Verify/KernelSpecs.lean#L7540), [`T10Rounding.lean#L210-L324`](Percolator/Verify/T10Rounding.lean#L210-L324) |
| `bilateralReduceCore` | [`#L1288-L1326`](Percolator/Program.lean#L1288-L1326) | [`KernelSpecs.lean#L8745`](Percolator/Verify/KernelSpecs.lean#L8745), [`KernelSpecs.lean#L17681`](Percolator/Verify/KernelSpecs.lean#L17681), [`PnlSolventKernels.lean#L641`](Percolator/Verify/PnlSolventKernels.lean#L641) |
| `tradeCore` (`@[noinline]`), `legCloseCapU64`, `tradeNettedCore` (`@[noinline]`) | [`#L1327-L1580`](Percolator/Program.lean#L1327-L1580) | [`KernelSpecs.lean#L8388`](Percolator/Verify/KernelSpecs.lean#L8388), [`#L10391-L12221`](Percolator/Verify/KernelSpecs.lean#L10391-L12221), [`#L15702-L16475`](Percolator/Verify/KernelSpecs.lean#L15702-L16475), [`#L17827-L18488`](Percolator/Verify/KernelSpecs.lean#L17827-L18488) |
| `closeSingleLegSide` | [`#L1637-L1654`](Percolator/Program.lean#L1637-L1654) | **[`CoreKernelClose.lean#L186-L346`](Percolator/Verify/CoreKernelClose.lean#L186-L346)** (`kernel_closeSingleLegSide_spec`, `kernel_closeSingleLegSide_winddown_succeeds`, `closeSideOiRedNat`, Wave 5 leaves `L21-L25`) |
| `validateMatcherHeader`, `validateMatcherLeg` | [`#L2073-L2101`](Percolator/Program.lean#L2073-L2101) | [`KernelSpecs.lean#L7695-L7704`](Percolator/Verify/KernelSpecs.lean#L7695-L7704) (`kernel_validateMatcherHeader_spec`, `kernel_validateMatcherLeg_spec`) |
| `cpiCallMatcher`, `checkDistinctMarketIdLoop`, `prepMatcherOffersLoop`, `settleMatcherOffersLoop` | [`#L2102-L2250`](Percolator/Program.lean#L2102-L2250) | [`HandlerFramesC.lean`](Percolator/Verify/HandlerFramesC.lean), [`PnlSolventDispatchC.lean`](Percolator/Verify/PnlSolventDispatchC.lean), [`Op23LegCoherent.lean`](Percolator/Verify/Op23LegCoherent.lean), [`ProofA_ExactRules.lean`](Percolator/Verify/ProofA_ExactRules.lean) |

---

## 4. All 21 Live Opcodes + Dead Opcodes 1-to-1 Audit Matrix

[`Program.dispatch`](Percolator/Program.lean#L2342-L2368) routes byte `ix[0]` to the 21 live handlers and rejects dead opcodes (`1, 3, 15, 18, 20, ≥26`) with `PErr.invalidInstruction` (`123`).

- **Frame (`ChainStepSummary`)**: [`HandlerFrames.dispatch_chainStepSummary`](Percolator/Verify/HandlerFrames.lean#L98-L283) dispatches across `HandlerFramesA` / `HandlerFramesB` / `HandlerFramesC`.
- **Whole-dispatch invariants**: [`Op23LegCoherent.agaveTrace_preserves_sideRawSumInv_and_legCoherent`](Percolator/Verify/Op23LegCoherent.lean#L11525-L11757) and [`PnlSolventDispatch.agaveTrace_preserves_pnlSolvent`](Percolator/Verify/PnlSolventDispatch.lean).
- **LiteSVM column**: builder/invocation site counts across [`svm-runner/src/main.rs`](svm-runner/src/main.rs) + [`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs).

| Op | Handler (`Program.lean`) | `Program.lean` | Frame (`ChainStepSummary`) | `PnlSolvent` / `SideRawSumInv` & `LegCoherent` | Exact Rules / Outflow / Liveness | LiteSVM (`main`+`boring`) |
|---:|---|---|---|---|---|---|
| **0** | `handleInitDex` | [`#L726-L772`](Percolator/Program.lean#L726-L772) | `HandlerFramesA:2459` (+`:2193` PDA) | `PnlSolventDispA:1326`; `Op23LegCoh:7281,11757` | `Promises:1020` (`initDex_establishes_chainGlobalInv`), `T2:613` | `14 + 6 = 20` |
| **2** | `handleCreateMarket` | [`#L800-L878`](Percolator/Program.lean#L800-L878) | `HandlerFramesA:2024` | `PnlSolventDispA:1623,1648`; `ProofC_WD:189` | `ProofA:11423` (Rule 7), `T2:614` | `45 + 56 = 101` |
| **4** | `handleUpdateOracle` | [`#L894-L958`](Percolator/Program.lean#L894-L958) | `HandlerFramesA:1588` | `PnlSolventDispA:2261` | `ProofA:10434` (Rule 1), `T5:542,2842,3211,3906`, `T2:615` | `22 + 48 = 70` |
| **5** | `handleInitPortfolio` | [`#L959-L969`](Percolator/Program.lean#L959-L969) | `HandlerFramesA:1303` | `PnlSolventDispA:1663` | `T2:616` | `33 + 5 = 38` |
| **6** | `handleDepositCollateral` | [`#L970-L990`](Percolator/Program.lean#L970-L990) | `HandlerFramesA:3591` | `PnlSolventDispA:889` | `T2:617` | `44 + 8 = 52` |
| **7** | `handleWithdrawCollateral` | [`#L991-L1039`](Percolator/Program.lean#L991-L1039) | `HandlerFramesA:3708` | `PnlSolventDispA:974` | `T2:150,620`, `Liveness:1529,1853`, `ResolveBridge:265` | `16 + 19 = 35` |
| **8** | `handleDepositInsurance` | [`#L1040-L1068`](Percolator/Program.lean#L1040-L1068) | `HandlerFramesA:3883` | `PnlSolventDispA:1072` | `T2:622`, `ProofDChain:19` (callee) | `14 + 24 = 38` |
| **9** | `handleWithdrawInsurance` | [`#L1069-L1100`](Percolator/Program.lean#L1069-L1100) | `HandlerFramesA:4008` | `PnlSolventDispA:1155` | `T2:190,626`, `ProofDChain:16` (callee) | `5 + 8 = 13` |
| **10** | `handleRefreshLeg` | [`#L1159-L1217`](Percolator/Program.lean#L1159-L1217) | `HandlerFramesB:3979` | `PnlSolventOp10:474`; `ProofC_WD:10695,10736` | `ProofA:2583,11004` (Rules 5,6), `CrossMarginWD:2992`, `T2:629` | `62 + 55 = 117` |
| **11** | `handleTrade` | [`#L1581-L1636`](Percolator/Program.lean#L1581-L1636) | `HandlerFramesB:7354` | `PnlSolventOp11:1484`; `ProofC_WD:12014,12312` | `ProofA:7722,10202` (Rule 4), `Promises:2458`, `T2:630` | `51 + 33 = 84` |
| **12** | `handleLiquidate` | [`#L1661-L1846`](Percolator/Program.lean#L1661-L1846) | `HandlerFramesB:13568` | `PnlSolventOp12:783`; `ProofC_Op12:4371,4623` | `ProofA:7138,7267` (Rules 2,3), `T2:244,634` (`S1(a)`) | `23 + 52 = 75` |
| **13** | `handleClearDeadLeg` | [`#L1847-L1899`](Percolator/Program.lean#L1847-L1899) | `HandlerFramesB:4932` | `PnlSolventOp13:308`; `ProofC_WD:4526,4668` | `ProofC_WD:3776`, `Liveness:5088`, `CrossMarginWD:2676,3776`, `T2:636` | `11 + 40 = 51` |
| **14** | `handleStartWindDown` | [`#L1900-L1915`](Percolator/Program.lean#L1900-L1915) | `HandlerFramesB:2020` | `PnlSolventDispA:1766` | `Liveness:2559`, `ConstrOutageExit:66`, `T2:637` | `5 + 20 = 25` |
| **16** | `handleResolveMarket` | [`#L1916-L1937`](Percolator/Program.lean#L1916-L1937) | `HandlerFramesB:2190` | `PnlSolventDispA:1790` | `Liveness:3060`, `ProofC_WD:4683`, `T2:638` | `6 + 22 = 28` |
| **17** | `handleClaimResolved` | [`#L1938-L1976`](Percolator/Program.lean#L1938-L1976) | `HandlerFramesB:3310` | `PnlSolventDispA:1835` | `T2:390,640`, `Liveness:3529`, `ResolveBridge:170` | `4 + 20 = 24` |
| **19** | `handleCloseAccount` | [`#L1977-L2018`](Percolator/Program.lean#L1977-L2018) | `HandlerFramesC:674,686` | `PnlSolventDispA:1976`; `ProofC_WD:11467,11490` | `T2:642` (zero-debit confirmed) | `10 + 13 = 23` |
| **21** | `handleClaimReward` | [`#L2019-L2049`](Percolator/Program.lean#L2019-L2049) | `HandlerFramesC:2743` | `PnlSolventDispA:1169` | `T2:430,645` | `2 + 4 = 6` |
| **22** | `handleSetPortfolioMatcher` | [`#L2050-L2072`](Percolator/Program.lean#L2050-L2072) | `HandlerFramesC:913,924` | `PnlSolventDispA:2087` | `T2:647` | `7 + 22 = 29` |
| **23** | `handleTradeWithMatcher` | [`#L2251-L2341`](Percolator/Program.lean#L2251-L2341) | `HandlerFramesC:7089,7102` | `PnlSolventDispC:12196`; `Op23LegCoh:3929,3940`; `ProofC_WD:12404` | `ProofA:9786,10202` (Rule 4), `T2:648` | `30 + 86 = 116` |
| **24** | `handleDepositBuffer` | [`#L1101-L1130`](Percolator/Program.lean#L1101-L1130) | `HandlerFramesA:4149` | `PnlSolventDispA:1080` | `T2:649` | `2 + 3 = 5` |
| **25** | `handleWithdrawBuffer` | [`#L1131-L1158`](Percolator/Program.lean#L1131-L1158) | `HandlerFramesA:4263` | `PnlSolventDispA:1162` | `T2:478,653` | `1 + 7 = 8` |
| **Dead** (`1,3,15,18,20,≥26`) | `SolanaM.fail` (`123`) | [`#L2367`](Percolator/Program.lean#L2367) | `Assumptions:112,133`, `HandlerFramesC:231,248` | Unchanged (`dispatch ≠ .ok` via `HandlerFrames:281`) | `Promises:3244-3249`, `T2:656` | `Op18: 8`, `Op15: 3`, `Op20: 2`, `1/3` tested |

---

## 5. Independent Verification Checklist

An external auditor can independently reproduce every Lean proof, compiler certification check, binary SHA-256 hash, and LiteSVM test with these 3 commands:

1. **Verify all Lean 4 proofs, pure axioms, `0 sorry`, `0` unconstrained existentials, and 4/4 `auditRecordLinkage` checks:**
   ```bash
   lake build
   ```
   Confirms `HygieneCheck` passes across `Percolator.Verify.*` (strictly `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0` warnings under `-DwarningAsError=true`, `0` unconstrained existentials, and 4/4 `auditRecordLinkage` checks on `SettleRecord`, `CompiledLiqTriggerAndFee`, `MktValueEvent`, and `MatcherTradeLeg`).

2. **Compile & `--certify` all 9 production sBPF v3 ELFs and verify SHA-256 digests (`0 B` heap, `0 B` `.rodata`):**
   ```bash
   lake build lean-svm:lean-svm && \
     LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
     .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Program Percolator.Program.entrypoint -o build/percolator.so --certify && \
     sha256sum build/percolator.so
   ```
   Expected production ELF SHA-256 hashes (compiled in [`scripts/build-and-test.sh`](scripts/build-and-test.sh)):
   - `percolator.so` (`97,416` B): `b5c6ff8bd87d29e3cb9e96205111a5640760aa0d5afeb3c98cb89f48dc7ad14f`
   - `insurance_module.so` (`16,256` B): `013d3dac31acab3f83adebb193c05a2058e91ec89b1feccf7f848de933e0ff2c`
   - `matcher.so` (`7,408` B): `58ed5ca1e41944aa1b711ce5123af3781fe8791c9bea731b946f741758bc8f27`
   - `limit_matcher.so` (`16,536` B): `42a92ca709ee7f6cf967e8084a488af1b1568bcab28851ecdb06e77f778f69f5`
   - `oracle_amm_matcher.so` (`25,656` B): `1fb047e96e73f109af8399765e236987af47b9cdaa87098f3764fde1aa56f02f`
   - `oracle_adapter.so` (`20,368` B): `2f060ed911f41335a72591ab2e8aaad83202739fa59a0310ebe4b27b2221a9ef`
   - `ewma_oracle.so` (`23,408` B): `daf3f3c476a46e65b125bed571dbec6a44e2470f4c08d35b8ed1dbf50f03b6d6`
   - `percolator_vault.so` (`30,944` B): `0737a198fa2046ba1d3163c36f386652777069f628d0b587db66420c5163aa70`
   - `reward_module.so` (`23,560` B): `7f067ab8dfc04e8c7bd3ccbcdf996bd19b493b300cbb8f1298986a60755a279c`

3. **Run the full build-and-test pipeline (17/17 LiteSVM suites + 61/61 `cargo test --release` adversarial/unit tests):**
   ```bash
   ./scripts/build-and-test.sh
   ```
   (Executes `lake build`, `lake build Percolator.EvilMatcher`, all 9 `--certify` ELF builds + `evil_matcher.so`, the 17 LiteSVM suites in `svm-runner/src/main.rs`, and all 61 unit/adversarial tests in `svm-runner/src/boring_tests.rs`.)
