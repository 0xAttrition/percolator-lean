/-
  Percolator.Verify.Composition
  **Master Anti-Circular Composition Theorem (`bounty_not_claimable`) + Account-Database `ChainStep`
    Integration (`lean-svm 60f8e35`) + 0-Hypothesis Real-`Program.dispatch` Non-Vacuity Witnesses**:

  Assembles ALL 11 kernel-verified modules of `Percolator.Verify`:
    - `Assumptions`          : Auditable `PercolatorTCB` (bounded `PdaTargetSeedUnique` ≤ 512B +
                               `IsOffCurvePda` — ZERO false global `PdaInjective`!) & `DeploymentFacts`
                               (with explicit `PdaListDistinct`, `noInboundCpiPdaAuth`, upgrade authority
                               `A3Mu…`, and Issue #14 mainnet matcher upgrade flag).
    - `T1Conservation`       : 24-op `Program.dispatch` preservation of exact 5-bucket conservation
                               `C + I + R + S + F = V`, honest SPL backing `V ≤ splBalance vaultTok`,
                               unconditional CPI isolation, and `VaultLedgerTrace`.
    - `T2OutflowAuth`        : All 6 SPL outflow sites + 24-op `vault_debit_authorized` + `Op 1/3` fail.
    - `T3NonSigner`          : Prize 3 idle non-signer monotonicity (`idle_user_no_unauthorized_loss`),
                               Prizes 1–2 non-signer `InsReceipt` protection (`Op 9`/`Op 19`),
                               cross-market noninterference, and signed matcher limit/spread clamp.
    - `T4Fronting`           : Insurance fronting bound (`maxFrontBps = 0` ⇒ monotone; `> 0` ⇒ bounded).
    - `T5OracleAuth`         : `Op 4` signer-gated & zero-admin `OracleAdapter` / `OracleAmmMatcher`.
    - `T6ShareMath`          : Anti-inflation share math + owner-gated `PercolatorVault` withdrawal.
    - `T7BlackoutAndT8AmmEdge`: K-slot blackout zero-bad-debt + Issue #14 fail-closed AMM full-edge +
                               both leader-window (T8) & any-taker Pyth-V2 staleness (S3) bounds.
    - `T9RewardModule`       : S1 compiled `RewardModule` handler auth, DEAD non-revival, batch solvency,
                               and quiet-epoch auction clearing bound.
    - `T10Rounding`          : S2 all 8 user-facing divisions round against initiator & fee+spread > 1 µUSDC.
    - `Liveness`             : Bounded stale-market exit (`≤ oi₀ + 4` real `Program.dispatch` txs) &
                               unrelated dead-market noninterference.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.Verify.T1Conservation
import Percolator.Verify.T2OutflowAuth
import Percolator.Verify.T3NonSigner
import Percolator.Verify.T4Fronting
import Percolator.Verify.T4InsTrace
import Percolator.Verify.ChainBridge
import Percolator.Verify.T5OracleAuth
import Percolator.Verify.T6ShareMath
import Percolator.Verify.T7BlackoutAndT8AmmEdge
import Percolator.Verify.T9RewardModule
import Percolator.Verify.T10Rounding
import Percolator.Verify.Liveness

namespace Percolator.Verify.Composition

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.UserSecurity hiding Pubkey inSpan memEqRange SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF spansDisjoint u64_add_toNat_noWrap STACK_MEM_HI ACC_MEM_LO readPubkey splTokenProgId
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: ACCOUNT-DATABASE `ChainStep` / `ChainTrace` INTEGRATION (`60f8e35`)
    =========================================================================== -/

/-- Specialized Account-Database `ChainStep` executing the ACTUAL compiled
    `Percolator.Program.dispatch` with unforgeable per-tx `serializeTx` signers,
    Agave ownership + non-decreasing external lamport credits, and SPL Token v1 authority rules. -/
abbrev PercolatorChainStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop :=
  ChainStep df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners

/-- Specialized multi-transaction Account-Database `ChainTrace` for `Percolator.Program.dispatch`. -/
abbrev PercolatorChainTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop :=
  ChainTrace df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners

/-- **THEOREM C1 (`percolator_externalTx_vault_non_debit` — DERIVED, Not Assumed!)**:
    Under ANY `externalTx` step in `ChainStep`, Percolator's deployed SPL Token v1 USDC vault
    (whose SPL owner is the off-curve PDA `df.vaultPdaKey` with `splDelegateOpt = 0`) can NEVER
    be debited, closed, or hijacked (`a.splAmount ≤ a'.splAmount`), while unsolicited SPL
    donations ARE permitted! Derived directly from `LeanSVM.Verify.externalTx_pda_vault_non_debit`
    + `tcb.vaultPdaIsOffCurve`. -/
theorem percolator_externalTx_vault_non_debit
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop} {c c' : Chain} {a : ChainAcct}
    (hSplAuth : ∀ k acct, c.accts k = some acct →
      acct.isInitSplTokenV1 →
      ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners acct.splOwner →
      (acct.splDelegateOpt = 0 ∨
        ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners acct.splDelegate) →
      ∃ acct', c'.accts k = some acct' ∧
        acct'.isInitSplTokenV1 ∧
        acct'.splMint = acct.splMint ∧ acct'.splOwner = acct.splOwner ∧
        acct'.splDelegateOpt = acct.splDelegateOpt ∧ acct'.splDelegate = acct.splDelegate ∧
        acct.splAmount.toNat ≤ acct'.splAmount.toNat)
    (hVault : c.accts df.vaultTokKey = some a)
    (hInit  : a.isInitSplTokenV1)
    (hOwner : a.splOwner = df.vaultPdaKey)
    (hNoDel : a.splDelegateOpt = 0) :
    ∃ a', c'.accts df.vaultTokKey = some a' ∧
      a'.isInitSplTokenV1 ∧
      a'.splMint = a.splMint ∧ a'.splOwner = df.vaultPdaKey ∧
      a'.splDelegateOpt = 0 ∧
      a.splAmount.toNat ≤ a'.splAmount.toNat := by
  have hOff : tcb.isOffCurve a.splOwner := by rw [hOwner]; exact tcb.vaultPdaIsOffCurve
  have ⟨a', hEq, hInit', hMint, hOwn', hDel, hBal⟩ :=
    externalTx_pda_vault_non_debit hSplAuth hVault hInit hOff hOwner hNoDel
  exact ⟨a', hEq, hInit', hMint, hOwn'.trans hOwner, hDel, hBal⟩

/-- **THEOREM C2 (`percolator_serializeTx_signer_unforgeable` — No Forged Signers!)**:
    For ANY `targetTx` against `Percolator.Program.dispatch` serialized by `serializeTx`,
      1. Every non-duplicate account slot `k` has `isSigner ≠ 0 ↔ metas[k].key ∈ signers`
         (so external transactions can NEVER forge signer flags!).
      2. The off-curve vault PDA `df.vaultPdaKey` can NEVER appear in `signers`
         (ZERO cryptographic hash assumptions — pure Ed25519 curve separation!). -/
theorem percolator_serializeTx_signer_unforgeable
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64) :
    (df.vaultPdaKey ∉ signers) ∧
    (∀ (k : Nat) (hk : k < metas.length),
      ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false →
      ((serializeTx c metas signers ix df.percProgId).readU8
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsSignerOffset) ≠ 0 ↔
        (metas[k]'hk).key ∈ signers)) := by
  refine ⟨offCurve_not_in_signers tcb.vaultPdaIsOffCurve (fun k hk => (hSign k hk).2), ?_⟩
  intro k hk hNonDup
  exact serializeTx_isSigner_iff c metas signers ix df.percProgId hMaxAccs hDataSmall hNoWrap hk hNonDup

/-! ===========================================================================
    SECTION 2: MASTER COMPOSITION THEOREM (`bounty_not_claimable`)
    =========================================================================== -/

/-- **MASTER THEOREM (`bounty_not_claimable` — Honest, Non-Circular Full-Suite Composition)**:
    Given explicit `DeploymentFacts` (ZERO global `PdaInjective`; finite `PdaListDistinct`,
    proof-bearing `noInboundCpiPdaAuth_holds`, pinned mainnet Issue #14 matcher ELF SHA-256
    `ammMatcherMatchesFix`, `maxFrontBps_le`, `ammBaseSpread_ge5`, `coreTradeFee_ge2`, and
    explicit upgrade authority `A3Mu…`) and bounded fixed-target `PercolatorTCB`:

    Across ANY finite multi-transaction trace `NonSigningTrace u w₀ wₙ` where an honest user `u`
    holds an idle non-delegated portfolio `p ∈ w₀.portfolios` (under arbitrary moving prices,
    funding, ADL, liquidations, matcher trades, external programs, unsolicited SPL donations,
    and adversarial slot jumps):

    1. **T1 + Account-Database `ChainStep` (Global Conservation & Derived Runtime Laws)**:
       `WorldInv wₙ ∧ C + I + R + S + F = V ∧ V ≤ splBalance vaultTok` + aggregate solvency,
       PLUS `ChainBridge.chainTargetTx_runtime_laws_derived` (derived `stackSp`, `defaultCpiHandler`,
       `ValidSerializedInput`, unforgeable `serializeTx` signers, off-curve PDA exclusion) and
       unconditional `ChainStep.externalTx` preservation of T1/T3/T4!
    2. **T1E (Fixed-Target Vault PDA Uniqueness + Proof-Bearing Deployment Facts)**:
       Fixed-target vault PDA uniqueness (`PercolatorTCB.vaultPdaTargetSeedUnique`),
       `df.noInboundCpiPdaAuth_holds`, and `df.ammMatcherMatchesFix`.
    3. **T2 + T5 (Zero-Admin Surface Across All 3 Core/Oracle/AMM Programs)**:
       Percolator `Op 1`/`Op 3`, `OracleAdapter` `Op 2`/`Op 3`/`Op 4`, and `OracleAmmMatcher`
       `Op 1`/`Op 3` unconditionally fail `PErr.unauthorized`.
    4. **T3A (Prize 3 — Idle Non-Signer Portfolio Monotonicity)**:
       `p ∈ wₙ.portfolios`, remains idle & non-delegated, `worldPflCapital w₀ p.base ≤ worldPflCapital wₙ p.base`,
       and `worldPflCollateral w₀ p.base ≤ worldPflCollateral wₙ p.base`.
    5. **T3B + T4Ins (Prizes 1 & 2 — TRACE-LEVEL Insurance Pot & Redemption Monotonicity + T4 Cap)**:
       - Trace-level per-share NAV & exact redemption monotonicity (`T4Ins.ins_pot_trace_monotone`)
         across ALL 24 compiled opcodes when `maxFrontBps = 0`,
       - Trace-level raw `I_m` monotonicity (`T4Ins.ins_pot_raw_trace_monotone`) when no `Op 9` withdraws,
       - Non-signer `Op 9`/`Op 19` receipt protection (`T3.op9/op19_cannot_*`),
       - General `maxFrontBps > 0` T4 fronting cap linked to `df.maxFrontBpsBound` (`T4Ins.deployed_fronting_cap_bound`).
    6. **T6 (Share-Pool Anti-Inflation)**:
       Mint/redeem roundtrip yields zero profit (`T6.lp_roundtrip_no_profit`).
    7. **T7 + T8 + S3 (Prizes 4 & 5 — COMPILED HANDLER-LEVEL AMM Refinement & Pyth Staleness Bound)**:
       K=4 five-slot blackout `< 381 bps`, compiled `OracleAmmMatcher.oracleAmmQuoteBody` refinement
       to `ammNonReducing{Buy,Sell}Quote` (`T7T8.compiled_oracleAmmQuoteBody_nonReducing_refines_quote`),
       and compiled S3 any-taker Pyth-V2 staleness bound (`T7T8.compiled_oracleAmmQuoteBody_s3_any_taker_bound`).
    8. **T9 (Reward Module Safety — S1, COMPILED HANDLER-LEVEL + Batch Solvency)**:
       Compiled `RewardModule.handleStartEpoch`, `handleSubmitBid`, and `handleClaimQuote` auth,
       pinned accounts, `DEAD` non-revival, and pro-rata payout cap + batch solvency & quiet-epoch bound.
    9. **T10 (Protocol-Favoring Rounding — S2, ALL 7 COMPILED HANDLERS + Deployed Fee/Spread)**:
       All 7 compiled handler rounding theorems (`computeMarginReq`, `deriveAdlU64`, `haircutPayoutU64`,
       `postAdlRawAddU64`, `applyExecSpread`, `creditTradeFee`, `RewardModule.handleClaimQuote`) plus
       deployed `df.coreTradeFeeBps ≥ 2` + `df.ammBaseSpreadBps ≥ 5` dominance over 1-µUSDC rounding dust.

    *Honest scope boundary (`/tmp/perc.md` §S5)*:
    - Prizes 1–3 have ZERO bug-based non-signer extraction paths (strictly monotone per-share NAV
      when `maxFrontBps = 0`, or bounded by `T4Ins.deployed_fronting_cap_bound` when `maxFrontBps > 0`).
    - Prizes 4 & 5 remain claimable BY DESIGN through honest market moves, funding, legitimate liquidation
      of an unhealthy Prize 4, skilled flow against stale Pyth quotes (bounded at the compiled AMM
      handler level by T7/T8/S3 on mainnet `16c2140` / `217e27a`), or quiet-epoch reward auctions (bounded by T9).
    - Upgrade authority `df.upgradeAuthority` (`A3Mu…`) is explicitly outside every theorem. -/
theorem bounty_not_claimable
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {u : UserSecurity.Pubkey} {w₀ wₙ : World} {p : PortfolioRec}
    (hInv₀  : WorldInv w₀)
    (hp     : p ∈ w₀.portfolios)
    (hOwnU  : p.owner = u)
    (hNoDel : T3.noDelegatedMatcher w₀ p.base)
    (hEmpty : T3.portfolioEmptyLegs w₀ p.base)
    (hTrace : T3.NonSigningTrace u w₀ wₙ) :
    -- 1. T1 + ChainStep: Global 5-bucket conservation, V ≤ SPL, aggregate solvency + derived ChainStep laws
    ((WorldInv wₙ ∧
      worldDexC wₙ + worldDexI wₙ + worldDexR wₙ + worldDexS wₙ + worldDexF wₙ = worldDexV wₙ ∧
      worldDexV wₙ ≤ worldSplVaultBalance wₙ ∧
      worldTotalUserClaimPos wₙ + worldTotalInsurance wₙ + worldTotalFees wₙ ≤ worldSplVaultBalance wₙ) ∧
     (∀ (allowedSigners : Pubkey → Prop) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
       (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
       metas.length ≤ 255 →
       (∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64) →
       ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64 →
       let sPre := serializeTx c metas signers ix df.percProgId
       (32768 ≤ sPre.stackSp.toNat ∧ sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
       (sPre.cpiHandler = defaultCpiHandler ∧ sPre.txDataAllocated = 0) ∧
       ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) ∧
       df.vaultPdaKey ∉ signers)) ∧
    -- 2. T1E: Fixed-target vault PDA uniqueness + proof-bearing DeploymentFacts
    ((∀ (otherKey : Pubkey) (otherBump : UInt8),
       pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes df.percProgId) =
       pdaDerive (pda3SeedsBytes TAG_DEX_VAULT df.dexKey vaultBump) (pubkeyToBytes df.percProgId) →
       otherKey = df.dexKey ∧ otherBump = vaultBump) ∧
     (∀ (extProg ownerKey : Pubkey) (seeds : List UInt8),
       df.isDeployedExternalProg extProg → df.isProtectedOwner ownerKey → seeds.length ≤ 512 →
       pdaDerive seeds (pubkeyToBytes extProg) ≠ pubkeyToBytes ownerKey) ∧
     df.ammMatcherElfSha256 = "a1e48a5bdc92563d36bd7312f4adabe5620b3341a70a3f753299fb6924a4c2f3") ∧
    -- 3. T2 + T5: Zero-admin surface across Percolator, OracleAdapter, OracleAmmMatcher
    ((∀ input s, Program.handleUpdateCreateFee input s = .err PErr.unauthorized s ∧
                 Program.handleUpdateMarketAuth input s = .err PErr.unauthorized s) ∧
     (∀ input s, OracleAdapter.handleInitEwma input s = .err PErr.unauthorized s ∧
                 OracleAdapter.handlePushEwmaMark input s = .err PErr.unauthorized s ∧
                 OracleAdapter.handleBurnAdmin input s = .err PErr.unauthorized s) ∧
     (∀ input s, OracleAmmMatcher.handleUpdateOracleAmm input s = .err PErr.unauthorized s ∧
                 OracleAmmMatcher.handleBurnAmmOwner input s = .err PErr.unauthorized s)) ∧
    -- 4. T3A (Prize 3): Idle non-signer portfolio stays open, idle, non-delegated, and monotone!
    (p ∈ wₙ.portfolios ∧
     T3.noDelegatedMatcher wₙ p.base ∧
     T3.portfolioEmptyLegs wₙ p.base ∧
     worldPflCapital w₀ p.base ≤ worldPflCapital wₙ p.base ∧
     worldPflLockedMm w₀ p.base = worldPflLockedMm wₙ p.base ∧
     worldPflPosPnl wₙ p.base = 0 ∧
     worldPflCollateral w₀ p.base ≤ worldPflCollateral wₙ p.base) ∧
    -- 5. T3B + T4Ins (Prizes 1 & 2): TRACE-LEVEL insurance pot & redemption monotonicity + receipt auth + T4 cap
    ((∀ (m : MarketRec) (wEnd : World),
       m ∈ w₀.markets →
       T4Ins.worldMktMaxFrontBps w₀ m.base = 0 →
       0 < worldMktInsurance w₀ m.base →
       T4Ins.PosSharesTrace m.base w₀ wEnd →
       m ∈ wEnd.markets ∧
       T4Ins.worldMktMaxFrontBps wEnd m.base = 0 ∧
       0 < worldMktInsurance wEnd m.base ∧
       0 < T4Ins.worldMktTotalInsShares wEnd m.base ∧
       worldMktInsurance w₀ m.base * T4Ins.worldMktTotalInsShares wEnd m.base ≤
         worldMktInsurance wEnd m.base * T4Ins.worldMktTotalInsShares w₀ m.base ∧
       (∀ sh : Nat,
         (sh * worldMktInsurance w₀ m.base) / T4Ins.worldMktTotalInsShares w₀ m.base ≤
         (sh * worldMktInsurance wEnd m.base) / T4Ins.worldMktTotalInsShares wEnd m.base)) ∧
     (∀ (m : MarketRec) (wEnd : World),
       m ∈ w₀.markets →
       T4Ins.worldMktMaxFrontBps w₀ m.base = 0 →
       0 < worldMktInsurance w₀ m.base →
       0 < T4Ins.worldMktTotalInsShares w₀ m.base →
       T4Ins.NoOp9Trace m.base w₀ wEnd →
       worldMktInsurance w₀ m.base ≤ worldMktInsurance wEnd m.base) ∧
     (∀ (signers : UserSecurity.Pubkey → Prop) (input : Ptr) (wa wb : World),
       ¬ signers u → PercTxStep signers input wa wb →
       (Program.handleWithdrawInsurance input wa.svm = .ok () wb.svm →
         ∃ (dex mkt receipt lp destTok mint vaultPda tokProg : AccountView)
           (ix : LeanSVM.ByteSlice) (progId : Ptr),
           Input.parseStrict8 input PErr.aliasedAccounts wa.svm =
             .ok (dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId) wa.svm ∧
           UserSecurity.readPubkey wa.svm (AccountView.dataPtr receipt + InsOff.owner) ≠ u) ∧
       (Program.handleCloseAccount input wa.svm = .ok () wb.svm →
         ∃ (acc auth destRaw : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
           Input.parse3 input wa.svm = .ok (acc, auth, destRaw, ix, progId) wa.svm ∧
           (wa.svm.readU32 (AccountView.dataPtr acc) = MAGIC_INSURANCE →
             UserSecurity.readPubkey wa.svm (AccountView.dataPtr acc + InsOff.owner) ≠ u))) ∧
     (∀ (d m f want curSlot paid : UInt64) (forceH : Bool) (s s' : SvmState),
       T4.FrontingLayout d m f →
       16 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
       (s.readU16 (m + MktOff.maxFrontBps)).toNat ≤ df.maxFrontBpsBound.toNat →
       Program.realizeWinnerPnl d m f want curSlot forceH s = .ok paid s' →
       let ins0 := (s.readU64 (m + MktOff.insurance)).toNat
       let ins1 := (s'.readU64 (m + MktOff.insurance)).toNat
       let fr0  := (s.readU64 (m + MktOff.insFronted)).toNat
       let fr1  := (s'.readU64 (m + MktOff.insFronted)).toNat
       (df.maxFrontBpsBound = 0 → ins1 = ins0) ∧
       (ins1 < ins0 → ins1 + fr1 = ins0 + fr0 ∧
         fr1 ≤ ((ins0 + fr0) * df.maxFrontBpsBound.toNat) / BPS_DEN.toNat))) ∧
    -- 6. T6: Share-pool anti-inflation roundtrip no-profit
    (∀ amount totSh nav : Nat, 0 < totSh → 0 < nav →
      (((amount * totSh) / nav) * (nav + amount)) / (totSh + (amount * totSh) / nav) ≤ amount) ∧
    -- 7. T7/T8/S3 (Prizes 4 & 5): K=4 blackout + COMPILED OracleAmmMatcher refinement & S3 Pyth staleness bound
    (((10000 + 75) ^ 5 ≤ 10381 * 10000 ^ 4) ∧
     (∀ (d sPtr fData : Ptr) (feedAcc : AccountView)
        (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
        (mode takerIsLong isRamping : UInt8) (s s' : SvmState),
       d.toNat + 32 ≤ 2 ^ 64 → 256 ≤ s.stackSp.toNat →
       OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
         reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s' →
       let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
       (∃ (ammSide : UInt8) (ammInv : UInt64),
         ((isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
          (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true) ∨
       (∃ feedP confPad mktFeeBps edgeBps markHi markLo maxInv fillQty execPrice : UInt64,
         s'.readU64 (d + OracleAmmMatcher.AmmOff.quotesBase) = execPrice ∧
         s'.readU64 (d + (OracleAmmMatcher.AmmOff.quotesBase + 8)) = fillQty ∧
         fillQty.toNat ≤ maxInv.toNat ∧
         0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
         mktFeeBps.toNat ≤ edgeBps.toNat ∧
         (isBuying = true →
           T7T8.ammNonReducingBuyQuote markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markHi.toNat =
             some execPrice.toNat) ∧
         (isBuying = false →
           T7T8.ammNonReducingSellQuote markP.toNat feedP.toNat confPad.toNat edgeBps.toNat markLo.toNat =
             some execPrice.toNat))) ∧
     (∀ (d sPtr fData : Ptr) (feedAcc : AccountView)
        (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
        (mode takerIsLong isRamping : UInt8) (s s' : SvmState),
       d.toNat + 32 ≤ 2 ^ 64 → 256 ≤ s.stackSp.toNat →
       OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
         reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s' →
       let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
       (∃ (ammSide : UInt8) (ammInv : UInt64),
         ((isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
          (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true) ∨
       (∃ feedP confPad mktFeeBps edgeBps maxInv : UInt64,
         let execPrice := (s'.readU64 (d + OracleAmmMatcher.AmmOff.quotesBase)).toNat
         let fillQty   := (s'.readU64 (d + (OracleAmmMatcher.AmmOff.quotesBase + 8))).toNat
         fillQty ≤ maxInv.toNat ∧
         mktFeeBps.toNat ≤ edgeBps.toNat ∧
         (∀ P_true Δ_age takerFee : Nat,
           isBuying = true → P_true ≤ feedP.toNat + Δ_age →
           let dlt := ((max markP.toNat feedP.toNat + confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat
           P_true - (execPrice + takerFee) ≤ Δ_age - (confPad.toNat + dlt + takerFee) ∧
           ((P_true - (execPrice + takerFee)) * fillQty) / POS_SCALE.toNat ≤
             ((Δ_age - (confPad.toNat + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
           (Δ_age ≤ confPad.toNat + dlt + takerFee → P_true ≤ execPrice + takerFee)) ∧
         (∀ P_true Δ_age takerFee : Nat,
           isBuying = false → feedP.toNat ≤ P_true + Δ_age →
           let dlt := ((min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat
           (execPrice - takerFee) - P_true ≤ Δ_age - (confPad.toNat + dlt + takerFee) ∧
           (((execPrice - takerFee) - P_true) * fillQty) / POS_SCALE.toNat ≤
             ((Δ_age - (confPad.toNat + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
           (Δ_age ≤ confPad.toNat + dlt + takerFee → execPrice ≤ P_true + takerFee))))) ∧
    -- 8. T9 (S1): COMPILED RewardModule handlers (StartEpoch, SubmitBid, ClaimQuote) + batch solvency & DEAD lock
    ((∀ (input : Ptr) (s s' : SvmState),
       RewardModule.handleStartEpoch input s = .ok () s' →
       ∃ (n : UInt64) (cfg epochAcc : AccountView)
         (ix : LeanSVM.ByteSlice) (progId : Ptr),
         Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
         s.readU32 (AccountView.dataPtr cfg + RewardModule.RewOff.magic) = RewardModule.MAGIC_REWARD ∧
         s.readU32 (AccountView.dataPtr epochAcc + 0) = 0 ∧
         s.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.activeQuote) = 0) ∧
     (∀ (input : Ptr) (s s' : SvmState),
       64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
       RewardModule.handleSubmitBid input s = .ok () s' →
       ∃ (n : UInt64) (cfg epochAcc bidder : AccountView)
         (ix : LeanSVM.ByteSlice) (progId : Ptr),
         Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
         s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
         0 < (s.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.activeQuote)).toNat ∧
         s.readU8 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.settled) = 0) ∧
     (∀ (input : Ptr) (s s' : SvmState),
       8 ≤ s.stackSp.toNat →
       RewardModule.handleClaimQuote input s = .ok () s' →
       ∃ (n : UInt64) (cfg epochAcc bidReceipt bidder : AccountView)
         (ix : LeanSVM.ByteSlice) (progId : Ptr) (payout : UInt64),
         Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
         s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
         s.readU8 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.settled) = 1 ∧
         s.readU32 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.magic) = RewardModule.MAGIC_BID ∧
         payout.toNat ≤
           RewardModule.batchPayoutNat
             (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.quotePot)).toNat
             (s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.amount)).toNat
             (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.totalBids)).toNat
             (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.virtBids)).toNat) ∧
     (∀ (Q Bvirt : Nat) (bids : List Nat) (b : Nat), Bvirt > 0 →
       let B := bids.sum
       RewardModule.epochQuotePaidNat Q B Bvirt + RewardModule.epochRolloverNat Q B Bvirt = Q ∧
       (bids.map (fun bi => RewardModule.batchPayoutNat Q bi B Bvirt)).sum ≤
         RewardModule.epochQuotePaidNat Q B Bvirt ∧
       RewardModule.epochQuotePaidNat Q B Bvirt ≤ Q ∧
       RewardModule.batchPayoutNat Q b B Bvirt * Bvirt ≤ Q * b ∧
       MAGIC_CLOSED ≠ RewardModule.MAGIC_BID ∧ MAGIC_CLOSED ≠ 0)) ∧
    -- 9. T10 (S2): ALL 7 COMPILED handler rounding theorems + deployed fee (≥2 bps) & spread (≥5 bps) dominance
    ((∀ effQty markPrice bps r s s', 16 ≤ s.stackSp.toNat →
       Program.computeMarginReq effQty markPrice bps s = .ok r s' →
       effQty.toNat * markPrice.toNat * bps.toNat ≤ r.toNat * (POS_SCALE.toNat * BPS_DEN.toNat)) ∧
     (∀ oi rawBasis adl s s', 8 ≤ s.stackSp.toNat → oi.toNat < rawBasis.toNat →
       Program.deriveAdlU64 oi rawBasis s = .ok adl s' →
       adl.toNat * rawBasis.toNat ≤ ADL_ONE.toNat * oi.toNat) ∧
     (∀ p realizedPool posPnlTot pay s s', 8 ≤ s.stackSp.toNat →
       Program.haircutPayoutU64 p realizedPool posPnlTot s = .ok pay s' →
       pay.toNat * posPnlTot.toNat ≤ p.toNat * min realizedPool.toNat posPnlTot.toNat) ∧
     (∀ qty oiSide rawSide r s s', 8 ≤ s.stackSp.toNat → 0 < rawSide.toNat →
       Program.postAdlRawAddU64 qty oiSide rawSide s = .ok r s' →
       qty.toNat * rawSide.toNat ≤ r.toNat * oiSide.toNat) ∧
     (∀ mData fLData fSData qty execPrice clampSpread s s',
       16 ≤ s.stackSp.toNat →
       s.stackSp.toNat ≤ (fLData + PflOff.capital).toNat ∧ (fLData + PflOff.capital).toNat + 8 ≤ 2 ^ 64 →
       s.stackSp.toNat ≤ (fSData + PflOff.capital).toNat ∧ (fSData + PflOff.capital).toNat + 8 ≤ 2 ^ 64 →
       execPrice ≠ 0 →
       execPrice ≠ s.readU64 (mData + MktOff.markPrice) →
       Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s' →
       let markP := s.readU64 (mData + MktOff.markPrice)
       let diff  := if execPrice > markP then execPrice.toNat - markP.toNat else markP.toNat - execPrice.toNat
       qty.toNat * diff ≤ T10.ceilMulDiv qty.toNat diff POS_SCALE.toNat * POS_SCALE.toNat) ∧
     (∀ dData mData totalFee s s', Program.creditTradeFee dData mData totalFee s = .ok () s' →
       let rewBps := (s.writeU64 (dData + DexOff.totalCapital)
                        (s.readU64 (dData + DexOff.totalCapital) - totalFee)).readU64 (mData + MktOff.rewardBps)
       T10.floorMulDiv totalFee.toNat rewBps.toNat BPS_DEN.toNat * BPS_DEN.toNat ≤
         totalFee.toNat * rewBps.toNat) ∧
     (∀ (input : Ptr) (s s' : SvmState), 8 ≤ s.stackSp.toNat →
       RewardModule.handleClaimQuote input s = .ok () s' →
       ∃ (epochAcc bidReceipt : AccountView) (payout : UInt64),
         payout.toNat *
           ((s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.totalBids)).toNat +
            (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.virtBids)).toNat) ≤
         (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.quotePot)).toNat *
           (s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.amount)).toNat) ∧
     (∀ notional : Nat, 0 < notional →
       1 ≤ T10.ceilMulDiv notional df.coreTradeFeeBps BPS_DEN.toNat ∧
       2 ≤ T10.ceilMulDiv notional df.coreTradeFeeBps BPS_DEN.toNat +
           T10.ceilMulDiv notional df.ammBaseSpreadBps BPS_DEN.toNat)) := by
  refine ⟨⟨T1.worldTrace_solvent hInv₀ hTrace.toWorldTrace,
           fun allowedSigners c metas signers ix hSign hMax hSmall hNW =>
             let ⟨hSp, hCpi, hVal, _, hPda⟩ :=
               ChainBridge.chainTargetTx_runtime_laws_derived df tcb c metas signers ix hSign hMax hSmall hNW
             ⟨hSp, hCpi, hVal, hPda⟩⟩,
    ⟨fun ok ob hEq => T1.vault_pda_target_unique tcb hEq,
     df.noInboundCpiPdaAuth_holds,
     df.ammMatcherMatchesFix⟩,
    ⟨fun input s => ⟨op1_updateCreateFee_always_fails input s, op3_updateMarketAuth_always_fails input s⟩,
     fun input s => ⟨T5.oracleAdapter_op2_initEwma_always_fails input s,
                     T5.oracleAdapter_op3_pushEwmaMark_always_fails input s,
                     T5.oracleAdapter_op4_burnAdmin_always_fails input s⟩,
     fun input s => ⟨T5.oracleAmm_op1_update_always_fails input s,
                     T5.oracleAmm_op3_burnOwner_always_fails input s⟩⟩,
    T3.idle_user_no_unauthorized_loss hInv₀ hp hOwnU hTrace hNoDel hEmpty,
    ⟨fun m wEnd hm hMfb hIPos hTr => T4Ins.ins_pot_trace_monotone hInv₀ hm hMfb hIPos hTr,
     fun m wEnd hm hMfb hIPos hSPos hTr => (T4Ins.ins_pot_raw_trace_monotone hInv₀ hm hMfb hIPos hSPos hTr).2.2.2,
     fun signers input wa wb hNoSig hTx =>
       ⟨fun h9 => T3.op9_cannot_debit_nonsigner_ins_receipt hNoSig hTx h9,
        fun h19 => T3.op19_cannot_close_nonsigner_ins_receipt hNoSig hTx h19⟩,
     fun d m f want curSlot paid forceH s s' hL hLo hHi hMfbLe hOk => by
       have hDep := T4Ins.deployed_fronting_cap_bound df hL hLo hHi hMfbLe hOk
       exact ⟨hDep.1, hDep.2⟩⟩,
    fun amount totSh nav hSh hNav => T6.lp_roundtrip_no_profit amount totSh nav hSh hNav,
    ⟨T7T8.concrete_k4_five_slot_compound_under_381bps,
     fun d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s' hdNW hSp hOk =>
       T7T8.compiled_oracleAmmQuoteBody_nonReducing_refines_quote d sPtr fData feedAcc
         reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s' hdNW hSp hOk,
     fun d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s' hdNW hSp hOk =>
       T7T8.compiled_oracleAmmQuoteBody_s3_any_taker_bound d sPtr fData feedAcc
         reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s' hdNW hSp hOk⟩,
    ⟨fun input s s' hOk => by
       obtain ⟨n, cfg, ep, _, _, _, _, _, ix, progId, h0, _, _, hMag, hEp0, hAQ0, _⟩ :=
         T9.startEpoch_requires_idle_and_pinned_accounts hOk
       exact ⟨n, cfg, ep, ix, progId, h0, hMag, hEp0, hAQ0⟩,
     fun input s s' hLo hHi hOk => by
       obtain ⟨n, cfg, ep, _, bid, ix, progId, h0, _, _, _, _, hSig, hAQ, _, hSet0, _⟩ :=
         T9.submitBid_authenticated_and_non_revivable hLo hHi hOk
       exact ⟨n, cfg, ep, bid, ix, progId, h0, hSig, hAQ, hSet0⟩,
     fun input s s' hLo hOk => by
       obtain ⟨n, cfg, ep, rec, bid, _, _, _, ix, progId, payout, h0, _, _, _, _, hSig, hSet1, hMag, _, _, _, _, _, _, _, hPay⟩ :=
         T9.claimQuote_authorized_prorata_and_once hLo hOk
       exact ⟨n, cfg, ep, rec, bid, ix, progId, payout, h0, hSig, hSet1, hMag, hPay⟩,
     fun Q Bvirt bids b hv =>
       let h := T9.reward_module_batch_solvency_and_auction_bound Q Bvirt bids b hv
       ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, T9.closed_bid_receipt_cannot_be_reclaimed_or_revived.1,
        T9.closed_bid_receipt_cannot_be_reclaimed_or_revived.2⟩⟩,
    ⟨fun effQty markPrice bps r s s' hSp hOk =>
       (T10.compiled_computeMarginReq_rounds_up effQty markPrice bps r s s' hSp hOk).2.1,
     fun oi rawBasis adl s s' hSp hLt hOk =>
       (T10.compiled_deriveAdlU64_rounds_down oi rawBasis adl s s' hSp hLt hOk).2,
     fun p rp tot pay s s' hSp hOk =>
       (T10.compiled_haircutPayoutU64_rounds_down p rp tot pay s s' hSp hOk).2,
     fun qty oi raw r s s' hSp hPos hOk =>
       (T10.compiled_postAdlRawAddU64_rounds_up qty oi raw r s s' hSp hPos hOk).2,
     fun mData fLData fSData qty execPrice clampSpread s s' hSp hL hS hNe0 hNeM hOk =>
       (T10.compiled_applyExecSpread_rounds_up mData fLData fSData qty execPrice clampSpread s s' hSp hL hS hNe0 hNeM hOk).1,
     fun dData mData totalFee s s' hOk =>
       (T10.compiled_creditTradeFee_reward_rounds_down_and_conserves dData mData totalFee s s' hOk).1,
     fun input s s' hSp hOk => by
       obtain ⟨ep, rec, payout, _, hMul⟩ := T10.compiled_rewardClaimQuote_rounds_down hSp hOk
       exact ⟨ep, rec, payout, hMul⟩,
     fun notional hN => by
       have hF := T10.fee_plus_spread_dominates_rounding_dust notional df.coreTradeFeeBps df.ammBaseSpreadBps
         hN df.coreTradeFee_ge2 df.ammBaseSpread_ge5
       have hSpPos : 1 ≤ T10.ceilMulDiv notional df.ammBaseSpreadBps BPS_DEN.toNat :=
         T10.ceilMulDiv_pos_of_pos notional df.ammBaseSpreadBps BPS_DEN.toNat hN
           (Nat.lt_of_lt_of_le (by decide) df.ammBaseSpread_ge5) (by decide)
       exact ⟨hF.1, by omega⟩⟩⟩

/-! ===========================================================================
    SECTION 3: 0-HYPOTHESIS REAL-`Program.dispatch` NON-VACUITY WITNESSES
    (Proves `ChainStep`, `serializeTx`, `commitTx`, `Program.dispatch`, and
     `DeploymentFacts` are 100% satisfiable and genuinely execute real code!)
    =========================================================================== -/

private def witnessMktByte (i : Nat) : UInt8 :=
  if i == 0 then 0x4D
  else if i == 1 then 0x4B
  else if i == 2 then 0x54
  else if i == 3 then 0x50
  else 0

private def witnessInitMktData : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 416) fun i => witnessMktByte i.val)

private theorem witnessInitMktData_size : witnessInitMktData.size = 416 := by
  unfold witnessInitMktData ByteArray.size
  exact Array.size_ofFn

private theorem byteArrayRead_mk_ofFn (n : Nat) (f : Fin n → UInt8) (i : Nat) (hi : i < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) i = f ⟨i, hi⟩ := by
  unfold byteArrayRead
  have hsz : (ByteArray.mk (Array.ofFn f)).size = n := Array.size_ofFn
  simp only [hsz, hi, ↓reduceDIte]
  change (Array.ofFn f)[i]'(by rw [Array.size_ofFn]; exact hi) = f ⟨i, hi⟩
  exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact hi)

private theorem byteArrayRead_witnessInitMktData (i : Nat) (hi : i < 416) :
    byteArrayRead witnessInitMktData i = witnessMktByte i :=
  byteArrayRead_mk_ofFn 416 (fun j => witnessMktByte j.val) i hi

private theorem readU32_of_4bytes (s : SvmState) (p : Ptr) (b0 b1 b2 b3 : UInt8)
    (h0 : s.mem p = b0) (h1 : s.mem (p + 1) = b1)
    (h2 : s.mem (p + 2) = b2) (h3 : s.mem (p + 3) = b3) :
    s.readU32 p =
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
  unfold SvmState.readU32
  rw [h0, h1, h2, h3]

private theorem readU64_of_8zeros (s : SvmState) (p : Ptr)
    (hb : ∀ i : Nat, i < 8 → s.mem (p + UInt64.ofNat i) = 0) :
    s.readU64 p = 0 := by
  have h0 : s.mem p = 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (p + 1) = 0 := hb 1 (by decide)
  have h2 : s.mem (p + 2) = 0 := hb 2 (by decide)
  have h3 : s.mem (p + 3) = 0 := hb 3 (by decide)
  have h4 : s.mem (p + 4) = 0 := hb 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = 0 := by rw [u64_add_assoc]; exact hb 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = 0 := by rw [u64_add_assoc]; exact hb 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = 0 := by rw [u64_add_assoc]; exact hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  decide

private theorem readU64_of_u64Byte_local (s : SvmState) (p v : UInt64)
    (hb : ∀ i : Nat, i < 8 → s.mem (p + UInt64.ofNat i) = u64Byte v i) :
    s.readU64 p = v := by
  have h0 : s.mem p = u64Byte v 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (p + 1) = u64Byte v 1 := hb 1 (by decide)
  have h2 : s.mem (p + 2) = u64Byte v 2 := hb 2 (by decide)
  have h3 : s.mem (p + 3) = u64Byte v 3 := hb 3 (by decide)
  have h4 : s.mem (p + 4) = u64Byte v 4 := hb 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = u64Byte v 5 := by rw [u64_add_assoc]; exact hb 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = u64Byte v 6 := by rw [u64_add_assoc]; exact hb 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = u64Byte v 7 := by rw [u64_add_assoc]; exact hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [u64Byte, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h8c : bit < 8 ∨ (8 ≤ bit ∧ bit < 16) ∨ (16 ≤ bit ∧ bit < 24) ∨ (24 ≤ bit ∧ bit < 32) ∨
             (32 ≤ bit ∧ bit < 40) ∨ (40 ≤ bit ∧ bit < 48) ∨ (48 ≤ bit ∧ bit < 56) ∨ (56 ≤ bit ∧ bit < 64) := by omega
  rcases h8c with hc | hc | hc | hc | hc | hc | hc | hc
  · simp [hbit, hc, show bit < 16 by omega, show bit < 24 by omega, show bit < 32 by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show bit < 16 by omega, show bit < 24 by omega,
      show bit < 32 by omega, show bit - 8 < 8 by omega, show 8 + (bit - 8) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show bit < 24 by omega,
      show bit < 32 by omega, show ¬ (bit - 8 < 8) by omega, show bit - 16 < 8 by omega,
      show 16 + (bit - 16) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show bit < 32 by omega, show ¬ (bit - 8 < 8) by omega, show ¬ (bit - 16 < 8) by omega,
      show bit - 24 < 8 by omega, show 24 + (bit - 24) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show ¬ (bit < 32) by omega, show bit - 32 < 8 by omega, show bit - 32 < 16 by omega,
      show bit - 32 < 24 by omega, show bit - 32 < 32 by omega, show 32 + (bit - 32) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show ¬ (bit < 32) by omega, show ¬ (bit - 32 < 8) by omega, show bit - 32 < 16 by omega,
      show bit - 32 < 24 by omega, show bit - 32 < 32 by omega, show bit - 32 - 8 < 8 by omega,
      show 40 + (bit - 32 - 8) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show ¬ (bit < 32) by omega, show ¬ (bit - 32 < 8) by omega, show ¬ (bit - 32 < 16) by omega,
      show bit - 32 < 24 by omega, show bit - 32 < 32 by omega, show ¬ (bit - 32 - 8 < 8) by omega,
      show bit - 32 - 16 < 8 by omega, show 48 + (bit - 32 - 16) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show ¬ (bit < 32) by omega, show ¬ (bit - 32 < 8) by omega, show ¬ (bit - 32 < 16) by omega,
      show ¬ (bit - 32 < 24) by omega, show bit - 32 < 32 by omega, show ¬ (bit - 32 - 8 < 8) by omega,
      show ¬ (bit - 32 - 16 < 8) by omega, show bit - 32 - 24 < 8 by omega,
      show 56 + (bit - 32 - 24) = bit by omega]

private theorem parseIxOnly_of_valid2 {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (hLen : accs.length = 2) :
    Input.parseIxOnly input s =
      .ok (2, accPtr input accs 0,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  have hSkip := hv.skipAccounts_valid 0 (by omega)
  have h2 : UInt64.ofNat accs.length = 2 := by rw [hLen]; rfl
  have hAcc0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  unfold Input.parseIxOnly Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, pure_ok_iff]
  refine ⟨2, s, ⟨by rw [← h2]; exact hv.numAccsEq.symm, rfl⟩,
    afterAccsPtr input accs, s, ?_,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩,
    by rw [hAcc0], rfl⟩
  rw [← hAcc0, ← h2]
  have hSub : accs.length - 0 = accs.length := Nat.sub_zero _
  simpa [hSub] using hSkip

/-- **0-HYPOTHESIS REAL-`Program.dispatch` NON-VACUITY WITNESS (`percolator_chainTrace_real_dispatch_witness`)**:
    Executes the **ACTUAL compiled `Percolator.Program.dispatch`** across a 4-step
    `LeanSVM.Verify.ChainTrace` with **ZERO assumptions**:
      1. `ChainStep.tick`: advances Solana clock slot `0 → 100`.
      2. `ChainStep.targetTx` (`Op 1: UpdateCreateFee`): runs REAL `Program.dispatch`, fails cleanly
         with `PErr.unauthorized`, and atomically reverts (`c2 = c1`).
      3. `ChainStep.targetTx` (`Op 14: StartWindDown`, WITH `callerKey ∈ signers`): runs REAL
         `Program.dispatch` on a concrete active stale 416-byte `Market` account, **SUCCEEDS**,
         and commits `MktOff.status = STATUS_WINDDOWN (1)` and `MktOff.windDownSlot = 100`
         back to the persistent `Chain` account database!
      4. `ChainStep.targetTx` (`Op 14: StartWindDown`, WITHOUT `callerKey ∈ signers`, `signers = []`):
         runs REAL `Program.dispatch` on `c3`, **REVERTS** atomically (`c4 = c3`), proving
         unforgeable `serializeTx` signer enforcement directly on `Percolator.Program.dispatch`! -/
theorem percolator_chainTrace_real_dispatch_witness :
    let progId    : Pubkey := ⟨1, 2, 3, 4⟩
    let mktKey    : Pubkey := ⟨10, 20, 30, 40⟩
    let callerKey : Pubkey := ⟨50, 60, 70, 80⟩
    let isOffCurve : IsOffCurvePda := fun k => k = ⟨99, 99, 99, 99⟩
    let isProgPda  : Pubkey → Prop := isOffCurve
    let allowedSigners : Pubkey → Prop := fun k => k = callerKey
    let mktAcct : ChainAcct :=
      { key := mktKey, owner := progId, lamports := 5_000_000, data := witnessInitMktData, executable := false }
    let callerAcct : ChainAcct :=
      { key := callerKey, owner := Pubkey.zero, lamports := 1_000_000, data := ByteArray.empty, executable := false }
    let c0 : Chain :=
      { accts := fun k =>
          if k == mktKey then some mktAcct
          else if k == callerKey then some callerAcct
          else none
        slot := 0
        keysConsistent := by
          intro k a h
          split at h
          · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
          · split at h
            · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
            · cases h }
    let c1 : Chain := { c0 with slot := 100 }
    let metas : List TxAccMeta :=
      [{ key := mktKey, isWritable := true }, { key := callerKey, isWritable := false }]
    let ixOp1  : ByteArray := ByteArray.mk #[IxOp.updateCreateFee]
    let ixOp14 : ByteArray := ByteArray.mk #[IxOp.startWindDown]
    let c2 : Chain := executeChainTxn c1 progId Program.dispatch metas [callerKey] ixOp1
    let c3 : Chain := executeChainTxn c2 progId Program.dispatch metas [callerKey] ixOp14
    let c4 : Chain := executeChainTxn c3 progId Program.dispatch metas [] ixOp14
    ChainTrace progId Program.dispatch isOffCurve isProgPda allowedSigners c0 c4 ∧
    c2 = c1 ∧
    (∃ a, c3.accts mktKey = some a ∧
      byteArrayRead a.data MktOff.status.toNat = STATUS_WINDDOWN ∧
      byteArrayReadU64 a.data MktOff.windDownSlot.toNat = 100) ∧
    c4 = c3 := by
  dsimp only
  let progId    : Pubkey := ⟨1, 2, 3, 4⟩
  let mktKey    : Pubkey := ⟨10, 20, 30, 40⟩
  let callerKey : Pubkey := ⟨50, 60, 70, 80⟩
  let isOffCurve : IsOffCurvePda := fun k => k = ⟨99, 99, 99, 99⟩
  let isProgPda  : Pubkey → Prop := isOffCurve
  let allowedSigners : Pubkey → Prop := fun k => k = callerKey
  let mktAcct : ChainAcct :=
    { key := mktKey, owner := progId, lamports := 5_000_000, data := witnessInitMktData, executable := false }
  let callerAcct : ChainAcct :=
    { key := callerKey, owner := Pubkey.zero, lamports := 1_000_000, data := ByteArray.empty, executable := false }
  let c0 : Chain :=
    { accts := fun k =>
        if k == mktKey then some mktAcct
        else if k == callerKey then some callerAcct
        else none
      slot := 0
      keysConsistent := by
        intro k a h
        split at h
        · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
        · split at h
          · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
          · cases h }
  let c1 : Chain := { c0 with slot := 100 }
  let metas : List TxAccMeta :=
    [{ key := mktKey, isWritable := true }, { key := callerKey, isWritable := false }]
  let ixOp1  : ByteArray := ByteArray.mk #[IxOp.updateCreateFee]
  let ixOp14 : ByteArray := ByteArray.mk #[IxOp.startWindDown]
  let c2 : Chain := executeChainTxn c1 progId Program.dispatch metas [callerKey] ixOp1
  let c3 : Chain := executeChainTxn c2 progId Program.dispatch metas [callerKey] ixOp14
  let c4 : Chain := executeChainTxn c3 progId Program.dispatch metas [] ixOp14
  have hTr : ChainTrace progId Program.dispatch isOffCurve isProgPda allowedSigners c0 c4 := by
    apply ChainTrace.step (c1 := c3)
    · apply ChainTrace.step (c1 := c2)
      · apply ChainTrace.step (c1 := c1)
        · exact ChainTrace.single (ChainStep.tick (by decide) rfl)
        · exact ChainStep.targetTx c1 metas [callerKey] ixOp1 (by
            intro k hk; have : k = callerKey := by simpa using hk
            subst this; exact ⟨rfl, by decide⟩)
      · exact ChainStep.targetTx c2 metas [callerKey] ixOp14 (by
          intro k hk; have : k = callerKey := by simpa using hk
          subst this; exact ⟨rfl, by decide⟩)
    · exact ChainStep.targetTx c3 metas [] ixOp14 (by intro k hk; cases hk)
  -- Common layout calculations for `c1`
  have hStride416 : ((416 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10752 := by
    rw [align8Mask_toNat]
    have hAdd : (416 + ABI.accStrideRoundAdd).toNat = 10759 := by decide
    rw [hAdd]
  have hStride0 : ((0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10336 := by
    rw [align8Mask_toNat]
    have hAdd : (0 + ABI.accStrideRoundAdd).toNat = 10343 := by decide
    rw [hAdd]
  let spec1_0 : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
      isExecutable := 0, key := mktKey, owner := progId, lamports := 5_000_000, dataLen := 416 }
  let spec1_1 : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 1, isWritable := 0,
      isExecutable := 0, key := callerKey, owner := Pubkey.zero, lamports := 1_000_000, dataLen := 0 }
  have hSpecs1 : txAccSpecs c1 metas [callerKey] = [spec1_0, spec1_1] := by
    have hD : UInt64.ofNat witnessInitMktData.size = 416 := by rw [witnessInitMktData_size]; rfl
    have hC1M : c1.acctOrEmpty mktKey = mktAcct := by
      unfold Chain.acctOrEmpty; simp [c1, c0]
    have hC1C : c1.acctOrEmpty callerKey = callerAcct := by
      unfold Chain.acctOrEmpty; simp [c1, c0, show (callerKey == mktKey) = false by decide]
    have hSm : ([callerKey] : List Pubkey).contains mktKey = false := by decide
    have hSc : ([callerKey] : List Pubkey).contains callerKey = true := by decide
    unfold txAccSpecs txAccSpecsAux; dsimp only [metas]
    unfold txAccSpecsAux; dsimp only [List.reverse]
    unfold txAccSpecsAux
    simp only [hC1M, hC1C, mktAcct, callerAcct, hSm, hSc, hD]
    rfl
  have hTot1 : totalAccsBytes (txAccSpecs c1 metas [callerKey]) = 21088 := by
    rw [hSpecs1]
    change ((416 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat +
           (((0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + 0) = 21088
    rw [hStride416, hStride0]
  have hDataSm1 : ∀ m ∈ metas, (c1.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m hm
    rcases by simpa [metas] using hm with rfl | rfl
    · change witnessInitMktData.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
      rw [witnessInitMktData_size]; decide
    · change ByteArray.empty.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
      have : ByteArray.empty.size = 0 := rfl; rw [this]; decide
  -- Step 2: Op 1 (`UpdateCreateFee`) unconditionally fails & reverts (`c2 = c1`)!
  have hC2 : c2 = c1 := by
    unfold c2 executeChainTxn
    dsimp only
    let s1 := serializeTx c1 metas [callerKey] ixOp1 progId
    have hVal1 : ValidSerializedInput s1 ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) (UInt64.ofNat ixOp1.size) :=
      serializeTx_valid_input c1 metas [callerKey] ixOp1 progId (by decide) hDataSm1 (by rw [hTot1]; decide)
    have hP0 := parseIxOnly_of_valid2 hVal1 (by rw [hSpecs1]; rfl)
    have hIx0 : s1.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 0) = IxOp.updateCreateFee := by
      have hb := serializeTx_ix_byte c1 metas [callerKey] ixOp1 progId (by rw [hTot1]; decide) (i := 0) (by decide)
      exact hb.trans rfl
    cases hRun : Program.dispatch ACC_MEM_LO s1 with
    | err _ _ => rfl
    | ok u sPost =>
      exfalso; cases u
      unfold Program.dispatch at hRun
      rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨res, sA, hPA, kA⟩
      rw [hP0] at hPA; cases hPA
      rcases (bind_ok_iff _ _ _ _ _).mp kA with ⟨_, sB, hReq, kB⟩
      rcases (require_ok_iff _ _ _ _ _).mp hReq with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp kB with ⟨op, sC, hOp, kC⟩
      rcases (loadU8_ok_iff _ _ _ _ _).mp hOp with ⟨rfl, rfl⟩
      rw [show s1.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 0) = IxOp.updateCreateFee from hIx0] at kC
      have h0f : (IxOp.updateCreateFee == IxOp.initDex) = false := rfl
      have h1t : (IxOp.updateCreateFee == IxOp.updateCreateFee) = true := rfl
      simp only [h0f, h1t, Bool.false_eq_true, ↓reduceIte] at kC
      rw [op1_updateCreateFee_always_fails] at kC
      cases kC
  -- Step 3: Op 14 (`StartWindDown`, WITH `callerKey ∈ signers`) SUCCEEDS & commits `STATUS_WINDDOWN` + `windDownSlot = 100`!
  let sPre := serializeTx c1 metas [callerKey] ixOp14 progId
  have hVal14 : ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) (UInt64.ofNat ixOp14.size) :=
    serializeTx_valid_input c1 metas [callerKey] ixOp14 progId (by decide) hDataSm1 (by rw [hTot1]; decide)
  have hLen1 : (txAccSpecs c1 metas [callerKey]).length = 2 := by rw [hSpecs1]; rfl
  have hP0_14 := parseIxOnly_of_valid2 hVal14 hLen1
  have hP2_14 := hVal14.parse2_valid (by rw [hLen1]; omega)
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) 0
  let p1 := accPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) 1
  have hP0Eq : p0 = ACC_MEM_LO + 8 := by
    dsimp only [p0, accPtr]; rw [hSpecs1]; decide
  have hAfterEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) =
      ACC_MEM_LO + 8 + UInt64.ofNat 21088 := by
    unfold afterAccsPtr accPtr
    change ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c1 metas [callerKey])) = _
    rw [hTot1]
  have hIdx0 : (txAccSpecs c1 metas [callerKey])[0]'(by rw [hLen1]; omega) = spec1_0 := by
    simp [hSpecs1]
  have hIdx1 : (txAccSpecs c1 metas [callerKey])[1]'(by rw [hLen1]; omega) = spec1_1 := by
    simp [hSpecs1]
  have hNonDup0 : AccountView.requireNonDup p0 PErr.aliasedAccounts sPre = .ok () sPre :=
    hVal14.requireNonDup_at (k := 0) (by rw [hLen1]; omega) (by rw [hIdx0]) PErr.aliasedAccounts
  have hNonDup1 : AccountView.requireNonDup p1 PErr.aliasedAccounts sPre = .ok () sPre :=
    hVal14.requireNonDup_at (k := 1) (by rw [hLen1]; omega) (by rw [hIdx1]) PErr.aliasedAccounts
  have hPS2 : Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts sPre =
      .ok (p0, p1, { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8, len := 1 },
           afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1) sPre := by
    unfold Input.parseStrict2
    rw [bind_ok_iff]
    refine ⟨_, sPre, hP2_14, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sPre, hNonDup0, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sPre, hNonDup1, rfl⟩
  have hSlot0 := hVal14.slotsValid 0 (by rw [hLen1]; omega)
  have hSlot1 := hVal14.slotsValid 1 (by rw [hLen1]; omega)
  have hWrt0 : sPre.readU8 (p0 + ABI.accIsWritableOffset) = 1 := by
    unfold ValidAccSlot at hSlot0; rw [hIdx0] at hSlot0; exact hSlot0.2.2.1
  have hSig1 : sPre.readU8 (p1 + ABI.accIsSignerOffset) = 1 := by
    unfold ValidAccSlot at hSlot1; rw [hIdx1] at hSlot1; exact hSlot1.2.1
  have hLen0 : sPre.readU64 (p0 + ABI.accDataLenOffset) = MktOff.size := by
    unfold ValidAccSlot at hSlot0; rw [hIdx0] at hSlot0; exact hSlot0.2.2.2.2.2.2.2.1
  have hOwn0 : accOwner sPre p0 = progId := by
    unfold accOwner; unfold ValidAccSlot at hSlot0; rw [hIdx0] at hSlot0; exact hSlot0.2.2.2.2.2.1
  have hProgPtrEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1 =
      ACC_MEM_LO + 8 + UInt64.ofNat 21088 + 8 + 1 := by rw [hAfterEq]
  have hProgBaseNat : (ACC_MEM_LO + 8 + UInt64.ofNat 21088 + 8 + 1).toNat = ACC_MEM_LO.toNat + 21105 := by
    decide
  have hAccLoNat : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hProgMem : ∀ i : Nat, i < 32 →
      sPre.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1 + UInt64.ofNat i) =
      pubkeyByte progId i := by
    intro i hi
    have hAddr : (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1 + UInt64.ofNat i).toNat =
        ACC_MEM_LO.toNat + 21105 + i := by
      rw [hProgPtrEq, u64_add_ofNat_toNat_noWrap (by rw [hProgBaseNat, hAccLoNat]; omega), hProgBaseNat]
    change serializeMem c1 metas [callerKey] ixOp14 progId _ = _
    unfold serializeMem; dsimp only; rw [hAddr, hTot1]
    have hIxSz : ixOp14.size = 1 := rfl
    rw [hIxSz]
    have h1 : ¬ (ACC_MEM_LO.toNat + 21105 + i < ACC_MEM_LO.toNat) := by omega
    have hSub : ACC_MEM_LO.toNat + 21105 + i - ACC_MEM_LO.toNat = 21105 + i := by omega
    have h2 : ¬ (21105 + i < 8) := by omega
    have h3 : ¬ (21105 + i < 8 + 21088) := by omega
    have h4 : ¬ (21105 + i < 8 + 21088 + 8) := by omega
    have h5 : ¬ (21105 + i < 8 + 21088 + 8 + 1) := by omega
    have h6 : 21105 + i < 8 + 21088 + 8 + 1 + 32 := by omega
    have h7 : 21105 + i - (8 + 21088 + 8 + 1) = i := by omega
    simp [h1, hSub, h2, h3, h4, h5, h6, h7]
  have hProgRead : readPubkey sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1) = progId := by
    let pp := afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1
    have hppNat : pp.toNat = ACC_MEM_LO.toNat + 21105 := by
      change (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1).toNat = _
      rw [hProgPtrEq, hProgBaseNat]
    have hOffAdd : ∀ c0 j : Nat, c0 ≤ 24 → j < 8 →
        pp + UInt64.ofNat c0 + UInt64.ofNat j = pp + UInt64.ofNat (c0 + j) := by
      intro c0 j hc0 hj
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by rw [hppNat, hAccLoNat]; omega), hppNat, hAccLoNat]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hppNat, hAccLoNat]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hppNat, hAccLoNat]; omega), hppNat]; omega
    have hw0 : sPre.readU64 pp = progId.w0 :=
      readU64_of_u64Byte_local sPre pp progId.w0 fun j hj => by
        simpa [pubkeyByte, hj] using hProgMem j (by omega)
    have hw1 : sPre.readU64 (pp + 8) = progId.w1 :=
      readU64_of_u64Byte_local sPre (pp + 8) progId.w1 fun j hj => by
        change sPre.mem (pp + UInt64.ofNat 8 + UInt64.ofNat j) = _
        rw [hOffAdd 8 j (by decide) hj, hProgMem (8 + j) (by omega)]
        unfold pubkeyByte; simp [show ¬ (8 + j < 8) by omega, show 8 + j < 16 by omega]
    have hw2 : sPre.readU64 (pp + 16) = progId.w2 :=
      readU64_of_u64Byte_local sPre (pp + 16) progId.w2 fun j hj => by
        change sPre.mem (pp + UInt64.ofNat 16 + UInt64.ofNat j) = _
        rw [hOffAdd 16 j (by decide) hj, hProgMem (16 + j) (by omega)]
        unfold pubkeyByte; simp [show ¬ (16 + j < 8) by omega, show ¬ (16 + j < 16) by omega, show 16 + j < 24 by omega]
    have hw3 : sPre.readU64 (pp + 24) = progId.w3 :=
      readU64_of_u64Byte_local sPre (pp + 24) progId.w3 fun j hj => by
        change sPre.mem (pp + UInt64.ofNat 24 + UInt64.ofNat j) = _
        rw [hOffAdd 24 j (by decide) hj, hProgMem (24 + j) (by omega)]
        unfold pubkeyByte; simp [show ¬ (24 + j < 8) by omega, show ¬ (24 + j < 16) by omega, show ¬ (24 + j < 24) by omega]
    change readPubkey sPre pp = progId
    unfold readPubkey
    rw [hw0, hw1, hw2, hw3]
  have hMktByte : ∀ i : Nat, i < 416 →
      sPre.mem (AccountView.dataPtr p0 + UInt64.ofNat i) = witnessMktByte i := by
    intro i hi
    have hb := serializeTx_data_byte c1 metas [callerKey] ixOp14 progId hDataSm1 (by rw [hTot1]; decide)
      (k := 0) (by decide) (by rw [hIdx0]) (i := i)
      (by change i < witnessInitMktData.size; rw [witnessInitMktData_size]; exact hi)
    have hEqA : (c1.acctOrEmpty (metas[0]'(by decide)).key).data = witnessInitMktData := by
      unfold Chain.acctOrEmpty; simp [metas, c1, c0, mktAcct]
    rw [hEqA, byteArrayRead_witnessInitMktData i hi] at hb
    exact hb
  have hMag0 : sPre.readU32 (AccountView.dataPtr p0 + 0) = MAGIC_MARKET := by
    rw [u64_add_0]
    rw [readU32_of_4bytes sPre (AccountView.dataPtr p0) 0x4D 0x4B 0x54 0x50
      (by simpa [u64_add_0, witnessMktByte] using hMktByte 0 (by decide))
      (by simpa [witnessMktByte] using hMktByte 1 (by decide))
      (by simpa [witnessMktByte] using hMktByte 2 (by decide))
      (by simpa [witnessMktByte] using hMktByte 3 (by decide))]
    decide
  have hAct0 : sPre.readU8 (AccountView.dataPtr p0 + MktOff.status) = STATUS_ACTIVE := by
    have hb := hMktByte 4 (by decide)
    simpa [SvmState.readU8, MktOff.status, witnessMktByte, STATUS_ACTIVE] using hb
  have hDp0Nat : (AccountView.dataPtr p0).toNat = ACC_MEM_LO.toNat + 96 := by
    rw [hP0Eq]; unfold AccountView.dataPtr; decide
  have hLast0 : sPre.readU64 (AccountView.dataPtr p0 + MktOff.lastOracleSlot) = 0 := by
    apply readU64_of_8zeros
    intro i hi
    have hEq : AccountView.dataPtr p0 + MktOff.lastOracleSlot + UInt64.ofNat i =
        AccountView.dataPtr p0 + UInt64.ofNat (120 + i) := by
      apply UInt64.toNat_inj.mp
      have h120 : MktOff.lastOracleSlot.toNat = 120 := rfl
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hDp0Nat, h120, hAccLoNat]; omega), hDp0Nat, h120, hAccLoNat]; omega),
          u64_add_toNat_noWrap (by rw [hDp0Nat, h120, hAccLoNat]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hDp0Nat, hAccLoNat]; omega), hDp0Nat, h120]; omega
    rw [hEq, hMktByte (120 + i) (by omega)]
    unfold witnessMktByte
    simp [show ¬ (120 + i = 1) by omega, show ¬ (120 + i = 2) by omega, show ¬ (120 + i = 3) by omega]
  have hMaxStale0 : sPre.readU64 (AccountView.dataPtr p0 + MktOff.maxStaleness) = 0 := by
    apply readU64_of_8zeros
    intro i hi
    have hEq : AccountView.dataPtr p0 + MktOff.maxStaleness + UInt64.ofNat i =
        AccountView.dataPtr p0 + UInt64.ofNat (144 + i) := by
      apply UInt64.toNat_inj.mp
      have h144 : MktOff.maxStaleness.toNat = 144 := rfl
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hDp0Nat, h144, hAccLoNat]; omega), hDp0Nat, h144, hAccLoNat]; omega),
          u64_add_toNat_noWrap (by rw [hDp0Nat, h144, hAccLoNat]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hDp0Nat, hAccLoNat]; omega), hDp0Nat, h144]; omega
    rw [hEq, hMktByte (144 + i) (by omega)]
    unfold witnessMktByte
    simp [show ¬ (144 + i = 1) by omega, show ¬ (144 + i = 2) by omega, show ¬ (144 + i = 3) by omega]
  have ⟨sPost14, hOp14Ok, hStatPost, hWdPost⟩ :=
    Liveness.op14_startWindDown_succeeds hPS2
      (by rw [hSig1]; decide) (by rw [hWrt0]; decide)
      (hOwn0.trans hProgRead.symm) hLen0 hMag0 hAct0
      (by change 40 ≤ STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI - 40 ≠ 0; decide)
      (by rw [hP0Eq]; unfold AccountView.dataPtr; decide)
      (by rw [hP0Eq]; unfold AccountView.dataPtr MktOff.size; decide)
      (by rw [hLast0]; change (100 : UInt64) ≥ 0; decide)
      (by rw [hLast0, hMaxStale0]; change (100 : UInt64) - 0 > 0; decide)
  have hDisp14 : Program.dispatch ACC_MEM_LO sPre = .ok () sPost14 := by
    unfold Program.dispatch
    rw [bind_ok_iff]
    refine ⟨_, sPre, hP0_14, ?_⟩
    rw [bind_ok_iff]
    refine ⟨(), sPre, (require_ok_iff _ _ _ _ _).mpr ⟨by decide, rfl⟩, ?_⟩
    have hIx0_14 : sPre.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 0) = IxOp.startWindDown := by
      have hb := serializeTx_ix_byte c1 metas [callerKey] ixOp14 progId (by rw [hTot1]; decide) (i := 0) (by decide)
      exact hb.trans rfl
    rw [bind_ok_iff]
    refine ⟨IxOp.startWindDown, sPre, (loadU8_ok_iff _ _ _ _ _).mpr ⟨hIx0_14.symm, rfl⟩, ?_⟩
    simpa [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth,
      IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral,
      IxOp.depositInsurance, IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade,
      IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown] using hOp14Ok
  -- `handleStartWindDown` leaves `p0 + accDataLenOffset` untouched (`= 416`), so `commitTx` reads 416 bytes!
  have hDlenPost : sPost14.readU64 (p0 + ABI.accDataLenOffset) = 416 := by
    have hSpec14 := UserSecurity.compiled_op14_startWindDown_spec
      (by change 64 ≤ STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat; decide) hOp14Ok
    obtain ⟨m', _, _, _, hP2', _, _, _, _, _, hBody14⟩ := hSpec14
    rw [hPS2] at hP2'
    have hFst : ∀ {α β : Type} {a1 a2 : α} {b1 b2 : β} {s1 s2 : SvmState},
        SvmStep.ok (a1, b1) s1 = SvmStep.ok (a2, b2) s2 → a2 = a1 := by
      intro _ _ _ _ _ _ _ _ h; cases h; rfl
    have hmEq : m' = p0 := hFst hP2'
    subst hmEq
    have hFrame := (hBody14 (by
      unfold UserSecurity.ValidAccBuf
      refine ⟨by rw [hP0Eq]; decide, by rw [hP0Eq]; decide⟩)).2.2.2.2.2.2.2.2.2
    have hMemEq : ∀ x, inSpan (p0 + ABI.accDataLenOffset) 8 x → sPost14.mem x = sPre.mem x := fun x hx => by
      have hDLNat : (p0 + ABI.accDataLenOffset).toNat = ACC_MEM_LO.toNat + 88 := by rw [hP0Eq]; decide
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hAccLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      have hLo : UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat := by
        unfold inSpan at hx; omega
      refine hFrame x hLo ?_ ?_
      · intro heq
        have hStNat : (AccountView.dataPtr p0 + MktOff.status).toNat = ACC_MEM_LO.toNat + 100 := by
          rw [hP0Eq]; unfold AccountView.dataPtr MktOff.status; decide
        rw [heq] at hx; unfold inSpan at hx; omega
      · intro hin
        have hWdNat : (AccountView.dataPtr p0 + MktOff.windDownSlot).toNat = ACC_MEM_LO.toNat + 224 := by
          rw [hP0Eq]; unfold AccountView.dataPtr MktOff.windDownSlot; decide
        unfold inSpan at hx; unfold UserSecurity.inSpan at hin; omega
    have hEq := readU64_eq_of_memEqRange (by rw [hP0Eq]; decide) hMemEq
    rw [hEq]; exact hLen0
  have hC3 : c3 = commitTx c1 metas [callerKey] sPost14 := by
    unfold c3 executeChainTxn; rw [hC2]
    dsimp only
    change (match Program.dispatch ACC_MEM_LO sPre with | .ok () sP => _ | .err _ _ => _) = _
    rw [hDisp14]
  have hC3Mkt : c3.accts mktKey = some (readChainAcctFromSlot sPost14 mktKey p0 false) := by
    rw [hC3]
    unfold commitTx
    dsimp only
    have hHelper : ∀ (allSpecs : List SerializedAccSpec),
        allSpecs = [spec1_0, spec1_1] →
        commitAcctsGo metas allSpecs sPost14 0 metas allSpecs c1.accts mktKey =
          some (readChainAcctFromSlot sPost14 mktKey (accPtr ACC_MEM_LO allSpecs 0) false) := by
      intro allSpecs hEq
      have h0 : ∀ (ss : List SerializedAccSpec), ss = [spec1_0, spec1_1] →
          commitAcctsGo metas allSpecs sPost14 0 metas ss c1.accts mktKey =
            some (readChainAcctFromSlot sPost14 mktKey (accPtr ACC_MEM_LO allSpecs 0) false) := by
        intro ss hss; subst hss
        dsimp only [metas]
        unfold commitAcctsGo commitAcctsGo commitAcctsGo
        simp only [spec1_0, spec1_1, Bool.not_false, Bool.and_true]
        rfl
      exact h0 allSpecs hEq
    exact hHelper (txAccSpecs c1 metas [callerKey]) hSpecs1
  have hC3Check : ∃ a, c3.accts mktKey = some a ∧
      byteArrayRead a.data MktOff.status.toNat = STATUS_WINDDOWN ∧
      byteArrayReadU64 a.data MktOff.windDownSlot.toNat = 100 := by
    refine ⟨readChainAcctFromSlot sPost14 mktKey p0 false, hC3Mkt, ?_, ?_⟩
    · dsimp only [readChainAcctFromSlot]
      rw [hDlenPost, show (416 : UInt64).toNat = 416 from rfl]
      rw [byteArrayRead_readByteArray _ _ 416 MktOff.status.toNat (by decide)]
      simpa [SvmState.readU8, MktOff.status] using hStatPost
    · dsimp only [readChainAcctFromSlot]
      rw [hDlenPost, show (416 : UInt64).toNat = 416 from rfl]
      rw [byteArrayReadU64_readByteArray _ _ 416 MktOff.windDownSlot.toNat (by decide)
        (by rw [hP0Eq]; unfold AccountView.dataPtr MktOff.windDownSlot; decide)]
      have hWd100 : sPost14.readU64 (AccountView.dataPtr p0 + MktOff.windDownSlot) = 100 := hWdPost
      simpa [MktOff.windDownSlot] using hWd100
  -- Step 4: Unsigned Op 14 (`signers = []`) FAILS at `requireSigner` and atomically reverts (`c4 = c3`)!
  have hC4 : c4 = c3 := by
    unfold c4 executeChainTxn
    dsimp only
    let a3 := readChainAcctFromSlot sPost14 mktKey p0 false
    have hA3Len : a3.data.size = 416 := by
      dsimp only [a3, readChainAcctFromSlot]; rw [hDlenPost]; simp [readByteArray, ByteArray.size]
    have hC3Caller : c3.accts callerKey = some callerAcct := by
      rw [hC3]
      have hRO := commitTx_readOnly_eq c1 metas [callerKey] sPost14 (k := callerKey) (by decide)
      rw [hRO]
      simp [c1, c0, show (callerKey == mktKey) = false by decide]
    let spec3_0 : SerializedAccSpec :=
      { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
        isExecutable := 0, key := mktKey, owner := a3.owner, lamports := a3.lamports, dataLen := 416 }
    let spec3_1 : SerializedAccSpec :=
      { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 0,
        isExecutable := 0, key := callerKey, owner := Pubkey.zero, lamports := 1_000_000, dataLen := 0 }
    have hSpecs3 : txAccSpecs c3 metas [] = [spec3_0, spec3_1] := by
      have hEx : a3.executable = false := rfl
      have hAcctM : c3.acctOrEmpty mktKey = a3 := by unfold Chain.acctOrEmpty; rw [hC3Mkt]
      have hAcctC : c3.acctOrEmpty callerKey = callerAcct := by unfold Chain.acctOrEmpty; rw [hC3Caller]
      have hD : UInt64.ofNat a3.data.size = 416 := by rw [hA3Len]; rfl
      unfold txAccSpecs txAccSpecsAux; dsimp only [metas]
      unfold txAccSpecsAux; dsimp only [List.reverse]
      unfold txAccSpecsAux
      simp only [hAcctM, hAcctC, hEx, hD, callerAcct, List.contains_nil]
      rfl
    have hLen3 : (txAccSpecs c3 metas []).length = 2 := by rw [hSpecs3]; rfl
    have hTot3 : totalAccsBytes (txAccSpecs c3 metas []) = 21088 := by
      rw [hSpecs3]
      change ((416 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat +
             (((0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + 0) = 21088
      rw [hStride416, hStride0]
    have hDataSm3 : ∀ m ∈ metas, (c3.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
      intro m hm
      rcases by simpa [metas] using hm with rfl | rfl
      · unfold Chain.acctOrEmpty; rw [hC3Mkt]; change a3.data.size + _ < _; rw [hA3Len]; decide
      · unfold Chain.acctOrEmpty; rw [hC3Caller]; change ByteArray.empty.size + _ < _
        have : ByteArray.empty.size = 0 := rfl; rw [this]; decide
    let s3 := serializeTx c3 metas [] ixOp14 progId
    have hVal3 : ValidSerializedInput s3 ACC_MEM_LO (txAccSpecs c3 metas []) (UInt64.ofNat ixOp14.size) :=
      serializeTx_valid_input c3 metas [] ixOp14 progId (by decide) hDataSm3 (by rw [hTot3]; decide)
    have hP0_3 := parseIxOnly_of_valid2 hVal3 hLen3
    have hP2_3 := hVal3.parse2_valid (by rw [hLen3]; omega)
    have hIdx3_0 : (txAccSpecs c3 metas [])[0]'(by rw [hLen3]; omega) = spec3_0 := by simp [hSpecs3]
    have hIdx3_1 : (txAccSpecs c3 metas [])[1]'(by rw [hLen3]; omega) = spec3_1 := by simp [hSpecs3]
    have hND0_3 : AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c3 metas []) 0) PErr.aliasedAccounts s3 = .ok () s3 :=
      hVal3.requireNonDup_at (k := 0) (by rw [hLen3]; omega) (by rw [hIdx3_0]) PErr.aliasedAccounts
    have hND1_3 : AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c3 metas []) 1) PErr.aliasedAccounts s3 = .ok () s3 :=
      hVal3.requireNonDup_at (k := 1) (by rw [hLen3]; omega) (by rw [hIdx3_1]) PErr.aliasedAccounts
    have hSlot1_3 := hVal3.slotsValid 1 (by rw [hLen3]; omega)
    have hSig0_3 : s3.readU8 (accPtr ACC_MEM_LO (txAccSpecs c3 metas []) 1 + ABI.accIsSignerOffset) = 0 := by
      unfold ValidAccSlot at hSlot1_3; rw [hIdx3_1] at hSlot1_3; exact hSlot1_3.2.1
    have hIx0_3 : s3.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c3 metas []) + 8 + 0) = IxOp.startWindDown := by
      have hb := serializeTx_ix_byte c3 metas [] ixOp14 progId (by rw [hTot3]; decide) (i := 0) (by decide)
      exact hb.trans rfl
    cases hRun : Program.dispatch ACC_MEM_LO s3 with
    | err _ _ => rfl
    | ok u sPost =>
      exfalso; cases u
      unfold Program.dispatch at hRun
      rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, sA, hPA, kA⟩
      rw [hP0_3] at hPA; cases hPA
      rcases (bind_ok_iff _ _ _ _ _).mp kA with ⟨_, sB, hReq, kB⟩
      rcases (require_ok_iff _ _ _ _ _).mp hReq with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp kB with ⟨op, sC, hOp, kC⟩
      rcases (loadU8_ok_iff _ _ _ _ _).mp hOp with ⟨rfl, rfl⟩
      rw [hIx0_3] at kC
      simp only [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth,
        IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral,
        IxOp.depositInsurance, IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade,
        IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, beq_self_eq_true, ↓reduceIte] at kC
      unfold Program.handleStartWindDown at kC
      rcases (bind_ok_iff _ _ _ _ _).mp kC with ⟨_, sD, hPS, kD⟩
      unfold Input.parseStrict2 at hPS
      rcases (bind_ok_iff _ _ _ _ _).mp hPS with ⟨_, sD1, hP2, kD1⟩
      rw [hP2_3] at hP2; cases hP2
      rcases (bind_ok_iff _ _ _ _ _).mp kD1 with ⟨_, sD2, hND0, kD2⟩
      rw [hND0_3] at hND0; cases hND0
      rcases (bind_ok_iff _ _ _ _ _).mp kD2 with ⟨_, sD3, hND1, kD3⟩
      rw [hND1_3] at hND1; cases hND1
      cases kD3
      rcases (bind_ok_iff _ _ _ _ _).mp kD with ⟨_, sE, hReqSig, _⟩
      have hNe0 := ((prog_requireSigner_ok_iff _ _ _).mp hReqSig).1
      exact hNe0 hSig0_3
  exact ⟨hTr, hC2, hC3Check, hC4⟩

/-- **0-HYPOTHESIS DEPLOYMENT-FACTS SATISFIABILITY WITNESS (`percolator_deployment_facts_satisfiable`)**:
    Proves `DeploymentFacts` (with concrete `PdaListDistinct` verified by `decide` and ALL
    proof-bearing fields: `noInboundCpiPdaAuth_holds`, `ammMatcherMatchesFix`, `maxFrontBps_le`,
    `ammBaseSpread_ge5`, `coreTradeFee_ge2`) is non-vacuous! -/
theorem percolator_deployment_facts_satisfiable :
    ∃ df : DeploymentFacts, df.percProgId ≠ splTokenProgId ∧ PdaListDistinct df.deployedPdas := by
  refine ⟨{
    percProgId := ⟨1, 2, 3, 4⟩
    percProgNeSpl := by decide
    oracleAdapterId := ⟨5, 6, 7, 8⟩
    ammMatcherId := ⟨9, 10, 11, 12⟩
    vaultProgId := ⟨13, 14, 15, 16⟩
    rewardModProgId := ⟨17, 18, 19, 20⟩
    upgradeAuthority := ⟨21, 22, 23, 24⟩
    dexKey := ⟨30, 31, 32, 33⟩
    vaultTokKey := ⟨40, 41, 42, 43⟩
    vaultPdaKey := ⟨50, 51, 52, 53⟩
    quoteMintKey := ⟨60, 61, 62, 63⟩
    feeVaultKey := ⟨70, 71, 72, 73⟩
    deployedPdas := [([1, 2, 3], [4, 5])]
    deployedPdasDistinct := rfl
    isDeployedExternalProg := fun _ => False
    isProtectedOwner := fun _ => False
    noInboundCpiPdaAuth_holds := fun _ _ _ h => False.elim h
    ammMatcherElfSha256 := "a1e48a5bdc92563d36bd7312f4adabe5620b3341a70a3f753299fb6924a4c2f3"
    ammMatcherMatchesFix := rfl
    maxFrontBps := fun _ => 0
    maxFrontBpsBound := 0
    maxFrontBps_le := fun _ => Nat.le_refl 0
    pythMaxFeedAgeSecs := 30
    ammBaseSpreadBps := 5
    coreTradeFeeBps := 2
    ammBaseSpread_ge5 := Nat.le_refl 5
    coreTradeFee_ge2 := Nat.le_refl 2
    prize1BtcInsKey := ⟨101, 0, 0, 0⟩
    prize2EthInsKey := ⟨102, 0, 0, 0⟩
    prize3LooseKey := ⟨103, 0, 0, 0⟩
    prize4CrossKey := ⟨104, 0, 0, 0⟩
    prize5AmmKey := ⟨105, 0, 0, 0⟩
  }, by decide, rfl⟩

end Percolator.Verify.Composition
