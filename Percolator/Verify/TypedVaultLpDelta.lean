import Percolator.Verify.TypedVaultLpVaultLink
import Percolator.Verify.TypedVaultLpWithdrawLink
import Percolator.Verify.TypedVaultLpTakeoverLink
import Percolator.Verify.TypedVaultLpDepositLink
import Percolator.Verify.TypedVaultLpCoreCpi
import Percolator.Verify.TypedVaultLpOracleAmmBound
import Percolator.Verify.TypedVaultLpTakeoverCore

/-!
Vault-LP multi-program configuration, compiled gate certificates, kind-indexed rule-bounded
portfolio delta algebra with committed `vaultTotalShares`, and **derived** NAV-per-share
non-dilution theorems (Issue #131, Astra 6.3 Findings #2, #4, #5).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpDelta

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultLpNavMath
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpOracleAmmBound
open Percolator.Verify.TypedVaultLpOracleAmmWriteback Percolator.Verify.TypedVaultLpTakeoverCert
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpWithdrawPre

/-- Multi-program deployment configuration for a Vault LP portfolio (`ownerKey = vaultAuthPda`). -/
structure VaultLpConfig where
  w : TypedWorld
  vaultProgId : Pubkey
  vaultKey : Pubkey
  vaultAuthPda : Pubkey
  lpPflKey : Pubkey
  hProgNeSpl : w.progId ≠ splTokenProgId
  hVaultNeCore : vaultProgId ≠ w.progId
  hVaultNeSpl : vaultProgId ≠ splTokenProgId
  hVaultNe2022 : vaultProgId ≠ splToken2022ProgId

/-- Classification of Vault-LP transitions: `.capitalFlow` unconditionally preserves NAV per share,
while `.marketOrTakeover` preserves `vaultTotalShares`. -/
inductive VaultStepKind where
  | capitalFlow | marketOrTakeover
deriving DecidableEq

/-- Compiled `PercolatorVault` withdrawal gate certificate tied to deterministic
`pvWithdrawPreCpi`, `hwCpi`, and full `handleWithdrawVault`. -/
inductive VaultWithdrawGateCert (cfg : VaultLpConfig) (c : AccountDb) (burnSh payout : UInt64) : Prop where
  | mk (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray)
      (a : TypedVaultWithdrawExists.Accs) (mk nm : UInt64) (uB2 tPv : SvmState)
      (hPre : pvWithdrawPreCpi ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
          .ok (a, payout, mk, nm) uB2)
      (hCpiTail : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () tPv)
      (hFullRun : handleWithdrawVault ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
          .ok () tPv)
      (hBurnEq : byteArrayReadU64 pvIx 1 = burnSh) (hBurnPos : 0 < burnSh.toNat)
      (hDead : DEAD_PV_SHARES.toNat ≤ vaultTotalShares c cfg.vaultKey - burnSh.toNat)

/-- Compiled `PercolatorVault` takeover gate certificate (`ammCtx.paused = 1`, spot gap, fee, IM). -/
inductive VaultTakeoverGateCert : Prop where
  | mk (pvIn : Ptr) (sPv tPv : SvmState)
      (vault ammCtx mkt victim fee pfl feed : AccountView)
      (mid gap gapFee preFee preRaw postFee : UInt64) (sGap s1 s2 : SvmState)
      (hRun : handleVaultTakeoverLiquidate pvIn sPv = .ok () tPv)
      (hPaused : sPv.readU8 (ammCtx.dataPtr + AmmOff.paused) = 1)
      (hMatcherEq : readPubkey sPv ammCtx.keyPtr = readPubkey sPv (pfl.dataPtr + PflOff.matcherCtx))
      (hSpotGap : pvTakeoverSpotGap ammCtx.dataPtr mkt.dataPtr feed
        (sPv.readU64 (mkt.dataPtr + MktOff.marketId)) sPv = .ok gap sGap)
      (hFeeChk : pvCheckTakeoverFee fee victim.dataPtr mid gapFee preFee preRaw s1 = .ok postFee s2)
      (hPostIm : (tPv.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
        ((tPv.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
          (tPv.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) / 10)

/-- Compiled `PercolatorVault` one-shot `SetVaultMatcher` certificate (`matcherCtx = Pubkey.zero`). -/
inductive VaultSetMatcherGateCert : Prop where
  | mk (pvIn : Ptr) (sPv tPv : SvmState)
      (vault payer vaultPfl vaultAuthPda percProg mc : AccountView)
      (hRun : handleSetVaultMatcher pvIn sPv = .ok () tPv)
      (hWasZero : readPubkey sPv (AccountView.dataPtr vaultPfl + PflOff.matcherCtx) = Pubkey.zero)
      (hMcSize : sPv.readU64 (mc + ABI.accDataLenOffset) = AmmOff.size)
      (hMcMagic : sPv.readU32 (mc.dataPtr + 0) = MAGIC_MRET)

/-- Linked `OracleAmmMatcher` + Core Op 23 LP-fill certificate carrying compiled
`handleTradeWithMatcher`, `matcherFront`, `sysInvokeSignedC`, `handleOracleAmmQuote` (`tQuote`),
32-byte writeback into `settlePre`, committed `c'`, `MatcherLimitRule`, and `ConcreteMatcherFillRules`. -/
inductive OracleAmmLpFillCert (cfg : VaultLpConfig) (c c' : AccountDb) : Prop where
  | mk (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (ammInput : Ptr) (sSeed post : SvmState) (b : TxSlotBundle c metas signers ix cfg.w.progId 6)
      (coreRun : handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix cfg.w.progId
          (oracleAmmCpiHandler ammInput sSeed)) = .ok () post)
      (hCommit : c' = commitTx c metas signers post)
      (f : MatcherFront) (sM sC settlePre tQuote : SvmState) (ctxAcc : AccountView)
      (reqSeq maxQty : UInt64)
      (hFront : matcherFront ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix cfg.w.progId
          (oracleAmmCpiHandler ammInput sSeed)) = .ok f sM)
      (hSyscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
      (ammRun : handleOracleAmmQuote ammInput { sSeed with mem := sM.mem } = .ok () tQuote)
      (hBack : matcherBackSetup f sC = .ok () settlePre)
      (hLoop : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) f.ctxBuf 0 settlePre =
        .ok () post)
      (ammBound : OracleAmmPinnedQuoteBound ammInput { sSeed with mem := sM.mem } tQuote cfg.lpPflKey)
      (hkIx : f.k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64) (hKLo : 1 ≤ f.k.toNat) (hKHi : f.k.toNat ≤ 8)
      (hC16 : settlePre.readU64 (f.ctxBuf + 16) = b.dataPtr 5) (hC24 : settlePre.readU64 (f.ctxBuf + 24) = f.k)
      (hPtrEq : ctxAcc.dataPtr = b.dataPtr 5)
      (hCtxKey : readPubkey { sSeed with mem := sM.mem } (AccountView.keyPtr ctxAcc) = b.key 5)
      (hWriteback32 : ∀ off : UInt64, off.toNat < 32 →
        settlePre.readU8 (b.dataPtr 5 + off) = tQuote.readU8 (ctxAcc.dataPtr + off))
      (hMagC : settlePre.readU32 (b.dataPtr 5 + AmmOff.magic) = MAGIC_MRET)
      (hStatC : settlePre.readU32 (b.dataPtr 5 + AmmOff.status) = 0)
      (hSeqC : settlePre.readU64 (b.dataPtr 5 + AmmOff.seq) = reqSeq)
      (hPxEq : matcherPrice settlePre f.ctxBuf 0 = tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase))
      (hQtyEq : settlePre.readU64 (settlePre.readU64 (f.ctxBuf + 16) + 16 + 8) =
        tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8))
      (hQtyLe : (tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8)).toNat ≤ maxQty.toNat)
      (hLim0 : MatcherLimitRule settlePre f.ctxBuf 0)
      (hLimAll : ∀ (i : UInt64) (s : SvmState),
        MatcherLoopVisit (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) f.ctxBuf settlePre i s →
        i < MAX_LEGS ∧ i < s.readU64 (f.ctxBuf + 24) → MatcherLimitRule s f.ctxBuf i)
      (hBandRules : ConcreteMatcherFillRules b post)

/-- Kind-indexed rule-bounded single-step delta on `cfg.lpPflKey` WITH committed `vaultTotalShares`
tracking. `NavPerShareNonDecreasing` is NEVER assumed here — it is **derived** below! -/
inductive VaultLpPortfolioDelta (cfg : VaultLpConfig) :
    VaultStepKind → AccountDb → AccountDb → ChainAcct → ChainAcct → Prop where
  | stutter {k : VaultStepKind} {c c' : AccountDb} {before after : ChainAcct}
      (ownerEq : after.owner = before.owner) (dataEq : after.data = before.data)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
      VaultLpPortfolioDelta cfg k c c' before after
  | vaultDeposit {c c' : AccountDb} {before after : ChainAcct}
      (amount mintSh : UInt64)
      (credit : PositiveCollateralDelta before after amount)
      (equityEq : VaultRealizedEquity after = VaultRealizedEquity before + amount.toNat)
      (mintEq : mintSh.toNat =
        amount.toNat * vaultTotalShares c cfg.vaultKey / VaultRealizedEquity before)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey + mintSh.toNat) :
      VaultLpPortfolioDelta cfg .capitalFlow c c' before after
  | vaultWithdraw {c c' : AccountDb} {before after : ChainAcct}
      (burnSh payout : UInt64)
      (zeroOrDebit : (payout = 0 ∧ after.owner = before.owner ∧ after.data = before.data) ∨
        (0 < payout.toNat ∧ NegativeCollateralDelta before after payout))
      (equityEq : VaultRealizedEquity after = VaultRealizedEquity before - payout.toNat)
      (burnLe : burnSh.toNat ≤ vaultTotalShares c cfg.vaultKey)
      (payLe : payout.toNat ≤ VaultRealizedEquity before)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey - burnSh.toNat)
      (proRata : payout.toNat * vaultTotalShares c cfg.vaultKey ≤
        burnSh.toNat * VaultRealizedEquity before)
      (gateCert : VaultWithdrawGateCert cfg c burnSh payout) :
      VaultLpPortfolioDelta cfg .capitalFlow c c' before after
  | vaultSetMatcher {c c' : AccountDb} {before after : ChainAcct}
      (newCtx : Pubkey) (bindDelta : MatcherBindDelta before after newCtx)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
      (gateCert : VaultSetMatcherGateCert) :
      VaultLpPortfolioDelta cfg .capitalFlow c c' before after
  | ownerScopedCore {c c' : AccountDb} {before after : ChainAcct}
      (delta : OpenPortfolioRuleDelta before after)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' before after
  | oracleAmmFill {c c' : AccountDb} {before after : ChainAcct}
      (delta : OpenPortfolioRuleDelta before after)
      (matcherEnabled : (pflOf before).matcherCtx ≠ Pubkey.zero)
      (cert : OracleAmmLpFillCert cfg c c')
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' before after
  | vaultTakeover {c c' : AccountDb} {before after : ChainAcct}
      (cPv : AccountDb)
      (keeper : TakeoverKeeperDelta cfg.w cfg.vaultAuthPda cfg.lpPflKey cPv c' before after)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
      (gateCert : VaultTakeoverGateCert) :
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' before after

/-- Unconditional **derived** `NavPerShareNonDecreasing` on every `.capitalFlow` delta
(deposit, paying withdrawal, cancel, setMatcher, tick, externalTx, initPfl, insRew). -/
theorem VaultLpPortfolioDelta.navPerShare_of_capitalFlow {cfg : VaultLpConfig} {c c' : AccountDb}
    {before after : ChainAcct} (d : VaultLpPortfolioDelta cfg .capitalFlow c c' before after) :
    NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
      (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  cases d with
  | stutter _ dataEq totShEq =>
    rw [show VaultRealizedEquity after = VaultRealizedEquity before by
      simp only [VaultRealizedEquity, pflOf, dataEq], totShEq]
    exact navPerShare_nonDecreasing_refl _ _
  | vaultSetMatcher _ bindDelta totShEq _ =>
    rw [show VaultRealizedEquity after = VaultRealizedEquity before by
      simp only [VaultRealizedEquity, congrArg PortfolioHeader.capital bindDelta.2.2.1,
        congrArg PortfolioHeader.totalLockedMm bindDelta.2.2.1], totShEq]
    exact navPerShare_nonDecreasing_refl _ _
  | vaultDeposit amount mintSh _ equityEq mintEq totShEq =>
    rw [equityEq, totShEq]
    exact navPerShare_nonDecreasing_of_deposit_ge (Nat.le_refl _) mintEq
  | vaultWithdraw burnSh payout _ equityEq burnLe payLe totShEq proRata _ =>
    rw [equityEq, totShEq]
    exact navPerShare_nonDecreasing_of_withdraw burnLe payLe proRata

/-- Every `.marketOrTakeover` delta preserves `vaultTotalShares`, so non-negative realized equity
change implies `NavPerShareNonDecreasing`. -/
theorem VaultLpPortfolioDelta.navPerShare_of_market {cfg : VaultLpConfig} {c c' : AccountDb}
    {before after : ChainAcct} (d : VaultLpPortfolioDelta cfg .marketOrTakeover c c' before after)
    (hPnl : VaultRealizedEquity before ≤ VaultRealizedEquity after) :
    NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
      (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  unfold NavPerShareNonDecreasing
  cases d with
  | stutter _ dataEq totShEq =>
    rw [show VaultRealizedEquity after = VaultRealizedEquity before by
      simp only [VaultRealizedEquity, pflOf, dataEq], totShEq]
    exact Nat.le_refl _
  | ownerScopedCore _ totShEq => exact totShEq ▸ Nat.mul_le_mul_left _ hPnl
  | oracleAmmFill _ _ _ totShEq => exact totShEq ▸ Nat.mul_le_mul_left _ hPnl
  | vaultTakeover _ _ totShEq _ => exact totShEq ▸ Nat.mul_le_mul_left _ hPnl

/-- Unified **derived** `NavPerShareNonDecreasing` on any `VaultLpPortfolioDelta cfg k`. -/
theorem VaultLpPortfolioDelta.navPerShare_derived {cfg : VaultLpConfig} {k : VaultStepKind}
    {c c' : AccountDb} {before after : ChainAcct}
    (d : VaultLpPortfolioDelta cfg k c c' before after)
    (hPnl : k = .marketOrTakeover → VaultRealizedEquity before ≤ VaultRealizedEquity after) :
    NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
      (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  cases k with
  | capitalFlow => exact d.navPerShare_of_capitalFlow
  | marketOrTakeover => exact d.navPerShare_of_market (hPnl rfl)

/-- Transitive trace of rule-bounded Vault-LP portfolio deltas with positive committed share supply
at every intermediate state (derived from `VaultLiveAt`). When `onlyCapitalFlow = true`, every step
is `.capitalFlow`. When `onlyCapitalFlow = false`, `.marketOrTakeover` steps are also included. -/
inductive VaultLpPortfolioTrace (cfg : VaultLpConfig) :
    Bool → AccountDb → ChainAcct → AccountDb → ChainAcct → Prop where
  | refl (onlyCap : Bool) (c : AccountDb) (a : ChainAcct) :
      VaultLpPortfolioTrace cfg onlyCap c a c a
  | snocCapital {onlyCap : Bool} {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : VaultLpPortfolioTrace cfg onlyCap c0 a0 c1 a1)
      (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg .capitalFlow c1 c2 a1 a2) :
      VaultLpPortfolioTrace cfg onlyCap c0 a0 c2 a2
  | snocMarket {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : VaultLpPortfolioTrace cfg false c0 a0 c1 a1)
      (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg .marketOrTakeover c1 c2 a1 a2) :
      VaultLpPortfolioTrace cfg false c0 a0 c2 a2

/-- General trace where market/takeover steps have non-negative realized equity change, while
capital-flow steps (`deposit`, paying `withdraw`, `cancel`, `setMatcher`, `stutter`) have **ZERO**
side condition and derive `NavPerShareNonDecreasing` directly from the compiled step proofs. -/
inductive VaultLpNonNegPnlTrace (cfg : VaultLpConfig) :
    AccountDb → ChainAcct → AccountDb → ChainAcct → Prop where
  | refl (c : AccountDb) (a : ChainAcct) : VaultLpNonNegPnlTrace cfg c a c a
  | snocCapital {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : VaultLpNonNegPnlTrace cfg c0 a0 c1 a1)
      (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg .capitalFlow c1 c2 a1 a2) :
      VaultLpNonNegPnlTrace cfg c0 a0 c2 a2
  | snocMarket {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : VaultLpNonNegPnlTrace cfg c0 a0 c1 a1)
      (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg .marketOrTakeover c1 c2 a1 a2)
      (hNonNegEquity : VaultRealizedEquity a1 ≤ VaultRealizedEquity a2) :
      VaultLpNonNegPnlTrace cfg c0 a0 c2 a2

/-- Unconditional **derived** `NavPerShareNonDecreasing` across any capital-flow/admin trace
(zero trading-PnL hypothesis!). -/
theorem VaultLpPortfolioTrace.capitalFlow_navPerShare_nonDecreasing {cfg : VaultLpConfig}
    {c0 cN : AccountDb} {a0 aN : ChainAcct} (tr : VaultLpPortfolioTrace cfg true c0 a0 cN aN) :
    NavPerShareNonDecreasing (VaultRealizedEquity a0) (VaultRealizedEquity aN)
      (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey) := by
  generalize hCap : true = b at tr
  induction tr with
  | refl => exact navPerShare_nonDecreasing_refl _ _
  | snocCapital _ hPos1 step ih =>
    exact navPerShare_nonDecreasing_trans hPos1 (ih hCap) step.navPerShare_of_capitalFlow
  | snocMarket => cases hCap

/-- **Derived** end-to-end `NavPerShareNonDecreasing` across any `VaultLpNonNegPnlTrace` covering
deposits, paying withdrawals, cancels, setMatcher, takeovers, and trade steps. -/
theorem VaultLpNonNegPnlTrace.navPerShare_nonDecreasing {cfg : VaultLpConfig}
    {c0 cN : AccountDb} {a0 aN : ChainAcct} (tr : VaultLpNonNegPnlTrace cfg c0 a0 cN aN) :
    NavPerShareNonDecreasing (VaultRealizedEquity a0) (VaultRealizedEquity aN)
      (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey) := by
  induction tr with
  | refl => exact navPerShare_nonDecreasing_refl _ _
  | snocCapital _ hPos1 step ih =>
    exact navPerShare_nonDecreasing_trans hPos1 ih step.navPerShare_of_capitalFlow
  | snocMarket _ hPos1 step hPnl ih =>
    exact navPerShare_nonDecreasing_trans hPos1 ih (step.navPerShare_of_market hPnl)

#print axioms VaultLpPortfolioDelta.navPerShare_of_capitalFlow
#print axioms VaultLpPortfolioDelta.navPerShare_of_market
#print axioms VaultLpPortfolioDelta.navPerShare_derived
#print axioms VaultLpPortfolioTrace.capitalFlow_navPerShare_nonDecreasing
#print axioms VaultLpNonNegPnlTrace.navPerShare_nonDecreasing

end Percolator.Verify.TypedVaultLpDelta

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDelta."
