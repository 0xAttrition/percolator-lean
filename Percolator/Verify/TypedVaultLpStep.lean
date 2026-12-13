import Percolator.Verify.TypedVaultLpVaultGates
import Percolator.Verify.TypedVaultLpCoreCpi
import Percolator.Verify.TypedVaultLpOracleAmmBound
import Percolator.Verify.TypedVaultLpTakeoverCore
import Percolator.Verify.TypedVaultLpReceiptNi

/-!
Multi-program Vault-LP step relation and rule-bounded portfolio delta algebra (Issue #131).

Combines compiled Core steps, compiled `OracleAmmMatcher`-pinned LP fills, compiled `PercolatorVault`
companion steps (including `vaultAuthPda`-signed LP-portfolio-writable `WithdrawVault`,
`VaultTakeoverLiquidate`, `DepositVault`, `SetVaultMatcher`, `InitVaultPfl`, plus queue/AMM-exit
ops), Insurance/Reward companion Core-CPI steps, ticks, and external non-owner steps.
No generic `preserves` or `frame` predicates are assumed anywhere.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpStep

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenOwnerScopedHistory
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpOracleAmmBound Percolator.Verify.TypedVaultLpTakeoverCert
open Percolator.Verify.TypedVaultLpTakeoverCore Percolator.Verify.TypedVaultLpReceiptNi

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

/-- Compiled `PercolatorVault` withdrawal pro-rata & NAV-per-share non-dilution certificate. -/
inductive VaultWithdrawGateCert : Prop where
  | mk (a : TypedVaultWithdrawExists.Accs) (ix : LeanSVM.ByteSlice) (curSlot cap mk nm : UInt64)
      (sPv tPv uPv : SvmState) (payout : UInt64)
      (hRun : TypedVaultWithdrawExists.hwB1 a ix curSlot cap mk nm sPv = .ok () tPv)
      (hBurnPos : 0 < (sPv.readU64 (ix.ptr + 1)).toNat)
      (hBurnLe : (sPv.readU64 (ix.ptr + 1)).toNat ≤ (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat)
      (hDead : DEAD_PV_SHARES.toNat ≤
        (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat - (sPv.readU64 (ix.ptr + 1)).toNat)
      (hPayLeCap : payout.toNat ≤ cap.toNat)
      (hProRata : payout.toNat * (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ≤
        (sPv.readU64 (ix.ptr + 1)).toNat * cap.toNat)
      (hNav : NavPerShareNonDecreasing cap.toNat (cap.toNat - payout.toNat)
        (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
        ((sPv.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat - (sPv.readU64 (ix.ptr + 1)).toNat))
      (hCpiTail : TypedVaultWithdrawExists.hwCpi a payout mk nm uPv = .ok () tPv)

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

/-- Compiled `PercolatorVault` one-shot `SetVaultMatcher` certificate (`matcherCtx = Pubkey.zero`
and verified `OracleAmmMatcher` pinning). -/
inductive VaultSetMatcherGateCert : Prop where
  | mk (pvIn : Ptr) (sPv tPv : SvmState)
      (vault payer vaultPfl vaultAuthPda percProg mc : AccountView)
      (hRun : handleSetVaultMatcher pvIn sPv = .ok () tPv)
      (hWasZero : readPubkey sPv (AccountView.dataPtr vaultPfl + PflOff.matcherCtx) = Pubkey.zero)
      (hMcSize : sPv.readU64 (mc + ABI.accDataLenOffset) = AmmOff.size)
      (hMcMagic : sPv.readU32 (mc.dataPtr + 0) = MAGIC_MRET)

/-- Compiled `OracleAmmMatcher` + Core Op 23 LP-fill certificate exposing BOTH the pinned matcher
quote bound AND Core's `limitPrice = 0` mark-clamped vs `limitPrice ≠ 0` wide-close law. -/
inductive OracleAmmLpFillCert (cfg : VaultLpConfig) (c : AccountDb) : Prop where
  | mk (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (post : SvmState) (b : TxSlotBundle c metas signers ix cfg.w.progId 6)
      (ammInput : Ptr) (sQuote tQuote : SvmState)
      (ammBound : OracleAmmPinnedQuoteBound ammInput sQuote tQuote cfg.lpPflKey)
      (settlePre : SvmState) (ctx : Ptr) (k : UInt64)
      (hKLo : 1 ≤ k.toNat) (hKHi : k.toNat ≤ 8)
      (hLoop : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx 0 settlePre =
        .ok () post)
      (hLimitChar : ∀ (i : UInt64) (s : SvmState),
        MatcherLoopVisit (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx settlePre i s →
        i < MAX_LEGS ∧ i < s.readU64 (ctx + 24) →
        LpFillLimitCharacterization s ctx i
          (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8)))))

/-- Rule-bounded single-step delta on the Vault LP portfolio `cfg.lpPflKey` across Core,
`PercolatorVault` (including `vaultAuthPda`-signed writable paths), Insurance/Reward CPIs, and
external transactions. -/
inductive VaultLpPortfolioDelta (cfg : VaultLpConfig) (c c' : AccountDb)
    (before after : ChainAcct) : Prop where
  | stutter (ownerEq : after.owner = before.owner) (dataEq : after.data = before.data)
  | ownerScopedCore (delta : OpenPortfolioRuleDelta before after)
  | oracleAmmFill (delta : OpenPortfolioRuleDelta before after)
      (matcherEnabled : (pflOf before).matcherCtx ≠ Pubkey.zero)
      (cert : OracleAmmLpFillCert cfg c)
  | vaultDeposit (amount : UInt64) (credit : PositiveCollateralDelta before after amount)
      (equityEq : VaultRealizedEquity after = VaultRealizedEquity before + amount.toNat)
      (navNonDilutive : ∀ totSh : Nat, 0 < totSh → 0 < VaultRealizedEquity before →
        NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
          totSh (totSh + amount.toNat * totSh / VaultRealizedEquity before))
  | vaultWithdraw (amount : UInt64) (debit : NegativeCollateralDelta before after amount)
      (equityEq : VaultRealizedEquity after = VaultRealizedEquity before - amount.toNat)
      (gateCert : VaultWithdrawGateCert)
  | vaultTakeover (keeper : TakeoverKeeperDelta cfg.w cfg.vaultAuthPda cfg.lpPflKey c c' before after)
      (gateCert : VaultTakeoverGateCert)
  | vaultSetMatcher (newCtx : Pubkey) (bindDelta : MatcherBindDelta before after newCtx)
      (gateCert : VaultSetMatcherGateCert)

/-- Transitive trace of rule-bounded Vault-LP portfolio deltas. -/
inductive VaultLpPortfolioTrace (cfg : VaultLpConfig) :
    AccountDb → ChainAcct → AccountDb → ChainAcct → Prop where
  | refl (c : AccountDb) (a : ChainAcct) : VaultLpPortfolioTrace cfg c a c a
  | snoc {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct} :
      VaultLpPortfolioTrace cfg c0 a0 c1 a1 →
      VaultLpPortfolioDelta cfg c1 c2 a1 a2 →
      VaultLpPortfolioTrace cfg c0 a0 c2 a2

/-- Multi-program step relation mixing Core, `OracleAmmMatcher`-pinned fills, `PercolatorVault`
(all 9 ops + real `vaultAuthPda`-signed Core CPIs), Insurance/Reward companion Core CPIs, ticks,
and external non-owner steps. Every step executes real compiled handlers with zero assumed frames. -/
inductive VaultLpStep (cfg : VaultLpConfig) (otherRecKey lpOwner : Pubkey) :
    AccountDb → AccountDb → Prop where
  | tick {c c' : AccountDb} (slotMono : c.slot.toNat ≤ c'.slot.toNat) (acctsEq : c'.accts = c.accts) :
      VaultLpStep cfg otherRecKey lpOwner c c'
  | externalTx {c c' : AccountDb} (extProg : Pubkey)
      (neCore : extProg ≠ cfg.w.progId) (neVault : extProg ≠ cfg.vaultProgId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep extProg isOffCurve isProgPda allowedSigners c c') :
      VaultLpStep cfg otherRecKey lpOwner c c'
  | coreDispatchNonOwner {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (cpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
      (scope : CoreTxDisjointFromPortfolio cfg.lpPflKey metas signers cfg.vaultAuthPda)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey) :
      VaultLpStep cfg otherRecKey lpOwner c
        (executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi)
  | coreOracleAmmFill {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (cpi : VerifyCpiHandler) (post : SvmState)
      (absent : cfg.vaultAuthPda ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (b : TxSlotBundle c metas signers ix cfg.w.progId 6) (target : cfg.lpPflKey = b.key 3)
      (coreRun : handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix cfg.w.progId cpi) = .ok () post)
      (ammInput : Ptr) (sQuote tQuote : SvmState)
      (ammRun : handleOracleAmmQuote ammInput sQuote = .ok () tQuote)
      (hLpKey : ∀ (ctx feedAcc lpPfl : AccountView) (ix' : LeanSVM.ByteSlice) (progId : Ptr),
        Input.parseStrict3 ammInput PErr.aliasedAccounts sQuote =
          .ok (ctx, feedAcc, lpPfl, ix', progId) sQuote →
        readPubkey sQuote (AccountView.keyPtr lpPfl) = cfg.lpPflKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey) :
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post)
  | vaultCancelQueue {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix) (hNoSign : lpOwner ∉ signers)
      (hPflRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (run : handleCancelWithdrawVault ACC_MEM_LO
        (serializeTx c metas signers ix cfg.vaultProgId) = .ok () post) :
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post)
  | vaultDispatchRO {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas signers ix)
      (env : CpiAgaveTxStrict cfg.vaultProgId
        (txSlotLayout c metas signers ix cfg.vaultProgId hCpi bounds) hCpi)
      (hPflRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey) :
      VaultLpStep cfg otherRecKey lpOwner c
        (executeChainTxnWithCpi c cfg.vaultProgId PercolatorVault.dispatch metas signers ix hCpi)
  | vaultDepositCpi {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (post : SvmState) (bounds : AgaveTxBounds c metas signers ix)
      (hTok : ∀ b : TxSlotBundle c metas signers ix cfg.w.progId 7, b.key 6 = splTokenProgId)
      (run : handleDepositCollateral ACC_MEM_LO
        (serializeTx c metas signers ix cfg.w.progId) = .ok () post) :
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post)
  | vaultWithdrawCpi {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (post : SvmState) (bounds : AgaveTxBounds c metas signers ix)
      (hTok : ∀ b : TxSlotBundle c metas signers ix cfg.w.progId 7, b.key 6 = splTokenProgId)
      (coreRun : handleWithdrawCollateral ACC_MEM_LO
        (serializeTx c metas signers ix cfg.w.progId) = .ok () post)
      (a : TypedVaultWithdrawExists.Accs) (pvIx : LeanSVM.ByteSlice) (curSlot cap mk nm : UInt64)
      (sPv tPv : SvmState) (hPvSp : 8 ≤ sPv.stackSp.toNat)
      (pvRun : TypedVaultWithdrawExists.hwB1 a pvIx curSlot cap mk nm sPv = .ok () tPv) :
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post)
  | vaultTakeoverCpi {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (cpi : VerifyCpiHandler) (post : SvmState)
      (hInv : cfg.w.Inv c) (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
      (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas signers)
      (hScope : cfg.w.VaultSeedScope .liquidate metas)
      (coreRun : handleLiquidate ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix cfg.w.progId cpi) = .ok () post)
      (hNotVictim : ∀ b : TxSlotBundle c metas signers ix cfg.w.progId 7, cfg.lpPflKey ≠ b.key 2)
      (pvIn : Ptr) (sPv tPv : SvmState)
      (hSpLo : 256 ≤ sPv.stackSp.toNat) (hSpHi : sPv.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (pvRun : handleVaultTakeoverLiquidate pvIn sPv = .ok () tPv) :
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post)
  | vaultSetMatcherCpi {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (post : SvmState) (bounds : AgaveTxBounds c metas signers ix)
      (coreRun : handleSetPortfolioMatcher ACC_MEM_LO
        (serializeTx c metas signers ix cfg.w.progId) = .ok () post)
      (pvIn : Ptr) (sPv tPv : SvmState)
      (pvRun : handleSetVaultMatcher pvIn sPv = .ok () tPv) :
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post)
  | vaultInitPflCpi {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (post : SvmState) (bounds : AgaveTxBounds c metas signers ix)
      (coreRun : handleInitPortfolio ACC_MEM_LO
        (serializeTx c metas signers ix cfg.w.progId) = .ok () post) :
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post)
  | insRewCoreCpi {c : AccountDb} (op : LiveOp)
      (hOp : op ∈ [.depositInsurance, .withdrawInsurance, .claimReward,
        .depositBuffer, .withdrawBuffer])
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (hTok : ∀ b : TxSlotBundle c metas signers ix cfg.w.progId 7, b.key 6 = splTokenProgId)
      (coreRun : op.handler ACC_MEM_LO
        (serializeTx c metas signers ix cfg.w.progId) = .ok () post) :
      VaultLpStep cfg otherRecKey lpOwner c (commitTx c metas signers post)

end Percolator.Verify.TypedVaultLpStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStep."
