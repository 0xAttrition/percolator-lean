import Percolator.Verify.TypedVaultLpVaultLink
import Percolator.Verify.TypedVaultLpCoreCpi
import Percolator.Verify.TypedVaultLpOracleAmmBound
import Percolator.Verify.TypedVaultLpTakeoverCore

/-!
Vault-LP multi-program configuration, compiled gate certificates, rule-bounded portfolio delta
algebra with committed `vaultTotalShares`, and NAV-per-share non-dilution lemmas (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpDelta

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultLpNavMath
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpOracleAmmBound
open Percolator.Verify.TypedVaultLpTakeoverCert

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

/-- Compiled `PercolatorVault` withdrawal pro-rata & `hwCpi` gate certificate. -/
inductive VaultWithdrawGateCert (burnSh payout : UInt64) : Prop where
  | mk (a : TypedVaultWithdrawExists.Accs) (ix : LeanSVM.ByteSlice) (curSlot cap mk nm : UInt64)
      (sPv tPv uPv : SvmState)
      (hRun : TypedVaultWithdrawExists.hwB1 a ix curSlot cap mk nm sPv = .ok () tPv)
      (hBurnEq : sPv.readU64 (ix.ptr + 1) = burnSh)
      (hBurnPos : 0 < burnSh.toNat)
      (hDead : DEAD_PV_SHARES.toNat ≤
        (sPv.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat - burnSh.toNat)
      (hPayLeCap : payout.toNat ≤ cap.toNat)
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

/-- Linked `OracleAmmMatcher` + Core Op 23 LP-fill certificate proving Core's `settlePre` consumes
the compiled `OracleAmmMatcher`'s exact quoted leg-0 `(price, fillQty)` on the same matcher context
account `b.key 5` with `settlePre.readU64 (ctx + 24) = k` (`1 ≤ k ≤ 8`) and leg 0 executed under
BOTH `limitPrice = 0` mark-clamped and `limitPrice ≠ 0` directional wide-close bounds. -/
inductive OracleAmmLpFillCert (cfg : VaultLpConfig) (c : AccountDb) : Prop where
  | mk (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (post : SvmState) (b : TxSlotBundle c metas signers ix cfg.w.progId 6)
      (ammInput : Ptr) (sQuote tQuote : SvmState)
      (ammBound : OracleAmmPinnedQuoteBound ammInput sQuote tQuote cfg.lpPflKey)
      (settlePre : SvmState) (ctx : Ptr) (k : UInt64) (ctxAcc : AccountView) (reqSeq maxQty : UInt64)
      (hkIx : k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64)
      (hKLo : 1 ≤ k.toNat) (hKHi : k.toNat ≤ 8)
      (hC16 : settlePre.readU64 (ctx + 16) = b.dataPtr 5)
      (hC24 : settlePre.readU64 (ctx + 24) = k)
      (hCtxKey : readPubkey sQuote (AccountView.keyPtr ctxAcc) = b.key 5)
      (hMagC : settlePre.readU32 (b.dataPtr 5 + AmmOff.magic) = MAGIC_MRET)
      (hStatC : settlePre.readU32 (b.dataPtr 5 + AmmOff.status) = 0)
      (hSeqC : settlePre.readU64 (b.dataPtr 5 + AmmOff.seq) = reqSeq)
      (hPxEq : matcherPrice settlePre ctx 0 = tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase))
      (hQtyEq : settlePre.readU64 (settlePre.readU64 (ctx + 16) + 16 + 8) =
        tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8))
      (hQtyLe : (tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8)).toNat ≤ maxQty.toNat)
      (hLoop : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx 0 settlePre =
        .ok () post)
      (hLeg0 : LpFillLimitCharacterization settlePre ctx 0
        (Market.read settlePre (AccountView.dataPtr (settlePre.readU64 (settlePre.readU64 (ctx + 8) + 0 * 8)))))
      (hLimitChar : ∀ (i : UInt64) (s : SvmState),
        MatcherLoopVisit (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctx settlePre i s →
        i < MAX_LEGS ∧ i < s.readU64 (ctx + 24) →
        LpFillLimitCharacterization s ctx i
          (Market.read s (AccountView.dataPtr (s.readU64 (s.readU64 (ctx + 8) + i * 8)))))

/-- Rule-bounded single-step delta on `cfg.lpPflKey` WITH committed `vaultTotalShares` tracking
and actual committed `NavPerShareNonDecreasing` on every deposit and withdrawal. -/
inductive VaultLpPortfolioDelta (cfg : VaultLpConfig) (c c' : AccountDb)
    (before after : ChainAcct) : Prop where
  | stutter (ownerEq : after.owner = before.owner) (dataEq : after.data = before.data)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
  | ownerScopedCore (delta : OpenPortfolioRuleDelta before after)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
  | oracleAmmFill (delta : OpenPortfolioRuleDelta before after)
      (matcherEnabled : (pflOf before).matcherCtx ≠ Pubkey.zero)
      (cert : OracleAmmLpFillCert cfg c)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
  | vaultDeposit (amount navDep mintSh : UInt64)
      (credit : PositiveCollateralDelta before after amount)
      (equityEq : VaultRealizedEquity after = VaultRealizedEquity before + amount.toNat)
      (mintEq : mintSh.toNat = amount.toNat * vaultTotalShares c cfg.vaultKey / navDep.toNat)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey + mintSh.toNat)
      (navNonDilutive : NavPerShareNonDecreasing (VaultRealizedEquity before)
        (VaultRealizedEquity after) (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey))
  | vaultWithdraw (burnSh payout : UInt64)
      (zeroOrDebit : (payout = 0 ∧ after.owner = before.owner ∧ after.data = before.data) ∨
        (0 < payout.toNat ∧ NegativeCollateralDelta before after payout))
      (equityEq : VaultRealizedEquity after = VaultRealizedEquity before - payout.toNat)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey - burnSh.toNat)
      (proRata : payout.toNat * vaultTotalShares c cfg.vaultKey ≤
        burnSh.toNat * VaultRealizedEquity before)
      (navNonDilutive : NavPerShareNonDecreasing (VaultRealizedEquity before)
        (VaultRealizedEquity after) (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey))
      (gateCert : VaultWithdrawGateCert burnSh payout)
  | vaultTakeover (cPv : AccountDb)
      (keeper : TakeoverKeeperDelta cfg.w cfg.vaultAuthPda cfg.lpPflKey cPv c' before after)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
      (gateCert : VaultTakeoverGateCert)
  | vaultSetMatcher (newCtx : Pubkey) (bindDelta : MatcherBindDelta before after newCtx)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
      (gateCert : VaultSetMatcherGateCert)

/-- Transitive trace of rule-bounded Vault-LP portfolio deltas with committed `vaultTotalShares`. -/
inductive VaultLpPortfolioTrace (cfg : VaultLpConfig) :
    AccountDb → ChainAcct → AccountDb → ChainAcct → Prop where
  | refl (c : AccountDb) (a : ChainAcct) : VaultLpPortfolioTrace cfg c a c a
  | snoc {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct} :
      VaultLpPortfolioTrace cfg c0 a0 c1 a1 →
      VaultLpPortfolioDelta cfg c1 c2 a1 a2 →
      VaultLpPortfolioTrace cfg c0 a0 c2 a2

/-- Non-trading Vault-LP deltas whose committed realized NAV per share never decreases. -/
inductive NavNonDilutiveTrace (cfg : VaultLpConfig) :
    AccountDb → ChainAcct → AccountDb → ChainAcct → Prop where
  | refl (c : AccountDb) (a : ChainAcct) : NavNonDilutiveTrace cfg c a c a
  | snoc {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : NavNonDilutiveTrace cfg c0 a0 c1 a1)
      (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg c1 c2 a1 a2)
      (hNav : NavPerShareNonDecreasing (VaultRealizedEquity a1) (VaultRealizedEquity a2)
        (vaultTotalShares c1 cfg.vaultKey) (vaultTotalShares c2 cfg.vaultKey)) :
      NavNonDilutiveTrace cfg c0 a0 c2 a2

/-- Committed `NavPerShareNonDecreasing` on any `stutter` delta. -/
theorem navPerShare_of_stutter {cfg : VaultLpConfig} {c c' : AccountDb} {before after : ChainAcct}
    (hData : after.data = before.data)
    (hTot : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
    NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
      (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  have hEq : VaultRealizedEquity after = VaultRealizedEquity before := by
    simp only [VaultRealizedEquity, pflOf, hData]
  rw [hEq, hTot]
  exact navPerShare_nonDecreasing_refl _ _

/-- Committed `NavPerShareNonDecreasing` on any `MatcherBindDelta` (leaves capital and lockedMm
unchanged and preserves `vaultTotalShares`). -/
theorem navPerShare_of_matcherBind {cfg : VaultLpConfig} {c c' : AccountDb}
    {before after : ChainAcct} {newCtx : Pubkey}
    (hBind : MatcherBindDelta before after newCtx)
    (hTot : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
    NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
      (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  have hCap : (pflOf after).capital = (pflOf before).capital := by
    simpa only using congrArg PortfolioHeader.capital hBind.2.2.1
  have hLock : (pflOf after).totalLockedMm = (pflOf before).totalLockedMm := by
    simpa only using congrArg PortfolioHeader.totalLockedMm hBind.2.2.1
  have hEq : VaultRealizedEquity after = VaultRealizedEquity before := by
    simp only [VaultRealizedEquity, hCap, hLock]
  rw [hEq, hTot]
  exact navPerShare_nonDecreasing_refl _ _

/-- Transitive committed NAV-per-share non-dilution across any `NavNonDilutiveTrace`. -/
theorem navNonDilutiveTrace_preserves_nav {cfg : VaultLpConfig} {c0 cN : AccountDb}
    {a0 aN : ChainAcct} (tr : NavNonDilutiveTrace cfg c0 a0 cN aN) :
    NavPerShareNonDecreasing (VaultRealizedEquity a0) (VaultRealizedEquity aN)
      (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey) := by
  induction tr with
  | refl => exact navPerShare_nonDecreasing_refl _ _
  | snoc _ hPos1 _ hNav ih => exact navPerShare_nonDecreasing_trans hPos1 ih hNav

#print axioms navPerShare_of_stutter
#print axioms navPerShare_of_matcherBind
#print axioms navNonDilutiveTrace_preserves_nav

end Percolator.Verify.TypedVaultLpDelta

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDelta."
