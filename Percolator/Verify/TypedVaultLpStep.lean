import Percolator.Verify.TypedVaultLpDelta

/-!
Kind-indexed linked multi-program Vault-LP step relation (Issue #131, Astra 6.3 Findings #1–#5).

- `vaultDepositCpi`: non-vacuous `hMktCap` bound (zero universal `∀ nMkts`), writable `lpPflKey`
  allowed in `pvMetas` under `deferredCoreCpiHandler`, exact 7-account Core Op 6 linkage.
- `vaultWithdrawCpi`: deterministic `pvWithdrawPreCpi` + `hwCpi` with single concrete `payout`
  (includes positive-payout Core Op 7 debits!), writable `lpPflKey` allowed, exact 7-account linkage.
- `vaultTakeoverCpi`: fixed Core Op 12 byte offsets (`byte 0 = IxOp.liquidate`, `byte 1 = 1`,
  `byte 2 = qty`), writable `lpPflKey` allowed, exact 9-account linkage.
- `vaultSetMatcherCpi`: writable `lpPflKey` allowed, exact 3-account Core Op 22 linkage.
- `coreOracleAmmFill`: uses real `oracleAmmCpiHandler` (compiled `handleOracleAmmQuote`) with zero
  assumed `hAgree`!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpStep

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpOracleAmmWriteback

/-- Kind-indexed linked multi-program step relation combining Core, `OracleAmmMatcher`-pinned fills,
atomic linked `PercolatorVault` + `Core` CPI transactions, Insurance/Reward Core CPIs, queue ops,
ticks, and external steps. -/
inductive VaultLpStep (cfg : VaultLpConfig) (otherRecKey lpOwner : Pubkey) :
    VaultStepKind → AccountDb → AccountDb → Prop where
  | tick {c c' : AccountDb} (slotMono : c.slot.toNat ≤ c'.slot.toNat) (acctsEq : c'.accts = c.accts) :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c c'
  | externalTx {c c' : AccountDb} (extProg : Pubkey)
      (neCore : extProg ≠ cfg.w.progId) (neVault : extProg ≠ cfg.vaultProgId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep extProg isOffCurve isProgPda allowedSigners c c') :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c c'
  | coreDispatchNonOwner {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (cpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
      (scope : CoreTxDisjointFromPortfolio cfg.lpPflKey metas signers cfg.vaultAuthPda)
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey) :
      VaultLpStep cfg otherRecKey lpOwner .marketOrTakeover c
        (executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi)
  | coreOracleAmmFill {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (ammInput : Ptr) (sSeed post : SvmState)
      (absent : cfg.vaultAuthPda ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgave cfg.w.progId (oracleAmmCpiHandler ammInput sSeed))
      (b : TxSlotBundle c metas signers ix cfg.w.progId 6) (target : cfg.lpPflKey = b.key 3)
      (hLen5Max : ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).acct 5).data.size ≤
        MAX_ACCOUNT_DATA_LEN.toNat)
      (coreRun : handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix cfg.w.progId
          (oracleAmmCpiHandler ammInput sSeed)) = .ok () post)
      (hAmmCtx : ∀ (sM : SvmState) (f : MatcherFront)
          (ctxAcc feedAcc lpPfl : AccountView) (ix' : LeanSVM.ByteSlice) (progId : Ptr),
        matcherFront ACC_MEM_LO
          (serializeTxWithCpi c metas signers ix cfg.w.progId
            (oracleAmmCpiHandler ammInput sSeed)) = .ok f sM →
        Input.parseStrict3 ammInput PErr.aliasedAccounts { sSeed with mem := sM.mem } =
          .ok (ctxAcc, feedAcc, lpPfl, ix', progId) { sSeed with mem := sM.mem } →
        ctxAcc.dataPtr = (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 5 ∧
        SpanValid ctxAcc.dataPtr AmmOff.size ∧
        readPubkey { sSeed with mem := sM.mem } (AccountView.keyPtr ctxAcc) =
          (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).key 5 ∧
        readPubkey { sSeed with mem := sM.mem } (AccountView.keyPtr lpPfl) = cfg.lpPflKey)
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey) :
      VaultLpStep cfg otherRecKey lpOwner .marketOrTakeover c (commitTx c metas signers post)
  | vaultCancelQueue {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix) (hNoSign : lpOwner ∉ signers)
      (hPflRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (run : handleCancelWithdrawVault ACC_MEM_LO
        (serializeTx c metas signers ix cfg.vaultProgId) = .ok () post) :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c (commitTx c metas signers post)
  | vaultDispatchRO {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas signers ix)
      (env : CpiAgaveTxStrict cfg.vaultProgId
        (txSlotLayout c metas signers ix cfg.vaultProgId hCpi bounds) hCpi)
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
      (hPflRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey) :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c
        (executeChainTxnWithCpi c cfg.vaultProgId PercolatorVault.dispatch metas signers ix hCpi)
  | vaultDepositCpi {c : AccountDb}
      (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray) (tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 10)
      (hNd : ∀ i : Fin 10, bPv.nonDup i = true)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK4 : bPv.key 4 = cfg.w.dexKey)
      (hPvK5 : bPv.key 5 = cfg.lpPflKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
      (hIxLen : 9 ≤ pvIx.size) (hRecNe : bPv.key 1 ≠ otherRecKey)
      (hMktCap : ∀ prePfl, c.accts cfg.lpPflKey = some prePfl →
        ((pflOf prePfl).totalIm = 0 → pvMetas.length ≤ 18) ∧ pvMetas.length ≤ 27)
      (pvRun : handleDepositVault ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
          .ok () tPv)
      (coreMetas : List TxAccMeta) (coreSigners : List Pubkey) (coreIx : ByteArray) (postCore : SvmState)
      (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
      (hCoreLink : bPv.key 2 ∈ coreSigners ∧
        TxBuilderAuto.byteArrayReadU8 coreIx 0 = IxOp.depositCollateral ∧
        byteArrayReadU64 coreIx 1 = byteArrayReadU64 pvIx 1 ∧
        ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
          coreIx cfg.w.progId 7,
          bC.key 0 = bPv.key 4 ∧ bC.key 1 = bPv.key 5 ∧ bC.key 2 = bPv.key 2 ∧
          bC.key 3 = bPv.key 3 ∧ bC.key 4 = bPv.key 6 ∧ bC.key 5 = bPv.key 7 ∧
          bC.key 6 = bPv.key 8 ∧ bC.key 6 = splTokenProgId)
      (coreRun : handleDepositCollateral ACC_MEM_LO
        (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
          .ok () postCore) :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
  | vaultWithdrawCpi {c c' : AccountDb}
      (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray)
      (a : TypedVaultWithdrawExists.Accs) (payout mk nm : UInt64) (uB2 tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 11)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK4 : bPv.key 4 = cfg.w.dexKey)
      (hPvK5 : bPv.key 5 = cfg.lpPflKey) (hPvK6 : bPv.key 6 = cfg.vaultAuthPda)
      (hRecNe1 : bPv.key 1 ≠ otherRecKey) (hRecNe2 : bPv.key 2 ≠ otherRecKey)
      (hPre : pvWithdrawPreCpi ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
          .ok (a, payout, mk, nm) uB2)
      (hCpiRun : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () tPv)
      (hCoreCpi :
        (payout = 0 ∧ c' = commitTx c pvMetas pvSigners tPv) ∨
        (0 < payout.toNat ∧ ∃ (coreMetas : List TxAccMeta) (coreSigners : List Pubkey)
            (coreIx : ByteArray) (postCore : SvmState),
          AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx ∧
          cfg.vaultAuthPda ∈ coreSigners ∧
          TxBuilderAuto.byteArrayReadU8 coreIx 0 = IxOp.withdrawCollateral ∧
          byteArrayReadU64 coreIx 1 = payout ∧
          (∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
            coreIx cfg.w.progId 7,
            bC.key 0 = bPv.key 4 ∧ bC.key 1 = bPv.key 5 ∧ bC.key 2 = bPv.key 6 ∧
            bC.key 3 = bPv.key 3 ∧ bC.key 4 = bPv.key 7 ∧ bC.key 5 = bPv.key 8 ∧
            bC.key 6 = bPv.key 9 ∧ bC.key 6 = splTokenProgId) ∧
          handleWithdrawCollateral ACC_MEM_LO
            (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
              .ok () postCore ∧
          c' = commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)) :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c c'
  | vaultTakeoverCpi {c : AccountDb}
      (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray) (tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
      (hNd : ∀ i : Fin 13, bPv.nonDup i = true)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK2 : bPv.key 2 = cfg.w.dexKey)
      (hPvK9 : bPv.key 9 = cfg.lpPflKey) (hPvK10 : bPv.key 10 = cfg.vaultAuthPda)
      (hw0 : TxCommitFrame.WritableSlot bPv 0)
      (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
          .ok () tPv)
      (coreMetas : List TxAccMeta) (coreSigners : List Pubkey) (coreIx : ByteArray)
      (cpi : VerifyCpiHandler) (postCore : SvmState)
      (hInv : cfg.w.Inv (commitTx c pvMetas pvSigners tPv))
      (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
      (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas coreSigners)
      (hScope : cfg.w.VaultSeedScope .liquidate coreMetas)
      (hCoreLink : cfg.vaultAuthPda ∈ coreSigners ∧
        TxBuilderAuto.byteArrayReadU8 coreIx 0 = IxOp.liquidate ∧
        TxBuilderAuto.byteArrayReadU8 coreIx 1 = 1 ∧
        byteArrayReadU64 coreIx 2 = byteArrayReadU64 pvIx 1 ∧
        ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
          coreIx cfg.w.progId 9,
          bC.key 0 = bPv.key 2 ∧ bC.key 1 = bPv.key 3 ∧ bC.key 2 = bPv.key 4 ∧
          bC.key 3 = bPv.key 5 ∧ bC.key 4 = bPv.key 6 ∧ bC.key 5 = bPv.key 7 ∧
          bC.key 6 = bPv.key 8 ∧ bC.key 7 = bPv.key 9 ∧ bC.key 8 = bPv.key 10)
      (hNotVictim : ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
        coreIx cfg.w.progId 7, cfg.lpPflKey ≠ bC.key 2)
      (coreRun : handleLiquidate ACC_MEM_LO
        (serializeTxWithCpi (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId cpi) =
          .ok () postCore) :
      VaultLpStep cfg otherRecKey lpOwner .marketOrTakeover c
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
  | vaultSetMatcherCpi {c : AccountDb}
      (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray) (tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 6)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK2 : bPv.key 2 = cfg.lpPflKey)
      (hPvK3 : bPv.key 3 = cfg.vaultAuthPda)
      (pvRun : handleSetVaultMatcher ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
          .ok () tPv)
      (coreMetas : List TxAccMeta) (coreSigners : List Pubkey) (coreIx : ByteArray) (postCore : SvmState)
      (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
      (hCoreLink : cfg.vaultAuthPda ∈ coreSigners ∧
        TxBuilderAuto.byteArrayReadU8 coreIx 0 = IxOp.setPortfolioMatcher ∧
        (coreMetas[0]?).map TxAccMeta.key = some (bPv.key 2) ∧
        (coreMetas[1]?).map TxAccMeta.key = some (bPv.key 3) ∧
        (coreMetas[2]?).map TxAccMeta.key = some (bPv.key 5))
      (coreRun : handleSetPortfolioMatcher ACC_MEM_LO
        (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
          .ok () postCore) :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
  | vaultInitPflCpi {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (post : SvmState) (bounds : AgaveTxBounds c metas signers ix)
      (coreRun : handleInitPortfolio ACC_MEM_LO
        (serializeTx c metas signers ix cfg.w.progId) = .ok () post) :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c (commitTx c metas signers post)
  | insRewCoreCpi {c : AccountDb} (op : LiveOp)
      (hOp : op ∈ [.depositInsurance, .withdrawInsurance, .claimReward,
        .depositBuffer, .withdrawBuffer])
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (hTok : ∀ b : TxSlotBundle c metas signers ix cfg.w.progId 7, b.key 6 = splTokenProgId)
      (coreRun : op.handler ACC_MEM_LO
        (serializeTx c metas signers ix cfg.w.progId) = .ok () post) :
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c (commitTx c metas signers post)

/-- Arbitrary-length multi-program history of linked `VaultLpStep` transitions.
When `onlyCapitalFlow = true`, every step is `.capitalFlow` (unconditional NAV non-dilution!).
When `onlyCapitalFlow = false`, `.marketOrTakeover` steps are also included. -/
inductive VaultLpHistory (cfg : VaultLpConfig) (otherRecKey lpOwner : Pubkey) :
    Bool → AccountDb → AccountDb → Prop where
  | refl (onlyCap : Bool) (c : AccountDb) : VaultLpHistory cfg otherRecKey lpOwner onlyCap c c
  | snocCapital {onlyCap : Bool} {c0 c1 c2 : AccountDb} :
      VaultLpHistory cfg otherRecKey lpOwner onlyCap c0 c1 →
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c1 c2 →
      VaultLpHistory cfg otherRecKey lpOwner onlyCap c0 c2
  | snocMarket {c0 c1 c2 : AccountDb} :
      VaultLpHistory cfg otherRecKey lpOwner false c0 c1 →
      VaultLpStep cfg otherRecKey lpOwner .marketOrTakeover c1 c2 →
      VaultLpHistory cfg otherRecKey lpOwner false c0 c2

/-- Multi-program history where market/takeover steps have non-negative realized equity change
(zero condition on deposits, paying withdrawals, cancels, setMatcher, ticks, externalTxs). -/
inductive VaultLpNonNegPnlHistory (cfg : VaultLpConfig) (otherRecKey lpOwner : Pubkey) :
    AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : VaultLpNonNegPnlHistory cfg otherRecKey lpOwner c c
  | snocCapital {c0 c1 c2 : AccountDb} :
      VaultLpNonNegPnlHistory cfg otherRecKey lpOwner c0 c1 →
      VaultLpStep cfg otherRecKey lpOwner .capitalFlow c1 c2 →
      VaultLpNonNegPnlHistory cfg otherRecKey lpOwner c0 c2
  | snocMarket {c0 c1 c2 : AccountDb} :
      VaultLpNonNegPnlHistory cfg otherRecKey lpOwner c0 c1 →
      VaultLpStep cfg otherRecKey lpOwner .marketOrTakeover c1 c2 →
      (∀ prePfl postPfl, c1.accts cfg.lpPflKey = some prePfl →
        c2.accts cfg.lpPflKey = some postPfl →
        VaultRealizedEquity prePfl ≤ VaultRealizedEquity postPfl) →
      VaultLpNonNegPnlHistory cfg otherRecKey lpOwner c0 c2

/-- Transitivity of multi-program `VaultLpHistory`. -/
theorem VaultLpHistory.trans {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {onlyCap : Bool} {c0 c1 c2 : AccountDb}
    (h01 : VaultLpHistory cfg otherRecKey lpOwner onlyCap c0 c1)
    (h12 : VaultLpHistory cfg otherRecKey lpOwner onlyCap c1 c2) :
    VaultLpHistory cfg otherRecKey lpOwner onlyCap c0 c2 := by
  induction h12 with
  | refl => exact h01
  | snocCapital _ s ih => exact .snocCapital (ih h01) s
  | snocMarket _ s ih => exact .snocMarket (ih h01) s

#print axioms VaultLpHistory.trans

end Percolator.Verify.TypedVaultLpStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStep."
