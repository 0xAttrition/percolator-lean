import Percolator.Verify.TypedVaultLpDelta

/-!
Linked multi-program Vault-LP step relation (Issue #131).

Every Vault+Core CPI constructor (`vaultDepositCpi`, `vaultWithdrawCpi`, `vaultTakeoverCpi`,
`vaultSetMatcherCpi`) binds the compiled `PercolatorVault` handler's serialized accounts,
instruction arguments, PDA signers, and committed intermediate state `cPv` directly to the linked
Core CPI execution and final committed state `c'`. Zero generic `preserves`/`frame` predicates.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpStep

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDelta

/-- Linked multi-program step relation combining Core, `OracleAmmMatcher`-pinned fills, atomic
linked `PercolatorVault` + `Core` CPI transactions, Insurance/Reward Core CPIs, queue ops, ticks,
and external steps. -/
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
      (ix : ByteArray) (cpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
      (scope : CoreTxDisjointFromPortfolio cfg.lpPflKey metas signers cfg.vaultAuthPda)
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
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
      (hAgree : ∀ (settlePre : SvmState) (ctx : Ptr)
          (ctxAcc feedAcc lpPfl : AccountView) (ix' : LeanSVM.ByteSlice) (progId : Ptr),
        settlePre.readU64 (ctx + 16) = (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 5 →
        settleMatcherOffersLoop
          ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 0)
          ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 1)
          ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 3) ctx 0 settlePre = .ok () post →
        Input.parseStrict3 ammInput PErr.aliasedAccounts sQuote =
          .ok (ctxAcc, feedAcc, lpPfl, ix', progId) sQuote →
        SpanValid ctxAcc.dataPtr AmmOff.size ∧
        readPubkey sQuote (AccountView.keyPtr ctxAcc) =
          (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).key 5 ∧
        readPubkey sQuote (AccountView.keyPtr lpPfl) = cfg.lpPflKey ∧
        ∀ off : UInt64, off.toNat < 32 →
          settlePre.readU8 ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 5 + off) =
            tQuote.readU8 (ctxAcc.dataPtr + off))
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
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
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
      (hPflRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey) :
      VaultLpStep cfg otherRecKey lpOwner c
        (executeChainTxnWithCpi c cfg.vaultProgId PercolatorVault.dispatch metas signers ix hCpi)
  | vaultDepositCpi {c : AccountDb}
      (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray)
      (pvCpi : VerifyCpiHandler) (tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 10)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK4 : bPv.key 4 = cfg.w.dexKey)
      (hPvK5 : bPv.key 5 = cfg.lpPflKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
      (hIxLen : 9 ≤ pvIx.size)
      (hPflROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ otherRecKey)
      (pvRun : handleDepositVault ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi) = .ok () tPv)
      (hRead : ∀ (prePfl : ChainAcct), c.accts cfg.lpPflKey = some prePfl →
        ∀ (receipt : Ptr) (vaultPfl : AccountView) (nMkts : UInt64)
          (pre navOut aligned : SvmState) (percProg : AccountView) (mCtx curSlot navDep : UInt64),
        loadFreshPvNav (bPv.dataPtr 0) vaultPfl percProg mCtx curSlot 1 pre = .ok (navDep, navDep) navOut →
        pvCheckDepositSpotAligned (bPv.dataPtr 0) vaultPfl percProg mCtx false navOut = .ok () aligned →
        DepositReadLayout (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi)
          (bPv.slotPtr 0) receipt vaultPfl ∧ nMkts.toNat ≤ 8 ∧ 8 ≤ aligned.stackSp.toNat ∧
          VaultRealizedEquity prePfl ≤ navDep.toNat)
      (hSupply : ∀ (receipt : Ptr) (vaultPfl percProg depositor depositorTok dex mint dexVault
          tokProg : AccountView) (curSlot amount mintSh newTotSh : UInt64) (sPre sPost : SvmState),
        pvApplyDepositReceipt (AccountView.dataPtr receipt) (bPv.dataPtr 0)
          ((serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi).readU32
            (AccountView.dataPtr receipt + PvRecOff.magic) != 0) curSlot amount
          mintSh newTotSh sPre = .ok () sPost →
        depositTransferTail percProg dex vaultPfl depositor depositorTok mint dexVault tokProg
          amount sPost = .ok () tPv →
        SpanValid (AccountView.dataPtr receipt) PvRecOff.size ∧
        SpanValid (bPv.dataPtr 0) PvOff.size ∧
        spansDisjoint (AccountView.dataPtr receipt) PvRecOff.size (bPv.dataPtr 0) PvOff.size ∧
        DepositSupplyLayout sPost (bPv.dataPtr 0)
          [dex, vaultPfl, depositor, depositorTok, mint, dexVault, tokProg])
      (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
      (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
      (coreMetas : List TxAccMeta) (coreSigners : List Pubkey) (coreIx : ByteArray) (postCore : SvmState)
      (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
      (hCoreLink : (∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
          coreIx cfg.w.progId 7, bC.key 0 = cfg.w.dexKey ∧ bC.key 1 = cfg.lpPflKey ∧
          bC.key 6 = splTokenProgId) ∧ byteArrayReadU64 coreIx 1 = byteArrayReadU64 pvIx 1)
      (coreRun : handleDepositCollateral ACC_MEM_LO
        (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
          .ok () postCore) :
      VaultLpStep cfg otherRecKey lpOwner c
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
  | vaultWithdrawCpi {c c' : AccountDb}
      (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray)
      (a : TypedVaultWithdrawExists.Accs) (ixS : LeanSVM.ByteSlice) (curSlot cap mk nm : UInt64)
      (sPv tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 11)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK4 : bPv.key 4 = cfg.w.dexKey)
      (hPvK5 : bPv.key 5 = cfg.lpPflKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
      (hSlots : a.vault = bPv.slotPtr 0 ∧ a.dex = bPv.slotPtr 4 ∧ a.vaultPfl = bPv.slotPtr 5)
      (hPflROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ otherRecKey)
      (hTotPre : sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares))
      (hCapLe : ∀ prePfl, c.accts cfg.lpPflKey = some prePfl → cap.toNat ≤ VaultRealizedEquity prePfl)
      (hPvSp : 8 ≤ sPv.stackSp.toNat)
      (pvRun : TypedVaultWithdrawExists.hwB1 a ixS curSlot cap mk nm sPv = .ok () tPv)
      (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
      (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
      (hTotPost : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) =
        sPv.readU64 (a.vault.dataPtr + PvOff.totalShares) - sPv.readU64 (ixS.ptr + 1))
      (hCoreCpi : ∀ p u, TypedVaultWithdrawExists.hwCpi a p mk nm u = .ok () tPv →
        (p = 0 ∧ c' = commitTx c pvMetas pvSigners tPv) ∨
        (0 < p.toNat ∧ ∃ (coreMetas : List TxAccMeta) (coreSigners : List Pubkey)
            (coreIx : ByteArray) (postCore : SvmState),
          AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx ∧
          cfg.vaultAuthPda ∈ coreSigners ∧ byteArrayReadU64 coreIx 1 = p ∧
          (∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
            coreIx cfg.w.progId 7, bC.key 0 = cfg.w.dexKey ∧ bC.key 1 = cfg.lpPflKey ∧
            bC.key 6 = splTokenProgId) ∧
          handleWithdrawCollateral ACC_MEM_LO
            (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
              .ok () postCore ∧
          c' = commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)) :
      VaultLpStep cfg otherRecKey lpOwner c c'
  | vaultTakeoverCpi {c : AccountDb}
      (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray)
      (pvCpi : VerifyCpiHandler) (tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK2 : bPv.key 2 = cfg.w.dexKey)
      (hPvK9 : bPv.key 9 = cfg.lpPflKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
      (hPflROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ otherRecKey)
      (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi) = .ok () tPv)
      (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
      (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
      (hTotSame : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) =
        bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares))
      (coreMetas : List TxAccMeta) (coreSigners : List Pubkey) (coreIx : ByteArray)
      (cpi : VerifyCpiHandler) (postCore : SvmState)
      (hInv : cfg.w.Inv (commitTx c pvMetas pvSigners tPv))
      (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
      (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas coreSigners)
      (hScope : cfg.w.VaultSeedScope .liquidate coreMetas)
      (hCoreLink : cfg.vaultAuthPda ∈ coreSigners ∧ byteArrayReadU64 coreIx 1 = byteArrayReadU64 pvIx 1 ∧
        ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
          coreIx cfg.w.progId 8, bC.key 0 = bPv.key 2 ∧ bC.key 1 = bPv.key 3 ∧
          bC.key 2 = bPv.key 4 ∧ bC.key 7 = bPv.key 9)
      (hNotVictim : ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
        coreIx cfg.w.progId 7, cfg.lpPflKey ≠ bC.key 2)
      (coreRun : handleLiquidate ACC_MEM_LO
        (serializeTxWithCpi (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId cpi) =
          .ok () postCore) :
      VaultLpStep cfg otherRecKey lpOwner c
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
  | vaultSetMatcherCpi {c : AccountDb}
      (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray)
      (pvCpi : VerifyCpiHandler) (tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 6)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK2 : bPv.key 2 = cfg.lpPflKey)
      (hPvK3 : bPv.key 3 = cfg.vaultAuthPda) (hw0 : TxCommitFrame.WritableSlot bPv 0)
      (hPflROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ otherRecKey)
      (pvRun : handleSetVaultMatcher ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId pvCpi) = .ok () tPv)
      (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
      (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
      (hTotSame : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) =
        bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares))
      (coreMetas : List TxAccMeta) (coreSigners : List Pubkey) (coreIx : ByteArray) (postCore : SvmState)
      (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
      (hCoreLink : cfg.vaultAuthPda ∈ coreSigners ∧
        (coreMetas[0]?).map TxAccMeta.key = some cfg.lpPflKey ∧
        (coreMetas[2]?).map TxAccMeta.key = some (bPv.key 5))
      (coreRun : handleSetPortfolioMatcher ACC_MEM_LO
        (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
          .ok () postCore) :
      VaultLpStep cfg otherRecKey lpOwner c
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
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

/-- Arbitrary-length multi-program history of linked `VaultLpStep` transitions. -/
inductive VaultLpHistory (cfg : VaultLpConfig) (otherRecKey lpOwner : Pubkey) :
    AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : VaultLpHistory cfg otherRecKey lpOwner c c
  | snoc {c0 c1 c2 : AccountDb} :
      VaultLpHistory cfg otherRecKey lpOwner c0 c1 →
      VaultLpStep cfg otherRecKey lpOwner c1 c2 →
      VaultLpHistory cfg otherRecKey lpOwner c0 c2

/-- Transitivity of multi-program `VaultLpHistory`. -/
theorem VaultLpHistory.trans {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c0 c1 c2 : AccountDb}
    (h01 : VaultLpHistory cfg otherRecKey lpOwner c0 c1)
    (h12 : VaultLpHistory cfg otherRecKey lpOwner c1 c2) :
    VaultLpHistory cfg otherRecKey lpOwner c0 c2 := by
  induction h12 with
  | refl => exact h01
  | snoc _ s ih => exact .snoc ih s

#print axioms VaultLpHistory.trans

end Percolator.Verify.TypedVaultLpStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStep."
