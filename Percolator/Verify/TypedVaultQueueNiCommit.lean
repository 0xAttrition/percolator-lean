import Percolator.Verify.TypedVaultQueueNiDeposit
import Percolator.Verify.TypedVaultQueueNiWithdraw
import LeanSVM.Verify.Hygiene

/-!
# Commit-Level Readback and Op 2 / Op 3 Step Bridges for `PercolatorVault`

Lifts `vault_deposit_dispatch_ratio_mono` (Op 2) and
`vault_withdraw_dispatch_ratio_mono` (Op 3) from `SvmState` across `commitTx`
to `executeChainTxnWithCpi` via `TxCommitFrame.SlotReadback`.
-/

namespace Percolator.Verify.TypedVaultQueueNiCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiDeposit
open Percolator.Verify.TypedVaultQueueNiWithdraw

private theorem bundle_pre_readU64 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) (hNd : b.nonDup i = true)
    (off : UInt64) (hFit : off.toNat + 8 ≤ (b.acct i).data.size) :
    (serializeTxWithCpi c metas sg ix progId hCpi).readU64 (b.dataPtr i.val + off) =
      byteArrayReadU64 (b.acct i).data off.toNat := by
  rw [serializeTxWithCpi_readU64]
  simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
    TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
    serializeTx_slot_readU64 c metas sg ix progId b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hNd) off.toNat hFit

/-- Pre-state `totalShares` readback from a non-duplicate `TxSlotBundle` slot. -/
theorem bundle_pre_vaultTotalShares {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) (hNd : b.nonDup i = true)
    (hKey : b.key i = vault) (hLive : isLiveVault progId c vault) :
    ((serializeTxWithCpi c metas sg ix progId hCpi).readU64
      (b.dataPtr i.val + PvOff.totalShares)).toNat = vaultTotalShares c vault := by
  obtain ⟨a, ha, _, hSz, _⟩ := hLive
  have hAcct : b.acct i = a := by
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hRd := bundle_pre_readU64 (hCpi := hCpi) b i hNd PvOff.totalShares (by
    rw [hAcct, hSz]
    decide)
  rw [hRd, hAcct]
  unfold vaultTotalShares
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha]

/-- Pre-state `vaultCapNav` readback from a non-duplicate `TxSlotBundle` slot. -/
theorem bundle_pre_vaultCapNav {progId percProgId vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) (hNd : b.nonDup i = true)
    (hKey : b.key i = vaultPfl) (hLive : isLiveVaultPfl percProgId c vaultPfl) :
    vaultNavNat (serializeTxWithCpi c metas sg ix progId hCpi) (b.slotPtr i.val) =
      vaultCapNav c vaultPfl := by
  obtain ⟨a, ha, _, hSz, _⟩ := hLive
  have hAcct : b.acct i = a := by
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hCap := bundle_pre_readU64 (hCpi := hCpi) b i hNd PflOff.capital (by
    rw [hAcct, hSz]
    decide)
  have hLock := bundle_pre_readU64 (hCpi := hCpi) b i hNd PflOff.totalLockedMm (by
    rw [hAcct, hSz]
    decide)
  unfold vaultNavNat vaultCapNav
  change ((serializeTxWithCpi c metas sg ix progId hCpi).readU64
      (b.dataPtr i.val + PflOff.capital)).toNat +
    ((serializeTxWithCpi c metas sg ix progId hCpi).readU64
      (b.dataPtr i.val + PflOff.totalLockedMm)).toNat = _
  rw [hCap, hLock, hAcct, AgaveAuto.acctOrEmpty_eq_of_lookup ha]

private theorem slotReadback_readU64 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    {b : TxSlotBundle c metas sg ix progId n} {i : Fin n}
    (hRb : SlotReadback b post i) (off : UInt64) (hFit : off.toNat + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 ((commitTx c metas sg post).acctOrEmpty (b.key i)).data off.toNat =
      post.readU64 (b.dataPtr i.val + off) := by
  rw [hRb.data_eq, byteArrayReadU64_readByteArray post (b.dataPtr i.val) (b.acct i).data.size
    off.toNat hFit (by have := hRb.span_valid.2
                       omega), UInt64.ofNat_toNat]

/-- Post-state `isLiveVault` and `vaultTotalShares` readback across `commitTx`. -/
theorem slotReadback_isLiveVault {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    {b : TxSlotBundle c metas sg ix progId n} {i : Fin n}
    (hRb : SlotReadback b post i) (hKey : b.key i = vault) (hLive : isLiveVault progId c vault)
    (hMag : post.readU32 (b.dataPtr i.val) = MAGIC_PVAULT) :
    isLiveVault progId (commitTx c metas sg post) vault ∧
      vaultTotalShares (commitTx c metas sg post) vault =
        (post.readU64 (b.dataPtr i.val + PvOff.totalShares)).toNat := by
  obtain ⟨a, ha, hOwn, hSz, _⟩ := hLive
  have hAcct : b.acct i = a := by
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hSz' : ((commitTx c metas sg post).acctOrEmpty vault).data.size = PvOff.size.toNat := by
    rw [← hKey, hRb.data_size_eq, hAcct, hSz]
  have hMag' : byteArrayReadU32 ((commitTx c metas sg post).acctOrEmpty vault).data 0 =
      MAGIC_PVAULT := by
    rw [← hKey, hRb.data_eq, byteArrayReadU32_readByteArray post (b.dataPtr i.val)
      (b.acct i).data.size 0 (by rw [hAcct, hSz]
                                 decide) hRb.span_valid.2]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hMag
  refine ⟨⟨(commitTx c metas sg post).acctOrEmpty vault, hKey ▸ hRb.lookup,
    by rw [← hKey, hRb.owner_eq, hAcct, hOwn], hSz', hMag'⟩, ?_⟩
  unfold vaultTotalShares
  rw [← hKey, slotReadback_readU64 hRb PvOff.totalShares (by rw [hAcct, hSz]
                                                             decide)]

/-- Post-state `isLiveVaultPfl` and `vaultCapNav` readback across `commitTx`. -/
theorem slotReadback_isLiveVaultPfl {progId percProgId vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    {b : TxSlotBundle c metas sg ix progId n} {i : Fin n}
    (hRb : SlotReadback b post i) (hKey : b.key i = vaultPfl)
    (hLive : isLiveVaultPfl percProgId c vaultPfl)
    (hMag : post.readU32 (b.dataPtr i.val) = MAGIC_PORTFOLIO) :
    isLiveVaultPfl percProgId (commitTx c metas sg post) vaultPfl ∧
      vaultCapNav (commitTx c metas sg post) vaultPfl = vaultNavNat post (b.slotPtr i.val) := by
  obtain ⟨a, ha, hOwn, hSz, _⟩ := hLive
  have hAcct : b.acct i = a := by
    simp only [TxSlotBundle.acct, hKey, AgaveAuto.acctOrEmpty_eq_of_lookup ha]
  have hSz' : ((commitTx c metas sg post).acctOrEmpty vaultPfl).data.size = PflOff.size.toNat := by
    rw [← hKey, hRb.data_size_eq, hAcct, hSz]
  have hMag' : byteArrayReadU32 ((commitTx c metas sg post).acctOrEmpty vaultPfl).data 0 =
      MAGIC_PORTFOLIO := by
    rw [← hKey, hRb.data_eq, byteArrayReadU32_readByteArray post (b.dataPtr i.val)
      (b.acct i).data.size 0 (by rw [hAcct, hSz]
                                 decide) hRb.span_valid.2]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hMag
  refine ⟨⟨(commitTx c metas sg post).acctOrEmpty vaultPfl, hKey ▸ hRb.lookup,
    by rw [← hKey, hRb.owner_eq, hAcct, hOwn], hSz', hMag'⟩, ?_⟩
  unfold vaultCapNav vaultNavNat
  rw [← hKey,
    slotReadback_readU64 hRb PflOff.capital (by rw [hAcct, hSz]
                                                decide),
    slotReadback_readU64 hRb PflOff.totalLockedMm (by rw [hAcct, hSz]
                                                      decide)]
  rfl

/-- Packaged Op 2 (`DepositVault`) execution and commit-readback witness for a
successful `PercolatorVault.dispatch` transaction. -/
def VaultDepositCommitSpec (vaultProgId vault vaultPfl : Pubkey) (c : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (post : SvmState) : Prop :=
  let s0 := serializeTxWithCpi c metas sg ix vaultProgId hCpi
  ∃ (b : TxSlotBundle c metas sg ix vaultProgId 11) (T : DepositPricingTrace ACC_MEM_LO s0)
    (sPre sPost : SvmState) (minted : UInt64) (mkts : List AccountView),
    b.nonDup 0 = true ∧ b.nonDup 5 = true ∧ b.key 0 = vault ∧ b.key 5 = vaultPfl ∧
    T.vault = b.slotPtr 0 ∧ T.pfl = b.slotPtr 5 ∧
    s0.readU8 (T.ix.ptr + 0) = 2 ∧ DepositReadLayout s0 T.vault T.receipt T.pfl ∧
    T.nMkts.toNat ≤ 8 ∧ 8 ≤ T.aligned.stackSp.toNat ∧
    T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares) ≠ 0 ∧
    Math.mulDiv64 (s0.readU64 (T.ix.ptr + 1))
      (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares)) T.nav T.aligned = .ok minted sPre ∧
    pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s0.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot
      (s0.readU64 (T.ix.ptr + 1)) minted
      (s0.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted) sPre = .ok () sPost ∧
    DepositSupplyLayout sPost T.vault.dataPtr
      [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg] ∧
    (∀ table u,
      SymExec.SymFrame (fun _ => False) sPost table → MathSpecs.StackStep sPost table 56 →
      SplTransport.TailMeta sPost table → CpiStaging.CfgKept sPost table →
      CpiStaging.CfgKept table u →
      let L := depositLayout (table.stackSp - 1208)
        T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
      memReadBytes u.mem (L.call.inv u).dataPtr 9 =
        [IxOp.depositCollateral] ++ u64ToLeBytes (s0.readU64 (T.ix.ptr + 1)) →
      CpiInvokeSpec table u L.call T.perc ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views →
      cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ _I : LinkedCoreDepositInputs table u L T.perc T.pfl (s0.readU64 (T.ix.ptr + 1)),
        Nonempty (PortfolioCommitGeometry u.mem (L.call.inv u) T.pfl) ∧
        PortfolioHeaderGeometry u.mem (L.call.inv u) T.pfl (accKey table T.perc)) ∧
    DepositNavGeometry T sPost mkts ∧ NavScanInputs s0 T.vault.dataPtr T.pfl T.perc mkts T.slot ∧
    MathSpecs.StackRoom s0 216 ∧ MathSpecs.StackRoom post 216 ∧
    Percolator.Verify.TypedVaultWithdrawFull.TrailCursors
      (Percolator.Verify.TypedVaultWithdrawFull.trailStartOf mkts) mkts s0 ∧
    T.nav.toNat = vaultNavNat s0 T.pfl ∧
    T.nav.toNat + (s0.readU64 (T.ix.ptr + 1)).toNat < 2 ^ 64 ∧
    SlotReadback b post 0 ∧ SlotReadback b post 5 ∧
    post.readU32 (b.dataPtr 0) = MAGIC_PVAULT ∧ post.readU32 (b.dataPtr 5) = MAGIC_PORTFOLIO

/-- Compiled Op 2 (`DepositVault`) commit-level liveness and NAV-per-share monotonicity. -/
theorem vault_deposit_commit_preserves {vaultProgId percProgId vault vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (live : VaultLive vaultProgId percProgId vault vaultPfl c)
    (hSpec : ∀ post, PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post →
      VaultDepositCommitSpec vaultProgId vault vaultPfl c metas sg ix hCpi post) :
    let c' := executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi
    VaultLive vaultProgId percProgId vault vaultPfl c' ∧
      vaultCapNav c vaultPfl * vaultTotalShares c' vault ≤
        vaultCapNav c' vaultPfl * vaultTotalShares c vault := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) with
  | err _ _ => exact ⟨live, Nat.le_refl _⟩
  | ok res post =>
    cases res
    obtain ⟨b, T, sPre, sPost, minted, mkts, nd0, nd5, key0, key5, tVault, tPfl, op, layout,
      count, room, shares, mul, applyRun, supplyLayout, linked, geometry, scan, beforeRoom,
      afterRoom, cursors, nav, fit, rb0, rb5, mag0, mag5⟩ := hSpec post run
    have hDep := vault_deposit_dispatch_ratio_mono T op run layout count room shares mul applyRun
      supplyLayout linked geometry scan beforeRoom afterRoom cursors nav fit
    have hV := slotReadback_isLiveVault rb0 key0 live.1 mag0
    have hP := slotReadback_isLiveVaultPfl rb5 key5 live.2.1 mag5
    have hPreS := bundle_pre_vaultTotalShares (hCpi := hCpi) b 0 nd0 key0 live.1
    have hPreN := bundle_pre_vaultCapNav (hCpi := hCpi) b 5 nd5 key5 live.2.1
    have hTvD : T.vault.dataPtr = b.dataPtr (0 : Fin 11).val := congrArg AccountView.dataPtr tVault
    have hTp' : T.pfl = b.slotPtr (5 : Fin 11).val := tPfl
    refine ⟨⟨hV.1, hP.1, ?_⟩, ?_⟩
    · rw [hV.2, ← hTvD]
      exact hDep.2.1
    · rw [hV.2, hP.2, ← hPreS, ← hPreN, ← hTvD, ← hTp']
      exact hDep.2.2

/-- Compiled Op 3 (`WithdrawVault`) commit-level liveness and NAV-per-share monotonicity. -/
theorem vault_withdraw_commit_preserves {vaultProgId percProgId vault vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (live : VaultLive vaultProgId percProgId vault vaultPfl c)
    (bounds : AgaveTxBounds c metas sg ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3)
    (hCpiPost : ∀ post (b : TxSlotBundle c metas sg ix vaultProgId 11) (burn payout : UInt64),
      PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post →
      burn = byteArrayReadU64 ix 1 →
      b.key 0 = vault ∧ b.key 5 = vaultPfl ∧
      SlotReadback b post 0 ∧ SlotReadback b post 5 ∧
      post.readU32 (b.dataPtr 0) = MAGIC_PVAULT ∧
      post.readU32 (b.dataPtr 5) = MAGIC_PORTFOLIO ∧
      (payout ≠ 0 →
        let s0 := serializeTxWithCpi c metas sg ix vaultProgId hCpi
        post.readU64 (b.dataPtr 0 + PvOff.totalShares) =
          s0.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn ∧
        vaultNavNat post (b.slotPtr 5) = vaultNavNat s0 (b.slotPtr 5) - payout.toNat)) :
    let c' := executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi
    VaultLive vaultProgId percProgId vault vaultPfl c' ∧
      vaultCapNav c vaultPfl * vaultTotalShares c' vault ≤
        vaultCapNav c' vaultPfl * vaultTotalShares c vault := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) with
  | err _ _ => exact ⟨live, Nat.le_refl _⟩
  | ok res post =>
    cases res
    obtain ⟨b, burn, payout, hNd, hBurnIx, _, _, _, _, hZero, hRatio⟩ :=
      vault_withdraw_dispatch_ratio_mono bounds nonempty opcode run
    obtain ⟨hK0, hK5, hRb0, hRb5, hM0, hM5, hPos⟩ := hCpiPost post b burn payout run hBurnIx
    have hPostEq : post.readU64 (b.dataPtr 0 + PvOff.totalShares) =
        (serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64
          (b.dataPtr 0 + PvOff.totalShares) - burn ∧
        vaultNavNat post (b.slotPtr 5) =
          vaultNavNat (serializeTxWithCpi c metas sg ix vaultProgId hCpi) (b.slotPtr 5) -
            payout.toNat := by
      by_cases hp : payout = 0
      · subst hp
        have hz := hZero rfl
        exact ⟨hz.1, by simp only [UInt64.toNat_zero, Nat.sub_zero]
                        exact hz.2⟩
      · exact hPos hp
    obtain ⟨hS1Pos, hRat⟩ := hRatio hPostEq
    have hV := slotReadback_isLiveVault hRb0 hK0 live.1 hM0
    have hP := slotReadback_isLiveVaultPfl hRb5 hK5 live.2.1 hM5
    have hPreS := bundle_pre_vaultTotalShares (hCpi := hCpi) b 0 (hNd 0) hK0 live.1
    have hPreN := bundle_pre_vaultCapNav (hCpi := hCpi) b 5 (hNd 5) hK5 live.2.1
    refine ⟨⟨hV.1, hP.1, hV.2 ▸ hS1Pos⟩, ?_⟩
    rw [hV.2, hP.2, ← hPreS, ← hPreN]
    exact hRat

#print axioms vault_deposit_commit_preserves
#print axioms vault_withdraw_commit_preserves

end Percolator.Verify.TypedVaultQueueNiCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiCommit."
