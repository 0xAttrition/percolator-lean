import Percolator.Verify.TypedVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
# Compiled `PercolatorVault.dispatch` Op 2 (`DepositVault`) & Core `DepositCollateral` NI

Proves NAV-per-share monotonicity directly over:
1. Compiled `PercolatorVault.dispatch` Op 2 (`DepositVault`) with compiled Core
   `DepositCollateral` CPI (`dispatch_spot_no_dilution_final_nav`).
2. Compiled Core `handleDepositCollateral` crediting `vaultPfl` directly
   (`handleDepositCollateral_complete_noWrap`).
-/

namespace Percolator.Verify.TypedVaultQueueNiDeposit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultWire
open Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiSteps

/-- Compiled `PercolatorVault.dispatch` Op 2 (`DepositVault`) with compiled Core
`DepositCollateral` CPI (`dispatch_spot_no_dilution_final_nav`) preserves
positive `totalShares` and never decreases `vaultNavNat / totalShares`. -/
theorem vault_deposit_dispatch_ratio_mono
    {input : Ptr} {s s1 sPre sPost : SvmState}
    (T : DepositPricingTrace input s) {minted : UInt64} {mkts : List AccountView}
    (op : s.readU8 (T.ix.ptr + 0) = 2)
    (run : PercolatorVault.dispatch input s = .ok () s1)
    (layout : DepositReadLayout s T.vault T.receipt T.pfl)
    (count : T.nMkts.toNat ≤ 8) (room : 8 ≤ T.aligned.stackSp.toNat)
    (shares : T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares) ≠ 0)
    (mul : Math.mulDiv64 (s.readU64 (T.ix.ptr + 1))
      (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares)) T.nav T.aligned = .ok minted sPre)
    (applyRun : pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot
      (s.readU64 (T.ix.ptr + 1)) minted
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted) sPre = .ok () sPost)
    (supplyLayout : DepositSupplyLayout sPost T.vault.dataPtr
      [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg])
    (linked : ∀ table u,
      SymFrame (fun _ => False) sPost table → MathSpecs.StackStep sPost table 56 →
      SplTransport.TailMeta sPost table → CpiStaging.CfgKept sPost table →
      CpiStaging.CfgKept table u →
      let L := depositLayout (table.stackSp - 1208)
        T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
      memReadBytes u.mem (L.call.inv u).dataPtr 9 =
        [IxOp.depositCollateral] ++ u64ToLeBytes (s.readU64 (T.ix.ptr + 1)) →
      CpiInvokeSpec table u L.call T.perc ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views →
      cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ _I : LinkedCoreDepositInputs table u L T.perc T.pfl (s.readU64 (T.ix.ptr + 1)),
        Nonempty (PortfolioCommitGeometry u.mem (L.call.inv u) T.pfl) ∧
        PortfolioHeaderGeometry u.mem (L.call.inv u) T.pfl (accKey table T.perc))
    (geometry : DepositNavGeometry T sPost mkts)
    (scan : NavScanInputs s T.vault.dataPtr T.pfl T.perc mkts T.slot)
    (beforeRoom : MathSpecs.StackRoom s 216)
    (afterRoom : MathSpecs.StackRoom s1 216)
    (cursors : Percolator.Verify.TypedVaultWithdrawFull.TrailCursors
      (Percolator.Verify.TypedVaultWithdrawFull.trailStartOf mkts) mkts s)
    (nav : T.nav.toNat = vaultNavNat s T.pfl)
    (fit : T.nav.toNat + (s.readU64 (T.ix.ptr + 1)).toNat < 2 ^ 64) :
    0 < (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat ∧
      0 < (s1.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat ∧
      vaultNavNat s T.pfl * (s1.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat ≤
        vaultNavNat s1 T.pfl * (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat ∧
      s1.readU32 T.pfl.dataPtr = MAGIC_PORTFOLIO ∧
      (SpanValid T.pfl 88 → s1.readU64 (T.pfl + ABI.accDataLenOffset) = PflOff.size) ∧
      (SpanValid T.pfl 88 → SpanValid T.perc 88 → accOwner s1 T.pfl = accKey s1 T.perc) ∧
      depositTransferTail T.perc T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
        (s.readU64 (T.ix.ptr + 1)) sPost = .ok () s1 := by
  obtain ⟨_, after, _, hPostEval, hSup, hCap, hNoOver, _, _⟩ :=
    dispatch_spot_no_dilution_final_nav T op run layout count room shares mul applyRun
      supplyLayout linked geometry scan beforeRoom afterRoom cursors nav fit
  have hPre := (deposit_prefix_preservation layout count T.receiptRun T.clockRun T.countRun
    T.contextRun T.navRun T.spotRun).2.1
  have hS0Pos : 0 < (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat :=
    Nat.pos_of_ne_zero fun h0 => by
      have h0' : (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat = 0 := by
        rw [hPre]
        exact h0
      exact shares (UInt64.toNat_inj.mp h0')
  unfold evalFreshPvNav at hPostEval
  obtain ⟨mCtx, sCtx, hCtx, hNavRun⟩ := (bind_ok_iff ..).mp hPostEval
  have hCtxFr : MemStackOr s1 sCtx (fun _ => False) ∧ MathSpecs.StackStep s1 sCtx 24 := by
    unfold freshNavContext at hCtx
    have hRm : MathSpecs.StackRoom s1 24 := ⟨by have := afterRoom.1
                                                omega, afterRoom.2⟩
    svm_symexec hCtx
    refine ⟨?_, hstack.mono (by decide)⟩
    have below (off : UInt64) (hOff : off.toNat + 8 ≤ 24) {x : Ptr}
        (hw : WSpan (ctx + off) 8 x) : x.toNat < STACK_MEM_HI.toNat := by
      have h1 := afterRoom.1
      have h2 := afterRoom.2
      have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hC : ctx.toNat + 24 ≤ STACK_MEM_HI.toNat := by omega
      have hAdd1 : (ctx + off).toNat = ctx.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      have hIn : inSpan (ctx + off) 8 x := by
        rw [← WSpan.iff_inSpan]
        · exact hw
        · rw [hAdd1]
          change ctx.toNat + off.toNat + 8 ≤ 2 ^ 64
          omega
      unfold inSpan at hIn
      rw [hAdd1] at hIn
      change ctx.toNat + off.toNat ≤ x.toNat ∧ x.toNat < ctx.toNat + off.toNat + 8 at hIn
      omega
    intro x hx
    apply hframe.mem x
    rintro (hLo | ((h0 | h1) | h2))
    · exact hx (Or.inl (Nat.lt_of_lt_of_le hLo afterRoom.2))
    · exact hx (Or.inl (below 0 (by decide) h0))
    · exact hx (Or.inl (below 8 (by decide) h1))
    · exact hx (Or.inl (below 16 (by decide) h2))
  have hNavGuards : sCtx.readU64 (T.pfl + ABI.accDataLenOffset) = PflOff.size ∧
      accOwner sCtx T.pfl = accKey sCtx T.perc ∧ sCtx.readU32 T.pfl.dataPtr = MAGIC_PORTFOLIO := by
    have hRun := hNavRun
    unfold loadFreshPvNav at hRun
    svm_symexec hRun 10
    exact ⟨hreq_2, hreq_1, by simpa only [PflOff.magic, PortfolioHeader.magicOff, u64_add_0] using hreq_3⟩
  have hPostNav : vaultNavNat s1 T.pfl = vaultNavNat s T.pfl + (s.readU64 (T.ix.ptr + 1)).toNat := by
    have hCap1 := loadFreshPvNav_totCap (by have := hCtxFr.2.1
                                            have := afterRoom.1
                                            omega) (Nat.le_trans hCtxFr.2.2 afterRoom.2)
      layout.portfolioValid hNavRun
    have hNavEqCtx : vaultNavNat sCtx T.pfl = vaultNavNat s1 T.pfl := by
      have hRd : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
          sCtx.readU64 (T.pfl.dataPtr + off) = s1.readU64 (T.pfl.dataPtr + off) := fun off hFit =>
        hCtxFr.1.readU64_outside layout.portfolioValid hFit (fun _ _ h => h)
      unfold vaultNavNat
      rw [hRd PflOff.capital (by decide), hRd PflOff.totalLockedMm (by decide)]
    rw [← hNavEqCtx, ← hCap1, u64_add_toNat_noWrap fit, nav]
  have hAddAndTail : (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat < 2 ^ 64 ∧
      depositTransferTail T.perc T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
        (s.readU64 (T.ix.ptr + 1)) sPost = .ok () s1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hp', c0', c1', c2', c3', c4', c5', c6', c7', c8',
      hR', hCl', hCn', _, hCt', hNv', hSp', _, _, hAm', hTt', hAr'⟩ :=
      dispatch_spot_no_dilution T.parse op run
    obtain ⟨hp1, _⟩ := SvmStep.ok.inj (T.parse.symm.trans hp')
    cases hp1
    obtain ⟨hc0, _⟩ := SvmStep.ok.inj (T.cursor.symm.trans c0')
    cases hc0
    obtain ⟨hc1, _⟩ := SvmStep.ok.inj (T.cursor1.symm.trans c1')
    cases hc1
    obtain ⟨hc2, _⟩ := SvmStep.ok.inj (T.cursor2.symm.trans c2')
    cases hc2
    obtain ⟨hc3, _⟩ := SvmStep.ok.inj (T.cursor3.symm.trans c3')
    cases hc3
    obtain ⟨hc4, _⟩ := SvmStep.ok.inj (T.cursor4.symm.trans c4')
    cases hc4
    obtain ⟨hc5, _⟩ := SvmStep.ok.inj (T.cursor5.symm.trans c5')
    cases hc5
    obtain ⟨hc6, _⟩ := SvmStep.ok.inj (T.cursor6.symm.trans c6')
    cases hc6
    obtain ⟨hc7, _⟩ := SvmStep.ok.inj (T.cursor7.symm.trans c7')
    cases hc7
    obtain ⟨hc8, _⟩ := SvmStep.ok.inj (T.cursor8.symm.trans c8')
    cases hc8
    obtain ⟨_, hr1⟩ := SvmStep.ok.inj (T.receiptRun.symm.trans hR')
    cases hr1
    obtain ⟨hcl1, hcl2⟩ := SvmStep.ok.inj (T.clockRun.symm.trans hCl')
    cases hcl1
    cases hcl2
    obtain ⟨hcn1, hcn2⟩ := SvmStep.ok.inj (T.countRun.symm.trans hCn')
    cases hcn1
    cases hcn2
    obtain ⟨hct1, hct2⟩ := SvmStep.ok.inj (T.contextRun.symm.trans hCt')
    cases hct1
    cases hct2
    obtain ⟨hnv1, hnv2⟩ := SvmStep.ok.inj (T.navRun.symm.trans hNv')
    cases hnv1
    cases hnv2
    obtain ⟨_, hsp2⟩ := SvmStep.ok.inj (T.spotRun.symm.trans hSp')
    cases hsp2
    obtain ⟨m', tot', sPre', sPost', hApp', hTail', _, _, hAr⟩ := hAr' room
    obtain ⟨hMul', _, hTot', _, _, _, _⟩ := hAr (hTt' ▸ shares)
    rw [hAm', hTt'] at hMul'
    cases hMul'.symm.trans mul
    rw [hTt', hPre] at hTot'
    have hLt := tot'.toNat_lt
    have hTotEq : tot' = s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by omega), ← hTot']
    rw [hAm', hTotEq] at hApp'
    rw [hAm'] at hTail'
    cases (SvmStep.ok.inj (hApp'.symm.trans applyRun)).2
    exact ⟨by omega, hTail'⟩
  have hS1Nat : (s1.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat =
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat := by
    rw [hSup, u64_add_toNat_noWrap hAddAndTail.1]
  refine ⟨hS0Pos, by omega, ?_, ?_, ?_, ?_, hAddAndTail.2⟩
  · rw [hS1Nat, hPostNav]
    calc vaultNavNat s T.pfl *
          ((s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat)
        = vaultNavNat s T.pfl * (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat +
            minted.toNat * vaultNavNat s T.pfl := by
          rw [Nat.mul_add, Nat.mul_comm (vaultNavNat s T.pfl) minted.toNat]
      _ ≤ vaultNavNat s T.pfl * (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat +
            (s.readU64 (T.ix.ptr + 1)).toNat *
              (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat :=
          Nat.add_le_add_left hNoOver _
      _ = (vaultNavNat s T.pfl + (s.readU64 (T.ix.ptr + 1)).toNat) *
            (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat :=
          (Nat.add_mul _ _ _).symm
  · have hM := hCtxFr.1.readU32_outside layout.portfolioValid (off := 0) (by decide) (fun _ _ h => h)
    rw [u64_add_0] at hM
    exact hM.symm.trans hNavGuards.2.2
  · intro hSpP
    have hL := hCtxFr.1.readU64_outside hSpP (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)
    exact hL.symm.trans hNavGuards.1
  · intro hSpP hSpC
    have hO := hCtxFr.1.readPubkey_outside hSpP (off := ABI.accOwnerOffset) (by decide) (fun _ _ h => h)
    have hK := hCtxFr.1.readPubkey_outside hSpC (off := ABI.accKeyOffset) (by decide) (fun _ _ h => h)
    exact hO.symm.trans (hNavGuards.2.1.trans hK)

/-- Compiled Core `handleDepositCollateral` crediting `vaultPfl` increases
`vaultCapNav` without wrapping, preserves `isLiveVaultPfl`, and leaves read-only
`vault` and `rKey` intact. -/
theorem core_depositCollateral_vault_ni
    {percProgId vault vaultPfl rKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hPol : CpiPolicyAgave percProgId hCpi) (hNe22 : percProgId ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix percProgId hCpi) = .ok () post)
    (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ vault)
    (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey)
    (hPflKey : (metas[1]?).map TxAccMeta.key = some vaultPfl) :
    let c' := commitTx c metas sg post
    c'.accts rKey = c.accts rKey ∧ c'.accts vault = c.accts vault ∧
      isLiveVaultPfl percProgId c' vaultPfl ∧
      vaultCapNav c vaultPfl ≤ vaultCapNav c' vaultPfl ∧
      vaultTotalShares c' vault = vaultTotalShares c vault := by
  obtain ⟨b, _, _, _, _, hPre, facts, _, hNW⟩ :=
    handleDepositCollateral_complete_noWrap hB hPol hNe22 run
  have hKey1 : b.key 1 = vaultPfl := by
    simpa [TxSlotBundle.key, TxSlotBundle.accMeta,
      List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen)] using hPflKey
  obtain ⟨a', ha', hOwn', hSz', hHdrEq⟩ := facts.1.stateCommit
  rw [hKey1] at ha'
  have hPreEq : (b.acct 1).data = (c.acctOrEmpty vaultPfl).data := by
    simp only [TxSlotBundle.acct, hKey1]
  have hCap := congrArg PortfolioHeader.capital hHdrEq
  have hLock := congrArg PortfolioHeader.totalLockedMm hHdrEq
  have hMag : byteArrayReadU32 a'.data 0 = MAGIC_PORTFOLIO := by
    have hM := congrArg PortfolioHeader.magic hHdrEq
    change byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct 1).data 0 at hM
    exact hM.trans hPre.stMagic
  have hLivePfl : isLiveVaultPfl percProgId (commitTx c metas sg post) vaultPfl :=
    ⟨a', ha', hOwn'.trans hPre.stOwner, hSz'.trans hPre.stSize, hMag⟩
  have hCapPre : (PortfolioHeader.readBytes (b.acct 1).data).capital =
      byteArrayReadU64 (c.acctOrEmpty vaultPfl).data PflOff.capital.toNat := by
    change byteArrayReadU64 (b.acct 1).data PortfolioHeader.capitalOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty vaultPfl).data PflOff.capital.toNat
    rw [hPreEq]
  have hCap' : (byteArrayReadU64 a'.data PflOff.capital.toNat).toNat =
      (byteArrayReadU64 (c.acctOrEmpty vaultPfl).data PflOff.capital.toNat).toNat +
        (byteArrayReadU64 ix 1).toNat := by
    have hCapPost : byteArrayReadU64 a'.data PflOff.capital.toNat =
        byteArrayReadU64 (c.acctOrEmpty vaultPfl).data PflOff.capital.toNat +
          byteArrayReadU64 ix 1 := by
      change (PortfolioHeader.readBytes a'.data).capital = _
      rw [hCap, hCapPre]
    rw [hCapPost, u64_add_toNat_noWrap (by simpa [hCapPre] using hNW)]
  have hLock' : byteArrayReadU64 a'.data PflOff.totalLockedMm.toNat =
      byteArrayReadU64 (c.acctOrEmpty vaultPfl).data PflOff.totalLockedMm.toNat := by
    change (PortfolioHeader.readBytes a'.data).totalLockedMm =
      (PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl).data).totalLockedMm
    rw [hLock, hPreEq]
  have hRecEq := TypedWithdrawQueueNiAgave.receipt_readOnly_frame c metas sg post hRecRO
  have hVEq := TypedWithdrawQueueNiAgave.receipt_readOnly_frame c metas sg post hVaultRO
  have hShEq : vaultTotalShares (commitTx c metas sg post) vault = vaultTotalShares c vault := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [hVEq]
  refine ⟨hRecEq, hVEq, hLivePfl, ?_, hShEq⟩
  unfold vaultCapNav
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha', hCap', hLock']
  omega

#print axioms vault_deposit_dispatch_ratio_mono
#print axioms core_depositCollateral_vault_ni

end Percolator.Verify.TypedVaultQueueNiDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDeposit."
