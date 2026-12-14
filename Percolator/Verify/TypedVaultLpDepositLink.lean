import Percolator.Verify.TypedVaultLpDepositAux2

/-!
Commit-level outer-Vault deposit linkage under `deferredCoreCpiHandler`, fixing Astra 6.3
Findings #1 and #3 (Issue #131).

Replaces the vacuous `∀ nMkts, ... → nMkts ≤ 8` hypothesis with `hMktCap` derived via
`PvMktCountSpec`, eliminates `hRead`/`hSupply`/`hHdr0`/`hMag0`/`hPflROPv`, and derives
`cPv.accts lpPflKey = c.accts lpPflKey` EVEN WHEN `lpPflKey` IS WRITABLE in `pvMetas`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpDepositLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpVaultFrames
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpDepositAux
open Percolator.Verify.TypedVaultLpDepositAux2
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Compiled `handleDepositVault` under `deferredCoreCpiHandler` commits exact
`vaultTotalShares cPv = totSh + mintSh`, `VaultLiveAt`, `NavPerShareNonDecreasing`,
`cPv.accts lpPflKey = c.accts lpPflKey` EVEN WHEN `lpPflKey` IS WRITABLE in `pvMetas`,
and exact preservation of every account outside `{vaultKey, bPv.key 1}`. -/
theorem pv_deposit_commit_supply_and_nav {vaultProgId vaultKey lpPflKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {tPv : SvmState} {prePfl : ChainAcct}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 10)
    (hNd : ∀ i : Fin 10, bPv.nonDup i = true)
    (hKey0 : bPv.key 0 = vaultKey) (hKey5 : bPv.key 5 = lpPflKey) (hw0 : WritableSlot bPv 0)
    (hIxLen : 9 ≤ pvIx.size) (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hPfl : c.accts lpPflKey = some prePfl) (hPflSz : prePfl.data.size = PflOff.size.toNat)
    (hMktCap : ((pflOf prePfl).totalIm = 0 → pvMetas.length ≤ 18) ∧ pvMetas.length ≤ 27)
    (hRun : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler) =
        .ok () tPv) :
    let cPv := commitTx c pvMetas pvSigners tPv
    let amount := byteArrayReadU64 pvIx 1
    ∃ (mintSh : UInt64),
      mintSh.toNat = amount.toNat * vaultTotalShares c vaultKey / VaultRealizedEquity prePfl ∧
      VaultLiveAt vaultProgId vaultKey cPv ∧
      vaultTotalShares cPv vaultKey = vaultTotalShares c vaultKey + mintSh.toNat ∧
      NavPerShareNonDecreasing (VaultRealizedEquity prePfl)
        (VaultRealizedEquity prePfl + amount.toNat)
        (vaultTotalShares c vaultKey) (vaultTotalShares cPv vaultKey) ∧
      cPv.accts lpPflKey = c.accts lpPflKey ∧
      (∀ k acct, c.accts k = some acct → k ≠ vaultKey → k ≠ bPv.key 1 → cPv.accts k = c.accts k) := by
  have hV := bPv.validInputWithCpi deferredCoreCpiHandler
  have hLen10 : 10 ≤ bPv.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using bPv.hLen
  obtain ⟨_, n, vault, ixS, progId, receipt, vaultPfl, percProg, depositor, depositorTok, dex,
    mint, dexVault, tokProg, mCtx, nMkts, curSlot, navDep, ready, sC, sM, pre, navOut, aligned,
    amount, totSh, hParse, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hRec, hClk, hCnt, hMktSp,
    hCtx, hNav, hAl, _, hInit, hAmt, hTotAl, hTail⟩ := handleDepositVault_spot_no_dilution hRun
  have hPair := SvmStep.ok.inj (hParse.symm.trans hV.parseIxOnly_valid)
  have hV0 : vault = bPv.slotPtr 0 := congrArg (fun x => x.2.1) hPair.1
  have hNEq : n = UInt64.ofNat bPv.specs.length := congrArg Prod.fst hPair.1
  have hIxEq : ixS = ⟨afterAccsPtr ACC_MEM_LO bPv.specs + 8, UInt64.ofNat pvIx.size⟩ :=
    congrArg (fun x => x.2.2.1) hPair.1
  subst hV0
  have step (k : Nat) (hk : k < bPv.specs.length) {u v : AccountView} (hu : u = bPv.slotPtr k)
      (hc : AccountView.nextCursor u (bPv.sPreCpi deferredCoreCpiHandler) =
        .ok v (bPv.sPreCpi deferredCoreCpiHandler)) : v = bPv.slotPtr (k + 1) := by
    rw [hu] at hc
    change AccountView.nextCursor (accPtr ACC_MEM_LO bPv.specs k) _ = _ at hc
    rw [hV.nextCursor_at hk] at hc
    exact (SvmStep.ok.inj hc).1.symm
  have e1 := step 0 (by omega) rfl hc0
  have e2 := step 1 (by omega) e1 hc1
  have e3 := step 2 (by omega) e2 hc2
  have e4 := step 3 (by omega) e3 hc3
  have e5 := step 4 (by omega) e4 hc4
  have e6 := step 5 (by omega) e5 hc5
  have e7 := step 6 (by omega) e6 hc6
  have e8 := step 7 (by omega) e7 hc7
  have e9 := step 8 (by omega) e8 hc8
  subst e1
  subst e5
  have ⟨⟨va, hva, _, vSz, _⟩, hPos⟩ := hLive
  have hAcct0 : bPv.acct 0 = va := by
    simp only [TxSlotBundle.acct, hKey0, acctOrEmpty_eq_of_lookup hva]
  have hAcct5 : bPv.acct 5 = prePfl := by
    simp only [TxSlotBundle.acct, hKey5, acctOrEmpty_eq_of_lookup hPfl]
  have hSz0 : (bPv.acct 0).data.size = PvOff.size.toNat := hAcct0 ▸ vSz
  have hSz1 : (bPv.acct 1).data.size = PvRecOff.size.toNat := deposit_slot1_len bPv hNd hRun
  have hSz5 : (bPv.acct 5).data.size = PflOff.size.toNat := hAcct5 ▸ hPflSz
  have hDepLay := deposit_read_layout_of_bundle (hCpi := deferredCoreCpiHandler) bPv hNd hSz0 hSz1 hSz5
  obtain ⟨hRecFr, hRecSp, _⟩ := receiptBranch_frame_stack_cpi rfl hDepLay.receiptValid hRec
  have hClkFr := withdraw_clk_frame (s0 := ready) hRecSp hClk
  have hSCFr : MemStackOr (bPv.sPreCpi deferredCoreCpiHandler) sC
      (inSpan (bPv.dataPtr 1) PvRecOff.size) :=
    (hRecFr.trans_union hClkFr.2.2).weaken (fun _ h => h.elim id False.elim)
  have hImS0 : (bPv.sPreCpi deferredCoreCpiHandler).readU64 (bPv.dataPtr 5 + PflOff.totalIm) =
      (pflOf prePfl).totalIm := by
    rw [TxSlotBundle.sPreCpi, serializeTxWithCpi_readU64]
    exact (read_slot5_u64_10 bPv (hNd 5) hKey5 hPfl hPflSz PflOff.totalIm (by decide)).trans rfl
  have hRecDisj (off : UInt64) (hFit : off.toNat + 8 ≤ PflOff.size.toNat) (x : Ptr)
      (hx : inSpan (bPv.dataPtr 5 + off) 8 x) (hW : inSpan (bPv.dataPtr 1) PvRecOff.size x) : False := by
    have hF := hDepLay.portfolioValid.field_noWrap hFit
    have hD := hDepLay.receiptPortfolio
    unfold spansDisjoint at hD
    unfold inSpan at hx hW
    dsimp only [TxSlotBundle.dataPtr] at hx hW
    rw [hF.1] at hx
    change _ ≤ x.toNat ∧ x.toNat < _ + 8 at hx
    omega
  have hImSC : sC.readU64 (bPv.dataPtr 5 + PflOff.totalIm) = (pflOf prePfl).totalIm :=
    (hSCFr.readU64_outside hDepLay.portfolioValid (off := PflOff.totalIm) (by decide)
      (hRecDisj PflOff.totalIm (by decide))).trans hImS0
  have hNLen : n.toNat = pvMetas.length := by
    rw [hNEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hV.lenLt64, TxSlotBundle.specs, txAccSpecs_length]
  have hNM : nMkts.toNat ≤ 8 := by
    by_cases hIm : (pflOf prePfl).totalIm = 0
    · have hE := hMktSp.1 (hImSC.trans hIm)
      have hLe18 := hMktCap.1 hIm
      rw [hE, u64_sub_toNat_noWrap (by rw [hNLen]
                                       have := bPv.hLen
                                       change 10 ≤ pvMetas.length
                                       omega), hNLen]
      change pvMetas.length - 10 ≤ 8
      omega
    · have ⟨h13, _, hE⟩ := hMktSp.2 (fun h => hIm (hImSC.symm.trans h))
      have hLe27 := hMktCap.2
      have h13N : 13 ≤ n.toNat := UInt64.le_iff_toNat_le.mp h13
      rw [hE, UInt64.toNat_shiftRight, u64_sub_toNat_noWrap (by change 11 ≤ n.toNat
                                                                omega), hNLen]
      change (pvMetas.length - 11) / 2 ≤ 8
      omega
  obtain ⟨hPreFr0, hPreLo, hPreHi, hAlLo, hAlHi, hAlCpi⟩ :=
    deposit_aligned_stack_cpi rfl hNM hDepLay.receiptValid hRec hClk hCnt hCtx hNav hAl
  have hInitReads := hInit hDepLay hNM
  have hTotPreS : totSh = bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares) := by
    simpa only [hTotAl, serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.dataPtr] using
      hInitReads.2.1
  have hTotNat : totSh.toNat = vaultTotalShares c vaultKey :=
    (congrArg UInt64.toNat hTotPreS).trans (vault_slot0_pre_totalShares bPv (by decide) hKey0 hw0.1 hLive)
  have hTotNz : totSh ≠ 0 := by
    intro hZ
    rw [hZ] at hTotNat
    change 0 = vaultTotalShares c vaultKey at hTotNat
    omega
  obtain ⟨mintSh, newTotSh, sPre, sPost, hApp, hTrTail, _, hSpanOut, hNzOut⟩ := hTail (by omega)
  obtain ⟨hMul, hMintEq, hNewTotEq, _⟩ := hNzOut hTotNz
  obtain ⟨hPostLo, hPostHi, hPostCpi⟩ := deposit_post_stack_cpi hAlLo hAlHi hMul hApp
  have hTailFr : MemStackOr sPost tPv (fun _ => False) :=
    depositTransferTail_deferred_frame hPostLo hPostHi (hPostCpi.trans hAlCpi) hTrTail
  let T : DepositPricingTrace ACC_MEM_LO (bPv.sPreCpi deferredCoreCpiHandler) :=
    ⟨n, bPv.slotPtr 0, ixS, progId, bPv.slotPtr 1, bPv.slotPtr 5, percProg, depositor, depositorTok,
     dex, mint, dexVault, tokProg, mCtx, nMkts, curSlot, navDep, ready, sC, sM, pre, navOut,
     aligned, hParse, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hRec, hClk, hCnt, hCtx, hNav, hAl⟩
  have hPreFr := before_transfer_frame T hDepLay hNM (by change 8 ≤ aligned.stackSp.toNat
                                                         omega) hMul hApp
  have hFullFr : MemStackOr bPv.sPre tPv (fun x =>
      inSpan (bPv.dataPtr 1) PvRecOff.size x ∨
      inSpan (bPv.dataPtr 0 + PvOff.totalShares) 8 x ∨
      inSpan (bPv.dataPtr 0 + PvOff.totalDeposited) 8 x) :=
    ((hPreFr.to_memStackOr (Nat.le_refl _)).trans_union hTailFr).weaken (fun _ h => h.elim id False.elim)
  have hRd5 (off : UInt64) (hFit : off.toNat + 8 ≤ PflOff.size.toNat) :
      pre.readU64 (bPv.dataPtr 5 + off) = byteArrayReadU64 prePfl.data off.toNat := by
    have hEq := hPreFr0.readU64_outside hDepLay.portfolioValid (off := off) hFit (hRecDisj off hFit)
    change pre.readU64 (AccountView.dataPtr (bPv.slotPtr 5) + off) = _
    rw [hEq, serializeTxWithCpi_readU64]
    exact read_slot5_u64_10 bPv (hNd 5) hKey5 hPfl hPflSz off hFit
  have hNavEq : navDep.toNat = VaultRealizedEquity prePfl := by
    have hCap := loadFreshPvNav_totCap hPreLo hPreHi hDepLay.portfolioValid hNav
    rw [hCap]
    unfold vaultNavNat VaultRealizedEquity pflOf PortfolioHeader.readBytes
    change (pre.readU64 (bPv.dataPtr 5 + PflOff.capital)).toNat +
        (pre.readU64 (bPv.dataPtr 5 + PflOff.totalLockedMm)).toNat = _
    rw [hRd5 PflOff.capital (by decide), hRd5 PflOff.totalLockedMm (by decide)]
  have hTotPost : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) = newTotSh :=
    (hTailFr.readU64_outside hDepLay.vaultValid (off := PvOff.totalShares) (by decide)
      (fun _ _ h => h)).trans
      (hSpanOut hDepLay.receiptValid hDepLay.vaultValid hDepLay.receiptVault).1
  have hAmtIx : amount = byteArrayReadU64 pvIx 1 := by
    rw [hAmt, hIxEq]
    exact (serializeTxWithCpi_readU64 ..).trans
      (serializeTx_ix_readU64 bPv.hB (progId := vaultProgId) (fun _ _ => rfl) (off := 1) hIxLen)
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hLo0 := (bPv.slot_info (hNd 0)).1
  have hHi0 := (bPv.slot_info (hNd 0)).2.1
  have hHi1 := (bPv.slot_info (hNd 1)).2.1
  change ACC_MEM_LO.toNat ≤ (bPv.slotPtr 0).toNat at hLo0
  change (bPv.slotPtr 0).toNat + 88 + (bPv.acct 0).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi0
  change (bPv.slotPtr 1).toNat + 88 + (bPv.acct 1).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi1
  have hDP0 : (bPv.dataPtr 0).toNat = (bPv.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := bPv.slotPtr 0) (by omega)
  have hDP1 : (bPv.dataPtr 1).toNat = (bPv.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := bPv.slotPtr 1) (by omega)
  have hF0 := hDepLay.vaultValid.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
  have hFD := hDepLay.vaultValid.field_noWrap (by decide : PvOff.totalDeposited.toNat + 8 ≤ PvOff.size.toNat)
  have hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 92 := fun x hx => by
    change (bPv.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (bPv.slotPtr 0).toNat + 92 at hx
    have hD01 := slotDisjoint (b := bPv) (i := 0) (j := 1) (by decide) (hNd 0) (hNd 1)
    unfold SlotDisjoint at hD01
    dsimp only [Fin.val_zero, Fin.val_one] at hD01
    exact (hFullFr x (fun h => h.elim (by omega) (fun hW => by
      rcases hW with hR | hS | hD
      · unfold inSpan at hR
        change (bPv.dataPtr 1).toNat ≤ _ ∧ _ < (bPv.dataPtr 1).toNat + 152 at hR
        omega
      · unfold inSpan at hS
        dsimp only [TxSlotBundle.dataPtr] at hS
        rw [hF0.1] at hS
        change (bPv.dataPtr 0).toNat + 152 ≤ _ ∧ _ < (bPv.dataPtr 0).toNat + 152 + 8 at hS
        omega
      · unfold inSpan at hD
        dsimp only [TxSlotBundle.dataPtr] at hD
        rw [hFD.1] at hD
        change (bPv.dataPtr 0).toNat + 272 ≤ _ ∧ _ < (bPv.dataPtr 0).toNat + 272 + 8 at hD
        omega))).symm
  obtain ⟨hRb0, hMag0⟩ :=
    TypedVaultQueueNiReadback.slot_readback_and_magic_of_unchanged92 hw0 hKey0 hLive.1 hHdr0
  have hV' := TypedVaultQueueNiReadback.slotReadback_isLiveVault hRb0 hKey0 hLive.1 hMag0
  have hTotAdd : vaultTotalShares (commitTx c pvMetas pvSigners tPv) vaultKey =
      vaultTotalShares c vaultKey + mintSh.toNat := by
    rw [hV'.2]
    change (tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares)).toNat = _
    rw [hTotPost, hNewTotEq, hTotNat]
  have hLive' : VaultLiveAt vaultProgId vaultKey (commitTx c pvMetas pvSigners tPv) :=
    ⟨hV'.1, by rw [hTotAdd]
               omega⟩
  have hMintC : mintSh.toNat =
      (byteArrayReadU64 pvIx 1).toNat * vaultTotalShares c vaultKey / VaultRealizedEquity prePfl := by
    rw [hMintEq, hAmtIx, hTotNat, hNavEq]
  have hOther := deposit_commit_other_unchanged bPv hNd hKey0 hSz0 hSz1 hDepLay.vaultValid hFullFr
  have hPflNe (i : Fin 10) (hi : i ≠ 5) : lpPflKey ≠ bPv.key i := fun hEq => by
    have hILt : i.val < pvMetas.length := Nat.lt_of_lt_of_le i.isLt bPv.hLen
    have h5Lt : 5 < pvMetas.length := Nat.lt_of_lt_of_le (by decide) bPv.hLen
    have h5i := txAccSpecs_nonDup_unique c pvMetas pvSigners h5Lt hILt
      (bPv.hNonDup 5 (hNd 5)) (bPv.hNonDup i (hNd i)) (hKey5.trans hEq)
    exact hi (Fin.ext h5i.symm)
  refine ⟨mintSh, hMintC, hLive', hTotAdd, ?_,
    hOther lpPflKey prePfl hPfl (hKey0 ▸ hPflNe 0 (by decide)) (hPflNe 1 (by decide)), hOther⟩
  rw [hTotAdd]
  exact navPerShare_nonDecreasing_of_deposit_ge (Nat.le_refl _) hMintC

#print axioms pv_deposit_commit_supply_and_nav

end Percolator.Verify.TypedVaultLpDepositLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDepositLink."
