import Percolator.Verify.TypedCoreNiSimpleVault
import Percolator.Verify.TypedCoreNiRefreshClaim
import Percolator.Verify.TypedCoreNiTrade

namespace Percolator.Verify.TypedCoreUnconditionalExit
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open TypedOutageExit TypedChainSums TypedSimpleWire
open TypedCoreNiSimpleVault TypedCoreNiRefreshClaim TypedCoreNiTrade TypedFrozenAndGenesis

/-- Permissionless credit handlers commute with replacement of the CPI handler. -/
private theorem credit_default_run {o : LiveOp} {c metas sg ix p hCpi post}
    (scope : o = .refreshLeg ∨ o = .claimResolved)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) = .ok () post) :
    ∃ t, o.handler ACC_MEM_LO (serializeTx c metas sg ix p) = .ok () t ∧
      commitTx c metas sg t = commitTx c metas sg post := by
  exact cpiFree_default_run (cpiFree_credit scope) run

/-- All live opcodes preserve the portfolio. Retired, unknown and failed instructions revert. -/
theorem core_dispatch_preserves_flat_nondelegated {w : TypedWorld} {c metas signers ix hCpi}
    {ownerKey pflKey : Pubkey} {minCap : Nat}
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (absent : ownerKey ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi) pflKey minCap := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
  | err _ _ => exact flat
  | ok value post =>
    cases value
    change FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post)
      pflKey minCap
    obtain ⟨o, _, _, _, _, _, _, _, _, handler⟩ := dispatch_ok_is_live run
    by_cases simple : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
        .startWindDown, .resolveMarket, .closeAccount, .setPortfolioMatcher]
    · exact simple_preserves_flat_nondelegated simple flat absent bounds policy h22 handler
    by_cases vault : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance,
        .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer]
    · exact vault_preserves_flat_nondelegated vault flat absent bounds policy handler
    by_cases credit : o = .refreshLeg ∨ o = .claimResolved
    · obtain ⟨t, ht, commit⟩ := credit_default_run credit handler
      rw [← commit]
      rcases credit with rfl | rfl
      · exact refreshLeg_preserves_flat_nondelegated flat bounds ht
      · exact claimResolved_preserves_flat_nondelegated flat bounds ht
    cases o
    all_goals simp_all
    all_goals first
      | exact trade_preserves_flat_nondelegated flat absent bounds handler
      | exact liquidate_preserves_flat_nondelegated flat absent bounds policy handler
      | exact clearDeadLeg_preserves_flat_nondelegated flat bounds handler
      | exact tradeWithMatcher_preserves_flat_nondelegated flat absent bounds policy handler

/-- Every Agave step without the owner's signature preserves the protected portfolio. -/
theorem agaveStep_preserves_flat_nondelegated {w : TypedWorld} {c c' : AccountDb} {sg : List Pubkey}
    {ownerKey pflKey : Pubkey} {minCap : Nat} {step : w.Step c c' sg}
    (scope : VaultScopedStep w step) (absent : ownerKey ∉ sg)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c' pflKey minCap := by
  cases scope with
  | tick _ eq => exact flat.of_accts_eq eq
  | external _ ne ext => exact flat.of_external ne ext
  | targetTx bounds _ _ | inboundCpi bounds _ _ =>
    exact core_dispatch_preserves_flat_nondelegated flat absent bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
  | matcherTx policy h22 _ bounds _ _ =>
    exact core_dispatch_preserves_flat_nondelegated flat absent bounds policy h22

/-- Arbitrary other-user history preserves flatness, identity, nondelegation and the capital floor. -/
theorem flat_nondelegated_survives_other_users {w : TypedWorld} {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} {ownerKey pflKey : Pubkey} {minCap : Nat}
    (_scope : VaultScopedTrace w tr) (history : NoOwnerSignTrace w ownerKey tr)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey minCap) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cN pflKey minCap := by
  suffices h : ∀ {cN : AccountDb} {tr : w.AgaveTrace c0 cN}, NoOwnerSignTrace w ownerKey tr →
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cN pflKey minCap from h history
  intro _ _ hist
  induction hist with
  | refl => exact flat
  | step _ absent sc ih => exact agaveStep_preserves_flat_nondelegated sc absent ih

/-- Withdraw all current capital after arbitrary other-user history, with exact SPL credit, zero remaining capital,
extended scoped history, preserved invariants and frozen rules. The remaining arguments are the endpoint checks. -/
theorem core_unconditional_flat_withdraw_after_other_users
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (pflKey ownerKey destKey mintKey tokKey : Pubkey) (cap0 : Nat)
    (history : NoOwnerSignTrace w ownerKey tr)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey cap0)
    (positive : 0 < cap0) (sums : TypedChainBucketSumsConserved w.progId cN w.dexKey)
    (d dst mnt vlt : ChainAcct) (ix : ByteArray)
    (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump))
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
      [ownerKey] ix)
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hdst : cN.accts destKey = some dst)
    (hmnt : cN.accts mintKey = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = (pflOf (cN.acctOrEmpty pflKey)).capital)
    (tokId : tokKey = splTokenProgId) (dexMint : (dexOf d).quoteMint = mintKey)
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals)
    (destSt : byteArrayRead dst.data 108 = 1) (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + (pflOf (cN.acctOrEmpty pflKey)).capital.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    let amount := (pflOf (cN.acctOrEmpty pflKey)).capital
    cap0 ≤ amount.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
          [ownerKey] ix w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] t ∧
      (∃ trOut : w.AgaveTrace c0 cOut, VaultScopedTrace w trOut) ∧
      w.Inv cOut ∧ w.Frozen c0 cOut ∧ RulesFrozen w.progId w.dexKey c0 cOut ∧
      ∃ (f' vlt' dst' : ChainAcct),
        cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
        cOut.accts destKey = some dst' ∧ (pflOf f').capital = 0 ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount :=
  core_full_flat_withdraw_of_endpoint w scope h0 pflKey ownerKey destKey mintKey tokKey cap0
    (flat_nondelegated_survives_other_users scope history flat) positive sums d dst mnt vlt ix
    hOwnerSign hSeedDom bounds distinct hd hdst hmnt hvlt ixOp ixLen ixAmt tokId dexMint splOwn splSz
    mintInit mintDec destSt destMint vaultNN destNN splNoOv pda

/-- Canonical instruction bytes witness full withdrawal after arbitrary other-user history. -/
theorem core_unconditional_flat_withdraw_exists_ix
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (pflKey ownerKey destKey mintKey tokKey : Pubkey) (cap0 : Nat)
    (history : NoOwnerSignTrace w ownerKey tr)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey cap0)
    (positive : 0 < cap0) (sums : TypedChainBucketSumsConserved w.progId cN w.dexKey)
    (d dst mnt vlt : ChainAcct)
    (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump))
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
      [ownerKey] (withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital))
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hdst : cN.accts destKey = some dst)
    (hmnt : cN.accts mintKey = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (tokId : tokKey = splTokenProgId) (dexMint : (dexOf d).quoteMint = mintKey)
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals)
    (destSt : byteArrayRead dst.data 108 = 1) (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + (pflOf (cN.acctOrEmpty pflKey)).capital.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    let amount := (pflOf (cN.acctOrEmpty pflKey)).capital
    ∃ ix : ByteArray, ix = withdrawIx amount ∧
    cap0 ≤ amount.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
          [ownerKey] ix w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] t ∧
      (∃ trOut : w.AgaveTrace c0 cOut, VaultScopedTrace w trOut) ∧
      w.Inv cOut ∧ w.Frozen c0 cOut ∧ RulesFrozen w.progId w.dexKey c0 cOut ∧
      ∃ (f' vlt' dst' : ChainAcct),
        cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
        cOut.accts destKey = some dst' ∧ (pflOf f').capital = 0 ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  refine ⟨withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital, rfl, ?_⟩
  exact core_unconditional_flat_withdraw_after_other_users w scope h0
    pflKey ownerKey destKey mintKey tokKey cap0 history flat positive sums d dst mnt vlt
    (withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital) hOwnerSign hSeedDom bounds distinct
    hd hdst hmnt hvlt (withdrawIx_op _) (by simp) (withdrawIx_amount _) tokId dexMint splOwn splSz
    mintInit mintDec destSt destMint vaultNN destNN splNoOv pda

/-- Withdraw exactly the original protected floor, leaving any later unsolicited credits behind. -/
theorem core_unconditional_floor_withdraw_after_other_users
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (pflKey ownerKey destKey mintKey tokKey : Pubkey) (cap0 : Nat)
    (history : NoOwnerSignTrace w ownerKey tr)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey cap0)
    (positive : 0 < cap0) (sums : TypedChainBucketSumsConserved w.progId cN w.dexKey)
    (d dst mnt vlt : ChainAcct)
    (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump))
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
      [ownerKey] (withdrawIx (UInt64.ofNat cap0)))
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hdst : cN.accts destKey = some dst)
    (hmnt : cN.accts mintKey = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (tokId : tokKey = splTokenProgId) (dexMint : (dexOf d).quoteMint = mintKey)
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals)
    (destSt : byteArrayRead dst.data 108 = 1) (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + cap0 < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    let amount := UInt64.ofNat cap0
    ∃ ix : ByteArray, ix = withdrawIx amount ∧
    cap0 ≤ amount.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
          [ownerKey] ix w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] t ∧
      (∃ trOut : w.AgaveTrace c0 cOut, VaultScopedTrace w trOut) ∧
      w.Inv cOut ∧ w.Frozen c0 cOut ∧ RulesFrozen w.progId w.dexKey c0 cOut ∧
      ∃ (f' vlt' dst' : ChainAcct),
        cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
        cOut.accts destKey = some dst' ∧ (pflOf f').capital = (pflOf (cN.acctOrEmpty pflKey)).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have endpoint := flat_nondelegated_survives_other_users scope history flat
  have backing := portfolio_le_totalCapital endpoint sums
  obtain ⟨f, hf, live, dex, owner, flat8, im, lock, _, lower⟩ := endpoint
  have readF : cN.acctOrEmpty pflKey = f := by simp only [Chain.acctOrEmpty, hf]
  have fit : cap0 < 2 ^ 64 := Nat.lt_of_le_of_lt lower (UInt64.toNat_lt _)
  have amountNat : (UInt64.ofNat cap0).toNat = cap0 := Nat.mod_eq_of_lt fit
  have total : cap0 ≤ (dexOf d).totalCapital.toNat := by
    simpa only [Chain.acctOrEmpty, hd] using Nat.le_trans backing.1 backing.2
  have noOv : ((pflOf f).capital.toNat - (UInt64.ofNat cap0).toNat) +
      (pflOf f).totalLockedMm.toNat < 2 ^ 64 := by
    rw [lock, UInt64.toNat_zero, Nat.add_zero]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt64.toNat_lt _)
  have imOk : (pflOf f).totalIm.toNat ≤
      ((pflOf f).capital.toNat - (UInt64.ofNat cap0).toNat) + (pflOf f).totalLockedMm.toNat := by
    rw [im, UInt64.toNat_zero]
    exact Nat.zero_le _
  have flatU : ∀ j : UInt64, j.toNat < 8 →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT :=
    fun j hj => flat8 ⟨j.toNat, hj⟩
  obtain ⟨_, _, _, _, _, _, t, cOut, disp, commit, hScoped, _, inv, frozen, rules, _, _,
      _, f', vlt', dst', _, hf', hv', hdst', _, _, capital, vault, dest⟩ :=
    TypedMigrationBounty.bounty_core_frozen_and_withdraw_to_migrate w scope h0
      pflKey ownerKey destKey mintKey tokKey d f dst mnt vlt (withdrawIx (UInt64.ofNat cap0))
      (UInt64.ofNat cap0) hOwnerSign hSeedDom bounds distinct hd hf hdst hmnt hvlt
      (withdrawIx_op _) (by simp) (withdrawIx_amount _) (by simpa only [amountNat] using positive)
      live.1 live.2.1 live.2.2 ⟨dex, owner⟩ tokId dexMint flatU
      (by simpa only [amountNat, pflOf] using lower) noOv imOk
      (by simpa only [amountNat, dexOf] using total) splOwn splSz mintInit mintDec destSt destMint
      vaultNN destNN (by simpa only [amountNat] using splNoOv) pda
  refine ⟨withdrawIx (UInt64.ofNat cap0), rfl, ?_, t, cOut, disp, commit, hScoped,
    inv, frozen, rules, f', vlt', dst', hf', hv', hdst', ?_, vault, dest⟩
  · exact Nat.le_of_eq amountNat.symm
  · simpa only [readF, pflOf] using capital

end Percolator.Verify.TypedCoreUnconditionalExit
#audit_namespace "Percolator.Verify.TypedCoreUnconditionalExit."
