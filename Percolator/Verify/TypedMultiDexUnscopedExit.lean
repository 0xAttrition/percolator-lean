import Percolator.Verify.TypedGenesisFlatExit
import Percolator.Verify.TypedMarketSumsTrace
import LeanSVM.Verify.Hygiene

/-!
# Multi-DEX exit without the vault-scope premise (percolator-lean#80)
`MultiDexSeedDomain` covers the vault seeds of the DEXes in `dexSet`. `Type` histories recurse before erasure. -/
namespace Percolator.Verify.TypedMultiDexUnscopedExit
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference TypedChainSums
open TypedOutageExit TypedSimpleWire TypedCoreOwnerScopedNi TypedFrozenAndGenesis

/-- `w`'s DEX is in `dexSet`, and every DEX of `dexSet` has all 256 bump seeds in `w.vaultSeedDomain`. -/
def MultiDexSeedDomain (w : TypedWorld) (dexSet : List Pubkey) : Prop :=
  w.dexKey ∈ dexSet ∧ ∀ d ∈ dexSet, ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT d bump)

inductive MultiDexStep (w : TypedWorld) (dexSet : List Pubkey) : AccountDb → AccountDb → List Pubkey → Type where
  | tick {c c' : AccountDb} (hs : c.slot.toNat ≤ c'.slot.toNat) (ha : c'.accts = c.accts) :
      MultiDexStep w dexSet c c' []
  | externalTx {c c' : AccountDb} (ext : Pubkey) (ne : ext ≠ w.progId)
      (h : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
      MultiDexStep w dexSet c c' []
  | targetTx {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas sg ix) (hS : ∀ k ∈ sg, w.allowedSigners k ∧ ¬ w.isOffCurve k)
      (hc : c' = executeChainTxn c w.progId Core.dispatch metas sg ix)
      (hm : ∀ hi : 0 < metas.length, (metas[0]'hi).key ∈ dexSet) : MultiDexStep w dexSet c c' sg
  | inboundCpi {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas sg ix) (hS : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hc : c' = executeChainTxn c w.progId Core.dispatch metas sg ix)
      (hm : ∀ hi : 0 < metas.length, (metas[0]'hi).key ∈ dexSet) : MultiDexStep w dexSet c c' sg
  | matcherTx {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (cpi : VerifyCpiHandler) (pol : CpiPolicyAgave w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi) (g : True)
      (hB : AgaveTxBounds c metas sg ix) (hS : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hc : c' = executeChainTxnWithCpi c w.progId Core.dispatch metas sg ix cpi)
      (hm : ∀ hi : 0 < metas.length, (metas[0]'hi).key ∈ dexSet) : MultiDexStep w dexSet c c' sg

theorem MultiDexStep.toAgaveStep {w : TypedWorld} {dexSet : List Pubkey} {c c' : AccountDb}
    {sg : List Pubkey} (s : MultiDexStep w dexSet c c' sg) : w.Step c c' sg := by
  cases s with
  | tick hs ha => exact ProgramAgaveStep.tick hs ha
  | externalTx ext ne h => exact ProgramAgaveStep.externalTx ext ne h
  | targetTx metas sg ix hB hS hc _ =>
    subst hc
    exact ProgramAgaveStep.targetTx _ metas sg ix hB hS
  | inboundCpi metas sg ix hB hS hc _ =>
    subst hc
    exact ProgramAgaveStep.inboundCpi _ metas sg ix hB hS
  | matcherTx metas sg ix cpi pol _ g hB hS hc _ =>
    subst hc
    exact ProgramAgaveStep.matcherTx _ metas sg ix cpi pol g hB hS

theorem MultiDexStep.toVaultScopedStep {w : TypedWorld} {dexSet : List Pubkey} (hD : MultiDexSeedDomain w dexSet)
    {c c' : AccountDb} {sg : List Pubkey} (s : MultiDexStep w dexSet c c' sg) : VaultScopedStep w s.toAgaveStep := by
  cases s with
  | tick hs ha => exact .tick hs ha
  | externalTx ext ne h => exact .external ext ne h
  | targetTx metas sg ix hB hS hc hm =>
    subst hc
    exact .targetTx hB hS fun o _ _ _ _ hi bump => hD.2 _ (hm hi) bump
  | inboundCpi metas sg ix hB hS hc hm =>
    subst hc
    exact .inboundCpi hB hS fun o _ _ _ _ hi bump => hD.2 _ (hm hi) bump
  | matcherTx metas sg ix cpi pol h22 g hB hS hc hm =>
    subst hc
    exact .matcherTx pol h22 g hB hS fun o _ _ _ _ hi bump => hD.2 _ (hm hi) bump

/-- Concrete data-valued multi-DEX history of `MultiDexStep`s. -/
inductive MultiDexHistory (w : TypedWorld) (dexSet : List Pubkey) : AccountDb → AccountDb → Type where
  | refl (c : AccountDb) : MultiDexHistory w dexSet c c
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} (pre : MultiDexHistory w dexSet c0 c1)
      (st : MultiDexStep w dexSet c1 c2 sg) : MultiDexHistory w dexSet c0 c2

theorem MultiDexHistory.toAgaveTrace {w : TypedWorld} {dexSet : List Pubkey} {c0 cN : AccountDb}
    (h : MultiDexHistory w dexSet c0 cN) : w.AgaveTrace c0 cN := by
  induction h with
  | refl => exact ProgramAgaveTrace.refl _
  | step _ st ih => exact ProgramAgaveTrace.step ih st.toAgaveStep

theorem MultiDexHistory.toVaultScopedTrace {w : TypedWorld} {dexSet : List Pubkey} (hD : MultiDexSeedDomain w dexSet)
    {c0 cN : AccountDb} (hist : MultiDexHistory w dexSet c0 cN) : VaultScopedTrace w hist.toAgaveTrace := by
  induction hist with
  | refl => exact .refl _
  | step pre st ih =>
    exact VaultScopedTrace.step (tr := pre.toAgaveTrace) (h := st.toAgaveStep) ih (st.toVaultScopedStep hD)

def OwnerScopedStep.UsesDexSet {w : TypedWorld} {ownerKey pflKey : Pubkey} {c c' : AccountDb}
    {sg : List Pubkey} (dexSet : List Pubkey) : OwnerScopedStep w ownerKey pflKey c c' sg → Prop
  | .tick .. | .externalTx .. => True
  | .targetTx metas .. | .inboundCpi metas .. | .matcherTx metas .. =>
    ∀ hi : 0 < metas.length, (metas[0]'hi).key ∈ dexSet

/-- Every step of an owner-scoped history uses `dexSet` (recursion on the `Type` history). -/
def OwnerScopedHistory.UsesDexSet {w : TypedWorld} {ownerKey pflKey : Pubkey} {c0 cN : AccountDb}
    (dexSet : List Pubkey) : OwnerScopedHistory w ownerKey pflKey c0 cN → Prop
  | .refl _ => True
  | .step pre st => OwnerScopedHistory.UsesDexSet dexSet pre ∧ OwnerScopedStep.UsesDexSet dexSet st

theorem OwnerScopedStep.toVaultScopedStep_of_usesDexSet {w : TypedWorld} {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {ownerKey pflKey : Pubkey} {c c' : AccountDb}
    {sg : List Pubkey} (st : OwnerScopedStep w ownerKey pflKey c c' sg)
    (hU : OwnerScopedStep.UsesDexSet dexSet st) : VaultScopedStep w st.toAgaveStep := by
  cases st with
  | tick hs ha => exact .tick hs ha
  | externalTx ext ne h => exact .external ext ne h
  | targetTx metas sg ix hB hS hc _ =>
    subst hc
    exact .targetTx hB hS fun o _ _ _ _ hi bump => hD.2 _ (hU hi) bump
  | inboundCpi metas sg ix hB hS hc _ =>
    subst hc
    exact .inboundCpi hB hS fun o _ _ _ _ hi bump => hD.2 _ (hU hi) bump
  | matcherTx metas sg ix cpi pol h22 g hB hS hc _ =>
    subst hc
    exact .matcherTx pol h22 g hB hS fun o _ _ _ _ hi bump => hD.2 _ (hU hi) bump

theorem OwnerScopedHistory.toVaultScopedTrace_of_usesDexSet {w : TypedWorld} {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {ownerKey pflKey : Pubkey} {c0 cN : AccountDb}
    (history : OwnerScopedHistory w ownerKey pflKey c0 cN)
    (hU : OwnerScopedHistory.UsesDexSet dexSet history) : VaultScopedTrace w history.toAgaveTrace := by
  induction history with
  | refl => exact .refl _
  | step pre st ih =>
    obtain ⟨hPre, hSt⟩ := hU
    exact VaultScopedTrace.step (tr := pre.toAgaveTrace) (h := st.toAgaveStep) (ih hPre)
      (OwnerScopedStep.toVaultScopedStep_of_usesDexSet hD st hSt)

/-- For `otherDex ∈ dexSet` other than `w.dexKey`, no bump derives `w.vaultKey`. -/
theorem foreign_dex_in_set_cannot_derive_vault (w : TypedWorld) {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {otherDex : Pubkey} (hIn : otherDex ∈ dexSet) (hOther : otherDex ≠ w.dexKey)
    (bump : UInt8) :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherDex bump) (pubkeyToBytes w.progId) ≠ pubkeyToBytes w.vaultKey :=
  fun hEq => hOther (w.vaultPdaTargetSeedUnique otherDex bump (hD.2 _ hIn bump) hEq).1

/-- Any concrete step preserves the invariant, frozen authorities, rules and `w.dexKey`'s sums. -/
theorem multiDex_step_preserves_world_and_sums (w : TypedWorld) {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {c c' : AccountDb} {sg : List Pubkey} (step : MultiDexStep w dexSet c c' sg)
    (hInv : w.Inv c) : w.Inv c' ∧ w.Frozen c c' ∧ RulesFrozen w.progId w.dexKey c c' ∧
      (PortfolioSums w.progId c w.dexKey → PortfolioSums w.progId c' w.dexKey) := by
  obtain ⟨_, typed⟩ := (step.toVaultScopedStep hD).typed
  have facts := typed.facts (TypedComposition.waveHandlers w) hInv
  exact ⟨facts.1, facts.2.1, market_rules_frozen_step typed hInv,
    TypedPortfolioSumsTrace.typedChainStep_preserves_portfolioSums typed hInv⟩

/-- From clean genesis, any concrete `MultiDexHistory` keeps the invariant, frozen authorities, rules and sums. -/
theorem multiDex_agaveTrace_from_genesis_inv_and_sums (w : TypedWorld) {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1) (hist : MultiDexHistory w dexSet c1 cN) :
    w.Inv cN ∧ w.Frozen c1 cN ∧ RulesFrozen w.progId w.dexKey c1 cN ∧ PortfolioSums w.progId cN w.dexKey := by
  have scope := hist.toVaultScopedTrace hD
  have start := TypedGenesisReachable.genesis_initDex_establishes_fullInv w genesis step
  have sums := (TypedPortfolioSumsTrace.programAgaveTrace_portfolioSums_from_genesis w genesis step scope).2
  have pres := TypedComposition.programAgaveTrace_preserves_globalInv w scope start.1
  exact ⟨pres.1, pres.2, market_rules_frozen_trace w scope start.1, sums⟩

/-- **P0.2.** From clean genesis, after any covered concrete `MultiDexHistory`, every live portfolio of
`w.dexKey` is individually backed by the SPL vault: `capital + totalLockedMm ≤ splVault`. -/
theorem multiDex_portfolio_le_vault_from_genesis (w : TypedWorld) {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1) (hist : MultiDexHistory w dexSet c1 cN)
    {key : Pubkey} {a : ChainAcct} (live : PortfolioAt w.progId w.dexKey cN key a) :
    (pflOf a).capital.toNat + (pflOf a).totalLockedMm.toNat ≤ (cN.acctOrEmpty w.vaultKey).splAmount.toNat :=
  (TypedMarketSumsTrace.programAgaveTrace_preserves_fullInv w (hist.toVaultScopedTrace hD)
    (TypedGenesisReachable.genesis_initDex_establishes_fullInv w genesis step)).portfolio_le_vault live

/-- Flat `Core.dispatch` withdrawal from clean genesis after `dexSet`-only prefix and suffix (given `hD`). -/
theorem multiDex_core_flat_withdraw_from_genesis
    (w : TypedWorld) {dexSet : List Pubkey} (hD : MultiDexSeedDomain w dexSet)
    {c0 c1 cMid cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    (hist1 : MultiDexHistory w dexSet c1 cMid) (pflKey ownerKey destKey mintKey' tokKey : Pubkey)
    (cap0 : Nat) (history : OwnerScopedHistory w ownerKey pflKey cMid cN)
    (hU2 : OwnerScopedHistory.UsesDexSet dexSet history)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cMid pflKey cap0) (positive : 0 < cap0)
    (d dst mnt vlt : ChainAcct) (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey' w.vaultKey tokKey)
      [ownerKey] (withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital))
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey', w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hdst : cN.accts destKey = some dst)
    (hmnt : cN.accts mintKey' = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (tokId : tokKey = splTokenProgId) (dexMint : (dexOf d).quoteMint = mintKey')
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1) (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals)
    (destSt : byteArrayRead dst.data 108 = 1) (destMint : byteArrayReadPubkey dst.data 0 = mintKey')
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + (pflOf (cN.acctOrEmpty pflKey)).capital.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    let amount := (pflOf (cN.acctOrEmpty pflKey)).capital
    cap0 ≤ amount.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb), Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey' w.vaultKey tokKey)
          [ownerKey] (withdrawIx amount) w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey' w.vaultKey tokKey) [ownerKey] t ∧
      w.Inv cOut ∧ w.Frozen c1 cOut ∧ RulesFrozen w.progId w.dexKey c1 cOut ∧ ∃ (f' vlt' dst' : ChainAcct),
        cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
        cOut.accts destKey = some dst' ∧ (pflOf f').capital = 0 ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount :=
  TypedGenesisFlatExit.core_unconditional_flat_withdraw_from_genesis w genesis step (hist1.toVaultScopedTrace hD)
    pflKey ownerKey destKey mintKey' tokKey cap0 history
    (OwnerScopedHistory.toVaultScopedTrace_of_usesDexSet hD history hU2) flat positive d dst mnt vlt hOwnerSign
    (hD.2 _ hD.1) bounds distinct hd hdst hmnt hvlt tokId dexMint splOwn splSz mintInit mintDec destSt destMint
    vaultNN destNN splNoOv pda

def foreignDex : Pubkey := ⟨1, 2, 3, 4⟩

private def foreignBumpCheck (bump : UInt8) : Bool :=
  LeanSVM.Verify.createProgramAddress (pda3SeedsBytes TAG_DEX_VAULT foreignDex bump)
    concreteTypedWorld.progId != concreteTypedWorld.vaultKey

private theorem foreignBumps_checked :
    (List.range 256).all (fun n => foreignBumpCheck (UInt8.ofNat n)) = true := by decide +kernel

/-- `concreteTypedWorld` with the seed domain widened to all 256 bumps of both DEXes (512 seeds). The
    kernel checks that no foreign-DEX bump derives the vault. -/
def concreteMultiDexWorld : TypedWorld :=
  { concreteTypedWorld with
    vaultSeedDomain := fun seeds => ∃ d ∈ [concreteTypedWorld.dexKey, foreignDex], ∃ bump : UInt8,
      seeds = pda3SeedsBytes TAG_DEX_VAULT d bump
    hVaultInDomain := ⟨_, List.mem_cons_self .., _, rfl⟩
    hVaultUnique := by
      rintro _ ⟨d, hd, bump, rfl⟩ hDer
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact concreteTypedWorld.hVaultUnique _ ⟨bump, rfl⟩ hDer
      · obtain rfl := List.mem_singleton.mp hd'
        have checked := List.all_eq_true.mp foreignBumps_checked bump.toNat
          (List.mem_range.mpr bump.toNat_lt)
        have hKey : LeanSVM.Verify.createProgramAddress (pda3SeedsBytes TAG_DEX_VAULT foreignDex bump)
            concreteTypedWorld.progId = concreteTypedWorld.vaultKey := by
          unfold LeanSVM.Verify.createProgramAddress
          rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
        simp [foreignBumpCheck, hKey] at checked }

theorem concreteMultiDexWorld_satisfies_domain : MultiDexSeedDomain concreteMultiDexWorld
    [concreteTypedWorld.dexKey, foreignDex] ∧ foreignDex ≠ concreteMultiDexWorld.dexKey :=
  ⟨⟨List.mem_cons_self .., fun d hd bump => ⟨d, hd, bump, rfl⟩⟩, by decide⟩

end Percolator.Verify.TypedMultiDexUnscopedExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMultiDexUnscopedExit."
