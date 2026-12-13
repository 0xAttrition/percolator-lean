import Percolator.Verify.TypedCoreUnconditionalExit

namespace Percolator.Verify.TypedCoreOwnerScopedNi
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open TypedOutageExit TypedChainSums TypedSimpleWire TypedCoreUnconditionalExit TypedFrozenAndGenesis

/-- Per-transaction premise for a Core (`progId`) transaction: either the owner did not sign,
or the protected portfolio is not writable in `metas` (including when it is absent from `metas`,
or passed read-only; `commitTx_readOnly_eq` preserves read-only accounts byte-for-byte). -/
def CoreTxDisjointFromPortfolio (pflKey : Pubkey) (metas : List TxAccMeta)
    (signers : List Pubkey) (ownerKey : Pubkey) : Prop :=
  ownerKey ∉ signers ∨ ∀ m ∈ metas, m.isWritable = true → m.key ≠ pflKey

/-- Concrete data-valued (`Type`) owner-scoped Agave step (avoiding `Prop`-valued trace proof
irrelevance): ticks, arbitrary foreign-program transactions (`ext ≠ w.progId`, where Solana's
owner-isolation model `AgaveExternalIxStep` preserves `progId`-owned accounts unconditionally),
and Core / CPI / matcher transactions satisfying `CoreTxDisjointFromPortfolio` (even when
`ownerKey ∈ signers` on another portfolio or market!). -/
inductive OwnerScopedStep (w : TypedWorld) (ownerKey pflKey : Pubkey) :
    AccountDb → AccountDb → List Pubkey → Type where
  | tick {c c' : AccountDb} (hs : c.slot.toNat ≤ c'.slot.toNat) (ha : c'.accts = c.accts) :
      OwnerScopedStep w ownerKey pflKey c c' []
  | externalTx {c c' : AccountDb} (ext : Pubkey) (ne : ext ≠ w.progId)
      (h : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
      OwnerScopedStep w ownerKey pflKey c c' []
  | targetTx {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas sg ix) (hS : ∀ k ∈ sg, w.allowedSigners k ∧ ¬ w.isOffCurve k)
      (hc : c' = executeChainTxn c w.progId Core.dispatch metas sg ix)
      (ok : CoreTxDisjointFromPortfolio pflKey metas sg ownerKey) :
      OwnerScopedStep w ownerKey pflKey c c' sg
  | inboundCpi {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas sg ix)
      (hS : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hc : c' = executeChainTxn c w.progId Core.dispatch metas sg ix)
      (ok : CoreTxDisjointFromPortfolio pflKey metas sg ownerKey) :
      OwnerScopedStep w ownerKey pflKey c c' sg
  | matcherTx {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (cpi : VerifyCpiHandler) (pol : CpiPolicyAgave w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi) (g : True)
      (hB : AgaveTxBounds c metas sg ix)
      (hS : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hc : c' = executeChainTxnWithCpi c w.progId Core.dispatch metas sg ix cpi)
      (ok : CoreTxDisjointFromPortfolio pflKey metas sg ownerKey) :
      OwnerScopedStep w ownerKey pflKey c c' sg

/-- Erase a concrete `OwnerScopedStep` to its underlying `w.Step`. -/
theorem OwnerScopedStep.toAgaveStep {w : TypedWorld} {ownerKey pflKey : Pubkey}
    {c c' : AccountDb} {sg : List Pubkey} (s : OwnerScopedStep w ownerKey pflKey c c' sg) :
    w.Step c c' sg := by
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

/-- A Core transaction where `pflKey` is not writable leaves its account record untouched. -/
private theorem exec_untouched {c : AccountDb} {progId pflKey : Pubkey} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (ro : ∀ m ∈ metas, m.isWritable = true → m.key ≠ pflKey) :
    (executeChainTxnWithCpi c progId Core.dispatch metas sg ix cpi).accts pflKey = c.accts pflKey := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId cpi) with
  | err _ _ => rfl
  | ok value post =>
    cases value
    refine commitTx_readOnly_eq c metas sg post ?_
    unfold metaIsWritable
    refine Bool.eq_false_iff.mpr fun any => ?_
    obtain ⟨m, hm, eq⟩ := List.any_eq_true.mp any
    obtain ⟨keyEq, wrEq⟩ := Bool.and_eq_true_iff.mp eq
    exact ro m hm wrEq (eq_of_beq keyEq)

private theorem flat_of_accts_at {p d o k : Pubkey} {db post : AccountDb}
    {n : Nat} (h : FlatNonDelegatedPortfolioAt p d o db k n) (eq : post.accts k = db.accts k) :
    FlatNonDelegatedPortfolioAt p d o post k n := by
  obtain ⟨a, ha, rest⟩ := h
  exact ⟨a, eq.trans ha, rest⟩

/-- Any single concrete `OwnerScopedStep` preserves the exact flat, nondelegated predicate with the
capital floor, even when the owner signed transactions on other portfolios, markets, or programs. -/
theorem flat_nondelegated_step_preserves_owner_scoped {w : TypedWorld} {c c' : AccountDb}
    {sg : List Pubkey} {ownerKey pflKey : Pubkey} {minCap : Nat}
    (sc : OwnerScopedStep w ownerKey pflKey c c' sg)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c' pflKey minCap := by
  cases sc with
  | tick _ eq => exact flat.of_accts_eq eq
  | externalTx _ ne ext => exact flat.of_external ne ext
  | targetTx _ _ _ bounds _ hc ok =>
    subst hc
    rcases ok with absent | ro
    · exact core_dispatch_preserves_flat_nondelegated flat absent bounds
        (defaultCpiHandler_satisfies_cpiPolicyAgave _)
        (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
    · exact flat_of_accts_at flat (exec_untouched ro)
  | inboundCpi _ _ _ bounds _ hc ok =>
    subst hc
    rcases ok with absent | ro
    · exact core_dispatch_preserves_flat_nondelegated flat absent bounds
        (defaultCpiHandler_satisfies_cpiPolicyAgave _)
        (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
    · exact flat_of_accts_at flat (exec_untouched ro)
  | matcherTx _ _ _ _ policy h22 _ bounds _ hc ok =>
    subst hc
    rcases ok with absent | ro
    · exact core_dispatch_preserves_flat_nondelegated flat absent bounds policy h22
    · exact flat_of_accts_at flat (exec_untouched ro)

/-- Concrete data-valued (`Type`) history of owner-scoped transactions. Each step is explicitly
witnessed as an `OwnerScopedStep` (no proof-irrelevance collapsing of intermediate transactions). -/
inductive OwnerScopedHistory (w : TypedWorld) (ownerKey pflKey : Pubkey) :
    AccountDb → AccountDb → Type where
  | refl (c : AccountDb) : OwnerScopedHistory w ownerKey pflKey c c
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey}
      (pre : OwnerScopedHistory w ownerKey pflKey c0 c1)
      (st : OwnerScopedStep w ownerKey pflKey c1 c2 sg) :
      OwnerScopedHistory w ownerKey pflKey c0 c2

/-- Erase a concrete `OwnerScopedHistory` to its underlying `w.AgaveTrace`. -/
theorem OwnerScopedHistory.toAgaveTrace {w : TypedWorld} {ownerKey pflKey : Pubkey}
    {c0 cN : AccountDb} (h : OwnerScopedHistory w ownerKey pflKey c0 cN) : w.AgaveTrace c0 cN := by
  induction h with
  | refl => exact ProgramAgaveTrace.refl _
  | step _ st ih => exact ProgramAgaveTrace.step ih st.toAgaveStep

/-- Arbitrary concrete history, including owner-signed transactions elsewhere, preserves the portfolio. -/
theorem flat_nondelegated_survives_owner_scoped_history {w : TypedWorld} {c0 cN : AccountDb}
    {ownerKey pflKey : Pubkey} {minCap : Nat}
    (history : OwnerScopedHistory w ownerKey pflKey c0 cN)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey minCap) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cN pflKey minCap := by
  induction history with
  | refl => exact flat
  | step _ st ih => exact flat_nondelegated_step_preserves_owner_scoped st ih

/-- `Prop`-level existence certificate: there exists a concrete `OwnerScopedHistory` between endpoints
(strictly generalizes `NoOwnerSignTrace`). -/
def OwnerScopedTrace (w : TypedWorld) (ownerKey pflKey : Pubkey) {c0 cN : AccountDb}
    (_tr : w.AgaveTrace c0 cN) : Prop :=
  Nonempty (OwnerScopedHistory w ownerKey pflKey c0 cN)

/-- The old owner-never-signs history embeds into `OwnerScopedTrace`. -/
theorem NoOwnerSignTrace.toScoped {w : TypedWorld} {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    {ownerKey : Pubkey} (pflKey : Pubkey) (_scope : VaultScopedTrace w tr)
    (h : NoOwnerSignTrace w ownerKey tr) :
    OwnerScopedTrace w ownerKey pflKey tr := by
  suffices aux : ∀ {cN : AccountDb} {tr : w.AgaveTrace c0 cN}, NoOwnerSignTrace w ownerKey tr →
      OwnerScopedTrace w ownerKey pflKey tr from aux h
  intro _ _ hist0
  induction hist0 with
  | refl => exact ⟨.refl _⟩
  | step _ absent sc ih =>
    obtain ⟨hist⟩ := ih
    cases sc with
    | tick hs ha => exact ⟨.step hist (.tick hs ha)⟩
    | external _ ne extStep => exact ⟨.step hist (.externalTx _ ne extStep)⟩
    | targetTx => exact ⟨.step hist (.targetTx _ _ _ ‹_› ‹_› rfl (Or.inl absent))⟩
    | inboundCpi => exact ⟨.step hist (.inboundCpi _ _ _ ‹_› ‹_› rfl (Or.inl absent))⟩
    | matcherTx pol h22 _ => exact ⟨.step hist (.matcherTx _ _ _ _ pol h22 ‹_› ‹_› ‹_› rfl (Or.inl absent))⟩

/-- Canonical full withdrawal after any concrete `OwnerScopedHistory` in which the owner kept signing
unrelated transactions (other portfolios or markets, read-only references, foreign programs). -/
theorem core_unconditional_flat_withdraw_with_owner_other_txs
    (w : TypedWorld) {c0 cN : AccountDb}
    (pflKey ownerKey destKey mintKey tokKey : Pubkey) (cap0 : Nat)
    (history : OwnerScopedHistory w ownerKey pflKey c0 cN)
    (scope : VaultScopedTrace w history.toAgaveTrace) (h0 : w.Inv c0)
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
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount :=
  ⟨withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital, rfl,
    core_full_flat_withdraw_of_endpoint w (tr := history.toAgaveTrace) scope h0 pflKey ownerKey destKey
      mintKey tokKey cap0 (flat_nondelegated_survives_owner_scoped_history history flat) positive sums d
      dst mnt vlt (withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital) hOwnerSign hSeedDom bounds distinct
      hd hdst hmnt hvlt (withdrawIx_op _) (by simp) (withdrawIx_amount _) tokId dexMint splOwn splSz
      mintInit mintDec destSt destMint vaultNN destNN splNoOv pda⟩

end Percolator.Verify.TypedCoreOwnerScopedNi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreOwnerScopedNi."
