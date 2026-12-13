import Percolator.Verify.TypedCoreUnconditionalExit
import LeanSVM.Verify.Hygiene

/-!
# Multi-DEX isolation (percolator-lean#80)

Anyone may create another `Dex` on the same program id. A Core transaction whose slot-0 DEX is
`otherDex ≠ w.dexKey` cannot touch `w`:
* **PDA separation** (`foreign_pda_cannot_sign_vault`): the other DEX's vault-PDA seeds differ from
  `w`'s (`pda3SeedsBytes_injective` through `vaultPdaTargetSeedUnique`), so it cannot sign out of
  `w.vaultKey`.
* **Writable-account binding** (`ForeignBound`): sufficient frame hypothesis requiring every
  **writable** meta account to avoid `w.dexKey` / `w.vaultKey`, to have pre- and post-images not
  bound to `w.dexKey`, and to keep retired accounts retired. Read-only metas may freely overlap
  (e.g. a read-only `oracleAuth` in `CreateMarket`), since `commitTx` never modifies read-only
  accounts (`commitTx_readOnly_eq`). Discharging `ForeignBound` per opcode from `requireDexM` /
  `requireDexP` and handler write footprints is handled in Part 2.
-/

namespace Percolator.Verify.TypedMultiDexIsolation
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference TypedChainSums
open TypedCoreUnconditionalExit TypedOutageExit

/-- The account is neither a `w`-bound market nor a `w`-bound portfolio. -/
def NotWBound (w : TypedWorld) (a : ChainAcct) : Prop :=
  ¬ (IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) ∧ ¬ (IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey)

/-- Sufficient writable-meta frame for a transaction on another DEX: writable metas avoid `w`'s DEX
and vault, have pre- and post-images not `w`-bound, and keep retired accounts retired. Read-only
metas may overlap arbitrarily because `commitTx` leaves them unchanged. -/
structure ForeignBound (w : TypedWorld) (metas : List TxAccMeta) (c c' : AccountDb) : Prop where
  disjoint : ∀ m ∈ metas, m.isWritable = true → m.key ≠ w.dexKey ∧ m.key ≠ w.vaultKey
  pre : ∀ m ∈ metas, m.isWritable = true → ∀ a, c.accts m.key = some a → NotWBound w a
  post : ∀ m ∈ metas, m.isWritable = true → ∀ a, c'.accts m.key = some a → NotWBound w a
  retired : ∀ m ∈ metas, m.isWritable = true → ∀ a, c.accts m.key = some a → IsRetiredAcct w.progId a →
    ∃ a', c'.accts m.key = some a' ∧ IsRetiredAcct w.progId a'

/-- A successful Core transaction whose slot-0 DEX is `otherDex ≠ w.dexKey`. -/
inductive ForeignStep (w : TypedWorld) : AccountDb → AccountDb → Prop where
  | mk (c : AccountDb) (otherDex : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (sPost : SvmState) (hOther : otherDex ≠ w.dexKey)
      (hFirst : ∀ h : 0 < metas.length, (metas[0]'h).key = otherDex)
      (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (hB : ForeignBound w metas c (commitTx c metas signers sPost)) :
      ForeignStep w c (commitTx c metas signers sPost)

/-- An unrelated DEX's vault-PDA seed (any bump) cannot derive `w.vaultKey`. -/
theorem foreign_pda_cannot_sign_vault (w : TypedWorld) {otherDex : Pubkey} (hOther : otherDex ≠ w.dexKey)
    (bump : UInt8) (hDom : w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT otherDex bump)) :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherDex bump) (pubkeyToBytes w.progId) ≠
      pubkeyToBytes w.vaultKey :=
  fun hEq => hOther (w.vaultPdaTargetSeedUnique otherDex bump hDom hEq).1

/-- Seeds of distinct DEXes are distinct for every pair of bumps. -/
theorem foreign_vault_seeds_ne {w : TypedWorld} {otherDex : Pubkey} (hOther : otherDex ≠ w.dexKey)
    (b1 b2 : UInt8) :
    pda3SeedsBytes TAG_DEX_VAULT otherDex b1 ≠ pda3SeedsBytes TAG_DEX_VAULT w.dexKey b2 :=
  fun h => hOther (pda3SeedsBytes_injective h).2.1

/-- `commitTx` leaves every account that is not a writable meta unchanged. -/
theorem commit_frame {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
    {k : Pubkey} (h : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k) :
    (commitTx c metas signers sPost).accts k = c.accts k :=
  commitTx_readOnly_eq _ _ _ _ (by
    unfold metaIsWritable
    simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    exact fun m hm hk hw => absurd hk (h m hm hw))

private theorem split_key (metas : List TxAccMeta) (k : Pubkey) :
    (∀ m ∈ metas, m.isWritable = true → m.key ≠ k) ∨ ∃ m ∈ metas, m.isWritable = true ∧ m.key = k :=
  Classical.byCases (fun h : ∃ m ∈ metas, m.isWritable = true ∧ m.key = k => .inr h)
    fun h => .inl fun m hm hw e => h ⟨m, hm, hw, e⟩

private theorem acctOrEmpty_congr {c c' : AccountDb} {k : Pubkey} (h : c'.accts k = c.accts k) :
    c'.acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [h]

private theorem credit_zero {w : TypedWorld} {db : AccountDb} {k : Pubkey}
    (h : ∀ a, db.accts k = some a → NotWBound w a) : portfolioCreditAt w.progId w.dexKey db k = 0 := by
  unfold portfolioCreditAt accountCreditAt
  cases ha : db.accts k with
  | none => rfl
  | some a => simp [(h a ha).2]

/-- A Core transaction on another DEX preserves `w`'s invariant, rules, ledger, sums and flat portfolios. -/
theorem multiDex_other_dex_preserves_world {w : TypedWorld} {c c' : AccountDb}
    (hs : ForeignStep w c c') (h : w.Inv c) :
    w.Inv c' ∧ w.Frozen c c' ∧ w.splBal c' = w.splBal c ∧ w.vaultBal c' = w.vaultBal c ∧
    (PortfolioSums w.progId c w.dexKey → PortfolioSums w.progId c' w.dexKey) ∧
    ∀ (ownerKey pflKey : Pubkey) (n : Nat),
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey n →
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c' pflKey n := by
  cases hs with
  | mk _ metas signers _ _ sPost _ _ _ B =>
  have hfd := commit_frame (c := c) (signers := signers) (sPost := sPost) (k := w.dexKey)
    fun m hm hw => (B.disjoint m hm hw).1
  have hfv := commit_frame (c := c) (signers := signers) (sPost := sPost) (k := w.vaultKey)
    fun m hm hw => (B.disjoint m hm hw).2
  have inPre : ∀ {k a}, c.accts k = some a → ¬ NotWBound w a →
      ∀ m ∈ metas, m.isWritable = true → m.key ≠ k :=
    fun hk hb m hm hw e => hb (B.pre m hm hw _ (e ▸ hk))
  have inPost : ∀ {k a}, (commitTx c metas signers sPost).accts k = some a → ¬ NotWBound w a →
      ∀ m ∈ metas, m.isWritable = true → m.key ≠ k :=
    fun hk hb m hm hw e => hb (B.post m hm hw _ (e ▸ hk))
  have bMk : ∀ {a}, IsMktAcct w.progId a → (mktOf a).dex = w.dexKey → ¬ NotWBound w a :=
    fun hl hd hn => hn.1 ⟨hl, hd⟩
  have bPf : ∀ {a}, IsPflAcct w.progId a → (pflOf a).dex = w.dexKey → ¬ NotWBound w a :=
    fun hl hd hn => hn.2 ⟨hl, hd⟩
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := h
  have hSpl : w.splBal (commitTx c metas signers sPost) = w.splBal c := by
    unfold TypedWorld.splBal
    rw [acctOrEmpty_congr hfv]
  have hVal : w.vaultBal (commitTx c metas signers sPost) = w.vaultBal c := by
    unfold TypedWorld.vaultBal
    rw [acctOrEmpty_congr hfd]
  refine ⟨⟨dA, vA, hfd.trans hD, hDl, hVk, hBk, hfv.trans hV, hVi, hMint, hOwn, hDel, hBack,
      fun k a h2 hl hd => hMk k a ((commit_frame (inPost h2 (bMk hl hd))).symm.trans h2) hl hd,
      fun k a h2 hl hd => hPf k a ((commit_frame (inPost h2 (bPf hl hd))).symm.trans h2) hl hd⟩,
    ⟨fun dA2 h1 hl => ⟨dA2, hfd.trans h1, hl, rfl, rfl⟩,
     fun k a h1 hl hd => ⟨a, (commit_frame (inPre h1 (bMk hl hd))).trans h1, Or.inl ⟨hl, hd, rfl⟩⟩,
     fun k a h1 hr => ?_⟩, hSpl, hVal, ?_, ?_⟩
  · rcases split_key metas k with hk | ⟨m, hm, hw, e⟩
    · exact ⟨a, (commit_frame hk).trans h1, hr⟩
    · subst e
      exact B.retired m hm hw a h1 hr
  · rintro ⟨keys, nd, hp, hsum⟩
    have hcr : portfolioCreditAt w.progId w.dexKey (commitTx c metas signers sPost) =
        portfolioCreditAt w.progId w.dexKey c := by
      funext k
      rcases split_key metas k with hk | ⟨m, hm, hw, e⟩
      · unfold portfolioCreditAt accountCreditAt
        rw [commit_frame hk]
      · subst e
        rw [credit_zero (B.post m hm hw), credit_zero (B.pre m hm hw)]
    refine ⟨keys, nd, fun k a ⟨h2, hl, hd⟩ => hp k a ⟨?_, hl, hd⟩, ?_⟩
    · exact (commit_frame (inPost h2 (bPf hl hd))).symm.trans h2
    · rw [hcr, acctOrEmpty_congr hfd]
      exact hsum
  · rintro ownerKey pflKey n ⟨a, ha, hl, hd, rest⟩
    exact ⟨a, (commit_frame (inPre ha (bPf hl hd))).trans ha, hl, hd, rest⟩

/-- One step of an interleaved trace: a `w`-scoped Agave step not signed by the exiting owner,
a foreign-DEX Core transaction, or an idle step. -/
inductive UnscopedCoreStep (w : TypedWorld) (ownerKey : Pubkey) : AccountDb → AccountDb → Prop where
  | inWorld {c c' : AccountDb} {sg : List Pubkey} (h : w.Step c c' sg) (scope : VaultScopedStep w h)
      (absent : ownerKey ∉ sg) : UnscopedCoreStep w ownerKey c c'
  | foreign {c c' : AccountDb} (f : ForeignStep w c c') : UnscopedCoreStep w ownerKey c c'
  | idle (c : AccountDb) : UnscopedCoreStep w ownerKey c c

/-- Arbitrary interleaving of `w` transactions, any number of other DEXes, external and idle steps. -/
inductive MultiDexTrace (w : TypedWorld) (ownerKey : Pubkey) : AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : MultiDexTrace w ownerKey c c
  | step {c0 c1 c2 : AccountDb} (tr : MultiDexTrace w ownerKey c0 c1) (s : UnscopedCoreStep w ownerKey c1 c2) :
      MultiDexTrace w ownerKey c0 c2

theorem multiDexTrace_preserves_inv_and_flat_exit {w : TypedWorld} (H : WaveHandlers w) {ownerKey : Pubkey}
    {c0 cN : AccountDb} (tr : MultiDexTrace w ownerKey c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN ∧ ∀ (pflKey : Pubkey) (n : Nat),
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey n →
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cN pflKey n := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _, fun _ _ f => f⟩
  | step _ s ih =>
    obtain ⟨hI, hF, hFl⟩ := ih
    cases s with
    | inWorld h scope absent =>
      obtain ⟨k, hk⟩ := scope.typed
      have hf := hk.facts H hI
      exact ⟨hf.1, hF.trans hf.2.1, fun p n f => agaveStep_preserves_flat_nondelegated scope absent (hFl p n f)⟩
    | foreign f =>
      obtain ⟨hI', hF', -, -, -, hFl'⟩ := multiDex_other_dex_preserves_world f hI
      exact ⟨hI', hF.trans (hF'), fun p n fl => hFl' _ _ _ (hFl p n fl)⟩
    | idle => exact ⟨hI, hF, hFl⟩

/-- Foreign-DEX interleaving does not stop the owner's flat portfolio from withdrawing in full. -/
theorem multiDexTrace_flat_exit
    (w : TypedWorld) (H : WaveHandlers w) {c0 cN : AccountDb} (pflKey ownerKey destKey mintKey tokKey : Pubkey)
    (tr : MultiDexTrace w ownerKey c0 cN) (h0 : w.Inv c0) (cap0 : Nat)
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
    cap0 ≤ amount.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
          [ownerKey] (withdrawIx amount) w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] t ∧ w.Inv cOut ∧ w.Frozen c0 cOut ∧
      ∃ (f' vlt' dst' : ChainAcct), cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
        cOut.accts destKey = some dst' ∧ (pflOf f').capital = 0 ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  obtain ⟨hI, hF, hFl⟩ := multiDexTrace_preserves_inv_and_flat_exit H tr h0
  obtain ⟨_, rfl, hcap, t, cOut, hrun, hOut, -, hI', hF', -, rest⟩ :=
    core_unconditional_flat_withdraw_exists_ix w (tr := ProgramAgaveTrace.refl cN)
      (VaultScopedTrace.refl cN) hI pflKey ownerKey destKey mintKey tokKey cap0
      (NoOwnerSignTrace.refl cN) (hFl pflKey cap0 flat) positive sums d dst mnt vlt hOwnerSign hSeedDom
      bounds distinct hd hdst hmnt hvlt tokId dexMint splOwn splSz mintInit mintDec destSt destMint
      vaultNN destNN splNoOv pda
  exact ⟨hcap, t, cOut, hrun, hOut, hI', hF.trans hF', rest⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMultiDexIsolation."

end Percolator.Verify.TypedMultiDexIsolation
