import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultSpecs
namespace Percolator.Verify.TypedVaultWire
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultSpecs LeanSVM.Verify.AgaveAuto
section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
theorem not_mkt {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ Market.size.toNat := by decide) : ¬ IsMktAcct p a := fun hm => hne (h ▸ hm.2.1)
theorem not_pfl {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ portfolioLayout.totalSize.toNat := by decide) : ¬ IsPflAcct p a := fun hp => hne (h ▸ hp.2.1)
theorem not_retired {p : Pubkey} {a : ChainAcct} {m : UInt32} (h : byteArrayReadU32 a.data 0 = m)
    (hne : m ≠ MAGIC_CLOSED := by decide) : ¬ IsRetiredAcct p a := fun hr => hne (h ▸ hr.2.2)
/-- One present data slot rewritten in place. -/
theorem spl_eq_of_data_eq {a a' : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    (a'.isInitSplTokenV1 ↔ a.isInitSplTokenV1) ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount := by simp only [ChainAcct.isInitSplTokenV1,
  ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner, ChainAcct.splDelegateOpt, ChainAcct.splAmount, hO, hD,
  and_self]
/-- Everything `StepFacts` needs about one rewritten key (market / portfolio / frozen / retired clauses). -/
structure DirtyOK (w : TypedWorld) (c c' : AccountDb) (k : Pubkey) : Prop where
  mkt : ∀ a', c'.accts k = some a' → IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey → MktGlobalInv (mktOf a')
  pfl : ∀ a', c'.accts k = some a' → IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey → PflMmExact a'
  fmkt : ∀ a, c.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey → ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct w.progId a' ∧ (mktOf a').dex = w.dexKey ∧ mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct w.progId a')
  fret : ∀ a, c.accts k = some a → IsRetiredAcct w.progId a → ∃ a', c'.accts k = some a' ∧ IsRetiredAcct w.progId a'
/-- Specialize the invariant obligations to the accounts identified by their database lookups. -/
theorem DirtyOK.of_lookups {w : TypedWorld} {c postDb : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (old : c.accts k = some pre) (new : postDb.accts k = some post)
    (market : IsMktAcct w.progId post → (mktOf post).dex = w.dexKey → MktGlobalInv (mktOf post))
    (portfolio : IsPflAcct w.progId post → (pflOf post).dex = w.dexKey → PflMmExact post)
    (frozen : IsMktAcct w.progId pre → (mktOf pre).dex = w.dexKey → (IsMktAcct w.progId post ∧
      (mktOf post).dex = w.dexKey ∧ mktFrozenFields (mktOf post) = mktFrozenFields (mktOf pre)) ∨
      IsRetiredAcct w.progId post)
    (retired : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c postDb k where
  mkt _ h := Option.some.inj (new.symm.trans h) ▸ market
  pfl _ h := Option.some.inj (new.symm.trans h) ▸ portfolio
  fmkt _ h hm key := ⟨post, new, (Option.some.inj (old.symm.trans h) ▸ frozen) hm key⟩
  fret _ h hr := ⟨post, new, retired (Option.some.inj (old.symm.trans h) ▸ hr)⟩
/-- A dirty key whose pre/post accounts are neither market- nor portfolio-sized. -/
theorem DirtyOK.sized {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hMktPre : pre.data.size ≠ Market.size.toNat)
    (hMktPost : post.data.size ≠ Market.size.toNat) (hPflPost : post.data.size ≠ portfolioLayout.totalSize.toNat)
    (hRet : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c c' k :=
  .of_lookups hPre hPost (fun hm => (hMktPost hm.2.1).elim) (fun hp => (hPflPost hp.2.1).elim)
    (fun hm => (hMktPre hm.2.1).elim) hRet
/-- Dirty-key certificate for an untouched key whose database entry (if present) kept owner and bytes. -/
theorem DirtyOK.unchanged {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hKeep : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hKeepN : c.accts k = none → ∀ a', c'.accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) :
    DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  cases hk : c.accts k with
  | none =>
    exact ⟨fun a ha hm _ => ((not_mkt (sz := 0) (hKeepN hk a ha).2) hm).elim,
      fun a ha hp _ => ((not_pfl (sz := 0) (hKeepN hk a ha).2) hp).elim, by simp [hk], by simp [hk]⟩
  | some a =>
    obtain ⟨a', ha', owner, data⟩ := hKeep a hk
    have legs j : legOf a' j = legOf a j := congrArg (portfolioLayout.readSlotBytes · j) data
    exact .of_lookups hk ha' (by simpa only [IsMktAcct, mktOf, owner, data] using hMk k a hk)
      (by simpa only [IsPflAcct, PflMmExact, TypedChainComposition.legSum, pflOf, owner, data, legs] using hPf k a hk)
      (fun hm hd => .inl ⟨by simpa only [IsMktAcct, mktOf, owner, data] using hm,
        by simpa only [mktOf, data] using hd, by simp only [mktOf, data]⟩)
      fun hr => by simpa only [IsRetiredAcct, owner, data] using hr
/-- **Core**: a handler rewriting only `DirtyKeys` (with `DirtyOK`) whose DEX + vault post-state matches `hDV`
    satisfies `StepFacts`. -/
theorem stepFacts_core (hInv : w.Inv c) (DirtyKeys : Pubkey → Prop)
    (hOth : ∀ k a, ¬ DirtyKeys k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hOthN : ∀ k, ¬ DirtyKeys k → c.accts k = none →
      ∀ a', (commitTx c metas signers sPost).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)
    (hDirty : ∀ k, DirtyKeys k → DirtyOK w c (commitTx c metas signers sPost) k)
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) → vA.isInitSplTokenV1 →
      vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey → vA.splDelegateOpt = 0 →
      (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat → ∃ dA' vA',
      (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
      (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
      vA'.splMint = (dexOf dA').quoteMint ∧ vA'.splOwner = w.vaultKey ∧ vA'.splDelegateOpt = 0 ∧
      (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat ∧
      vA.splAmount.toNat + (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat + (dexOf dA).vaultBalance.toNat ∧
      (o.isOutflow = false → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, -, -⟩ := id hInv
  obtain ⟨dA', vA', hD', hDxl, hVk', hBk', hQm', hV', hVi', hMint', hOwn', hDel', hBack', hLed, hMono⟩ :=
    hDV dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  have checked (k : Pubkey) : DirtyOK w c (commitTx c metas signers sPost) k := by
    by_cases hd : DirtyKeys k
    · exact hDirty k hd
    · exact DirtyOK.unchanged hInv (hOth k · hd) (hOthN k hd)
  unfold StepFacts
  simp only [TypedWorld.splBal, TypedWorld.vaultBal, acctOrEmpty_eq_of_lookup hV', acctOrEmpty_eq_of_lookup hV,
    acctOrEmpty_eq_of_lookup hD', acctOrEmpty_eq_of_lookup hD]
  exact ⟨⟨dA', vA', hD', hDxl, hVk', hBk', hV', hVi', hMint', hOwn', hDel', hBack',
      fun k => (checked k).mkt, fun k => (checked k).pfl⟩,
    ⟨fun _ h _ => Option.some.inj (hD.symm.trans h) ▸ ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩,
      fun k => (checked k).fmkt, fun k => (checked k).fret⟩, hLed, hMono⟩
private theorem dirtyOK_token {c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hsz : pre.data.size = 165) (hsz' :
      post.data.size = 165) (hO : post.owner = pre.owner) (hM : byteArrayReadU32 post.data 0 = byteArrayReadU32
      pre.data 0) : DirtyOK w c c' k :=
  DirtyOK.sized hPre hPost (hsz ▸ by decide) (hsz' ▸ by decide) (hsz' ▸ by decide)
    fun hr => ⟨hO.trans hr.1, hsz' ▸ by decide, hM.trans hr.2.2⟩
section Transfer
variable {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
  {stSz : UInt64} {stMagic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
private theorem slot_eq_of_key {i : Fin 7} {key : Pubkey} {a : ChainAcct}
    (hit : b.key i = key) (old : c.accts key = some a) : b.acct i = a :=
  (congrArg c.acctOrEmpty hit).trans (acctOrEmpty_eq_of_lookup old)
private theorem different_sizes {i : Fin 7} {key : Pubkey} {a : ChainAcct} (old : c.accts key = some a)
    (left : (b.acct i).data.size = n) (right : a.data.size = m) (ne : n ≠ m) : b.key i ≠ key :=
  fun hit => ne (left.symm.trans (slot_eq_of_key hit old ▸ right))
private theorem vault_credit (P : SplPostGen b src dst mint amount sPost)
    (hOth : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    {v : ChainAcct} (lookup : c.accts w.vaultKey = some v) (init : v.isInitSplTokenV1)
    (d0 : b.key 0 ≠ w.vaultKey) (d1 : b.key 1 ≠ w.vaultKey) (dSrc : b.key src ≠ w.vaultKey) :
    ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isInitSplTokenV1 ∧
      v'.splMint = v.splMint ∧ v'.splOwner = v.splOwner ∧ v'.splDelegateOpt = v.splDelegateOpt ∧
      v'.splAmount.toNat = v.splAmount.toNat + if b.key dst = w.vaultKey then amount.toNat else 0 := by
  classical
  by_cases dest : b.key dst = w.vaultKey
  · obtain rfl : b.acct dst = v := slot_eq_of_key dest lookup
    obtain ⟨v', hv', owner, size, mint, auth, state, delegate, bound, balance, -⟩ := P.dstCommit
    exact ⟨v', dest ▸ hv', ⟨owner.trans P.dstOwner, size, state⟩, mint.trans P.dstMintPre.symm,
      auth, delegate, by rw [balance, UInt64.toNat_add, Nat.mod_eq_of_lt bound, ite_eq_left dest]⟩
  · obtain ⟨v', hv', owner, data⟩ := hOth _ _ d0.symm d1.symm dSrc.symm (Ne.symm dest) lookup
    obtain ⟨token, mint, auth, delegate, balance⟩ := spl_eq_of_data_eq owner data
    exact ⟨v', hv', token.mpr init, mint, auth, delegate, by rw [balance, ite_eq_right dest, Nat.add_zero]⟩
private inductive VaultMove {o : LiveOp} (b : TxSlotBundle c metas signers ix w.progId 7) (amount : UInt64)
    (du : Dex → Dex) : Fin 7 → Fin 7 → Fin 7 → Prop where
  | deposit (auth : Authorization b vaultSlots)
      (authority : b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1)
      (credit : ∀ d, (du d).vaultBalance = d.vaultBalance + amount) : VaultMove b amount du 3 5 4
  | withdraw {sl : TransferSlots} (auth : Authorization b sl) (outflow : o.isOutflow = true)
      (scope : w.VaultSeedScope o metas) (seed : b.key sl.vault ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
          pubkeyToBytes (b.key sl.vault))
      (funded : amount.toNat ≤ (dexOf (b.acct 0)).vaultBalance.toNat)
      (debit : ∀ d, (du d).vaultBalance = d.vaultBalance - amount) :
      VaultMove b amount du sl.vault sl.counterparty sl.mint
private theorem transferStep {hCpi : VerifyCpiHandler} (hInv : w.Inv c)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (sign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (pre : PreGen codec b stSz stMagic) (post : PostGen codec b src dst mint amount du au hCpi sPost)
    (move : VaultMove (o := o) b amount du src dst mint)
    (state : DirtyOK w c (commitTx c metas signers sPost) (b.key 1))
    (fields : ∀ d, (du d).magic = d.magic ∧ (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint := by
      exact fun _ => ⟨rfl, rfl, rfl⟩) (size : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165 := by decide) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  refine stepFacts_core hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
    (fun k a nk ha => post.others k a (by simp_all) (by simp_all) (by simp_all) (by simp_all) ha)
    (fun k nk hn => post.othersNone k (by simp_all) (by simp_all) (by simp_all) (by simp_all) hn) ?_ ?_
  · have slot_ok (i : Fin 7) (hi : i = src ∨ i = dst) : DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
      rcases post.tokProg with hTok1 | hTok22
      · let spl := post.spl hTok1
        rcases hi with rfl | rfl
        · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := spl.srcCommit
          exact dirtyOK_token (token_slot_present spl.srcSize) hsc spl.srcSize hssz hso hsmg
        · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := spl.dstCommit
          exact dirtyOK_token (token_slot_present spl.dstSize) hsc spl.dstSize hssz hso hsmg
      · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
        · have ownA (a : ChainAcct) (ha : c.accts (b.key i) = some a) : a.owner = splToken2022ProgId :=
            (congrArg (·.owner) (acctOrEmpty_eq_of_lookup ha)).symm.trans hOwn
          exact ⟨fun _ ha hm _ => absurd hm.1 (post.tok22NoEsc hTok22 h22 i hi hOwn _ ha),
            fun _ ha hp _ => absurd hp.1 (post.tok22NoEsc hTok22 h22 i hi hOwn _ ha),
            fun _ ha hm _ => absurd (hm.1.symm.trans (ownA _ ha)) w.hProgNe2022,
            fun _ ha hr => absurd (hr.1.symm.trans (ownA _ ha)) w.hProgNe2022⟩
        · exact DirtyOK.unchanged hInv (post.tok22Keep hTok22 i hi hOwn).1 (post.tok22Keep hTok22 i hi hOwn).2
    rintro k (rfl | rfl | rfl | rfl)
    · obtain ⟨_, hdc, -, hdsz, -⟩ := post.dexCommit
      have hdx : (b.acct 0).data.size ≠ Market.size.toNat := pre.dexSize ▸ by decide
      exact DirtyOK.sized pre.dexPresent hdc hdx (hdsz ▸ hdx) (hdsz ▸ pre.dexSize ▸ by decide)
        (absurd · (not_retired pre.dexMagic))
    · exact state
    · exact slot_ok src (Or.inl rfl)
    · exact slot_ok dst (Or.inr rfl)
  intro d v hd hv isDex vault conserved token mintKey owner delegate backed
  have d0 := different_sizes hv pre.dexSize token.2.1 (by decide)
  have d1 := different_sizes hv pre.stSize token.2.1 size.2
  have depositor (auth : Authorization b vaultSlots)
      (authority : (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) (hit : b.key 3 = w.vaultKey) :
      False := by
    obtain rfl : b.acct 3 = v := slot_eq_of_key hit hv
    exact authority.elim (fun key => w.vaultKey_not_mem_signers sign (owner.symm.trans key ▸ auth.signer))
      (fun del => absurd (delegate.symm.trans del) (by decide))
  have source (hTok1 : b.key 6 = splTokenProgId) (hit : b.key src = w.vaultKey) : b.key 0 = w.dexKey := by
    cases move with
    | deposit auth authority _ => exact (depositor auth (authority hTok1) hit).elim
    | withdraw _ outflow scope seed _ _ =>
      obtain ⟨bump, pda⟩ := seed (hit ▸ w.vaultKey_not_mem_signers sign)
      exact (w.vaultPdaTargetSeedUnique _ bump (scope outflow (Nat.lt_of_lt_of_le (by decide) b.hLen) bump)
        (hit ▸ pda)).1
  by_cases tracked : b.key 0 = w.dexKey
  · obtain rfl : b.acct 0 = d := slot_eq_of_key tracked hd
    obtain ⟨magic, pda, quote⟩ := fields (dexOf (b.acct 0))
    obtain ⟨d', lookup, owner', size', read⟩ := post.dexCommit
    obtain ⟨_, lookup', _, _, buckets⟩ := post.conservationCommit conserved
    cases lookup'.symm.trans lookup
    have good : IsDexAcct w.progId d' := ⟨owner'.trans isDex.1, size'.trans isDex.2.1,
      (congrArg Dex.magic read).trans (magic.trans isDex.2.2)⟩
    have lookup' : (commitTx c metas signers sPost).accts w.dexKey = some d' := tracked ▸ lookup
    change DexBucketsConserved (dexOf d') at buckets
    change dexOf d' = du (dexOf (b.acct 0)) at read
    rw [read] at buckets
    refine ⟨d', ?_⟩
    simp only [lookup', good, buckets, read, pda, quote, vault, true_and]
    cases move with
    | deposit auth authority credit =>
      have dstKey : b.key 5 = w.vaultKey := auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans vault)
      have hTok1 : b.key 6 = splTokenProgId :=
        (auth.vaultOwner.symm.trans (congrArg (·.owner) (slot_eq_of_key dstKey hv))).trans token.1
      obtain ⟨v', hv', init, mint', owner', del', balance⟩ :=
        vault_credit (post.spl hTok1) post.others hv token d0 d1 (depositor auth (authority hTok1))
      rw [ite_eq_left dstKey] at balance
      refine ⟨v', hv', init, mint'.trans mintKey, owner'.trans owner, del'.trans delegate, ?_⟩
      rw [credit]
      svm_u64_arith
    | withdraw auth outflow _ _ funded debit =>
      have srcKey := auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans vault)
      obtain rfl : b.acct _ = v := slot_eq_of_key srcKey hv
      have hTok1 : b.key 6 = splTokenProgId := auth.vaultOwner.symm.trans token.1
      let spl := post.spl hTok1
      obtain ⟨v', hv', ho, sz, hm, hw, hs, del, bound, balance, -⟩ := spl.srcCommit
      refine ⟨v', srcKey ▸ hv', ⟨ho.trans spl.srcOwner, sz, hs⟩, hm.trans (spl.srcMintPre.symm.trans mintKey),
        hw.trans owner, del delegate, ?_⟩
      simp only [debit, balance, outflow, Bool.true_eq_false, false_implies, and_true]
      rw [MathAuto.toNat_sub_eq funded, MathAuto.toNat_sub_eq bound]
      omega
  · rcases post.tokProg with hTok1 | hTok22
    · let spl := post.spl hTok1
      obtain ⟨d', hdc, ho, bytes⟩ := post.others _ _ (Ne.symm tracked)
        (different_sizes hd pre.stSize isDex.2.1 size.1).symm
        (different_sizes hd spl.srcSize isDex.2.1 (by decide)).symm
        (different_sizes hd spl.dstSize isDex.2.1 (by decide)).symm hd
      have read : dexOf d' = dexOf d := congrArg Dex.readBytes bytes
      obtain ⟨v', hv', init, hm, hw, del, bal⟩ := vault_credit spl post.others hv token d0 d1 (tracked ∘ source hTok1)
      let _ := congrArg (fun x : Dex => x.vaultBalance.toNat) read
      exact ⟨d', v', hdc, by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read ▸ vault, read ▸ conserved,
        congrArg Dex.quoteMint read, hv', init, read ▸ hm.trans mintKey, hw.trans owner, del.trans delegate,
        ⟨by omega, by omega, fun _ => by omega⟩⟩
    · have keep22 {k : Pubkey} {a : ChainAcct} (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1)
          (hOwn : a.owner ≠ splToken2022ProgId) (hk : c.accts k = some a) :
          ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
        have of22 s (hs : s = src ∨ s = dst) (ek : b.key s = k) := ek ▸ (post.tok22Keep hTok22 s hs fun h =>
          hOwn ((congrArg ChainAcct.owner (ek ▸ acctOrEmpty_eq_of_lookup hk)).symm.trans h)).1 a (ek ▸ hk)
        exact if hs : b.key src = k then of22 src (Or.inl rfl) hs
          else if hd' : b.key dst = k then of22 dst (Or.inr rfl) hd'
          else post.others k a h0 h1 (Ne.symm hs) (Ne.symm hd') hk
      obtain ⟨d', hdc, ho, bytes⟩ := keep22 (Ne.symm tracked)
        (different_sizes hd pre.stSize isDex.2.1 size.1).symm (isDex.1 ▸ w.hProgNe2022) hd
      obtain ⟨v', hv', vo, vd⟩ := keep22 d0.symm d1.symm (token.1 ▸ by decide) hv
      have read : dexOf d' = dexOf d := congrArg Dex.readBytes bytes
      obtain ⟨init, hm, hw, del, balance⟩ := spl_eq_of_data_eq vo vd
      exact ⟨d', v', hdc, by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read ▸ vault, read ▸ conserved,
        congrArg Dex.quoteMint read, hv', init.mpr token, read ▸ hm.trans mintKey, hw.trans owner, del.trans delegate,
        read ▸ balance ▸ backed, read ▸ balance ▸ Nat.le_refl _,
        fun _ => Nat.le_of_eq (congrArg UInt64.toNat balance.symm)⟩
end Transfer
end Commit
/-- All 7 compiled vault handlers preserve the invariant, frozen fields and ledger inequality. -/
theorem vaultOpsPres (w : TypedWorld) : VaultOpsPres w := by
  constructor
  all_goals intro c metas signers ix hCpi sPost hB hInv hPol h22 hSig hRun hScope
  case' depositCollateral =>
    obtain ⟨b, Auth, -, -, source, Pre, ⟨Post, _⟩, ⟨a, lookup, legs⟩⟩ :=
      handleDepositCollateral_complete hB hPol w.hProgNe2022 hRun
    let update (p : PortfolioHeader) := {p with capital := p.capital + byteArrayReadU64 ix 1}
    apply transferStep hInv h22 hSig Pre Post (.deposit Auth source fun _ => rfl)
  case' withdrawCollateral =>
    obtain ⟨b, Auth, -, -, seed, funded, Pre, ⟨Post, _⟩, ⟨a, lookup, legs⟩, _⟩ :=
      handleWithdrawCollateral_complete hB hPol w.hProgNe2022 hRun
    let update (p : PortfolioHeader) := {p with capital := p.capital - byteArrayReadU64 ix 1}
    apply transferStep hInv h22 hSig Pre Post (.withdraw Auth rfl hScope seed funded fun _ => rfl)
  case depositCollateral | withdrawCollateral =>
    obtain ⟨a, lookup', -, size, read⟩ := Post.stateCommit
    cases lookup.symm.trans lookup'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
    refine .of_lookups Pre.stPresent lookup (absurd · (not_mkt (size.trans Pre.stSize))) (fun _ hd => ?_)
      (absurd · (not_mkt Pre.stSize)) (absurd · (not_retired Pre.stMagic))
    have hEx := hPf (b.key 1) (b.acct 1) Pre.stPresent ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩
      ((congrArg PortfolioHeader.dex read).symm.trans hd)
    unfold PflMmExact TypedChainComposition.legSum at hEx ⊢
    rw [show pflOf a = update (pflOf (b.acct 1)) from read, hEx]
    exact congrArg List.sum (List.map_congr_left fun j hj =>
      by rw [show legOf a j = legOf (b.acct 1) j from legs j (List.mem_range.mp hj)])
  case' depositInsurance =>
    obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post, _⟩ := handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 hRun
  case' depositBuffer =>
    obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post⟩ := handleDepositBuffer_gen hB hPol w.hProgNe2022 hRun
  case' depositInsurance | depositBuffer =>
    apply transferStep hInv h22 hSig Pre Post (.deposit Auth hAuthF fun _ => rfl)
  case' claimReward =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, ⟨Post, _⟩⟩ := handleClaimReward_complete hB hPol w.hProgNe2022 hRun
  case' withdrawInsurance =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawInsurance_gen hB hPol w.hProgNe2022 hRun
  case' withdrawBuffer =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawBuffer_gen hB hPol w.hProgNe2022 hRun
  case' claimReward | withdrawInsurance | withdrawBuffer =>
    apply transferStep hInv h22 hSig Pre Post (.withdraw Auth rfl hScope hPda hLeV fun _ => rfl)
  all_goals
    obtain ⟨a, lookup, owner, size, read⟩ := Post.stateCommit
    have old : IsMktAcct w.progId (b.acct 1) := ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id hInv
    refine .of_lookups Pre.stPresent lookup (fun _ key => ?_) (absurd · (not_pfl (size.trans Pre.stSize)))
      (fun _ key => Or.inl ⟨⟨owner.trans Pre.stOwner, size.trans Pre.stSize, ?_⟩, ?_, ?_⟩)
      (absurd · (not_retired Pre.stMagic))
    · rw [show mktOf a = _ from read] at key ⊢
      exact markets _ _ Pre.stPresent old key
    · rw [show mktOf a = _ from read]
      exact Pre.stMagic
    · rw [show mktOf a = _ from read]
      exact key
    · rw [show mktOf a = _ from read]
      rfl
/-- Dirty-key certificate for a market state slot rewritten with preserved DEX link, frozen fields, and magic. -/
theorem dirtyOK_market {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size) (hIs : IsMktAcct w.progId pre)
    (hKeep : (mktOf post).dex = (mktOf pre).dex ∧ mktFrozenFields (mktOf post) = mktFrozenFields (mktOf pre) ∧
      (mktOf post).magic = (mktOf pre).magic ∧ (MktGlobalInv (mktOf pre) → MktGlobalInv (mktOf post)))
    (hGI : (mktOf pre).dex = w.dexKey → MktGlobalInv (mktOf pre)) : DirtyOK w c c' k :=
  .of_lookups hPre hPost (fun _ key => hKeep.2.2.2 (hGI (hKeep.1 ▸ key)))
    (absurd · (not_pfl (hsz.trans hIs.2.1)))
    (fun _ key => Or.inl ⟨⟨hO.trans hIs.1, hsz.trans hIs.2.1, hKeep.2.2.1.trans hIs.2.2⟩, hKeep.1.trans key,
      hKeep.2.1⟩)
    (absurd · (not_retired hIs.2.2))
/-- Market state slot rewritten by a typed record update `au` that keeps DEX link, frozen fields, magic and inv. -/
theorem dirtyOK_market_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct} (hInv : w.Inv c)
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hO : post.owner = pre.owner)
    (hsz : post.data.size = pre.data.size) (hOwn : pre.owner = w.progId) (hSize : pre.data.size = Market.size.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_MARKET) {au : Market → Market}
    (hAu : ∀ m, (au m).dex = m.dex ∧ mktFrozenFields (au m) = mktFrozenFields m ∧ (au m).magic = m.magic ∧
      (MktGlobalInv m → MktGlobalInv (au m)))
    (har : Market.readBytes post.data = au (Market.readBytes pre.data)) : DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, _⟩ := id hInv
  have hIs : IsMktAcct w.progId pre := ⟨hOwn, hSize, hMag⟩
  have hm : mktOf post = au (mktOf pre) := har
  exact dirtyOK_market hPre hPost hO hsz hIs (hm ▸ hAu (mktOf pre)) (hMk k pre hPre hIs)
/-- Portfolio state slot rewritten by a typed header update `au` keeping DEX link, `totalLockedMm`, and all legs. -/
theorem dirtyOK_portfolio_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : w.Inv c) (hPre : c.accts k = some pre)
    (hPost : c'.accts k = some post) (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = portfolioLayout.totalSize.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_PORTFOLIO) {au : PortfolioHeader → PortfolioHeader}
    (hAu : ∀ p, (au p).dex = p.dex ∧ (au p).totalLockedMm = p.totalLockedMm)
    (har : PortfolioHeader.readBytes post.data = au (PortfolioHeader.readBytes pre.data))
    (hLeg : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes post.data j = portfolioLayout.readSlotBytes pre.data j) :
    DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
  have hpf : pflOf post = au (pflOf pre) := har
  obtain ⟨hDx, hLk⟩ := hAu (pflOf pre)
  refine .of_lookups hPre hPost (absurd · (not_mkt (hsz.trans hSize))) (fun _ hd => ?_)
    (absurd · (not_mkt hSize)) (absurd · (not_retired hMag))
  have hEx := hPf k pre hPre ⟨hOwn, hSize, hMag⟩ (hDx ▸ hpf ▸ hd)
  unfold PflMmExact TypedChainComposition.legSum at hEx ⊢
  rw [hpf, hLk, hEx]
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    by rw [show legOf post j = legOf pre j from hLeg j (List.mem_range.mp hj)])
#print axioms vaultOpsPres

theorem DirtyOK.of_not_progOwned {w : TypedWorld} {c c' : AccountDb} {k : Pubkey}
    (hPre : ∀ a, c.accts k = some a → a.owner ≠ w.progId)
    (hPost : ∀ a', c'.accts k = some a' → a'.owner ≠ w.progId) : DirtyOK w c c' k :=
  ⟨fun _ ha hm => absurd hm.1 (hPost _ ha), fun _ ha hp => absurd hp.1 (hPost _ ha),
   fun _ ha hm => absurd hm.1 (hPre _ ha), fun _ ha hr => absurd hr.1 (hPre _ ha)⟩

theorem commit_slot_unchanged_of_mem {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n)
    {j : Fin n} (nd : b.nonDup j = true) {sPost : SvmState}
    (hMem : ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
      inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
      sPost.mem x = b.sPre.mem x) :
    (∀ a, c.accts (b.key j) = some a → ∃ a', (commitTx c metas signers sPost).accts (b.key j) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts (b.key j) = none → ∀ a', (commitTx c metas signers sPost).accts (b.key j) = some a' →
      a'.owner = Pubkey.zero ∧ a'.data.size = 0) := by
  have hInfo := b.slot_info nd
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80 : (b.slotPtr j.val + ABI.accDataLenOffset).toNat = (b.slotPtr j.val).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  have hDlen : sPost.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size :=
    (readU64_eq_of_memEqRange (by omega) fun x hx => hMem x (Or.inr (by
      unfold inSpan at hx
      unfold inSpanNat
      have : (8 : UInt64).toNat = 8 := rfl
      exact ⟨hx.1, by omega⟩))).trans hInfo.2.2.2.2.2.2.1
  have hOwn : accOwner sPost (b.slotPtr j.val) = (b.acct j).owner := by
    have ho := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hMem x (Or.inl hx)).trans hInfo.2.2.2.2.1
  have hDataAg : ∀ x, inSpanNat (b.dataPtr j.val) (b.acct j).data.size x → sPost.mem x = b.sPre.mem x := by
    intro x hx
    have hd : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    unfold inSpanNat at hx
    exact hMem x (Or.inr ⟨by omega, by omega⟩)
  have hDlenNat : (sPost.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size := by
    rw [hDlen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun a ha => ?_, fun hNone a' ha' => ?_⟩
  · cases hw : metaIsWritable metas (b.key j) with
    | false => exact ⟨a, (commitTx_readOnly_eq c metas signers sPost hw).trans ha, rfl, rfl⟩
    | true =>
      have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ hOwn hDlenNat
      have hEqA : b.acct j = a := acctOrEmpty_eq_of_lookup ha
      have hDataEq : ((commitTx c metas signers sPost).acctOrEmpty (b.key j)).data = a.data := by
        rw [← hEqA, rd.data_eq]
        refine byteArray_ext_of_read_eq (readByteArray_size _ _ _) fun k hk => ?_
        have hk' : k < (b.acct j).data.size := by rwa [readByteArray_size] at hk
        rw [byteArrayRead_readByteArray sPost _ _ k hk']
        have hdp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
          dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
        have hNW := u64_add_ofNat_toNat_noWrap (a := b.dataPtr j.val) (k := k) (by omega)
        exact (hDataAg (b.dataPtr j.val + UInt64.ofNat k) ⟨by omega, by omega⟩).trans
          (hInfo.2.2.2.2.2.2.2.2.2 k hk')
      exact ⟨_, rd.lookup, rd.owner_eq.trans (congrArg ChainAcct.owner hEqA), hDataEq⟩
  · have hw : metaIsWritable metas (b.key j) = true := Classical.byContradiction fun hro => by
      have hro' : metaIsWritable metas (b.key j) = false := Bool.eq_false_iff.mpr hro
      rw [commitTx_readOnly_eq c metas signers sPost hro', hNone] at ha'
      cases ha'
    have hSz0 : (b.acct j).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
    have hOwn0 : (b.acct j).owner = Pubkey.zero := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
    have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ hOwn hDlenNat
    cases ha'.symm.trans rd.lookup
    exact ⟨rd.owner_eq.trans hOwn0, rd.data_size_eq.trans hSz0⟩

theorem commit_slot_not_progOwned {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n)
    {j : Fin n} (nd : b.nonDup j = true) {sFee sPost : SvmState}
    (hPreOwn : (b.acct j).owner ≠ pid) (hFeeOwn : accOwner sFee (b.slotPtr j.val) ≠ pid)
    (hOwnerMem : ∀ x : Ptr, inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x → sPost.mem x = sFee.mem x) :
    (∀ a, c.accts (b.key j) = some a → a.owner ≠ pid) ∧
    (∀ a', (commitTx c metas signers sPost).accts (b.key j) = some a' → a'.owner ≠ pid) := by
  have hInfo := b.slot_info nd
  have hPostOwn : accOwner sPost (b.slotPtr j.val) ≠ pid := by
    have ho := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    change readPubkey sPost (AccountView.ownerPtr (b.slotPtr j.val)) ≠ pid
    rw [readPubkey_eq_of_memEqRange (by omega) hOwnerMem]
    exact hFeeOwn
  refine ⟨fun a ha => (congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup ha)).symm ▸ hPreOwn, fun a' ha' => ?_⟩
  cases hw : metaIsWritable metas (b.key j) with
  | false =>
    rw [commitTx_readOnly_eq c metas signers sPost hw] at ha'
    exact (congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup ha')).symm ▸ hPreOwn
  | true =>
    have hEq : a' = readChainAcctFromSlot sPost (b.key j) (b.slotPtr j.val) (b.acct j).executable :=
      Option.some.inj (ha'.symm.trans (commitTx_writable_at_slot c metas signers sPost hw
        (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nd)))
    rw [hEq, readChainAcctFromSlot_owner]
    exact hPostOwn

theorem checkDexVaultAndMint_tok_vault {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 7)
    (hnd : ∀ i, b.nonDup i = true) {hCpi : VerifyCpiHandler}
    (hVM : Core.Kernels.checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi)) :
    (b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId) ∧ (b.acct 5).owner = b.key 6 ∧
      readPubkey (b.sPreCpi hCpi) (b.dataPtr 0 + Dex.vaultPdaOff) = b.key 5 := by
  unfold Core.Kernels.checkDexVaultAndMint at hVM
  iterate 3 svm_peel hVM
  obtain ⟨⟨⟩, _, tok, hVM⟩ := (bind_ok_iff ..).mp hVM
  obtain ⟨k6, rfl⟩ := (TypedVaultSpecs.kernel_checkToken_iff ..).mp tok
  obtain ⟨_, hVM⟩ := PeelFrameAuto.bind_requireKeyEq_ok hVM
  obtain ⟨⟨⟩, _, hVlt, hVM⟩ := (bind_ok_iff ..).mp hVM
  obtain ⟨hv, rfl⟩ := (requireKeyEq_ok_iff ..).mp hVlt
  obtain ⟨_, hVM⟩ := PeelFrameAuto.bind_requireKeyEq_ok hVM
  obtain ⟨hOwn5, -⟩ := (requireKeyEq_ok_iff ..).mp hVM
  have hR (p : Ptr) : readPubkey (b.sPreCpi hCpi) p = readPubkey b.sPre p := rfl
  have rk6 := (hR (AccountView.keyPtr (b.slotPtr 6))).trans (b.slot_info (hnd 6)).2.2.2.1
  have rk5 := (hR (AccountView.keyPtr (b.slotPtr 5))).trans (b.slot_info (hnd 5)).2.2.2.1
  have ho5 : (b.acct 5).owner = readPubkey (b.sPreCpi hCpi) (AccountView.ownerPtr (b.slotPtr 5)) :=
    ((b.slot_info (hnd 5)).2.2.2.2.1).symm.trans (hR _).symm
  have hv' : readPubkey (b.sPreCpi hCpi) (b.dataPtr 0 + Dex.vaultPdaOff) = b.key 5 := hv.symm.trans rk5
  exact ⟨k6.imp rk6.symm.trans rk6.symm.trans, ho5.trans (hOwn5.trans rk6), hv'⟩

theorem span_owner_or_data_sub_slot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n)
    {j : Fin n} (nd : b.nonDup j = true) {x : Ptr}
    (hx : inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
      inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) :
    inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x := by
  have hiInfo := b.slot_info nd
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80 : (b.slotPtr j.val + ABI.accDataLenOffset).toNat = (b.slotPtr j.val).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  rcases hx with hx | hx
  · unfold inSpan at hx
    exact ⟨by omega, by omega⟩
  · unfold inSpanNat at hx
    exact ⟨by omega, by omega⟩

theorem tok22_fee_slots {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} (b : TxSlotBundle c metas signers ix w.progId 7)
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    {sD sFee sPost : SvmState} {fee : Nat}
    (hdrOwn : ∀ i : Fin 7, accOwner sD (b.slotPtr i.val) = (b.acct i).owner)
    (hOwn5 : (b.acct 5).owner = b.key 6) (hTok22 : b.key 6 = splToken2022ProgId)
    (hKeep : ∀ j : Fin 7, accOwner sD (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x : Ptr,
      (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
      sFee.mem x = sD.mem x)
    (hGuard : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi → ∀ j : Fin 7,
      j = 5 ∨ j = 3 → accOwner sD (b.slotPtr j.val) = splToken2022ProgId →
      accOwner sFee (b.slotPtr j.val) ≠ w.progId)
    (hPostMem : ∀ j : Fin 7, j = 5 ∨ j = 3 → ∀ x,
      inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x → sPost.mem x = sFee.mem x)
    (hDPreMem : ∀ j : Fin 7, j = 5 ∨ j = 3 → ∀ x,
      inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x → sD.mem x = b.sPre.mem x)
    (dexNe0 : b.key 0 ≠ w.dexKey) :
    ((∀ j (hj : j < metas.length), j ∈ ([5, 3] : List Nat) → (metas[j]'hj).key ≠ w.dexKey) ∨
      (∀ dA : ChainAcct, c.accts w.dexKey = some dA → ∃ d',
        (commitTx c metas signers sPost).accts w.dexKey = some d' ∧ d'.owner = dA.owner ∧ d'.data = dA.data)) ∧
    ((∀ j (hj : j < metas.length), j ∈ ([5, 3] : List Nat) →
        DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key) ∧
      (∀ vA : ChainAcct, c.accts w.vaultKey = some vA →
        ((∀ j (hj : j < metas.length), j ∈ ([5, 3] : List Nat) → (metas[j]'hj).key ≠ w.vaultKey) →
          ∃ a', (commitTx c metas signers sPost).accts w.vaultKey = some a' ∧
            a'.owner = vA.owner ∧ a'.data = vA.data) →
        vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
        ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isInitSplTokenV1 ∧
          v'.splMint = vA.splMint ∧ v'.splOwner = vA.splOwner ∧ v'.splDelegateOpt = 0 ∧
          (if b.key 0 = w.dexKey then v'.splAmount.toNat + fee = vA.splAmount.toNat
           else vA.splAmount.toNat ≤ v'.splAmount.toNat))) := by
  have slotKeep (j : Fin 7) (hj : j = 5 ∨ j = 3) (hNot22 : (b.acct j).owner ≠ splToken2022ProgId) :=
    commit_slot_unchanged_of_mem b (hnd j) fun x hx =>
      have hSub := span_owner_or_data_sub_slot b (hnd j) hx
      (hPostMem j hj x hSub).trans ((hKeep j ((hdrOwn j).symm ▸ hNot22) x hx).trans (hDPreMem j hj x hSub))
  refine ⟨?_, fun j hj mem => ?_, fun vA hvA keepV init del => ?_⟩
  · by_cases k3 : b.key 3 = w.dexKey
    · refine Or.inr fun dA hdA => k3 ▸ (slotKeep 3 (.inr rfl) ?_).1 dA (k3.symm ▸ hdA)
      have eq3 : b.acct 3 = dA := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hdA)
      obtain ⟨dA0, _, hdA0, hDl, -⟩ := id hInv
      obtain rfl : dA0 = dA := Option.some.inj (hdA0.symm.trans hdA)
      rw [eq3, hDl.1]
      exact w.hProgNe2022
    · refine Or.inl fun j hj mem eq => ?_
      have hj53 : j = 5 ∨ j = 3 := by simpa using mem
      rcases hj53 with rfl | rfl
      · obtain ⟨dA0, _, hdA0, hDl, -⟩ := id hInv
        have eq5 : b.acct 5 = dA0 := (congrArg c.acctOrEmpty eq).trans (acctOrEmpty_eq_of_lookup hdA0)
        exact w.hProgNe2022 (hDl.1.symm.trans (eq5 ▸ hOwn5.trans hTok22))
      · exact k3 eq
  · have slotDok (i : Fin 7) (hi : i = 5 ∨ i = 3) :
        DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
      by_cases hOwn22 : (b.acct i).owner = splToken2022ProgId
      · have hInfo := b.slot_info (hnd i)
        have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have ownerMem : ∀ x : Ptr, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x →
            sPost.mem x = sFee.mem x := fun x hx => by
          unfold inSpan at hx
          exact hPostMem i hi x ⟨by omega, by omega⟩
        obtain ⟨hP, hQ⟩ := commit_slot_not_progOwned b (hnd i) (hOwn22 ▸ w.hProgNe2022.symm)
          (hGuard h22 i hi ((hdrOwn i).trans hOwn22)) ownerMem
        exact DirtyOK.of_not_progOwned hP hQ
      · obtain ⟨hK1, hK2⟩ := slotKeep i hi hOwn22
        exact DirtyOK.unchanged hInv hK1 hK2
    have hj53 : j = 5 ∨ j = 3 := by simpa using mem
    rcases hj53 with rfl | rfl
    · exact slotDok 5 (.inl rfl)
    · exact slotDok 3 (.inr rfl)
  · simp only [dexNe0, ↓reduceIte]
    by_cases k3 : b.key 3 = w.vaultKey
    · have eq3 : b.acct 3 = vA := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hvA)
      have not22 : (b.acct 3).owner ≠ splToken2022ProgId :=
        eq3 ▸ init.1.symm ▸ (by decide : splTokenProgId ≠ splToken2022ProgId)
      obtain ⟨v', hv', ow, da⟩ := (slotKeep 3 (.inr rfl) not22).1 vA (k3 ▸ hvA)
      obtain ⟨t, m, ow', dl, bl⟩ := spl_eq_of_data_eq ow da
      exact ⟨v', k3 ▸ hv', t.mpr init, m, ow', dl.trans del, bl ▸ Nat.le_refl _⟩
    · have k5 : b.key 5 ≠ w.vaultKey := fun eq5 => by
        have e5 : b.acct 5 = vA := (congrArg c.acctOrEmpty eq5).trans (acctOrEmpty_eq_of_lookup hvA)
        exact (by decide : splToken2022ProgId ≠ splTokenProgId) (hTok22.symm.trans (hOwn5.symm.trans (e5 ▸ init.1)))
      have nSpl : ∀ j (hj : j < metas.length), j ∈ ([5, 3] : List Nat) → (metas[j]'hj).key ≠ w.vaultKey :=
        fun j hj mem => by
          have hj53 : j = 5 ∨ j = 3 := by simpa using mem
          rcases hj53 with rfl | rfl
          · exact k5
          · exact k3
      obtain ⟨v', hv', ow, da⟩ := keepV nSpl
      obtain ⟨t, m, ow', dl, bl⟩ := spl_eq_of_data_eq ow da
      exact ⟨v', hv', t.mpr init, m, ow', dl.trans del, bl ▸ Nat.le_refl _⟩

theorem spl_tok_commit {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7} {i : Fin 7}
    {sD t post : SvmState} {mint : Pubkey} (nd : b.nonDup i = true)
    (pre : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))))
    (header : AccMemUnchanged post t (b.slotPtr i.val) 253) (clean : i ∉ ([0, 1, 2] : List (Fin 7)))
    (hz : (b.acct i).data.size = 165) (hw : metaIsWritable metas (b.key i) = true)
    (ownD : accOwner sD (b.slotPtr i.val) = splTokenProgId)
    (mintD : readPubkey sD (AccountView.dataPtr (b.slotPtr i.val)) = mint)
    (length : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (owner : accOwner t (b.slotPtr i.val) = splTokenProgId) (state : splState t (b.slotPtr i.val) = 1)
    (mintT : splMint t (b.slotPtr i.val) = mint) :
    VaultTokenFields.read sD (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data ∧
      ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.isInitSplTokenV1 ∧
        a'.splMint = (b.acct i).splMint ∧ a'.splOwner = splOwner t (b.slotPtr i.val) ∧
        a'.splAmount = splBalance t (b.slotPtr i.val) ∧ a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧
        DirtyOK w c (commitTx c metas signers post) (b.key i) := by
  have old := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots pre nd)).2.1.symm.trans ownD
  have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := hz ▸ by decide
  have inside := FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)
  have rI := (VaultTokenFields.read_eq_of_mem_agree (FrameAuto.slot_spanValid inside nd)
    (cleanSlot_unchanged pre inside nd clean)).trans (VaultTokenFields.readBytes_eq_read_pre b nd fit).symm
  have valid := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (w := 253) (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans length
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans owner
  have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ (own.trans old.symm)
    ((congrArg UInt64.toNat len).trans hz.symm)
  have fields := (rd.readStruct (svm_codec VaultTokenFields) fit).trans
    (VaultTokenFields.read_eq_of_mem_agree (FrameAuto.slot_spanValid inside nd)
      (header.subspan (off := ABI.accDataOffset) valid (by decide)).symm)
  have rm : readPubkey sD (b.dataPtr i.val + 0) = (b.acct i).splMint := congrArg VaultTokenFields.mint rI
  rw [UInt64.add_zero] at rm
  have postMint := (congrArg VaultTokenFields.mint fields).trans (mintT.trans (mintD.symm.trans rm))
  have head (v : ChainAcct) : v.splMint.w0.toUInt32 = byteArrayReadU32 v.data 0 := by
    change ((byteArrayReadU32 v.data 0).toUInt64 ||| ((byteArrayReadU32 v.data 4).toUInt64 <<< 32)).toUInt32 = _
    apply UInt32.toBitVec_inj.mp
    ext k hk
    simp [UInt64.toBitVec_toUInt32]
  have bsz := rd.data_size_eq.trans hz
  exact ⟨rI, _, rd.lookup, ⟨rd.owner_eq.trans old, bsz, (congrArg VaultTokenFields.state fields).trans state⟩,
    postMint, congrArg VaultTokenFields.wallet fields, congrArg VaultTokenFields.amount fields,
    congrArg VaultTokenFields.delegateOpt fields,
    .sized (token_slot_present hz) rd.lookup (hz ▸ by decide) (bsz ▸ by decide) (bsz ▸ by decide)
      fun hr => ⟨rd.owner_eq.trans hr.1, bsz ▸ by decide,
        (head _).symm.trans ((congrArg (fun p : Pubkey => p.w0.toUInt32) postMint).trans ((head _).trans hr.2.2))⟩⟩

theorem market_dirty {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    {t : SvmState} {a : ChainAcct} (old : c.accts (b.key i) = some a) (typed : IsMktAcct w.progId a)
    (rd : TxCommitFrame.SlotReadback b t i) (link : (Market.read t (b.dataPtr i.val)).dex = (mktOf a).dex)
    (magic : (Market.read t (b.dataPtr i.val)).magic = (mktOf a).magic)
    (keep : (mktOf a).dex = w.dexKey → MktGlobalInv (Market.read t (b.dataPtr i.val)) ∧
      mktFrozenFields (Market.read t (b.dataPtr i.val)) = mktFrozenFields (mktOf a)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  have read := rd.readStruct (svm_codec Market) (eq ▸ Nat.le_of_eq typed.2.1.symm)
  change mktOf ((commitTx c metas signers t).acctOrEmpty (b.key i)) = Market.read t (b.dataPtr i.val) at read
  have size := rd.data_size_eq.trans ((congrArg (·.data.size) eq).trans typed.2.1)
  have sameDex := (congrArg Market.dex read).trans link
  exact .of_lookups old rd.lookup (fun _ key => read ▸ (keep (sameDex ▸ key)).1)
    (fun hp => absurd (size.symm.trans hp.2.1) (by decide))
    (fun _ key => .inl ⟨⟨rd.owner_eq.trans ((congrArg ChainAcct.owner eq).trans typed.1), size,
      (congrArg Market.magic read).trans (magic.trans typed.2.2)⟩, sameDex.trans key, read ▸ (keep key).2⟩)
    (fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide))

end Percolator.Verify.TypedVaultWire
