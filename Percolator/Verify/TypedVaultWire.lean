/-
  Percolator.Verify.TypedVaultWire

  Typed `AccountDb` / `ChainTrace` handler preservation proofs for the `Percolator.Core.VaultOps`
  handlers over compiled `Percolator.Core.dispatch` (`CpiPolicyAgave` + `AgaveTxBounds`), using the
  unconditional (native / delegated / any token state) SPL transfer layer of `TypedVaultSpecs`
  (`PostGen` / `PreGen`) and `SplTransferSlotsGen` of lean-svm.

  Pure Lean 4 kernel ONLY (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultSpecs
import LeanSVM.Verify.CommitLift
import Percolator.Verify.TypedCommitAndSplBridge

namespace Percolator.Verify.TypedVaultWire

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedCommitAndSplBridge

/-! ## 1. Account classification helpers -/

private theorem acctOrEmpty_some_eq {c : AccountDb} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty; rw [h]

private theorem mkt_magic_eq_u32 (a : ChainAcct) : (mktOf a).magic = byteArrayReadU32 a.data 0 := by
  unfold mktOf Market.readBytes; rfl

private theorem pfl_magic_eq_u32 (a : ChainAcct) : (pflOf a).magic = byteArrayReadU32 a.data 0 := by
  unfold pflOf PortfolioHeader.readBytes; rfl

private theorem dex_magic_eq_u32 (a : ChainAcct) : (dexOf a).magic = byteArrayReadU32 a.data 0 := by
  unfold dexOf Dex.readBytes; rfl

private theorem isDexAcct_of_eq {progId : Pubkey} {a a' : ChainAcct}
    (hO : a'.owner = a.owner) (hD : a'.data = a.data) (h : IsDexAcct progId a) : IsDexAcct progId a' :=
  ⟨hO.trans h.1, by rw [hD]; exact h.2.1, by unfold dexOf; rw [hD]; exact h.2.2⟩

private theorem isMktAcct_of_eq {progId : Pubkey} {a a' : ChainAcct}
    (hO : a'.owner = a.owner) (hD : a'.data = a.data) (h : IsMktAcct progId a) : IsMktAcct progId a' :=
  ⟨hO.trans h.1, by rw [hD]; exact h.2.1, by unfold mktOf; rw [hD]; exact h.2.2⟩

private theorem isPflAcct_of_eq {progId : Pubkey} {a a' : ChainAcct}
    (hO : a'.owner = a.owner) (hD : a'.data = a.data) (h : IsPflAcct progId a) : IsPflAcct progId a' :=
  ⟨hO.trans h.1, by rw [hD]; exact h.2.1, by unfold pflOf; rw [hD]; exact h.2.2⟩

private theorem isRetiredAcct_of_eq {progId : Pubkey} {a a' : ChainAcct}
    (hO : a'.owner = a.owner) (hD : a'.data = a.data) (h : IsRetiredAcct progId a) : IsRetiredAcct progId a' :=
  ⟨hO.trans h.1, by rw [hD]; exact h.2.1, by rw [hD]; exact h.2.2⟩

private theorem not_isMktAcct_of_sz0 {progId : Pubkey} {a : ChainAcct} (h : a.data.size = 0) :
    ¬ IsMktAcct progId a := fun hm => by
  have := hm.2.1; rw [h] at this; exact absurd this (by decide)

private theorem not_isPflAcct_of_sz0 {progId : Pubkey} {a : ChainAcct} (h : a.data.size = 0) :
    ¬ IsPflAcct progId a := fun hp => by
  have := hp.2.1; rw [h] at this; exact absurd this (by decide)

private theorem not_isRetiredAcct_of_sz0 {progId : Pubkey} {a : ChainAcct} (h : a.data.size = 0) :
    ¬ IsRetiredAcct progId a := fun hr => by
  have := hr.2.1; omega

private theorem not_isMktAcct_of_size_ne {p : Pubkey} {a : ChainAcct}
    (h : a.data.size ≠ Market.size.toNat) : ¬ IsMktAcct p a := fun hm => h hm.2.1

private theorem not_isPflAcct_of_size_ne {p : Pubkey} {a : ChainAcct}
    (h : a.data.size ≠ portfolioLayout.totalSize.toNat) : ¬ IsPflAcct p a := fun hp => h hp.2.1

private theorem not_isRetiredAcct_of_dex {p : Pubkey} {a : ChainAcct}
    (h : byteArrayReadU32 a.data 0 = MAGIC_DEX) : ¬ IsRetiredAcct p a := fun hr => by
  have h1 := hr.2.2; rw [h] at h1; exact absurd h1 (by decide)

private theorem not_isRetiredAcct_of_mkt {p : Pubkey} {a : ChainAcct}
    (h : byteArrayReadU32 a.data 0 = MAGIC_MARKET) : ¬ IsRetiredAcct p a := fun hr => by
  have h1 := hr.2.2; rw [h] at h1; exact absurd h1 (by decide)

private theorem not_isRetiredAcct_of_pfl {p : Pubkey} {a : ChainAcct}
    (h : byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO) : ¬ IsRetiredAcct p a := fun hr => by
  have h1 := hr.2.2; rw [h] at h1; exact absurd h1 (by decide)

private theorem spl_eq_of_data_eq {a a' : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    (a'.isInitSplTokenV1 ↔ a.isInitSplTokenV1) ∧ a'.splMint = a.splMint ∧
    a'.splOwner = a.splOwner ∧ a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ChainAcct.isInitSplTokenV1 ChainAcct.splState; rw [hO, hD]
  · unfold ChainAcct.splMint; rw [hD]
  · unfold ChainAcct.splOwner; rw [hD]
  · unfold ChainAcct.splDelegateOpt; rw [hD]
  · unfold ChainAcct.splAmount; rw [hD]

/-! ## 2. Behaviour of a dirty key (the four accounts a vault handler may rewrite) -/

/-- Everything `StepFacts` needs about one rewritten key (market / portfolio / frozen / retired clauses). -/
structure DirtyOK (w : TypedWorld) (c c' : AccountDb) (k : Pubkey) : Prop where
  mkt : ∀ a', c'.accts k = some a' → IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey →
    MktGlobalInv (mktOf a')
  pfl : ∀ a', c'.accts k = some a' → IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey → PflMmExact a'
  fmkt : ∀ a, c.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey →
    ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct w.progId a' ∧ (mktOf a').dex = w.dexKey ∧ mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct w.progId a')
  fret : ∀ a, c.accts k = some a → IsRetiredAcct w.progId a →
    ∃ a', c'.accts k = some a' ∧ IsRetiredAcct w.progId a'

/-- A dirty key whose pre/post accounts are neither market- nor portfolio-sized. -/
theorem DirtyOK.sized {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hMktPre : pre.data.size ≠ Market.size.toNat)
    (hMktPost : post.data.size ≠ Market.size.toNat) (hPflPost : post.data.size ≠ portfolioLayout.totalSize.toNat)
    (hRet : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c c' k where
  mkt a' h hm _ := by
    rw [hPost] at h; cases h; exact absurd hm (not_isMktAcct_of_size_ne hMktPost)
  pfl a' h hp _ := by
    rw [hPost] at h; cases h; exact absurd hp (not_isPflAcct_of_size_ne hPflPost)
  fmkt a h hm _ := by
    rw [hPre] at h; cases h; exact absurd hm (not_isMktAcct_of_size_ne hMktPre)
  fret a h hr := by
    rw [hPre] at h; cases h; exact ⟨post, hPost, hRet hr⟩

/-! ## 3. The generic vault-handler `StepFacts` core -/

/-- **Core**: a handler that rewrites only the keys in `DirtyKeys` (each with a `DirtyOK` certificate),
    leaves every other key's owner / data intact, and whose DEX + vault post-state is described by `hDV`
    satisfies `StepFacts`. -/
theorem stepFacts_core {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
    (hInv : w.Inv c) (DirtyKeys : Pubkey → Prop)
    (hOth : ∀ k a, ¬ DirtyKeys k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hOthN : ∀ k, ¬ DirtyKeys k → c.accts k = none →
      ∀ a', (commitTx c metas signers sPost).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)
    (hDirty : ∀ k, DirtyKeys k → DirtyOK w c (commitTx c metas signers sPost) k)
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA →
      IsDexAcct w.progId dA → (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      vA.isInitSplTokenV1 → vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey →
      vA.splDelegateOpt = 0 → (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat →
      ∃ dA' vA', (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
        (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
        (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
        vA'.splMint = (dexOf dA').quoteMint ∧ vA'.splOwner = w.vaultKey ∧ vA'.splDelegateOpt = 0 ∧
        (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat ∧
        vA.splAmount.toNat + (dexOf dA').vaultBalance.toNat ≤
          vA'.splAmount.toNat + (dexOf dA).vaultBalance.toNat ∧
        (o.isOutflow = false → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := id hInv
  obtain ⟨dA', vA', hD', hDxl, hVk', hBk', hQm', hV', hVi', hMint', hOwn', hDel', hBack', hLed, hMono⟩ :=
    hDV dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  have hSb : w.splBal (commitTx c metas signers sPost) = vA'.splAmount.toNat := by
    unfold TypedWorld.splBal; rw [acctOrEmpty_some_eq hV']
  have hSb0 : w.splBal c = vA.splAmount.toNat := by
    unfold TypedWorld.splBal; rw [acctOrEmpty_some_eq hV]
  have hVb : w.vaultBal (commitTx c metas signers sPost) = (dexOf dA').vaultBalance.toNat := by
    unfold TypedWorld.vaultBal; rw [acctOrEmpty_some_eq hD']
  have hVb0 : w.vaultBal c = (dexOf dA).vaultBalance.toNat := by
    unfold TypedWorld.vaultBal; rw [acctOrEmpty_some_eq hD]
  refine ⟨⟨dA', vA', hD', hDxl, hVk', hBk', hV', hVi', hMint', hOwn', hDel', hBack', ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k a' hk' hMl hMd
    by_cases hDk : DirtyKeys k
    · exact (hDirty k hDk).mkt a' hk' hMl hMd
    · cases hk : c.accts k with
      | none => exact absurd hMl (not_isMktAcct_of_sz0 (hOthN k hDk hk a' hk').2)
      | some a =>
        obtain ⟨a1, hk1, hO1, hD1⟩ := hOth k a hDk hk
        rw [hk'] at hk1; cases hk1
        have hm1 : IsMktAcct w.progId a := isMktAcct_of_eq hO1.symm hD1.symm hMl
        have hmd1 : (mktOf a).dex = w.dexKey := by unfold mktOf; rw [← hD1]; exact hMd
        have hmEq : mktOf a' = mktOf a := by unfold mktOf; rw [hD1]
        rw [hmEq]; exact hMk k a hk hm1 hmd1
  · intro k a' hk' hPl hPd
    by_cases hDk : DirtyKeys k
    · exact (hDirty k hDk).pfl a' hk' hPl hPd
    · cases hk : c.accts k with
      | none => exact absurd hPl (not_isPflAcct_of_sz0 (hOthN k hDk hk a' hk').2)
      | some a =>
        obtain ⟨a1, hk1, hO1, hD1⟩ := hOth k a hDk hk
        rw [hk'] at hk1; cases hk1
        have hp1 : IsPflAcct w.progId a := isPflAcct_of_eq hO1.symm hD1.symm hPl
        have hpd1 : (pflOf a).dex = w.dexKey := by unfold pflOf; rw [← hD1]; exact hPd
        have hPflEq : pflOf a' = pflOf a := by unfold pflOf; rw [hD1]
        have hLegEq : ∀ j, legOf a' j = legOf a j := fun j => by unfold legOf; rw [hD1]
        unfold PflMmExact TypedChainComposition.legSum at hPf ⊢
        rw [hPflEq]
        simpa only [hLegEq] using hPf k a hk hp1 hpd1
  · intro dA0 h0 _
    rw [hD] at h0; cases h0
    exact ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩
  · intro k a hk hMl hMd
    by_cases hDk : DirtyKeys k
    · exact (hDirty k hDk).fmkt a hk hMl hMd
    · obtain ⟨a', hk', hO, hD0⟩ := hOth k a hDk hk
      have hmEq : mktOf a' = mktOf a := by unfold mktOf; rw [hD0]
      exact ⟨a', hk', Or.inl ⟨isMktAcct_of_eq hO hD0 hMl, by rw [hmEq]; exact hMd, by rw [hmEq]⟩⟩
  · intro k a hk hRl
    by_cases hDk : DirtyKeys k
    · exact (hDirty k hDk).fret a hk hRl
    · obtain ⟨a', hk', hO, hD0⟩ := hOth k a hDk hk
      exact ⟨a', hk', isRetiredAcct_of_eq hO hD0 hRl⟩
  · rw [hSb, hSb0, hVb, hVb0]; omega
  · intro hOut; rw [hSb, hSb0]; exact hMono hOut


/-! ## 4. Deposit wrapper (user-signed transfer into the vault) -/

private theorem tok_present {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 7) {i : Fin 7}
    (h : (b.acct i).data.size = 165) : c.accts (b.key i) = some (b.acct i) := by
  cases he : c.accts (b.key i) with
  | some a =>
    have : b.acct i = a := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [he]
    rw [this]
  | none =>
    have ho : (b.acct i).data.size = 0 := by
      unfold TxSlotBundle.acct Chain.acctOrEmpty
      rw [he]
      rfl
    omega

private theorem same_acct {c : AccountDb} {k k' : Pubkey} {a a' : ChainAcct}
    (h : c.accts k = some a) (hk : k = k') (h' : c.accts k' = some a') : a = a' := by
  rw [hk] at h; exact Option.some.inj (h.symm.trans h')

/-- Dirty-key certificate for a token slot: size 165 before/after, same owner, same magic word. -/
private theorem dirtyOK_token {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hsz : pre.data.size = 165) (hsz' : post.data.size = 165) (hO : post.owner = pre.owner)
    (hM : byteArrayReadU32 post.data 0 = byteArrayReadU32 pre.data 0) : DirtyOK w c c' k :=
  DirtyOK.sized hPre hPost (by rw [hsz]; decide) (by rw [hsz']; decide) (by rw [hsz']; decide)
    (fun hr => ⟨hO.trans hr.1, by rw [hsz']; decide, hM.trans hr.2.2⟩)

/-- Dirty-key certificate for the DEX slot. -/
private theorem dirtyOK_dex {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hsz : pre.data.size = Dex.size.toNat) (hsz' : post.data.size = pre.data.size)
    (hM : byteArrayReadU32 pre.data 0 = MAGIC_DEX) : DirtyOK w c c' k :=
  DirtyOK.sized hPre hPost (by rw [hsz]; decide) (by rw [hsz', hsz]; decide) (by rw [hsz', hsz]; decide)
    (fun hr => absurd hr (not_isRetiredAcct_of_dex hM))

/-- Dirty-key certificate for a market state slot rewritten by a typed update that keeps
    the DEX link, authority keys, and magic, and preserves the global market invariant. -/
theorem dirtyOK_market {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size)
    (hIs : IsMktAcct w.progId pre)
    (hKeep : (mktOf post).dex = (mktOf pre).dex ∧ mktFrozenFields (mktOf post) = mktFrozenFields (mktOf pre) ∧
      (mktOf post).magic = (mktOf pre).magic ∧ (MktGlobalInv (mktOf pre) → MktGlobalInv (mktOf post)))
    (hGI : (mktOf pre).dex = w.dexKey → MktGlobalInv (mktOf pre)) : DirtyOK w c c' k where
  mkt a' h hm hd := by
    rw [hPost] at h; cases h
    exact hKeep.2.2.2 (hGI (hKeep.1 ▸ hd))
  pfl a' h hp _ := by
    rw [hPost] at h; cases h
    exact absurd hp (not_isPflAcct_of_size_ne (by rw [hsz, hIs.2.1]; decide))
  fmkt a h hm hd := by
    rw [hPre] at h; cases h
    refine ⟨post, hPost, Or.inl ⟨⟨hO.trans hIs.1, hsz.trans hIs.2.1, ?_⟩, hKeep.1.trans hd, hKeep.2.1⟩⟩
    rw [hKeep.2.2.1]; exact hIs.2.2
  fret a h hr := by
    rw [hPre] at h; cases h
    exact absurd hr (not_isRetiredAcct_of_mkt (by rw [← mkt_magic_eq_u32]; exact hIs.2.2))

/-- **Deposit wrapper**: a handler that moves tokens from a user account (slot 3, user-signed) into the
    vault (slot 5) and rewrites the DEX account (slot 0) and one state account (slot 1). -/
theorem stepFacts_deposit {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : w.Inv c)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    {α : Type} {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32}
    (b : TxSlotBundle c metas signers ix w.progId 7)
    {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (Auth : Authorization b vaultSlots)
    (hAuthFact : (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1)
    (Pre : PreGen codec b stSz stMagic) (P : PostGen codec b 3 5 4 amount du au sPost)
    (hDu : ∀ d, (du d).vaultBalance = d.vaultBalance + amount ∧ (du d).magic = d.magic ∧
      (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint)
    (hSz1 : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165)
    (hSt : DirtyOK w c (commitTx c metas signers sPost) (b.key 1)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have hP3 : c.accts (b.key 3) = some (b.acct 3) := tok_present b P.srcSize
  have hP5 : c.accts (b.key 5) = some (b.acct 5) := tok_present b P.dstSize
  have hP0 := Pre.dexPresent
  have hP1 := Pre.stPresent
  have hQ : b.key 4 = (dexOf (b.acct 0)).quoteMint :=
    Auth.quoteMint.trans (congrArg Dex.quoteMint Pre.dexRead.symm)
  have hVa : b.key 5 = (dexOf (b.acct 0)).vaultPda :=
    Auth.vault.trans (congrArg Dex.vaultPda Pre.dexRead.symm)
  refine stepFacts_core (o := o) hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 3 ∨ k = b.key 5)
    (fun k a hk ha => P.others k a (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) ha)
    (fun k hk hn a' ha' => P.othersNone k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) hn a' ha')
    ?_ ?_
  · intro k hk
    rcases hk with rfl | rfl | rfl | rfl
    · obtain ⟨d', hdc, hdo, hdsz, _⟩ := P.dexCommit
      exact dirtyOK_dex hP0 hdc Pre.dexSize hdsz Pre.dexMagic
    · exact hSt
    · obtain ⟨s', hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := P.srcCommit
      exact dirtyOK_token hP3 hsc P.srcSize hssz hso hsmg
    · obtain ⟨s', hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := P.dstCommit
      exact dirtyOK_token hP5 hsc P.dstSize hssz hso hsmg
  intro dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  have hVaSz : vA.data.size = 165 := hVi.2.1
  have hk3 : b.key 3 ≠ w.vaultKey := by
    intro h
    have hA : b.acct 3 = vA := same_acct hP3 h hV
    rcases hAuthFact with ho | hd
    · rw [hA, hOwn] at ho
      exact w.vaultKey_not_mem_signers hSig (by rw [ho]; exact Auth.signer)
    · rw [hA, hDel] at hd; exact absurd hd (by decide)
  have ne0V : b.key 0 ≠ w.vaultKey := fun h => by
    have := same_acct hP0 h hV
    have h1 := Pre.dexSize; rw [this, hVaSz] at h1; exact absurd h1 (by decide)
  have ne1V : b.key 1 ≠ w.vaultKey := fun h => by
    have := same_acct hP1 h hV
    have h1 := Pre.stSize; rw [this, hVaSz] at h1; exact hSz1.2 h1.symm
  have ne1D : b.key 1 ≠ w.dexKey := fun h => by
    have := same_acct hP1 h hD
    have h1 := Pre.stSize; rw [this, hDl.2.1] at h1; exact hSz1.1 h1.symm
  have ne3D : b.key 3 ≠ w.dexKey := fun h => by
    have := same_acct hP3 h hD
    have h1 := P.srcSize; rw [this, hDl.2.1] at h1; exact absurd h1.symm (by decide)
  have ne5D : b.key 5 ≠ w.dexKey := fun h => by
    have := same_acct hP5 h hD
    have h1 := P.dstSize; rw [this, hDl.2.1] at h1; exact absurd h1.symm (by decide)
  by_cases hk5 : b.key 5 = w.vaultKey
  · have hA5 : b.acct 5 = vA := same_acct hP5 hk5 hV
    obtain ⟨v', hvc, hvo, hvsz, hvm, hvow, hvst, hvdel, hnov, hvamt, -⟩ := P.dstCommit
    have hvc' : (commitTx c metas signers sPost).accts w.vaultKey = some v' := by rw [← hk5]; exact hvc
    have vInit : v'.isInitSplTokenV1 := ⟨hvo.trans P.dstOwner, hvsz, hvst⟩
    have vOwn : v'.splOwner = w.vaultKey := hvow.trans (by rw [hA5]; exact hOwn)
    have vDel : v'.splDelegateOpt = 0 := hvdel.trans (by rw [hA5]; exact hDel)
    have hnov' : vA.splAmount.toNat + amount.toNat < 2 ^ 64 := by rw [hA5] at hnov; exact hnov
    have hAmt : v'.splAmount.toNat = vA.splAmount.toNat + amount.toNat := by
      rw [hvamt, hA5, UInt64.toNat_add, Nat.mod_eq_of_lt hnov']
    have hMintB : b.key 4 = vA.splMint := by rw [← hA5]; exact P.dstMintPre.symm
    by_cases hk0 : b.key 0 = w.dexKey
    · have hA0 : b.acct 0 = dA := same_acct hP0 hk0 hD
      obtain ⟨d', hdc, hdo, hdsz, hdrd⟩ := P.dexCommit
      have hdc' : (commitTx c metas signers sPost).accts w.dexKey = some d' := by rw [← hk0]; exact hdc
      have hdex : dexOf d' = du (dexOf dA) := by unfold dexOf; rw [hdrd, hA0]
      obtain ⟨hVb, hMg, hVp, hQm⟩ := hDu (dexOf dA)
      have hIs : IsDexAcct w.progId d' :=
        ⟨hdo.trans (by rw [hA0]; exact hDl.1), hdsz.trans (by rw [hA0]; exact hDl.2.1),
          by rw [hdex, hMg]; exact hDl.2.2⟩
      obtain ⟨d2, hdc2, -, -, hC⟩ := P.conservationCommit (by rw [hA0]; exact hBk)
      have hd2 : d2 = d' := Option.some.inj (hdc2.symm.trans hdc)
      subst hd2
      have hVn : (dexOf d2).vaultBalance.toNat = (dexOf dA).vaultBalance.toNat + amount.toNat := by
        rw [hdex, hVb, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact ⟨d2, v', hdc', hIs, by rw [hdex, hVp]; exact hVk, hC, by rw [hdex, hQm], hvc', vInit,
        by rw [hdex, hQm]; exact hvm.trans (hMintB.trans hMint), vOwn, vDel,
        by rw [hVn, hAmt]; omega, by rw [hVn, hAmt]; omega, fun _ => by rw [hAmt]; omega⟩
    · obtain ⟨d', hdc, hdo, hdd⟩ := P.others w.dexKey dA (Ne.symm hk0) (Ne.symm ne1D) (Ne.symm ne3D)
        (Ne.symm ne5D) hD
      have hdex : dexOf d' = dexOf dA := by unfold dexOf; rw [hdd]
      exact ⟨d', v', hdc, isDexAcct_of_eq hdo hdd hDl, by rw [hdex]; exact hVk,
        by rw [hdex]; exact hBk, by rw [hdex], hvc', vInit,
        by rw [hdex]; exact hvm.trans (hMintB.trans hMint), vOwn, vDel,
        by rw [hdex, hAmt]; omega, by rw [hdex, hAmt]; omega, fun _ => by rw [hAmt]; omega⟩
  · obtain ⟨v', hvc, hvo, hvd⟩ := P.others w.vaultKey vA (Ne.symm ne0V) (Ne.symm ne1V) (Ne.symm hk3)
      (Ne.symm hk5) hV
    have hk0 : b.key 0 ≠ w.dexKey := fun h => hk5 (by
      have := same_acct hP0 h hD
      rw [hVa, this]; exact hVk)
    obtain ⟨d', hdc, hdo, hdd⟩ := P.others w.dexKey dA (Ne.symm hk0) (Ne.symm ne1D) (Ne.symm ne3D)
      (Ne.symm ne5D) hD
    have hdex : dexOf d' = dexOf dA := by unfold dexOf; rw [hdd]
    have hSpl := spl_eq_of_data_eq hvo hvd
    exact ⟨d', v', hdc, isDexAcct_of_eq hdo hdd hDl, by rw [hdex]; exact hVk,
      by rw [hdex]; exact hBk, by rw [hdex], hvc, hSpl.1.mpr hVi,
      by rw [hdex]; exact hSpl.2.1.trans hMint, hSpl.2.2.1.trans hOwn, hSpl.2.2.2.1.trans hDel,
      by rw [hdex, hSpl.2.2.2.2]; exact hBack, by rw [hdex, hSpl.2.2.2.2]; omega,
      fun _ => by rw [hSpl.2.2.2.2]; omega⟩

/-! ## 5. Withdraw wrapper (PDA-signed transfer out of the vault) -/

/-- **Withdraw wrapper**: a handler that moves tokens out of the vault (slot 5, PDA-signed by the DEX's
    vault seeds) into a destination (slot 3) and rewrites the DEX account (slot 0) and one state
    account (slot 1). -/
theorem stepFacts_withdraw {w : TypedWorld} {o : LiveOp} (hOut : o.isOutflow = true)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : w.Inv c)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    {α : Type} {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32}
    (b : TxSlotBundle c metas signers ix w.progId 7)
    {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (Auth : Authorization b vaultSlots)
    (hPda : ∃ bump : UInt8, b.key 5 ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
        pubkeyToBytes (b.key 5))
    (hLeV : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat)
    (Pre : PreGen codec b stSz stMagic) (P : PostGen codec b 5 3 4 amount du au sPost)
    (hDu : ∀ d, amount.toNat ≤ d.vaultBalance.toNat →
      (du d).vaultBalance = d.vaultBalance - amount ∧ (du d).magic = d.magic ∧
      (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint)
    (hSz1 : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165)
    (hSt : DirtyOK w c (commitTx c metas signers sPost) (b.key 1)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have hP5 : c.accts (b.key 5) = some (b.acct 5) := tok_present b P.srcSize
  have hP3 : c.accts (b.key 3) = some (b.acct 3) := tok_present b P.dstSize
  have hP0 := Pre.dexPresent
  have hP1 := Pre.stPresent
  have hQ : b.key 4 = (dexOf (b.acct 0)).quoteMint :=
    Auth.quoteMint.trans (congrArg Dex.quoteMint Pre.dexRead.symm)
  have hVa : b.key 5 = (dexOf (b.acct 0)).vaultPda :=
    Auth.vault.trans (congrArg Dex.vaultPda Pre.dexRead.symm)
  refine stepFacts_core (o := o) hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 5 ∨ k = b.key 3)
    (fun k a hk ha => P.others k a (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) ha)
    (fun k hk hn a' ha' => P.othersNone k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) hn a' ha')
    ?_ ?_
  · intro k hk
    rcases hk with rfl | rfl | rfl | rfl
    · obtain ⟨d', hdc, hdo, hdsz, _⟩ := P.dexCommit
      exact dirtyOK_dex hP0 hdc Pre.dexSize hdsz Pre.dexMagic
    · exact hSt
    · obtain ⟨s', hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := P.srcCommit
      exact dirtyOK_token hP5 hsc P.srcSize hssz hso hsmg
    · obtain ⟨s', hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := P.dstCommit
      exact dirtyOK_token hP3 hsc P.dstSize hssz hso hsmg
  intro dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  have hVaSz : vA.data.size = 165 := hVi.2.1
  have ne0V : b.key 0 ≠ w.vaultKey := fun h => by
    have := same_acct hP0 h hV
    have h1 := Pre.dexSize; rw [this, hVaSz] at h1; exact absurd h1 (by decide)
  have ne1V : b.key 1 ≠ w.vaultKey := fun h => by
    have := same_acct hP1 h hV
    have h1 := Pre.stSize; rw [this, hVaSz] at h1; exact hSz1.2 h1.symm
  have ne1D : b.key 1 ≠ w.dexKey := fun h => by
    have := same_acct hP1 h hD
    have h1 := Pre.stSize; rw [this, hDl.2.1] at h1; exact hSz1.1 h1.symm
  have ne3D : b.key 3 ≠ w.dexKey := fun h => by
    have := same_acct hP3 h hD
    have h1 := P.dstSize; rw [this, hDl.2.1] at h1; exact absurd h1.symm (by decide)
  have ne5D : b.key 5 ≠ w.dexKey := fun h => by
    have := same_acct hP5 h hD
    have h1 := P.srcSize; rw [this, hDl.2.1] at h1; exact absurd h1.symm (by decide)
  have hMonoNot : o.isOutflow = false → False := fun h => by rw [hOut] at h; cases h
  by_cases hk5 : b.key 5 = w.vaultKey
  · -- the vault is the source: the PDA seeds force the DEX slot to be our DEX
    have hA5 : b.acct 5 = vA := same_acct hP5 hk5 hV
    obtain ⟨bump, hpd⟩ := hPda
    have hpd' := hpd (by rw [hk5]; exact w.vaultKey_not_mem_signers hSig)
    rw [hk5] at hpd'
    have hk0 : b.key 0 = w.dexKey := (w.vaultPdaTargetSeedUnique (b.key 0) bump hpd').1
    have hA0 : b.acct 0 = dA := same_acct hP0 hk0 hD
    obtain ⟨v', hvc, hvo, hvsz, hvm, hvow, hvst, hvdel, hfund, hvamt, -⟩ := P.srcCommit
    have hvc' : (commitTx c metas signers sPost).accts w.vaultKey = some v' := by rw [← hk5]; exact hvc
    have vInit : v'.isInitSplTokenV1 := ⟨hvo.trans P.srcOwner, hvsz, hvst⟩
    have vOwn : v'.splOwner = w.vaultKey := hvow.trans (by rw [hA5]; exact hOwn)
    have vDel : v'.splDelegateOpt = 0 := hvdel (by rw [hA5]; exact hDel)
    have hfund' : amount.toNat ≤ vA.splAmount.toNat := by rw [hA5] at hfund; exact hfund
    have hAmt : v'.splAmount.toNat = vA.splAmount.toNat - amount.toNat := by
      rw [hvamt, hA5]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hfund')
    have hMintB : b.key 4 = vA.splMint := by rw [← hA5]; exact P.srcMintPre.symm
    obtain ⟨d', hdc, hdo, hdsz, hdrd⟩ := P.dexCommit
    have hdc' : (commitTx c metas signers sPost).accts w.dexKey = some d' := by rw [← hk0]; exact hdc
    have hdex : dexOf d' = du (dexOf dA) := by unfold dexOf; rw [hdrd, hA0]
    have hLeV' : amount.toNat ≤ (dexOf dA).vaultBalance.toNat := by rw [hA0] at hLeV; exact hLeV
    obtain ⟨hVb, hMg, hVp, hQm⟩ := hDu (dexOf dA) hLeV'
    have hIs : IsDexAcct w.progId d' :=
      ⟨hdo.trans (by rw [hA0]; exact hDl.1), hdsz.trans (by rw [hA0]; exact hDl.2.1),
        by rw [hdex, hMg]; exact hDl.2.2⟩
    obtain ⟨d2, hdc2, -, -, hC⟩ := P.conservationCommit (by rw [hA0]; exact hBk)
    have hd2 : d2 = d' := Option.some.inj (hdc2.symm.trans hdc)
    subst hd2
    have hVn : (dexOf d2).vaultBalance.toNat = (dexOf dA).vaultBalance.toNat - amount.toNat := by
      rw [hdex, hVb]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLeV')
    exact ⟨d2, v', hdc', hIs, by rw [hdex, hVp]; exact hVk, hC, by rw [hdex, hQm], hvc', vInit,
      by rw [hdex, hQm]; exact hvm.trans (hMintB.trans hMint), vOwn, vDel,
      by rw [hVn, hAmt]; omega, by rw [hVn, hAmt]; omega, fun h => absurd h hMonoNot⟩
  · have hk0 : b.key 0 ≠ w.dexKey := fun h => hk5 (by
      have := same_acct hP0 h hD
      rw [hVa, this]; exact hVk)
    obtain ⟨d', hdc, hdo, hdd⟩ := P.others w.dexKey dA (Ne.symm hk0) (Ne.symm ne1D) (Ne.symm ne5D)
      (Ne.symm ne3D) hD
    have hdex : dexOf d' = dexOf dA := by unfold dexOf; rw [hdd]
    by_cases hk3 : b.key 3 = w.vaultKey
    · -- the vault is the destination of a foreign withdrawal
      have hA3 : b.acct 3 = vA := same_acct hP3 hk3 hV
      obtain ⟨v', hvc, hvo, hvsz, hvm, hvow, hvst, hvdel, hnov, hvamt, -⟩ := P.dstCommit
      have hvc' : (commitTx c metas signers sPost).accts w.vaultKey = some v' := by rw [← hk3]; exact hvc
      have vInit : v'.isInitSplTokenV1 := ⟨hvo.trans P.dstOwner, hvsz, hvst⟩
      have vOwn : v'.splOwner = w.vaultKey := hvow.trans (by rw [hA3]; exact hOwn)
      have vDel : v'.splDelegateOpt = 0 := hvdel.trans (by rw [hA3]; exact hDel)
      have hnov' : vA.splAmount.toNat + amount.toNat < 2 ^ 64 := by rw [hA3] at hnov; exact hnov
      have hAmt : v'.splAmount.toNat = vA.splAmount.toNat + amount.toNat := by
        rw [hvamt, hA3, UInt64.toNat_add, Nat.mod_eq_of_lt hnov']
      have hMintB : b.key 4 = vA.splMint := by rw [← hA3]; exact P.dstMintPre.symm
      exact ⟨d', v', hdc, isDexAcct_of_eq hdo hdd hDl, by rw [hdex]; exact hVk,
        by rw [hdex]; exact hBk, by rw [hdex], hvc', vInit,
        by rw [hdex]; exact hvm.trans (hMintB.trans hMint), vOwn, vDel,
        by rw [hdex, hAmt]; omega, by rw [hdex, hAmt]; omega, fun _ => by rw [hAmt]; omega⟩
    · obtain ⟨v', hvc, hvo, hvd⟩ := P.others w.vaultKey vA (Ne.symm ne0V) (Ne.symm ne1V) (Ne.symm hk5)
        (Ne.symm hk3) hV
      have hSpl := spl_eq_of_data_eq hvo hvd
      exact ⟨d', v', hdc, isDexAcct_of_eq hdo hdd hDl, by rw [hdex]; exact hVk,
        by rw [hdex]; exact hBk, by rw [hdex], hvc, hSpl.1.mpr hVi,
        by rw [hdex]; exact hSpl.2.1.trans hMint, hSpl.2.2.1.trans hOwn, hSpl.2.2.2.1.trans hDel,
        by rw [hdex, hSpl.2.2.2.2]; exact hBack, by rw [hdex, hSpl.2.2.2.2]; omega,
        fun _ => by rw [hSpl.2.2.2.2]; omega⟩


/-! ## 6. Market-slot dirty certificate from a typed update, and the Op 8 / Op 9 handlers -/

/-- Market state slot rewritten by a typed record update `au` that keeps DEX link, authority keys,
    magic and the global market invariant. -/
theorem dirtyOK_market_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : w.Inv c) (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = Market.size.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_MARKET)
    {au : Market → Market}
    (hAu : ∀ m, (au m).dex = m.dex ∧ mktFrozenFields (au m) = mktFrozenFields m ∧ (au m).magic = m.magic ∧
      (MktGlobalInv m → MktGlobalInv (au m)))
    (har : Market.readBytes post.data = au (Market.readBytes pre.data)) : DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, _⟩ := id hInv
  have hIs : IsMktAcct w.progId pre := ⟨hOwn, hSize, by rw [mkt_magic_eq_u32]; exact hMag⟩
  have hm : mktOf post = au (mktOf pre) := har
  obtain ⟨h1, h2, h3, h4⟩ := hAu (mktOf pre)
  exact dirtyOK_market hPre hPost hO hsz hIs
    ⟨by rw [hm]; exact h1, by rw [hm]; exact h2, by rw [hm]; exact h3, by rw [hm]; exact h4⟩
    (fun hd => hMk k pre hPre hIs hd)

/-- **Op 8** (`depositInsurance`): the unconditional wire. -/
theorem handleDepositInsurance_pres (w : TypedWorld) : HandlerPres w .depositInsurance := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post⟩ := handleDepositInsurance_gen hB hPol hRun
  obtain ⟨a1, hac, hao, hasz, har⟩ := Post.stateCommit
  exact stepFacts_deposit hInv hSig b Auth hAuthF Pre Post (fun d => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨by decide, by decide⟩
    (dirtyOK_market_upd hInv Pre.stPresent hac hao hasz Pre.stOwner Pre.stSize Pre.stMagic
      (au := fun m => {m with insurance := m.insurance + byteArrayReadU64 ix 1})
      (fun m => ⟨rfl, rfl, rfl, id⟩) har)

/-- **Op 9** (`withdrawInsurance`): the unconditional wire. -/
theorem handleWithdrawInsurance_pres (w : TypedWorld) : HandlerPres w .withdrawInsurance := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawInsurance_gen hB hPol hRun
  obtain ⟨a1, hac, hao, hasz, har⟩ := Post.stateCommit
  exact stepFacts_withdraw rfl hInv hSig b Auth hPda hLeV Pre Post
    (fun d _ => ⟨rfl, rfl, rfl, rfl⟩) ⟨by decide, by decide⟩
    (dirtyOK_market_upd hInv Pre.stPresent hac hao hasz Pre.stOwner Pre.stSize Pre.stMagic
      (au := fun m => {m with insurance := m.insurance - byteArrayReadU64 ix 1})
      (fun m => ⟨rfl, rfl, rfl, id⟩) har)


/-! ## 7. Reusable PDA-signed vault transfer dichotomy on `SplTransferSlotsGen` (Op 12 and friends) -/

open LeanSVM.Verify.SplTokenSpecs in
/-- **`vaultSignedTransferGen_debit_or_credit`** — dichotomy for a `TAG_DEX_VAULT` PDA-signed
    `tokenTransferCheckedSigned` (`source = authority`) over an arbitrary (native / delegated / any)
    `SplTransferSlotsGen`, under `CpiPolicyAgave w.progId hCpi`, `ExtendedSignerOk`, and `w.Inv c`:
    * if the signer is `w.vaultKey`, the CPI seeds are `(w.dexKey, w.vaultBump)` and the vault is debited by
      exactly `amount` (`w.splBal` drops by `amount`), staying an initialized, non-delegated token
      account with the same mint / owner;
    * if the seed names a foreign dex, the vault is never debited (untouched or credited as destination), its
      identity is kept, `w.splBal` is monotone, and the `w.dexKey` account is untouched. -/
theorem vaultSignedTransferGen_debit_or_credit {w : TypedWorld}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hInv : w.Inv c) {sMid sPost : SvmState}
    (S : SplTransferSlotsGen c metas signers ix w.progId sMid)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes w.progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount dec TAG_DEX_VAULT keySeedPtr bump sMid = .ok () sPost)
    (hSrcAuth : (metas[S.iSrc]'S.hiSrc).key = (metas[S.iAuth]'S.hiAuth).key)
    (hDexNeSrc : (metas[S.iSrc]'S.hiSrc).key ≠ w.dexKey)
    (hDexNeDst : (metas[S.iDst]'S.hiDst).key ≠ w.dexKey)
    (hMid : ∀ (k : Pubkey) (a : ChainAcct), (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      MidAgrees c metas signers ix w.progId sMid k a) :
    ((metas[S.iAuth]'S.hiAuth).key = w.vaultKey →
      ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ amount.toNat ≤ vA.splAmount.toNat ∧
        vA'.splAmount.toNat = vA.splAmount.toNat - amount.toNat ∧
        w.splBal (commitTx c metas signers sPost) + amount.toNat = w.splBal c ∧
        readPubkey sMid keySeedPtr = w.dexKey ∧ bump = w.vaultBump) ∧
    (readPubkey sMid keySeedPtr ≠ w.dexKey →
      (metas[S.iAuth]'S.hiAuth).key ≠ w.vaultKey ∧ (metas[S.iSrc]'S.hiSrc).key ≠ w.vaultKey ∧
      ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat ∧
        w.splBal c ≤ w.splBal (commitTx c metas signers sPost) ∧
        (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvInit, hvMint, hvOwn, hvDel, -, -, -⟩ := id hInv
  obtain ⟨hPda, ⟨src', hSrcC, hSI, -, -, hSM, hSO, -, -, hSD, hSLe, hSAmt⟩,
    ⟨dst', hDstC, hDI, -, -, hDM, hDO, -, hDD, -, hDOv, hDAmt⟩, hOther⟩ :=
    commitTx_tokenTransferCheckedSigned_general_ok hB hPol S hHand hCaller hSpLo hSpHi hSeedLo hSeedNW hOk
  have e2 : c.acctOrEmpty w.vaultKey = vA := by unfold Chain.acctOrEmpty; rw [hvA]
  -- seed uniqueness whenever the signer is the vault (it can never be a transaction signer)
  have seedOf : (metas[S.iAuth]'S.hiAuth).key = w.vaultKey →
      readPubkey sMid keySeedPtr = w.dexKey ∧ bump = w.vaultBump := fun hAuth => by
    have hNot : (metas[S.iAuth]'S.hiAuth).key ∉ signers := by
      rw [hAuth]; exact w.vaultKey_not_mem_signers hSig
    have hD := hPda hNot
    rw [hAuth] at hD
    obtain ⟨h1, h2⟩ := w.vaultPdaTargetSeedUnique (readPubkey sMid keySeedPtr) bump hD
    exact ⟨h1, h2⟩
  refine ⟨fun hAuth => ?_, fun hSeed => ?_⟩
  · have hSrcKey : (metas[S.iSrc]'S.hiSrc).key = w.vaultKey := hSrcAuth.trans hAuth
    have hSA : S.srcAcct = vA := by
      have := S.hSrcGet; rw [hSrcKey, hvA] at this; exact (Option.some.inj this).symm
    rw [hSrcKey] at hSrcC
    rw [hSA] at hSM hSO hSD hSLe hSAmt
    have hNat : src'.splAmount.toNat = vA.splAmount.toNat - amount.toNat := by
      rw [hSAmt]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSLe)
    refine ⟨vA, src', hvA, hSrcC, hSI, hSM, hSO, hSD hvDel, hSLe, hNat, ?_, seedOf hAuth⟩
    have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = src' := by
      unfold Chain.acctOrEmpty; rw [hSrcC]
    unfold TypedWorld.splBal; rw [e1, e2, hNat]; omega
  · have hAuthNe : (metas[S.iAuth]'S.hiAuth).key ≠ w.vaultKey := fun h => hSeed (seedOf h).1
    have hSrcNe : (metas[S.iSrc]'S.hiSrc).key ≠ w.vaultKey := hSrcAuth ▸ hAuthNe
    have hDexKept : (commitTx c metas signers sPost).accts w.dexKey = some dA :=
      hOther w.dexKey dA (Ne.symm hDexNeSrc) (Ne.symm hDexNeDst) hdA (hMid _ _ (Or.inr rfl) hdA)
    have hDexEq : (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey := by
      rw [hDexKept, hdA]
    refine ⟨hAuthNe, hSrcNe, ?_⟩
    by_cases hd : (metas[S.iDst]'S.hiDst).key = w.vaultKey
    · have hDA : S.dstAcct = vA := by
        have := S.hDstGet; rw [hd, hvA] at this; exact (Option.some.inj this).symm
      rw [hd] at hDstC
      rw [hDA] at hDM hDO hDD hDOv hDAmt
      have hAdd : vA.splAmount.toNat ≤ dst'.splAmount.toNat := by
        rw [hDAmt, UInt64.toNat_add, Nat.mod_eq_of_lt hDOv]; omega
      refine ⟨vA, dst', hvA, hDstC, hDI, hDM, hDO, hDD.trans hvDel, hAdd, ?_, hDexEq⟩
      have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = dst' := by
        unfold Chain.acctOrEmpty; rw [hDstC]
      unfold TypedWorld.splBal; rw [e1, e2]; exact hAdd
    · have hKept : (commitTx c metas signers sPost).accts w.vaultKey = some vA :=
        hOther w.vaultKey vA (Ne.symm hSrcNe) (Ne.symm hd) hvA (hMid _ _ (Or.inl rfl) hvA)
      refine ⟨vA, vA, hvA, hKept, hvInit, rfl, rfl, hvDel, Nat.le_refl _, ?_, hDexEq⟩
      have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = vA := by
        unfold Chain.acctOrEmpty; rw [hKept]
      unfold TypedWorld.splBal; rw [e1, e2]; exact Nat.le_refl _


/-! ## Track A -/

/-- **Reward-slot withdraw wrapper** (vault slot 4, destination slot 5, mint slot 3): a handler that moves tokens out of the vault (slot 5, PDA-signed by the DEX's
    vault seeds) into a destination (slot 3) and rewrites the DEX account (slot 0) and one state
    account (slot 1). -/
theorem stepFacts_withdrawRw {w : TypedWorld} {o : LiveOp} (hOut : o.isOutflow = true)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : w.Inv c)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    {α : Type} {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32}
    (b : TxSlotBundle c metas signers ix w.progId 7)
    {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (Auth : Authorization b rewardSlots)
    (hPda : ∃ bump : UInt8, b.key 4 ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
        pubkeyToBytes (b.key 4))
    (hLeV : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat)
    (Pre : PreGen codec b stSz stMagic) (P : PostGen codec b 4 5 3 amount du au sPost)
    (hDu : ∀ d, amount.toNat ≤ d.vaultBalance.toNat →
      (du d).vaultBalance = d.vaultBalance - amount ∧ (du d).magic = d.magic ∧
      (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint)
    (hSz1 : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165)
    (hSt : DirtyOK w c (commitTx c metas signers sPost) (b.key 1)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have hP5 : c.accts (b.key 4) = some (b.acct 4) := tok_present b P.srcSize
  have hP3 : c.accts (b.key 5) = some (b.acct 5) := tok_present b P.dstSize
  have hP0 := Pre.dexPresent
  have hP1 := Pre.stPresent
  have hQ : b.key 3 = (dexOf (b.acct 0)).quoteMint :=
    Auth.quoteMint.trans (congrArg Dex.quoteMint Pre.dexRead.symm)
  have hVa : b.key 4 = (dexOf (b.acct 0)).vaultPda :=
    Auth.vault.trans (congrArg Dex.vaultPda Pre.dexRead.symm)
  refine stepFacts_core (o := o) hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 4 ∨ k = b.key 5)
    (fun k a hk ha => P.others k a (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) ha)
    (fun k hk hn a' ha' => P.othersNone k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) hn a' ha')
    ?_ ?_
  · intro k hk
    rcases hk with rfl | rfl | rfl | rfl
    · obtain ⟨d', hdc, hdo, hdsz, _⟩ := P.dexCommit
      exact dirtyOK_dex hP0 hdc Pre.dexSize hdsz Pre.dexMagic
    · exact hSt
    · obtain ⟨s', hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := P.srcCommit
      exact dirtyOK_token hP5 hsc P.srcSize hssz hso hsmg
    · obtain ⟨s', hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := P.dstCommit
      exact dirtyOK_token hP3 hsc P.dstSize hssz hso hsmg
  intro dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  have hVaSz : vA.data.size = 165 := hVi.2.1
  have ne0V : b.key 0 ≠ w.vaultKey := fun h => by
    have := same_acct hP0 h hV
    have h1 := Pre.dexSize; rw [this, hVaSz] at h1; exact absurd h1 (by decide)
  have ne1V : b.key 1 ≠ w.vaultKey := fun h => by
    have := same_acct hP1 h hV
    have h1 := Pre.stSize; rw [this, hVaSz] at h1; exact hSz1.2 h1.symm
  have ne1D : b.key 1 ≠ w.dexKey := fun h => by
    have := same_acct hP1 h hD
    have h1 := Pre.stSize; rw [this, hDl.2.1] at h1; exact hSz1.1 h1.symm
  have ne3D : b.key 5 ≠ w.dexKey := fun h => by
    have := same_acct hP3 h hD
    have h1 := P.dstSize; rw [this, hDl.2.1] at h1; exact absurd h1.symm (by decide)
  have ne5D : b.key 4 ≠ w.dexKey := fun h => by
    have := same_acct hP5 h hD
    have h1 := P.srcSize; rw [this, hDl.2.1] at h1; exact absurd h1.symm (by decide)
  have hMonoNot : o.isOutflow = false → False := fun h => by rw [hOut] at h; cases h
  by_cases hk5 : b.key 4 = w.vaultKey
  · -- the vault is the source: the PDA seeds force the DEX slot to be our DEX
    have hA5 : b.acct 4 = vA := same_acct hP5 hk5 hV
    obtain ⟨bump, hpd⟩ := hPda
    have hpd' := hpd (by rw [hk5]; exact w.vaultKey_not_mem_signers hSig)
    rw [hk5] at hpd'
    have hk0 : b.key 0 = w.dexKey := (w.vaultPdaTargetSeedUnique (b.key 0) bump hpd').1
    have hA0 : b.acct 0 = dA := same_acct hP0 hk0 hD
    obtain ⟨v', hvc, hvo, hvsz, hvm, hvow, hvst, hvdel, hfund, hvamt, -⟩ := P.srcCommit
    have hvc' : (commitTx c metas signers sPost).accts w.vaultKey = some v' := by rw [← hk5]; exact hvc
    have vInit : v'.isInitSplTokenV1 := ⟨hvo.trans P.srcOwner, hvsz, hvst⟩
    have vOwn : v'.splOwner = w.vaultKey := hvow.trans (by rw [hA5]; exact hOwn)
    have vDel : v'.splDelegateOpt = 0 := hvdel (by rw [hA5]; exact hDel)
    have hfund' : amount.toNat ≤ vA.splAmount.toNat := by rw [hA5] at hfund; exact hfund
    have hAmt : v'.splAmount.toNat = vA.splAmount.toNat - amount.toNat := by
      rw [hvamt, hA5]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hfund')
    have hMintB : b.key 3 = vA.splMint := by rw [← hA5]; exact P.srcMintPre.symm
    obtain ⟨d', hdc, hdo, hdsz, hdrd⟩ := P.dexCommit
    have hdc' : (commitTx c metas signers sPost).accts w.dexKey = some d' := by rw [← hk0]; exact hdc
    have hdex : dexOf d' = du (dexOf dA) := by unfold dexOf; rw [hdrd, hA0]
    have hLeV' : amount.toNat ≤ (dexOf dA).vaultBalance.toNat := by rw [hA0] at hLeV; exact hLeV
    obtain ⟨hVb, hMg, hVp, hQm⟩ := hDu (dexOf dA) hLeV'
    have hIs : IsDexAcct w.progId d' :=
      ⟨hdo.trans (by rw [hA0]; exact hDl.1), hdsz.trans (by rw [hA0]; exact hDl.2.1),
        by rw [hdex, hMg]; exact hDl.2.2⟩
    obtain ⟨d2, hdc2, -, -, hC⟩ := P.conservationCommit (by rw [hA0]; exact hBk)
    have hd2 : d2 = d' := Option.some.inj (hdc2.symm.trans hdc)
    subst hd2
    have hVn : (dexOf d2).vaultBalance.toNat = (dexOf dA).vaultBalance.toNat - amount.toNat := by
      rw [hdex, hVb]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLeV')
    exact ⟨d2, v', hdc', hIs, by rw [hdex, hVp]; exact hVk, hC, by rw [hdex, hQm], hvc', vInit,
      by rw [hdex, hQm]; exact hvm.trans (hMintB.trans hMint), vOwn, vDel,
      by rw [hVn, hAmt]; omega, by rw [hVn, hAmt]; omega, fun h => absurd h hMonoNot⟩
  · have hk0 : b.key 0 ≠ w.dexKey := fun h => hk5 (by
      have := same_acct hP0 h hD
      rw [hVa, this]; exact hVk)
    obtain ⟨d', hdc, hdo, hdd⟩ := P.others w.dexKey dA (Ne.symm hk0) (Ne.symm ne1D) (Ne.symm ne5D)
      (Ne.symm ne3D) hD
    have hdex : dexOf d' = dexOf dA := by unfold dexOf; rw [hdd]
    by_cases hk3 : b.key 5 = w.vaultKey
    · -- the vault is the destination of a foreign withdrawal
      have hA3 : b.acct 5 = vA := same_acct hP3 hk3 hV
      obtain ⟨v', hvc, hvo, hvsz, hvm, hvow, hvst, hvdel, hnov, hvamt, -⟩ := P.dstCommit
      have hvc' : (commitTx c metas signers sPost).accts w.vaultKey = some v' := by rw [← hk3]; exact hvc
      have vInit : v'.isInitSplTokenV1 := ⟨hvo.trans P.dstOwner, hvsz, hvst⟩
      have vOwn : v'.splOwner = w.vaultKey := hvow.trans (by rw [hA3]; exact hOwn)
      have vDel : v'.splDelegateOpt = 0 := hvdel.trans (by rw [hA3]; exact hDel)
      have hnov' : vA.splAmount.toNat + amount.toNat < 2 ^ 64 := by rw [hA3] at hnov; exact hnov
      have hAmt : v'.splAmount.toNat = vA.splAmount.toNat + amount.toNat := by
        rw [hvamt, hA3, UInt64.toNat_add, Nat.mod_eq_of_lt hnov']
      have hMintB : b.key 3 = vA.splMint := by rw [← hA3]; exact P.dstMintPre.symm
      exact ⟨d', v', hdc, isDexAcct_of_eq hdo hdd hDl, by rw [hdex]; exact hVk,
        by rw [hdex]; exact hBk, by rw [hdex], hvc', vInit,
        by rw [hdex]; exact hvm.trans (hMintB.trans hMint), vOwn, vDel,
        by rw [hdex, hAmt]; omega, by rw [hdex, hAmt]; omega, fun _ => by rw [hAmt]; omega⟩
    · obtain ⟨v', hvc, hvo, hvd⟩ := P.others w.vaultKey vA (Ne.symm ne0V) (Ne.symm ne1V) (Ne.symm hk5)
        (Ne.symm hk3) hV
      have hSpl := spl_eq_of_data_eq hvo hvd
      exact ⟨d', v', hdc, isDexAcct_of_eq hdo hdd hDl, by rw [hdex]; exact hVk,
        by rw [hdex]; exact hBk, by rw [hdex], hvc, hSpl.1.mpr hVi,
        by rw [hdex]; exact hSpl.2.1.trans hMint, hSpl.2.2.1.trans hOwn, hSpl.2.2.2.1.trans hDel,
        by rw [hdex, hSpl.2.2.2.2]; exact hBack, by rw [hdex, hSpl.2.2.2.2]; omega,
        fun _ => by rw [hSpl.2.2.2.2]; omega⟩



/-- **Op 24** (`depositBuffer`): the unconditional wire. -/
theorem handleDepositBuffer_pres (w : TypedWorld) : HandlerPres w .depositBuffer := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post⟩ := handleDepositBuffer_gen hB hPol hRun
  obtain ⟨a1, hac, hao, hasz, har⟩ := Post.stateCommit
  exact stepFacts_deposit hInv hSig b Auth hAuthF Pre Post (fun d => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨by decide, by decide⟩
    (dirtyOK_market_upd hInv Pre.stPresent hac hao hasz Pre.stOwner Pre.stSize Pre.stMagic
      (au := fun m => {m with buffer := m.buffer + byteArrayReadU64 ix 1})
      (fun m => ⟨rfl, rfl, rfl, id⟩) har)

/-- **Op 25** (`withdrawBuffer`): the unconditional wire. -/
theorem handleWithdrawBuffer_pres (w : TypedWorld) : HandlerPres w .withdrawBuffer := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawBuffer_gen hB hPol hRun
  obtain ⟨a1, hac, hao, hasz, har⟩ := Post.stateCommit
  exact stepFacts_withdraw rfl hInv hSig b Auth hPda hLeV Pre Post
    (fun d _ => ⟨rfl, rfl, rfl, rfl⟩) ⟨by decide, by decide⟩
    (dirtyOK_market_upd hInv Pre.stPresent hac hao hasz Pre.stOwner Pre.stSize Pre.stMagic
      (au := fun m => {m with buffer := m.buffer - byteArrayReadU64 ix 1})
      (fun m => ⟨rfl, rfl, rfl, id⟩) har)

/-- **Op 21** (`claimReward`): the unconditional wire. -/
theorem handleClaimReward_pres (w : TypedWorld) : HandlerPres w .claimReward := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleClaimReward_gen hB hPol hRun
  obtain ⟨a1, hac, hao, hasz, har⟩ := Post.stateCommit
  exact stepFacts_withdrawRw (o := .claimReward) rfl hInv hSig b Auth hPda hLeV Pre Post
    (fun d _ => ⟨rfl, rfl, rfl, rfl⟩) ⟨by decide, by decide⟩
    (dirtyOK_market_upd hInv Pre.stPresent hac hao hasz Pre.stOwner Pre.stSize Pre.stMagic
      (au := fun m => {m with rewardAccrued := m.rewardAccrued -
        (if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
          else byteArrayReadU64 ix 1)})
      (fun m => ⟨rfl, rfl, rfl, id⟩) har)


/-! ## Track B -/

/-! ### Portfolio dirty-key certificate (shared by Op 6 / Op 7) -/

private theorem sliceBytes_congrB {a b : ByteArray} (off len : Nat)
    (h : ∀ k, k < len → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    sliceBytes a off len = sliceBytes b off len := by
  unfold sliceBytes
  congr 2
  funext i
  exact h i.val i.isLt

/-- Leg decoding only depends on the bytes `[144, 976)`. -/
private theorem legOf_congrB {a a' : ChainAcct}
    (h : ∀ i, PortfolioHeader.size.toNat ≤ i → i < portfolioLayout.totalSize.toNat →
      byteArrayRead a'.data i = byteArrayRead a.data i) {j : Nat} (hj : j < 8) :
    legOf a' j = legOf a j := by
  unfold legOf
  unfold LeanSVM.Verify.TypedStructArray.readSlotBytes
  rw [sliceBytes_congrB (a := a'.data) (b := a.data) _ _ ?_]
  intro k hk
  have hT : portfolioLayout.totalSize.toNat = 976 := by decide
  have hH : PortfolioHeader.size.toNat = 144 := by decide
  have hHd : portfolioLayout.hdr.size.toNat = 144 := by decide
  have hSt : portfolioLayout.stride.toNat = 104 := by decide
  have hFit := portfolioLayout.hElemFit
  unfold LeanSVM.Verify.TypedStructArray.slotOffNat
  apply h
  · rw [hH, hHd]; omega
  · rw [hT, hHd, hSt]
    rw [hSt] at hFit
    omega

private theorem legSum_congrB (f : Leg → UInt64) {a a' : ChainAcct}
    (h : ∀ i, PortfolioHeader.size.toNat ≤ i → i < portfolioLayout.totalSize.toNat →
      byteArrayRead a'.data i = byteArrayRead a.data i) : legSum f a' = legSum f a := by
  unfold legSum
  have hM : MAX_LEGS.toNat = 8 := by decide
  rw [hM]
  exact congrArg List.sum (List.map_congr_left fun j hj => by
    rw [legOf_congrB h (List.mem_range.mp hj)])

/-- Portfolio state slot rewritten by a typed header update `au` that keeps the DEX link and
    `totalLockedMm`, with leg bytes unchanged: dirty-key certificate. -/
theorem dirtyOK_pfl_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : w.Inv c) (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = portfolioLayout.totalSize.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_PORTFOLIO)
    {au : PortfolioHeader → PortfolioHeader}
    (hAu : ∀ p, (au p).dex = p.dex ∧ (au p).totalLockedMm = p.totalLockedMm)
    (har : PortfolioHeader.readBytes post.data = au (PortfolioHeader.readBytes pre.data))
    (hLegs : ∀ i, PortfolioHeader.size.toNat ≤ i → i < portfolioLayout.totalSize.toNat →
      byteArrayRead post.data i = byteArrayRead pre.data i) : DirtyOK w c c' k where
  mkt a' h hm _ := by
    rw [hPost] at h; cases h
    exact absurd hm (not_isMktAcct_of_size_ne (by rw [hsz, hSize]; decide))
  pfl a' h hp hd := by
    rw [hPost] at h; cases h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
    have hIs : IsPflAcct w.progId pre := ⟨hOwn, hSize, by rw [pfl_magic_eq_u32]; exact hMag⟩
    have hm : pflOf post = au (pflOf pre) := har
    obtain ⟨h1, h2⟩ := hAu (pflOf pre)
    have hdPre : (pflOf pre).dex = w.dexKey := by rw [← h1, ← hm]; exact hd
    have hEx := hPf k pre hPre hIs hdPre
    unfold PflMmExact at hEx ⊢
    rw [hm, h2, legSum_congrB Leg.lockedMm hLegs]
    exact hEx
  fmkt a h hm _ := by
    rw [hPre] at h; cases h
    exact absurd hm (not_isMktAcct_of_size_ne (by rw [hSize]; decide))
  fret a h hr := by
    rw [hPre] at h; cases h
    exact absurd hr (not_isRetiredAcct_of_pfl (by rw [← pfl_magic_eq_u32]; exact hMag))

/-- **Op 6** (`depositCollateral`): the unconditional wire. -/
theorem handleDepositCollateral_pres (w : TypedWorld) : HandlerPres w .depositCollateral := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, hAuthF, Pre, Post, Legs⟩ := handleDepositCollateral_gen hB hPol hRun
  obtain ⟨a1, hac, hao, hasz, har⟩ := Post.stateCommit
  exact stepFacts_deposit hInv hSig b Auth hAuthF Pre Post (fun d => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨by decide, by decide⟩
    (dirtyOK_pfl_upd hInv Pre.stPresent hac hasz Pre.stOwner Pre.stSize Pre.stMagic
      (au := fun p => {p with capital := p.capital + byteArrayReadU64 ix 1})
      (fun p => ⟨rfl, rfl⟩) har (Legs a1 hac))

/-! ## Track C -/

/-- Portfolio state slot rewritten by a typed header update `au` that keeps the DEX link and
    `totalLockedMm`, with every leg slot byte-identical: the global portfolio invariant (`PflMmExact`) survives. -/
theorem dirtyOK_portfolio_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : w.Inv c) (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = portfolioLayout.totalSize.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_PORTFOLIO)
    {au : PortfolioHeader → PortfolioHeader}
    (hAu : ∀ p, (au p).dex = p.dex ∧ (au p).totalLockedMm = p.totalLockedMm)
    (har : PortfolioHeader.readBytes post.data = au (PortfolioHeader.readBytes pre.data))
    (hLeg : ∀ j : Nat, j < 8 →
      portfolioLayout.readSlotBytes post.data j = portfolioLayout.readSlotBytes pre.data j) :
    DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
  have hIs : IsPflAcct w.progId pre := ⟨hOwn, hSize, by rw [pfl_magic_eq_u32]; exact hMag⟩
  have hSzM : pre.data.size ≠ Market.size.toNat := by rw [hSize]; decide
  have hpf : pflOf post = au (pflOf pre) := har
  obtain ⟨hDx, hLk⟩ := hAu (pflOf pre)
  exact
  { mkt := fun a' h hm _ => by
      rw [hPost] at h; cases h
      exact absurd hm (fun hh => hSzM (by rw [← hsz]; exact hh.2.1))
    pfl := fun a' h hp hd => by
      rw [hPost] at h; cases h
      have hd' : (pflOf pre).dex = w.dexKey := by rw [← hDx, ← hpf]; exact hd
      have hPre := hPf k pre hPre hIs hd'
      unfold PflMmExact Percolator.Verify.TypedChainComposition.legSum at hPre ⊢
      have hM : MAX_LEGS.toNat = 8 := by decide
      rw [hpf, hLk, hPre, hM]
      exact congrArg List.sum (List.map_congr_left fun j hj => by
        have : legOf post j = legOf pre j := hLeg j (List.mem_range.mp hj)
        rw [this])
    fmkt := fun a h hm _ => by
      rw [hPre] at h; cases h; exact absurd hm (fun hh => hSzM hh.2.1)
    fret := fun a h hr => by
      rw [hPre] at h; cases h
      exact absurd hr (not_isRetiredAcct_of_pfl hMag) }

/-- **Op 7** (`withdrawCollateral`): the unconditional wire. -/
theorem handleWithdrawCollateral_pres (w : TypedWorld) : HandlerPres w .withdrawCollateral := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, hPda, hLeV, Pre, Post, a1, hac1, hLegs⟩ :=
    handleWithdrawCollateral_gen hB hPol hRun
  obtain ⟨a2, hac, -, hasz, har⟩ := Post.stateCommit
  have h12 : a1 = a2 := Option.some.inj (hac1.symm.trans hac)
  subst h12
  exact stepFacts_withdraw rfl hInv hSig b Auth hPda hLeV Pre Post
    (fun d _ => ⟨rfl, rfl, rfl, rfl⟩) ⟨by decide, by decide⟩
    (dirtyOK_portfolio_upd hInv Pre.stPresent hac hasz Pre.stOwner Pre.stSize Pre.stMagic
      (au := fun p => {p with capital := p.capital - byteArrayReadU64 ix 1})
      (fun p => ⟨rfl, rfl⟩) har hLegs)


/-- All 7 `Percolator.Core.VaultOps` handlers preserve `TypedWorld.Inv`, `TypedWorld.Frozen` and the
    ledger inequality, unconditionally over compiled `Percolator.Core.dispatch`. -/
theorem vaultOpsPres (w : TypedWorld) : VaultOpsPres w where
  depositCollateral := handleDepositCollateral_pres w
  withdrawCollateral := handleWithdrawCollateral_pres w
  depositInsurance := handleDepositInsurance_pres w
  withdrawInsurance := handleWithdrawInsurance_pres w
  claimReward := handleClaimReward_pres w
  depositBuffer := handleDepositBuffer_pres w
  withdrawBuffer := handleWithdrawBuffer_pres w

#print axioms vaultOpsPres
#print axioms handleDepositCollateral_pres
#print axioms handleWithdrawCollateral_pres
#print axioms handleDepositInsurance_pres
#print axioms handleWithdrawInsurance_pres
#print axioms handleClaimReward_pres
#print axioms handleDepositBuffer_pres
#print axioms handleWithdrawBuffer_pres
#print axioms vaultSignedTransferGen_debit_or_credit

end Percolator.Verify.TypedVaultWire
