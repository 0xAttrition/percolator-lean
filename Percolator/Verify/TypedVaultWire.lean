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
  simp only [Chain.acctOrEmpty, h]

private theorem mkt_magic_eq_u32 (a : ChainAcct) : (mktOf a).magic = byteArrayReadU32 a.data 0 := rfl

private theorem pfl_magic_eq_u32 (a : ChainAcct) : (pflOf a).magic = byteArrayReadU32 a.data 0 := rfl

private theorem isDexAcct_of_eq {progId : Pubkey} {a a' : ChainAcct} (hO : a'.owner = a.owner)
    (hD : a'.data = a.data) (h : IsDexAcct progId a) : IsDexAcct progId a' := by
  simpa only [IsDexAcct, dexOf, hO, hD] using h

private theorem isMktAcct_of_eq {progId : Pubkey} {a a' : ChainAcct} (hO : a'.owner = a.owner)
    (hD : a'.data = a.data) (h : IsMktAcct progId a) : IsMktAcct progId a' := by
  simpa only [IsMktAcct, mktOf, hO, hD] using h

private theorem isPflAcct_of_eq {progId : Pubkey} {a a' : ChainAcct} (hO : a'.owner = a.owner)
    (hD : a'.data = a.data) (h : IsPflAcct progId a) : IsPflAcct progId a' := by
  simpa only [IsPflAcct, pflOf, hO, hD] using h

private theorem isRetiredAcct_of_eq {progId : Pubkey} {a a' : ChainAcct} (hO : a'.owner = a.owner)
    (hD : a'.data = a.data) (h : IsRetiredAcct progId a) : IsRetiredAcct progId a' := by
  simpa only [IsRetiredAcct, hO, hD] using h

private theorem not_isMktAcct_of_size_ne {p : Pubkey} {a : ChainAcct}
    (h : a.data.size ≠ Market.size.toNat) : ¬ IsMktAcct p a := fun hm => h hm.2.1

private theorem not_isPflAcct_of_size_ne {p : Pubkey} {a : ChainAcct}
    (h : a.data.size ≠ portfolioLayout.totalSize.toNat) : ¬ IsPflAcct p a := fun hp => h hp.2.1

private theorem not_isRetiredAcct_of_magic {p : Pubkey} {a : ChainAcct} {m : UInt32}
    (h : byteArrayReadU32 a.data 0 = m) (hm : m ≠ MAGIC_CLOSED := by decide) :
    ¬ IsRetiredAcct p a := fun hr => hm (h.symm.trans hr.2.2)

private theorem spl_eq_of_data_eq {a a' : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    (a'.isInitSplTokenV1 ↔ a.isInitSplTokenV1) ∧ a'.splMint = a.splMint ∧
    a'.splOwner = a.splOwner ∧ a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount := by
  simp only [ChainAcct.isInitSplTokenV1, ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner,
    ChainAcct.splDelegateOpt, ChainAcct.splAmount, hO, hD, and_self]

/-! ## 2. Behaviour of a dirty key (the four accounts a vault handler may rewrite) -/

/-- Everything `StepFacts` needs about one rewritten key (market / portfolio / frozen / retired
    clauses). -/
structure DirtyOK (w : TypedWorld) (c c' : AccountDb) (k : Pubkey) : Prop where
  mkt : ∀ a', c'.accts k = some a' → IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey →
    MktGlobalInv (mktOf a')
  pfl : ∀ a', c'.accts k = some a' → IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey → PflMmExact a'
  fmkt : ∀ a, c.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey →
    ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct w.progId a' ∧ (mktOf a').dex = w.dexKey ∧
          mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct w.progId a')
  fret : ∀ a, c.accts k = some a → IsRetiredAcct w.progId a →
    ∃ a', c'.accts k = some a' ∧ IsRetiredAcct w.progId a'

/-- A dirty key whose pre/post accounts are neither market- nor portfolio-sized. -/
theorem DirtyOK.sized {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hMktPre : pre.data.size ≠ Market.size.toNat)
    (hMktPost : post.data.size ≠ Market.size.toNat)
    (hPflPost : post.data.size ≠ portfolioLayout.totalSize.toNat)
    (hRet : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c c' k where
  mkt _ h hm _ := absurd hm (not_isMktAcct_of_size_ne (Option.some.inj (hPost.symm.trans h) ▸ hMktPost))
  pfl _ h hp _ := absurd hp (not_isPflAcct_of_size_ne (Option.some.inj (hPost.symm.trans h) ▸ hPflPost))
  fmkt _ h hm _ := absurd hm (not_isMktAcct_of_size_ne (Option.some.inj (hPre.symm.trans h) ▸ hMktPre))
  fret _ h hr := ⟨post, hPost, hRet (Option.some.inj (hPre.symm.trans h) ▸ hr)⟩

/-! ## 3. The generic vault-handler `StepFacts` core -/

/-- **Core**: a handler that rewrites only the keys in `DirtyKeys` (each with a `DirtyOK` certificate),
    leaves every other key's owner / data intact, and whose DEX + vault post-state is described by
    `hDV` satisfies `StepFacts`. -/
theorem stepFacts_core {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
    (hInv : w.Inv c) (DirtyKeys : Pubkey → Prop)
    (hOth : ∀ k a, ¬ DirtyKeys k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hOthN : ∀ k, ¬ DirtyKeys k → c.accts k = none →
      ∀ a', (commitTx c metas signers sPost).accts k = some a' →
        a'.owner = Pubkey.zero ∧ a'.data.size = 0)
    (hDirty : ∀ k, DirtyKeys k → DirtyOK w c (commitTx c metas signers sPost) k)
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA →
      IsDexAcct w.progId dA → (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      vA.isInitSplTokenV1 → vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey →
      vA.splDelegateOpt = 0 → (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat →
      ∃ dA' vA', (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧
        IsDexAcct w.progId dA' ∧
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
    simp only [TypedWorld.splBal, acctOrEmpty_some_eq hV']
  have hSb0 : w.splBal c = vA.splAmount.toNat := by
    simp only [TypedWorld.splBal, acctOrEmpty_some_eq hV]
  have hVb : w.vaultBal (commitTx c metas signers sPost) = (dexOf dA').vaultBalance.toNat := by
    simp only [TypedWorld.vaultBal, acctOrEmpty_some_eq hD']
  have hVb0 : w.vaultBal c = (dexOf dA).vaultBalance.toNat := by
    simp only [TypedWorld.vaultBal, acctOrEmpty_some_eq hD]
  refine ⟨⟨dA', vA', hD', hDxl, hVk', hBk', hV', hVi', hMint', hOwn', hDel', hBack', ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, by omega, fun hOut => by simpa only [hSb, hSb0] using hMono hOut⟩
  · intro k a' hk' hMl hMd
    by_cases hDk : DirtyKeys k
    · exact (hDirty k hDk).mkt a' hk' hMl hMd
    cases hk : c.accts k with
    | none => exact absurd hMl (not_isMktAcct_of_size_ne ((hOthN k hDk hk a' hk').2 ▸ by decide))
    | some a =>
      obtain ⟨a1, hk1, hO1, hD1⟩ := hOth k a hDk hk
      cases hk'.symm.trans hk1
      have hmEq : mktOf a' = mktOf a := congrArg Market.readBytes hD1
      rw [hmEq]
      exact hMk k a hk (isMktAcct_of_eq hO1.symm hD1.symm hMl) (hmEq ▸ hMd)
  · intro k a' hk' hPl hPd
    by_cases hDk : DirtyKeys k
    · exact (hDirty k hDk).pfl a' hk' hPl hPd
    cases hk : c.accts k with
    | none => exact absurd hPl (not_isPflAcct_of_size_ne ((hOthN k hDk hk a' hk').2 ▸ by decide))
    | some a =>
      obtain ⟨a1, hk1, hO1, hD1⟩ := hOth k a hDk hk
      cases hk'.symm.trans hk1
      have hPflEq : pflOf a' = pflOf a := congrArg PortfolioHeader.readBytes hD1
      have hLegEq : ∀ j, legOf a' j = legOf a j := fun j => congrArg (portfolioLayout.readSlotBytes · j) hD1
      have hpd : (pflOf a).dex = w.dexKey := hPflEq ▸ hPd
      have h := hPf k a hk (isPflAcct_of_eq hO1.symm hD1.symm hPl) hpd
      unfold PflMmExact TypedChainComposition.legSum at h ⊢
      rw [hPflEq]
      simpa only [hLegEq] using h
  · intro dA0 h0 _
    cases hD.symm.trans h0
    exact ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩
  · intro k a hk hMl hMd
    by_cases hDk : DirtyKeys k
    · exact (hDirty k hDk).fmkt a hk hMl hMd
    obtain ⟨a', hk', hO, hD0⟩ := hOth k a hDk hk
    have hmEq : mktOf a' = mktOf a := congrArg Market.readBytes hD0
    exact ⟨a', hk', Or.inl ⟨isMktAcct_of_eq hO hD0 hMl, hmEq ▸ hMd, by rw [hmEq]⟩⟩
  · intro k a hk hRl
    by_cases hDk : DirtyKeys k
    · exact (hDirty k hDk).fret a hk hRl
    obtain ⟨a', hk', hO, hD0⟩ := hOth k a hDk hk
    exact ⟨a', hk', isRetiredAcct_of_eq hO hD0 hRl⟩

/-! ## 4. Shared transfer facts (two record slots `0`, `1` and two token slots `src`, `dst`) -/

private theorem tok_present {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 7) {i : Fin 7}
    (h : (b.acct i).data.size = 165) : c.accts (b.key i) = some (b.acct i) := by
  cases he : c.accts (b.key i) with
  | some a => simp only [TxSlotBundle.acct, Chain.acctOrEmpty, he]
  | none =>
    have ho : (b.acct i).data.size = 0 := by
      simp only [TxSlotBundle.acct, Chain.acctOrEmpty, he]
      rfl
    omega

private theorem same_acct {c : AccountDb} {k k' : Pubkey} {a a' : ChainAcct}
    (h : c.accts k = some a) (hk : k = k') (h' : c.accts k' = some a') : a = a' :=
  Option.some.inj ((hk ▸ h).symm.trans h')

/-- Dirty-key certificate for a token slot: size 165 before/after, same owner, same magic word. -/
private theorem dirtyOK_token {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hsz : pre.data.size = 165) (hsz' : post.data.size = 165) (hO : post.owner = pre.owner)
    (hM : byteArrayReadU32 post.data 0 = byteArrayReadU32 pre.data 0) : DirtyOK w c c' k :=
  DirtyOK.sized hPre hPost (hsz ▸ by decide) (hsz' ▸ by decide) (hsz' ▸ by decide)
    (fun hr => ⟨hO.trans hr.1, hsz' ▸ by decide, hM.trans hr.2.2⟩)

/-- `StepFacts` of a vault transfer that rewrites the DEX (slot 0), one record (slot 1) and two token
    accounts, reduced to its DEX + vault post-state obligation. -/
private theorem stepFacts_xfer {w : TypedWorld} {o : LiveOp} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} (hInv : w.Inv c)
    {α : Type} {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {au : α → α} (Pre : PreGen codec b stSz stMagic)
    (P : PostGen codec b src dst mint amount du au sPost)
    (hSt : DirtyOK w c (commitTx c metas signers sPost) (b.key 1))
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA →
      IsDexAcct w.progId dA → (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      vA.isInitSplTokenV1 → vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey →
      vA.splDelegateOpt = 0 → (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat →
      ∃ dA' vA', (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧
        IsDexAcct w.progId dA' ∧
        (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
        (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
        vA'.splMint = (dexOf dA').quoteMint ∧ vA'.splOwner = w.vaultKey ∧ vA'.splDelegateOpt = 0 ∧
        (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat ∧
        vA.splAmount.toNat + (dexOf dA').vaultBalance.toNat ≤
          vA'.splAmount.toNat + (dexOf dA).vaultBalance.toNat ∧
        (o.isOutflow = false → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  refine stepFacts_core hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
    (fun k a hk => P.others k a (fun h => hk (.inl h)) (fun h => hk (.inr (.inl h)))
      (fun h => hk (.inr (.inr (.inl h)))) (fun h => hk (.inr (.inr (.inr h)))))
    (fun k hk => P.othersNone k (fun h => hk (.inl h)) (fun h => hk (.inr (.inl h)))
      (fun h => hk (.inr (.inr (.inl h)))) (fun h => hk (.inr (.inr (.inr h)))))
    ?_ hDV
  rintro k (rfl | rfl | rfl | rfl)
  · obtain ⟨_, hdc, -, hdsz, -⟩ := P.dexCommit
    have hdx : (b.acct 0).data.size ≠ Market.size.toNat := Pre.dexSize ▸ by decide
    exact DirtyOK.sized Pre.dexPresent hdc hdx (hdsz ▸ hdx) (hdsz ▸ Pre.dexSize ▸ by decide)
      (fun hr => absurd hr (not_isRetiredAcct_of_magic Pre.dexMagic))
  · exact hSt
  · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := P.srcCommit
    exact dirtyOK_token (tok_present b P.srcSize) hsc P.srcSize hssz hso hsmg
  · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := P.dstCommit
    exact dirtyOK_token (tok_present b P.dstSize) hsc P.dstSize hssz hso hsmg

/-- The record and token slots of a vault transfer are never the DEX or the vault (sizes differ). -/
private theorem xfer_ne {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    {α : Type} {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {au : α → α} (Pre : PreGen codec b stSz stMagic)
    (P : PostGen codec b src dst mint amount du au sPost)
    (hSz1 : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165) {dA vA : ChainAcct}
    (hD : c.accts w.dexKey = some dA) (hV : c.accts w.vaultKey = some vA)
    (hDsz : dA.data.size = Dex.size.toNat) (hVsz : vA.data.size = 165) :
    b.key 0 ≠ w.vaultKey ∧ b.key 1 ≠ w.vaultKey ∧ b.key 1 ≠ w.dexKey ∧
      b.key src ≠ w.dexKey ∧ b.key dst ≠ w.dexKey := by
  have e {i : Fin 7} {k : Pubkey} {a : ChainAcct} (hi : c.accts (b.key i) = some (b.acct i))
      (hk : c.accts k = some a) (h : b.key i = k) : (b.acct i).data.size = a.data.size := by
    rw [same_acct hi h hk]
  refine ⟨fun h => ?_, fun h => hSz1.2 ?_, fun h => hSz1.1 ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (Pre.dexSize.symm.trans ((e Pre.dexPresent hV h).trans hVsz)) (by decide)
  · exact Pre.stSize.symm.trans ((e Pre.stPresent hV h).trans hVsz)
  · exact Pre.stSize.symm.trans ((e Pre.stPresent hD h).trans hDsz)
  · exact absurd (P.srcSize.symm.trans ((e (tok_present b P.srcSize) hD h).trans hDsz)) (by decide)
  · exact absurd (P.dstSize.symm.trans ((e (tok_present b P.dstSize) hD h).trans hDsz)) (by decide)

/-- A clean DEX slot: `w.dexKey` keeps its account, so every DEX field is unchanged. -/
private theorem dex_kept {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (P : PostGen codec b src dst mint amount du au sPost) {dA : ChainAcct}
    (hD : c.accts w.dexKey = some dA) (hDl : IsDexAcct w.progId dA) (h0 : b.key 0 ≠ w.dexKey)
    (h1 : b.key 1 ≠ w.dexKey) (hs : b.key src ≠ w.dexKey) (hd : b.key dst ≠ w.dexKey) :
    ∃ d', (commitTx c metas signers sPost).accts w.dexKey = some d' ∧ IsDexAcct w.progId d' ∧
      dexOf d' = dexOf dA := by
  obtain ⟨d', hdc, hdo, hdd⟩ := P.others w.dexKey dA h0.symm h1.symm hs.symm hd.symm hD
  exact ⟨d', hdc, isDexAcct_of_eq hdo hdd hDl, congrArg Dex.readBytes hdd⟩

/-- Dirty-key certificate for a market state slot rewritten by a typed update that keeps
    the DEX link, authority keys, and magic, and preserves the global market invariant. -/
theorem dirtyOK_market {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size)
    (hIs : IsMktAcct w.progId pre)
    (hKeep : (mktOf post).dex = (mktOf pre).dex ∧
      mktFrozenFields (mktOf post) = mktFrozenFields (mktOf pre) ∧
      (mktOf post).magic = (mktOf pre).magic ∧ (MktGlobalInv (mktOf pre) → MktGlobalInv (mktOf post)))
    (hGI : (mktOf pre).dex = w.dexKey → MktGlobalInv (mktOf pre)) : DirtyOK w c c' k where
  mkt _ h _ hd := by
    cases hPost.symm.trans h
    exact hKeep.2.2.2 (hGI (hKeep.1 ▸ hd))
  pfl _ h hp _ := by
    cases hPost.symm.trans h
    exact absurd hp (not_isPflAcct_of_size_ne (hsz.trans hIs.2.1 ▸ by decide))
  fmkt _ h _ hd := by
    cases hPre.symm.trans h
    exact ⟨post, hPost, Or.inl ⟨⟨hO.trans hIs.1, hsz.trans hIs.2.1, hKeep.2.2.1.trans hIs.2.2⟩,
      hKeep.1.trans hd, hKeep.2.1⟩⟩
  fret _ h hr := by
    cases hPre.symm.trans h
    exact absurd hr (not_isRetiredAcct_of_magic hIs.2.2)

/-- **Deposit wrapper**: a handler that moves tokens from a user account (slot 3, user-signed) into the
    vault (slot 5) and rewrites the DEX account (slot 0) and one state account (slot 1). -/
theorem stepFacts_deposit {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState}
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
  have hP3 := tok_present b P.srcSize
  have hP5 := tok_present b P.dstSize
  have hVa : b.key 5 = (dexOf (b.acct 0)).vaultPda :=
    Auth.vault.trans (congrArg Dex.vaultPda Pre.dexRead.symm)
  refine stepFacts_xfer hInv Pre P hSt ?_
  intro dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  obtain ⟨ne0V, ne1V, ne1D, ne3D, ne5D⟩ := xfer_ne Pre P hSz1 hD hV hDl.2.1 hVi.2.1
  have ⟨hDo, hDs, _⟩ := hDl
  have hk3 : b.key 3 ≠ w.vaultKey := by
    intro h
    obtain rfl : b.acct 3 = vA := same_acct hP3 h hV
    rcases hAuthFact with ho | hd
    · exact w.vaultKey_not_mem_signers hSig (hOwn.symm.trans ho ▸ Auth.signer)
    · exact absurd (hDel.symm.trans hd) (by decide)
  by_cases hk5 : b.key 5 = w.vaultKey
  · obtain rfl : b.acct 5 = vA := same_acct hP5 hk5 hV
    obtain ⟨v', hvc, hvo, hvsz, hvm, hvow, hvst, hvdel, hnov, hvamt, -⟩ := P.dstCommit
    have hAmt : v'.splAmount.toNat = (b.acct 5).splAmount.toNat + amount.toNat := by
      rw [hvamt, UInt64.toNat_add, Nat.mod_eq_of_lt hnov]
    have vInit : v'.isInitSplTokenV1 := ⟨hvo.trans P.dstOwner, hvsz, hvst⟩
    have vMint : v'.splMint = (dexOf dA).quoteMint := hvm.trans (P.dstMintPre.symm.trans hMint)
    by_cases hk0 : b.key 0 = w.dexKey
    · obtain rfl : b.acct 0 = dA := same_acct Pre.dexPresent hk0 hD
      obtain ⟨d', hdc, hdo, hdsz, hdrd⟩ := P.dexCommit
      obtain ⟨d2, hdc2, -, -, hC⟩ := P.conservationCommit hBk
      have hd2 : d2 = d' := Option.some.inj (hdc2.symm.trans hdc)
      subst hd2
      have hdex : dexOf d2 = du (dexOf (b.acct 0)) := hdrd
      obtain ⟨hVb, hMg, hVp, hQm⟩ := hDu (dexOf (b.acct 0))
      have hVn : (dexOf d2).vaultBalance.toNat =
          (dexOf (b.acct 0)).vaultBalance.toNat + amount.toNat := by
        rw [hdex, hVb, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact ⟨d2, v', hk0 ▸ hdc, ⟨hdo.trans hDo, hdsz.trans hDs, by rwa [hdex, hMg]⟩,
        by rwa [hdex, hVp], hC, by rw [hdex, hQm], hk5 ▸ hvc, vInit, by rwa [hdex, hQm],
        hvow.trans hOwn, hvdel.trans hDel, by omega, by omega, fun _ => by omega⟩
    · obtain ⟨d', hdc, hIs, hdex⟩ := dex_kept P hD hDl hk0 ne1D ne3D ne5D
      have hX : (dexOf d').vaultBalance.toNat = (dexOf dA).vaultBalance.toNat := by rw [hdex]
      exact ⟨d', v', hdc, hIs, by rwa [hdex], by rwa [hdex], by rw [hdex], hk5 ▸ hvc, vInit,
        by rwa [hdex], hvow.trans hOwn, hvdel.trans hDel, by omega, by omega, fun _ => by omega⟩
  · obtain ⟨v', hvc, hvo, hvd⟩ := P.others w.vaultKey vA ne0V.symm ne1V.symm hk3.symm (Ne.symm hk5) hV
    have hk0 : b.key 0 ≠ w.dexKey := fun h => hk5 (hVa.trans
      ((congrArg (fun a => (dexOf a).vaultPda) (same_acct Pre.dexPresent h hD)).trans hVk))
    obtain ⟨d', hdc, hIs, hdex⟩ := dex_kept P hD hDl hk0 ne1D ne3D ne5D
    obtain ⟨hI, hM, hO, hDg, hA⟩ := spl_eq_of_data_eq hvo hvd
    have hX : (dexOf d').vaultBalance.toNat = (dexOf dA).vaultBalance.toNat := by rw [hdex]
    have hY : v'.splAmount.toNat = vA.splAmount.toNat := by rw [hA]
    exact ⟨d', v', hdc, hIs, by rwa [hdex], by rwa [hdex], by rw [hdex], hvc, hI.mpr hVi,
      by rwa [hdex, hM], hO.trans hOwn, hDg.trans hDel, by omega, by omega, fun _ => by omega⟩

/-! ## 5. Withdraw wrappers (PDA-signed transfer out of the vault) -/

/-- **Slot-generic withdraw**: the vault slot `sl.vault` is debited (PDA-signed by the DEX's vault
    seeds) into the counterparty slot `sl.counterparty`; the DEX (slot 0) and one state account
    (slot 1) are rewritten. -/
private theorem stepFacts_withdrawGen {w : TypedWorld} {o : LiveOp} (hOut : o.isOutflow = true)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hInv : w.Inv c)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    {α : Type} {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32}
    (b : TxSlotBundle c metas signers ix w.progId 7) (sl : TransferSlots)
    {amount : UInt64} {du : Dex → Dex} {au : α → α} (Auth : Authorization b sl)
    (hPda : b.key sl.vault ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
        pubkeyToBytes (b.key sl.vault))
    (hLeV : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat)
    (Pre : PreGen codec b stSz stMagic)
    (P : PostGen codec b sl.vault sl.counterparty sl.mint amount du au sPost)
    (hDu : ∀ d, amount.toNat ≤ d.vaultBalance.toNat →
      (du d).vaultBalance = d.vaultBalance - amount ∧ (du d).magic = d.magic ∧
      (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint)
    (hSz1 : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165)
    (hSt : DirtyOK w c (commitTx c metas signers sPost) (b.key 1)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have hPS := tok_present b P.srcSize
  have hPD := tok_present b P.dstSize
  have hVa : b.key sl.vault = (dexOf (b.acct 0)).vaultPda :=
    Auth.vault.trans (congrArg Dex.vaultPda Pre.dexRead.symm)
  refine stepFacts_xfer hInv Pre P hSt ?_
  intro dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  obtain ⟨ne0V, ne1V, ne1D, neSD, neDD⟩ := xfer_ne Pre P hSz1 hD hV hDl.2.1 hVi.2.1
  have ⟨hDo, hDs, _⟩ := hDl
  by_cases hkS : b.key sl.vault = w.vaultKey
  · -- the vault is the source: the PDA seeds force the DEX slot to be our DEX
    obtain ⟨bump, hpd⟩ := hPda (hkS ▸ w.vaultKey_not_mem_signers hSig)
    have hk0 : b.key 0 = w.dexKey := (w.vaultPdaTargetSeedUnique (b.key 0) bump (hkS ▸ hpd)).1
    obtain rfl : b.acct sl.vault = vA := same_acct hPS hkS hV
    obtain rfl : b.acct 0 = dA := same_acct Pre.dexPresent hk0 hD
    obtain ⟨v', hvc, hvo, hvsz, hvm, hvow, hvst, hvdel, hfund, hvamt, -⟩ := P.srcCommit
    obtain ⟨d', hdc, hdo, hdsz, hdrd⟩ := P.dexCommit
    obtain ⟨d2, hdc2, -, -, hC⟩ := P.conservationCommit hBk
    have hd2 : d2 = d' := Option.some.inj (hdc2.symm.trans hdc)
    subst hd2
    have hdex : dexOf d2 = du (dexOf (b.acct 0)) := hdrd
    have hLe : amount.toNat ≤ (dexOf (b.acct 0)).vaultBalance.toNat := hLeV
    obtain ⟨hVb, hMg, hVp, hQm⟩ := hDu (dexOf (b.acct 0)) hLe
    have hAmt : v'.splAmount.toNat = (b.acct sl.vault).splAmount.toNat - amount.toNat := by
      rw [hvamt]
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hfund)
    have hVn : (dexOf d2).vaultBalance.toNat = (dexOf (b.acct 0)).vaultBalance.toNat - amount.toNat := by
      rw [hdex, hVb]
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)
    have vMint : v'.splMint = (dexOf (b.acct 0)).quoteMint := hvm.trans (P.srcMintPre.symm.trans hMint)
    exact ⟨d2, v', hk0 ▸ hdc, ⟨hdo.trans hDo, hdsz.trans hDs, by rwa [hdex, hMg]⟩, by rwa [hdex, hVp],
      hC, by rw [hdex, hQm], hkS ▸ hvc, ⟨hvo.trans P.srcOwner, hvsz, hvst⟩, by rwa [hdex, hQm],
      hvow.trans hOwn, hvdel hDel, by omega, by omega, fun h => absurd (hOut.symm.trans h) (by decide)⟩
  have hk0 : b.key 0 ≠ w.dexKey := fun h => hkS (hVa.trans
    ((congrArg (fun a => (dexOf a).vaultPda) (same_acct Pre.dexPresent h hD)).trans hVk))
  obtain ⟨d', hdc, hIs, hdex⟩ := dex_kept P hD hDl hk0 ne1D neSD neDD
  have hX : (dexOf d').vaultBalance.toNat = (dexOf dA).vaultBalance.toNat := by rw [hdex]
  by_cases hkD : b.key sl.counterparty = w.vaultKey
  · -- the vault is the destination of a foreign withdrawal
    obtain rfl : b.acct sl.counterparty = vA := same_acct hPD hkD hV
    obtain ⟨v', hvc, hvo, hvsz, hvm, hvow, hvst, hvdel, hnov, hvamt, -⟩ := P.dstCommit
    have hAmt : v'.splAmount.toNat = (b.acct sl.counterparty).splAmount.toNat + amount.toNat := by
      rw [hvamt, UInt64.toNat_add, Nat.mod_eq_of_lt hnov]
    have vMint : v'.splMint = (dexOf dA).quoteMint := hvm.trans (P.dstMintPre.symm.trans hMint)
    exact ⟨d', v', hdc, hIs, by rwa [hdex], by rwa [hdex], by rw [hdex], hkD ▸ hvc,
      ⟨hvo.trans P.dstOwner, hvsz, hvst⟩, by rwa [hdex], hvow.trans hOwn, hvdel.trans hDel,
      by omega, by omega, fun _ => by omega⟩
  obtain ⟨v', hvc, hvo, hvd⟩ := P.others w.vaultKey vA ne0V.symm ne1V.symm (Ne.symm hkS) (Ne.symm hkD) hV
  obtain ⟨hI, hM, hO, hDg, hA⟩ := spl_eq_of_data_eq hvo hvd
  have hY : v'.splAmount.toNat = vA.splAmount.toNat := by rw [hA]
  exact ⟨d', v', hdc, hIs, by rwa [hdex], by rwa [hdex], by rw [hdex], hvc, hI.mpr hVi,
    by rwa [hdex, hM], hO.trans hOwn, hDg.trans hDel, by omega, by omega, fun _ => by omega⟩

/-- **Withdraw wrapper**: a handler that moves tokens out of the vault (slot 5, PDA-signed by the DEX's
    vault seeds) into a destination (slot 3) and rewrites the DEX account (slot 0) and one state
    account (slot 1). -/
theorem stepFacts_withdraw {w : TypedWorld} {o : LiveOp} (hOut : o.isOutflow = true)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState}
    (hInv : w.Inv c)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    {α : Type} {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32}
    (b : TxSlotBundle c metas signers ix w.progId 7)
    {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (Auth : Authorization b vaultSlots)
    (hPda : b.key 5 ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
        pubkeyToBytes (b.key 5))
    (hLeV : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat)
    (Pre : PreGen codec b stSz stMagic) (P : PostGen codec b 5 3 4 amount du au sPost)
    (hDu : ∀ d, amount.toNat ≤ d.vaultBalance.toNat →
      (du d).vaultBalance = d.vaultBalance - amount ∧ (du d).magic = d.magic ∧
      (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint)
    (hSz1 : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165)
    (hSt : DirtyOK w c (commitTx c metas signers sPost) (b.key 1)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) :=
  stepFacts_withdrawGen hOut hInv hSig b vaultSlots Auth hPda hLeV Pre P hDu hSz1 hSt

/-- **Reward-slot withdraw wrapper** (vault slot 4, destination slot 5, mint slot 3): a handler that
    moves tokens out of the vault (PDA-signed by the DEX's vault seeds) into the destination and
    rewrites the DEX account (slot 0) and one state account (slot 1). -/
theorem stepFacts_withdrawRw {w : TypedWorld} {o : LiveOp} (hOut : o.isOutflow = true)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState}
    (hInv : w.Inv c)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    {α : Type} {codec : TypedStructCodec α} {stSz : UInt64} {stMagic : UInt32}
    (b : TxSlotBundle c metas signers ix w.progId 7)
    {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (Auth : Authorization b rewardSlots)
    (hPda : b.key 4 ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
        pubkeyToBytes (b.key 4))
    (hLeV : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat)
    (Pre : PreGen codec b stSz stMagic) (P : PostGen codec b 4 5 3 amount du au sPost)
    (hDu : ∀ d, amount.toNat ≤ d.vaultBalance.toNat →
      (du d).vaultBalance = d.vaultBalance - amount ∧ (du d).magic = d.magic ∧
      (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint)
    (hSz1 : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165)
    (hSt : DirtyOK w c (commitTx c metas signers sPost) (b.key 1)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) :=
  stepFacts_withdrawGen hOut hInv hSig b rewardSlots Auth hPda hLeV Pre P hDu hSz1 hSt

/-! ## 6. Market-slot dirty certificate from a typed update, and the market-record handlers -/

/-- Market state slot rewritten by a typed record update `au` that keeps DEX link, authority keys,
    magic and the global market invariant. -/
theorem dirtyOK_market_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : w.Inv c) (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = Market.size.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_MARKET)
    {au : Market → Market}
    (hAu : ∀ m, (au m).dex = m.dex ∧ mktFrozenFields (au m) = mktFrozenFields m ∧
      (au m).magic = m.magic ∧ (MktGlobalInv m → MktGlobalInv (au m)))
    (har : Market.readBytes post.data = au (Market.readBytes pre.data)) : DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, _⟩ := id hInv
  have hIs : IsMktAcct w.progId pre := ⟨hOwn, hSize, hMag⟩
  have hm : mktOf post = au (mktOf pre) := har
  exact dirtyOK_market hPre hPost hO hsz hIs (hm ▸ hAu (mktOf pre)) (hMk k pre hPre hIs)

/-- The market state slot (slot 1) of a vault transfer whose typed update keeps the DEX link,
    authority keys, magic and the global market invariant is a `DirtyOK` key. -/
private theorem dirtyOK_mktSlot {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} (hInv : w.Inv c)
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {au : Market → Market}
    (Pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (Post : PostGen (svm_codec Market) b src dst mint amount du au sPost)
    (hAu : ∀ m, (au m).dex = m.dex ∧ mktFrozenFields (au m) = mktFrozenFields m ∧
      (au m).magic = m.magic ∧ (MktGlobalInv m → MktGlobalInv (au m))) :
    DirtyOK w c (commitTx c metas signers sPost) (b.key 1) := by
  obtain ⟨_, hac, hao, hasz, har⟩ := Post.stateCommit
  exact dirtyOK_market_upd hInv Pre.stPresent hac hao hasz Pre.stOwner Pre.stSize Pre.stMagic hAu har

/-- **Op 8** (`depositInsurance`): the unconditional wire. -/
theorem handleDepositInsurance_pres (w : TypedWorld) : HandlerPres w .depositInsurance := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post⟩ := handleDepositInsurance_gen hB hPol hRun
  exact stepFacts_deposit hInv hSig b Auth hAuthF Pre Post (fun d => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨by decide, by decide⟩ (dirtyOK_mktSlot hInv Pre Post fun m => ⟨rfl, rfl, rfl, id⟩)

/-- **Op 9** (`withdrawInsurance`): the unconditional wire. -/
theorem handleWithdrawInsurance_pres (w : TypedWorld) : HandlerPres w .withdrawInsurance := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawInsurance_gen hB hPol hRun
  exact stepFacts_withdraw rfl hInv hSig b Auth hPda hLeV Pre Post (fun d _ => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨by decide, by decide⟩ (dirtyOK_mktSlot hInv Pre Post fun m => ⟨rfl, rfl, rfl, id⟩)

/-- **Op 24** (`depositBuffer`): the unconditional wire. -/
theorem handleDepositBuffer_pres (w : TypedWorld) : HandlerPres w .depositBuffer := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post⟩ := handleDepositBuffer_gen hB hPol hRun
  exact stepFacts_deposit hInv hSig b Auth hAuthF Pre Post (fun d => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨by decide, by decide⟩ (dirtyOK_mktSlot hInv Pre Post fun m => ⟨rfl, rfl, rfl, id⟩)

/-- **Op 25** (`withdrawBuffer`): the unconditional wire. -/
theorem handleWithdrawBuffer_pres (w : TypedWorld) : HandlerPres w .withdrawBuffer := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawBuffer_gen hB hPol hRun
  exact stepFacts_withdraw rfl hInv hSig b Auth hPda hLeV Pre Post (fun d _ => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨by decide, by decide⟩ (dirtyOK_mktSlot hInv Pre Post fun m => ⟨rfl, rfl, rfl, id⟩)

/-- **Op 21** (`claimReward`): the unconditional wire. -/
theorem handleClaimReward_pres (w : TypedWorld) : HandlerPres w .claimReward := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleClaimReward_gen hB hPol hRun
  exact stepFacts_withdrawRw (o := .claimReward) rfl hInv hSig b Auth hPda hLeV Pre Post
    (fun d _ => ⟨rfl, rfl, rfl, rfl⟩) ⟨by decide, by decide⟩
    (dirtyOK_mktSlot hInv Pre Post fun m => ⟨rfl, rfl, rfl, id⟩)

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
  obtain ⟨dA, vA, hdA, -, -, -, hvA, hvInit, -, -, hvDel, -, -, -⟩ := id hInv
  obtain ⟨hPda, ⟨src', hSrcC, hSI, -, -, hSM, hSO, -, -, hSD, hSLe, hSAmt⟩,
    ⟨dst', hDstC, hDI, -, -, hDM, hDO, -, hDD, -, hDOv, hDAmt⟩, hOther⟩ :=
    commitTx_tokenTransferCheckedSigned_general_ok hB hPol S hHand hCaller hSpLo hSpHi hSeedLo hSeedNW hOk
  have e2 : c.acctOrEmpty w.vaultKey = vA := acctOrEmpty_some_eq hvA
  have bal {a : ChainAcct} (h : (commitTx c metas signers sPost).accts w.vaultKey = some a) :
      w.splBal (commitTx c metas signers sPost) = a.splAmount.toNat := by
    simp only [TypedWorld.splBal, acctOrEmpty_some_eq h]
  have bal0 : w.splBal c = vA.splAmount.toNat := by simp only [TypedWorld.splBal, e2]
  -- seed uniqueness whenever the signer is the vault (it can never be a transaction signer)
  have seedOf (hAuth : (metas[S.iAuth]'S.hiAuth).key = w.vaultKey) :
      readPubkey sMid keySeedPtr = w.dexKey ∧ bump = w.vaultBump :=
    w.vaultPdaTargetSeedUnique _ bump (hAuth ▸ hPda (hAuth ▸ w.vaultKey_not_mem_signers hSig))
  refine ⟨fun hAuth => ?_, fun hSeed => ?_⟩
  · have hSrcKey : (metas[S.iSrc]'S.hiSrc).key = w.vaultKey := hSrcAuth.trans hAuth
    obtain rfl : S.srcAcct = vA := Option.some.inj ((hSrcKey ▸ S.hSrcGet).symm.trans hvA)
    have hNat : src'.splAmount.toNat = S.srcAcct.splAmount.toNat - amount.toNat := by
      rw [hSAmt]
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSLe)
    have hB' := bal (hSrcKey ▸ hSrcC)
    exact ⟨S.srcAcct, src', hvA, hSrcKey ▸ hSrcC, hSI, hSM, hSO, hSD hvDel, hSLe, hNat, by omega,
      seedOf hAuth⟩
  have hAuthNe : (metas[S.iAuth]'S.hiAuth).key ≠ w.vaultKey := fun h => hSeed (seedOf h).1
  have hSrcNe : (metas[S.iSrc]'S.hiSrc).key ≠ w.vaultKey := hSrcAuth ▸ hAuthNe
  have hDexEq : (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey :=
    (hOther w.dexKey dA (Ne.symm hDexNeSrc) (Ne.symm hDexNeDst) hdA (hMid _ _ (Or.inr rfl) hdA)).trans hdA.symm
  refine ⟨hAuthNe, hSrcNe, ?_⟩
  by_cases hd : (metas[S.iDst]'S.hiDst).key = w.vaultKey
  · obtain rfl : S.dstAcct = vA := Option.some.inj ((hd ▸ S.hDstGet).symm.trans hvA)
    have hAdd : S.dstAcct.splAmount.toNat ≤ dst'.splAmount.toNat := by
      rw [hDAmt, UInt64.toNat_add, Nat.mod_eq_of_lt hDOv]
      omega
    have hB' := bal (hd ▸ hDstC)
    exact ⟨S.dstAcct, dst', hvA, hd ▸ hDstC, hDI, hDM, hDO, hDD.trans hvDel, hAdd, by omega, hDexEq⟩
  have hKept : (commitTx c metas signers sPost).accts w.vaultKey = some vA :=
    hOther w.vaultKey vA (Ne.symm hSrcNe) (Ne.symm hd) hvA (hMid _ _ (Or.inl rfl) hvA)
  exact ⟨vA, vA, hvA, hKept, hvInit, rfl, rfl, hvDel, Nat.le_refl _, (bal hKept).trans bal0.symm ▸ Nat.le_refl _,
    hDexEq⟩

/-! ## 8. Portfolio dirty-key certificates (shared by Op 6 / Op 7) -/

/-- Portfolio state slot rewritten by a typed header update `au` that keeps the DEX link and
    `totalLockedMm`, with every leg slot byte-identical: the global portfolio invariant (`PflMmExact`)
    survives. -/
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
  have hSzM : pre.data.size ≠ Market.size.toNat := hSize ▸ by decide
  have hpf : pflOf post = au (pflOf pre) := har
  obtain ⟨hDx, hLk⟩ := hAu (pflOf pre)
  refine ⟨fun _ h hm _ => ?_, fun _ h _ hd => ?_, fun _ h hm _ => ?_, fun _ h hr => ?_⟩
  · cases hPost.symm.trans h
    exact absurd hm (not_isMktAcct_of_size_ne (hsz ▸ hSzM))
  · cases hPost.symm.trans h
    have hEx := hPf k pre hPre ⟨hOwn, hSize, hMag⟩ (hDx ▸ hpf ▸ hd)
    unfold PflMmExact TypedChainComposition.legSum at hEx ⊢
    rw [hpf, hLk, hEx]
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      rw [show legOf post j = legOf pre j from hLeg j (List.mem_range.mp hj)])
  · cases hPre.symm.trans h
    exact absurd hm (not_isMktAcct_of_size_ne hSzM)
  · cases hPre.symm.trans h
    exact absurd hr (not_isRetiredAcct_of_magic hMag)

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
  unfold legOf LeanSVM.Verify.TypedStructArray.readSlotBytes
  rw [sliceBytes_congrB (a := a'.data) (b := a.data) _ _ ?_]
  intro k hk
  have hT : portfolioLayout.totalSize.toNat = 976 := by decide
  have hH : PortfolioHeader.size.toNat = 144 := by decide
  have hHd : portfolioLayout.hdr.size.toNat = 144 := by decide
  have hSt : portfolioLayout.stride.toNat = 104 := by decide
  have hFit := portfolioLayout.hElemFit
  unfold LeanSVM.Verify.TypedStructArray.slotOffNat
  rw [hSt] at hFit ⊢
  exact h _ (by omega) (by omega)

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
      byteArrayRead post.data i = byteArrayRead pre.data i) : DirtyOK w c c' k :=
  dirtyOK_portfolio_upd hInv hPre hPost hsz hOwn hSize hMag hAu har fun _ hj => legOf_congrB hLegs hj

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

/-- **Op 7** (`withdrawCollateral`): the unconditional wire. -/
theorem handleWithdrawCollateral_pres (w : TypedWorld) : HandlerPres w .withdrawCollateral := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun
  obtain ⟨b, Auth, -, -, hPda, hLeV, Pre, Post, a1, hac1, hLegs⟩ :=
    handleWithdrawCollateral_gen hB hPol hRun
  obtain ⟨a2, hac, -, hasz, har⟩ := Post.stateCommit
  cases hac1.symm.trans hac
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
